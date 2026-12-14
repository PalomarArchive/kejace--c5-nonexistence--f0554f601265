module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingPolePath
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZA10SemiInvEngine
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3N0Alg

/-!
# World II, Subcase S2, `Sing`: Complete Unconditional Closure of `{1, 2, 3}` & `{0, 1, 2}` (`World2S2ZSparsePartialW3N0Close`)

Implements **Theorem 2** of `docs/conjectures/o1-s2z-pilot-g3-uncond.md` in 100% pure-kernel Lean 4
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`),
unconditionally closing **all 2,048 supports** of `{1, 2, 3}` and `{0, 1, 2}` (`n₀ ∈ {0, 3}`)
on Open Input #2 (`SingData Q`) — completely self-contained (requires NEITHER `polePath` NOR Lane `J_c`,
ZERO genericity, ZERO `layBPerturb`, ZERO `DoublePoleVanishData`)!

## Structure
1. **Section 1 — Self-Contained `SingData` Primitives (`n₀ = 0`):**
   - `false_of_dr_two_coords_vanish_n0c`: universal two-coordinate `Dr` kill on `SingData Q` with `c = 0`.
   - `false_of_unbounded_excess_n0c`: irreducibility + `fullSupport` kill from unbounded excess order in `F = {lagW3 0}`.
   - `pair_cross_polyCombo_n0c` & `dr_pair_of_sing_polyCombo_n0c`: exact first-order cross-identity and
     `s = 1` vs `s = -1` `Dr`-identity for `Rem = S_p * shiftPolyBT U (killVarBT top4V Q) - P_p * shiftPolyBT U (pderiv top4V Q)`
     with `S_p, P_p ∈ K[X (lagW3 0)]` across `{1, 2, 3, 4}`.
2. **Section 2 — Arbitrary-`deg₆` `{1, 2, 3, 4}`-Invariant Classification (`semiInv_123_a0_classify_any_deg6`):**
   - Uses `(X 1, X 2, X 6)`-grading + a one-line second-derivative identity killing `X 1 * X 2` +
     `semiInv_123_a0_classify_n0c` to classify every homogeneous `{1, 2, 3, 4}`-invariant
     `P : MvPolynomial (Fin 10) K` that is multiaffine in `k ≠ 6` (arbitrary degree in `X 6 = X (lagW3 0)`):
     `P = C α * X 6^d + C β * X 6^(d-1) * P1Poly g + C γ * X 6^(d-2) * E2PolyN0 (g 1) ε`.
3. **Section 3 — `U`-Elimination Wrapper for `false_of_dr_E2PolyN0_234` (`false_of_dr_E2_U_combo_234_n0c`):**
   - Kills `Dr'.degreeOf (lagW3 0) = 0` via `t ↦ η t` on `(2, 3)` (`edgeV 6` has `bit 0 = true`, so `U` is
     constant in `t`!), then sets `U = 0` via `v5Init 24` without changing `Dr'(lowEta η 1..4)` or `zShiftL η 4..9`,
     and feeds directly into `false_of_dr_E2PolyN0_234_n0c`!
4. **Section 4 — Unified Excess-Order Closure & Master Theorem 2 (`false_of_sing_w3SuppEq_123_of_c_zero`, `false_of_sing_w3SuppEq_012_of_c_zero`):**
   - Uses committed `kerImgClosure_n0_a012_ne_zero_dichotomy`, `kerImgClosure_n0_a012_zero_dichotomy`,
     `uCov15N0_dot_tauUp_eq`, `surj_S1N0_of_n0`, `surj_S1N0_1_of_n0_a012`, plus self-contained `coupledKerImgClosure`
     Face-1 lifts to close ALL of Cases A, B, and C (`∀ a : Fin 6 → K`) once `c = 0` on `SingData Q`!
   - Transports `{1, 2, 3}` to `{0, 1, 2}` via `revDirPoly`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube Matrix
open Function (update update_self update_of_ne update_eq_self update_apply)
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revVertex revDirPoly revVertex_lagW3)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Self-Contained `SingData` Primitives (`n₀ = 0`) -/

private theorem wt_ins_true_n0c (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by
  revert m v; decide

private theorem wt_ins_true_top_n0c (m : Fin 5) :
    Cube.weight (Fin.insertNth m true top4V : Vertex 5) = 5 := by
  revert m; decide

private theorem top4_eq_n0c : PoleJetGood.top4 = top4V := by decide

private theorem up_eq_n0c (m : Fin 5) (v : Vertex 4) :
    PoleJetGood.up m v = Fin.insertNth m true v := by
  revert m v; decide

private theorem missCoord_ins_true_lagW3_n0c (m : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth m true (lagW3 q)) = m.succAbove q := by
  revert m q; decide

private theorem lagIdx_lagW3_n0c (q : Fin 4) : PoleJetGood.lagIdx (lagW3 q) = q := by
  revert q; decide

private theorem exists_lagW3_of_wt3_n0c {v : Vertex 4} (hv : Cube.weight v = 3) :
    ∃ q : Fin 4, v = lagW3 q := by
  revert v hv; decide

private theorem eq_top4V_of_wt_gt3_n0c {v : Vertex 4} (h2 : ¬ Cube.weight v ≤ 2) (h3 : Cube.weight v ≠ 3) :
    v = top4V := by
  revert v h2 h3; decide

private theorem lagW3_ne_top4V_n0c (q : Fin 4) : lagW3 q ≠ top4V := by
  revert q; decide

private theorem lagW3_inj_n0c {a b : Fin 4} (h : lagW3 a = lagW3 b) : a = b := by
  revert a b h; decide

private theorem filter_wt3_eq_image_lagW3_n0c :
    Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) = Finset.image lagW3 Finset.univ := by
  decide

private theorem wt_ins_false_top_n0c (m : Fin 5) :
    Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by
  revert m; decide

private theorem wt_singV_n0c (p : Fin 4) : Cube.weight (singV p) = 1 := by
  revert p; decide

private theorem singV_ne_of_ne_n0c {p₁ p₂ : Fin 4} (h : p₁ ≠ p₂) : singV p₂ ≠ singV p₁ := by
  revert p₁ p₂ h; decide

private theorem bot4V_ne_singV_n0c (p : Fin 4) : bot4V ≠ singV p := by
  revert p; decide

private theorem top4V_ne_singV_n0c (p : Fin 4) : top4V ≠ singV p := by
  revert p; decide

private theorem wt_pair_n0c {p₁ p₂ : Fin 4} (h : p₁ ≠ p₂) :
    Cube.weight (fun i : Fin 4 ↦ decide (i = p₁ ∨ i = p₂)) = 2 := by
  revert p₁ p₂ h; decide

private theorem weightFin5_val_n0c (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

private theorem v16_cases_n0c (v : Vertex 4) :
    v = top4V ∨ v = bot4V ∨ v = singV 0 ∨ v = singV 1 ∨ v = singV 2 ∨ v = singV 3 ∨
    v = w2V 0 ∨ v = w2V 1 ∨ v = w2V 2 ∨ v = w2V 3 ∨ v = w2V 4 ∨ v = w2V 5 ∨
    v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 := by
  revert v; decide

private theorem v_cases_tauUp_n0c (i : Fin 5) (v : Vertex 4) :
    v = top4V ∨ v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 ∨
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) i true v : Vertex 5) < 4 := by
  revert i v; decide

private theorem not_wt_lt4_ins_true_top_n0c (i : Fin 5) :
    ¬ Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) i true top4V : Vertex 5) < 4 := by
  revert i; decide

private theorem not_wt_eq4_ins_true_top_n0c (i : Fin 5) :
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) i true top4V : Vertex 5) ≠ 4 := by
  revert i; decide

private theorem wt_ins_false_lagW3_n0c (i : Fin 5) (q p : Fin 4) :
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) (i.succAbove q) false (lagW3 p) : Vertex 5) = 3 := by
  revert i q p; decide

private theorem wt_ins_true_lagW3_n0c (i : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) i true (lagW3 q) : Vertex 5) = 4 := by
  revert i q; decide

private theorem lagW3_ne_bot4V_n0c (q : Fin 4) : lagW3 q ≠ bot4V := by
  revert q; decide

private theorem lagW3_ne_singV_n0c (q p : Fin 4) : lagW3 q ≠ singV p := by
  revert q p; decide

private theorem lagW3_ne_w2V_n0c (q : Fin 4) (k : Fin 6) : lagW3 q ≠ w2V k := by
  revert q k; decide

private theorem mem_S1N0_cases_n0c (i : Fin 5) (hi : i ∈ S1N0) :
    i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i hi; decide

private theorem mem_S1N0_1_cases_n0c (i : Fin 5) (hi : i ∈ S1N0_1) :
    i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i hi; decide

private theorem degreeOf_X_of_ne_n0c {σ : Type*} [DecidableEq σ] {a b : σ} (h : a ≠ b) :
    (X b : MvPolynomial σ K).degreeOf a = 0 := by
  rw [MvPolynomial.degreeOf_X, ite_eq_right h]

private theorem isHomog_sum_eq_n0c {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

private theorem isHomogeneous_pderiv_n0c {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {d : ℕ} (i : σ) (h : P.IsHomogeneous d) :
    (pderiv i P).IsHomogeneous (d - 1) := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hP0 : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hs (by rw [h0, zero_mul])
  have hsd := isHomog_sum_eq_n0c h hP0
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hsd
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]; omega

private theorem homogPartBT_zero_eq_C_n0c {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ K) :
    homogPartBT 0 P = C (P.coeff 0) := by
  ext s; rw [coeff_homogPartBT, coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    have hpos : s.sum (fun _ e ↦ e) ≠ 0 := by
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
      have h1 := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
      have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
    rw [ite_eq_right hpos]

private theorem eval_zero_eq_coeff_zero_n0c {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ K) : eval (0 : σ → K) P = P.coeff 0 := by
  rw [MvPolynomial.eval_eq]
  by_cases h0 : (0 : σ →₀ ℕ) ∈ P.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs0
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hp : (∏ i ∈ s.support, (0 : σ → K) i ^ s i) = 0 :=
        Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv))
      rw [hp, mul_zero]
    · intro hnot; exact absurd h0 hnot
  · rw [notMem_support_iff.mp h0]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs0 : s ≠ 0 := fun h ↦ h0 (h ▸ hs)
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs0
    have hp : (∏ i ∈ s.support, (0 : σ → K) i ^ s i) = 0 :=
      Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv))
    rw [hp, mul_zero]

private theorem shiftPolyBT_coeff_zero_n0c {σ : Type*} [DecidableEq σ] (U : σ → K)
    (P : MvPolynomial σ K) : (shiftPolyBT U P).coeff 0 = eval U P := by
  rw [← eval_zero_eq_coeff_zero_n0c]
  unfold shiftPolyBT
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, Pi.zero_apply, zero_add, ih]

private theorem homogPartBT_zero_n0c {σ : Type*} [DecidableEq σ] (m : ℕ) :
    homogPartBT m (0 : MvPolynomial σ K) = 0 := by
  ext s; rw [coeff_homogPartBT]; simp

private theorem eval_smul_of_isHomog_n0c {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) (t : K) (w : σ → K) :
    eval (t • w) P = t ^ d * eval w P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_n0c h (MvPolynomial.mem_support_iff.mp hs)
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ a ∈ s.support, s a = d := hsd
  rw [hsum]; ring

private theorem eval_aeval_n0c {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (y : τ → K) :
    MvPolynomial.eval y (aeval f P) = MvPolynomial.eval (fun a ↦ MvPolynomial.eval y (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval_eval₂_n0c {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (y : τ → K) :
    MvPolynomial.eval y (eval₂ C f P) = MvPolynomial.eval (fun a ↦ MvPolynomial.eval y (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]

private theorem eval_shiftPolyBT_n0c {σ : Type*} [DecidableEq σ] (base w : σ → K) (F : MvPolynomial σ K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem midProf_add_n0c (m₁ m₂ : Fin 3 → K) (v : Vertex 4) :
    midProf (fun i ↦ m₁ i + m₂ i) v = midProf m₁ v + midProf m₂ v := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hw : weightFin5 v = 0 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 4 := Fin.ext h; simp [midProf, hw]

private theorem midProf_smul_n0c (t : K) (Δ : Fin 3 → K) (v : Vertex 4) :
    midProf (fun i ↦ t * Δ i) v = t * midProf Δ v := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hw : weightFin5 v = 0 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 4 := Fin.ext h; simp [midProf, hw]

private theorem eval₂_poly_ray_coeff_n0c {σ : Type*} [DecidableEq σ] [Fintype σ]
    (F : MvPolynomial σ K) (w : σ → K) (d : ℕ) :
    (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X) F).coeff d =
      eval w (homogPartBT d F) := by
  classical
  have hsum_ev :
      MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X) F =
        ∑ s ∈ F.support, MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X)
          (monomial s (F.coeff s)) := by
    conv_lhs => rw [MvPolynomial.as_sum F]
    exact map_sum (MvPolynomial.eval₂Hom Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X)) _ _
  rw [hsum_ev, Polynomial.finsetSum_coeff, eval_eq']
  have hmon (s : σ →₀ ℕ) :
      (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X)
        (monomial s (F.coeff s))).coeff d =
      if s.sum (fun _ e ↦ e) = d then F.coeff s * ∏ v ∈ s.support, w v ^ s v else 0 := by
    rw [eval₂_monomial, Finsupp.prod]
    have hprod : (∏ v ∈ s.support, (Polynomial.C (w v) * Polynomial.X) ^ s v) =
        Polynomial.C (∏ v ∈ s.support, w v ^ s v) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]; rfl
    rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hsd : s.sum (fun _ e ↦ e) = d
    · rw [ite_eq_left hsd.symm, ite_eq_left hsd]
    · rw [ite_eq_right (Ne.symm hsd), ite_eq_right hsd]
  simp_rw [hmon]; rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun s hs ↦ ?_
  · ext s; simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, coeff_homogPartBT]
    by_cases hsd : s.sum (fun _ e ↦ e) = d <;> simp [hsd]
  · have hsd : s.sum (fun _ e ↦ e) = d :=
      isHomog_sum_eq_n0c (homogPartBT_isHomogeneous d F) (MvPolynomial.mem_support_iff.mp hs)
    rw [coeff_homogPartBT, ite_eq_left hsd]; congr 1
    exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero]

private theorem eval₂_poly_ray_eval_n0c {σ : Type*} (F : MvPolynomial σ K) (w : σ → K) (t : K) :
    (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X) F).eval t =
      eval (fun v ↦ t * w v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a v ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, eval_X, ih]; ring

private theorem eval_homogPartBT_trans_of_globalMinOrder_n0c [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hCQ : AllDegCandidate Q)
    (m : Fin 3 → K) (w : Vertex 4 → K) (Δm : Fin 3 → K) :
    eval (w + midProf Δm)
      (homogPartBT (globalMinOrderBT hCQ) (shiftPolyBT (midProf m) (botTopDisc Q))) =
    eval w
      (homogPartBT (globalMinOrderBT hCQ) (shiftPolyBT (midProf m) (botTopDisc Q))) := by
  set F := botTopDisc Q
  set r := globalMinOrderBT hCQ
  have hvan : ∀ (m' : Fin 3 → K) (k : ℕ), k < r → homogPartBT k (shiftPolyBT (midProf m') F) = 0 :=
    fun m' k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCQ hk m'
  let P2 : MvPolynomial (Fin 2) K :=
    MvPolynomial.eval₂ MvPolynomial.C
      (fun v ↦ MvPolynomial.C (midProf m v) + MvPolynomial.C (midProf Δm v) * X 0 +
        MvPolynomial.C (w v) * X 1) F
  have hP2_eval (u t : K) : eval ![u, t] P2 =
      eval (fun v ↦ midProf m v + u * midProf Δm v + t * w v) F := by
    have hgen (G : MvPolynomial (Vertex 4) K) :
        eval ![u, t] (MvPolynomial.eval₂ MvPolynomial.C
          (fun v ↦ MvPolynomial.C (midProf m v) + MvPolynomial.C (midProf Δm v) * X 0 +
            MvPolynomial.C (w v) * X 1) G) =
        eval (fun v ↦ midProf m v + u * midProf Δm v + t * w v) G := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ih]; ring
    exact hgen F
  have hP2_coeff (a b : ℕ) (hb : b < r) : P2.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
    have hcoeff_u (u : K) :
        (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then Polynomial.C u else Polynomial.X) P2).coeff b = 0 := by
      set q1 : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then Polynomial.C u else Polynomial.X) P2
      set q2 : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X)
          (shiftPolyBT (midProf (fun i ↦ m i + u * Δm i)) F)
      have hq_eq : q1 = q2 := Polynomial.funext fun t ↦ by
        have h1 : q1.eval t = eval ![u, t] P2 := by
          have hgen (G : MvPolynomial (Fin 2) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then Polynomial.C u else Polynomial.X) G).eval t =
                eval ![u, t] G := by
            induction G using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
            | mul_X p i ih =>
              fin_cases i <;>
                simp [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                  map_mul, eval_X, ih]
          exact hgen P2
        rw [h1, hP2_eval, eval₂_poly_ray_eval_n0c, eval_shiftPolyBT_n0c]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
        rw [midProf_add_n0c, midProf_smul_n0c]; ring
      rw [hq_eq, eval₂_poly_ray_coeff_n0c, hvan _ b hb, map_zero]
    let pu : Polynomial K :=
      ∑ s ∈ P2.support.filter (fun s : Fin 2 →₀ ℕ ↦ s 1 = b),
        Polynomial.C (P2.coeff s) * Polynomial.X ^ (s 0)
    have hpu_eval (u : K) : pu.eval u = 0 := by
      have hq_sum : (MvPolynomial.eval₂ Polynomial.C
          (fun i : Fin 2 ↦ if i = 0 then Polynomial.C u else Polynomial.X) P2).coeff b = pu.eval u := by
        have h1 : MvPolynomial.eval₂ Polynomial.C
            (fun i : Fin 2 ↦ if i = 0 then Polynomial.C u else Polynomial.X) P2 =
            ∑ s ∈ P2.support, MvPolynomial.eval₂ Polynomial.C
              (fun i : Fin 2 ↦ if i = 0 then Polynomial.C u else Polynomial.X) (monomial s (P2.coeff s)) := by
          conv_lhs => rw [MvPolynomial.as_sum P2]
          exact map_sum (MvPolynomial.eval₂Hom Polynomial.C _) _ _
        rw [h1, Polynomial.finsetSum_coeff]
        have hmon (s : Fin 2 →₀ ℕ) :
            (MvPolynomial.eval₂ Polynomial.C
              (fun i : Fin 2 ↦ if i = 0 then Polynomial.C u else Polynomial.X)
              (monomial s (P2.coeff s))).coeff b =
            if s 1 = b then P2.coeff s * u ^ s 0 else 0 := by
          rw [eval₂_monomial]
          have hfp : s.prod (fun (i : Fin 2) e ↦ (if i = 0 then Polynomial.C u else Polynomial.X) ^ e) =
              Polynomial.C (u ^ s 0) * Polynomial.X ^ s 1 := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _)]
            simp [Fin.prod_univ_two, map_pow]
          rw [hfp, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases hs1 : s 1 = b
          · rw [ite_eq_left hs1.symm, ite_eq_left hs1]
          · rw [ite_eq_right (Ne.symm hs1), ite_eq_right hs1]
        simp_rw [hmon, ← Finset.sum_filter]
        dsimp only [pu]; simp [Polynomial.eval_finsetSum]
      rw [← hq_sum]; exact hcoeff_u u
    have hpu0 : pu = 0 := Polynomial.funext fun u ↦ by rw [hpu_eval u, Polynomial.eval_zero]
    have hca := congrArg (fun p : Polynomial K ↦ p.coeff a) hpu0
    rw [Polynomial.coeff_zero] at hca
    dsimp only [pu] at hca
    rw [Polynomial.finsetSum_coeff] at hca
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hca
    set s0 : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
    have hs0_0 : s0 0 = a := by simp [s0]
    have hs0_1 : s0 1 = b := by simp [s0]
    by_cases hmem : s0 ∈ P2.support
    · rw [Finset.sum_eq_single s0] at hca
      · rwa [hs0_0, ite_eq_left rfl] at hca
      · intro s hs hne
        have hs1 : s 1 = b := (Finset.mem_filter.mp hs).2
        refine ite_eq_right fun ha ↦ hne ?_
        ext i; fin_cases i
        · exact ha.symm.trans hs0_0.symm
        · exact hs1.trans hs0_1.symm
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs0_1⟩) hnot
    · exact Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hmem)
  let qDiag : Polynomial K := MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 2 ↦ Polynomial.X) P2
  let qAxis : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X) P2
  have hDiag_eq : qDiag.coeff r =
      eval (w + midProf Δm) (homogPartBT r (shiftPolyBT (midProf m) F)) := by
    have heq : qDiag = MvPolynomial.eval₂ Polynomial.C
        (fun v ↦ Polynomial.C ((w + midProf Δm) v) * Polynomial.X) (shiftPolyBT (midProf m) F) :=
      Polynomial.funext fun t ↦ by
        have h1 : qDiag.eval t = eval ![t, t] P2 := by
          have hgen (G : MvPolynomial (Fin 2) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 2 ↦ Polynomial.X) G).eval t = eval ![t, t] G := by
            induction G using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
            | mul_X p i ih =>
              fin_cases i <;> simp [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_X, map_mul, eval_X, ih]
          exact hgen P2
        rw [h1, hP2_eval, eval₂_poly_ray_eval_n0c, eval_shiftPolyBT_n0c]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ by simp only [Pi.add_apply]; ring)
    rw [heq, eval₂_poly_ray_coeff_n0c]
  have hAxis_eq : qAxis.coeff r = eval w (homogPartBT r (shiftPolyBT (midProf m) F)) := by
    have heq : qAxis = MvPolynomial.eval₂ Polynomial.C
        (fun v ↦ Polynomial.C (w v) * Polynomial.X) (shiftPolyBT (midProf m) F) :=
      Polynomial.funext fun t ↦ by
        have h1 : qAxis.eval t = eval ![0, t] P2 := by
          have hgen (G : MvPolynomial (Fin 2) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X) G).eval t =
                eval ![0, t] G := by
            induction G using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
            | mul_X p i ih =>
              fin_cases i <;>
                simp [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_zero, Polynomial.eval_X,
                  map_mul, eval_X, ih]
          exact hgen P2
        rw [h1, hP2_eval, eval₂_poly_ray_eval_n0c, eval_shiftPolyBT_n0c]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ by ring)
    rw [heq, eval₂_poly_ray_coeff_n0c]
  rw [← hDiag_eq, ← hAxis_eq]
  have hD_c : qDiag.coeff r = P2.coeff (Finsupp.single 1 r) := by
    have h1 : qDiag = ∑ s ∈ P2.support,
        MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 2 ↦ Polynomial.X) (monomial s (P2.coeff s)) := by
      dsimp only [qDiag]; conv_lhs => rw [MvPolynomial.as_sum P2]
      exact map_sum (MvPolynomial.eval₂Hom Polynomial.C _) _ _
    rw [h1, Polynomial.finsetSum_coeff]
    have hmon (s : Fin 2 →₀ ℕ) :
        (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 2 ↦ Polynomial.X) (monomial s (P2.coeff s))).coeff r =
          if s 0 + s 1 = r then P2.coeff s else 0 := by
      rw [eval₂_monomial]
      have hfp : s.prod (fun (_ : Fin 2) e ↦ (Polynomial.X : Polynomial K) ^ e) =
          Polynomial.X ^ (s 0 + s 1) := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _)]
        simp [Fin.prod_univ_two, pow_add]
      rw [hfp, Polynomial.coeff_C_mul_X_pow]
      by_cases hsum : s 0 + s 1 = r
      · rw [ite_eq_left hsum.symm, ite_eq_left hsum]
      · rw [ite_eq_right (Ne.symm hsum), ite_eq_right hsum]
    simp_rw [hmon]
    have hsplit (s : Fin 2 →₀ ℕ) : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    by_cases hmem : Finsupp.single (1 : Fin 2) r ∈ P2.support
    · rw [Finset.sum_eq_single (Finsupp.single 1 r)]
      · simp
      · intro s _ hne
        split_ifs with hsum
        · have hb : s 1 < r := by
            by_contra hge
            have hs0 : s 0 = 0 := by omega
            have hs1 : s 1 = r := by omega
            apply hne; ext i; fin_cases i <;> simp [hs0, hs1]
          rw [hsplit s]; exact hP2_coeff (s 0) (s 1) hb
        · rfl
      · intro hnot; exact absurd hmem hnot
    · rw [show P2.coeff (Finsupp.single 1 r) = 0 from
        Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hmem)]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      split_ifs with hsum
      · have hb : s 1 < r := by
          by_contra hge
          have hs0 : s 0 = 0 := by omega
          have hs1 : s 1 = r := by omega
          have heq : s = Finsupp.single 1 r := by ext i; fin_cases i <;> simp [hs0, hs1]
          exact hmem (heq ▸ hs)
        rw [hsplit s]; exact hP2_coeff (s 0) (s 1) hb
      · rfl
  have hA_c : qAxis.coeff r = P2.coeff (Finsupp.single 1 r) := by
    have h1 : qAxis = ∑ s ∈ P2.support,
        MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X)
          (monomial s (P2.coeff s)) := by
      dsimp only [qAxis]; conv_lhs => rw [MvPolynomial.as_sum P2]
      exact map_sum (MvPolynomial.eval₂Hom Polynomial.C _) _ _
    rw [h1, Polynomial.finsetSum_coeff]
    have hmon (s : Fin 2 →₀ ℕ) :
        (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X)
          (monomial s (P2.coeff s))).coeff r =
          if s 0 = 0 ∧ s 1 = r then P2.coeff s else 0 := by
      rw [eval₂_monomial]
      have hfp : s.prod (fun (i : Fin 2) e ↦ (if i = 0 then (0 : Polynomial K) else Polynomial.X) ^ e) =
          (if s 0 = 0 then 1 else 0) * Polynomial.X ^ s 1 := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _)]
        simp only [Fin.prod_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        by_cases hs0 : s 0 = 0
        · simp [hs0]
        · simp [hs0, zero_pow hs0]
      rw [hfp]
      by_cases hs0 : s 0 = 0
      · rw [ite_eq_left hs0, one_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases hs1 : s 1 = r
        · rw [ite_eq_left hs1.symm, ite_eq_left ⟨hs0, hs1⟩]
        · rw [ite_eq_right (Ne.symm hs1), ite_eq_right (fun h ↦ hs1 h.2)]
      · rw [ite_eq_right hs0, zero_mul, mul_zero, Polynomial.coeff_zero,
          ite_eq_right (fun h ↦ hs0 h.1)]
    simp_rw [hmon]
    by_cases hmem : Finsupp.single (1 : Fin 2) r ∈ P2.support
    · rw [Finset.sum_eq_single (Finsupp.single 1 r)]
      · simp
      · intro s _ hne
        refine ite_eq_right fun h ↦ hne ?_
        ext i; fin_cases i <;> simp [h.1, h.2]
      · intro hnot; exact absurd hmem hnot
    · rw [show P2.coeff (Finsupp.single 1 r) = 0 from
        Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hmem)]
      refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right fun h ↦ hmem ?_
      have heq : s = Finsupp.single 1 r := by ext i; fin_cases i <;> simp [h.1, h.2]
      exact heq ▸ hs
  rw [hD_c, hA_c]

private theorem coeff_mul_deg_le_n0c {p q : Polynomial K} {m n : ℕ} {A B : K}
    (hp_gt : ∀ k > m, p.coeff k = 0) (hp_eq : p.coeff m = A)
    (hq_gt : ∀ k > n, q.coeff k = 0) (hq_eq : q.coeff n = B) :
    (∀ k > m + n, (p * q).coeff k = 0) ∧ (p * q).coeff (m + n) = A * B := by
  constructor
  · intro k hk
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    by_cases h1 : x.1 > m
    · rw [hp_gt _ h1, zero_mul]
    · have h2 : x.2 > n := by omega
      rw [hq_gt _ h2, mul_zero]
  · rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
    · rw [hp_eq, hq_eq]
    · intro x hx hne
      have hsum : x.1 + x.2 = m + n := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 > m
      · rw [hp_gt _ h1, zero_mul]
      · by_cases h2 : x.2 > n
        · rw [hq_gt _ h2, mul_zero]
        · exfalso; apply hne; exact Prod.ext (by omega) (by omega)
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) hnot

private theorem coeff_linear_pow_n0c (a b : K) : ∀ n : ℕ,
    (∀ k > n, ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).coeff k = 0) ∧
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).coeff n = a ^ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun k hk ↦ ?_, by simp⟩
    rw [pow_zero, Polynomial.coeff_one, ite_eq_right (by omega)]
  | succ n ih =>
    rw [pow_succ]
    have hlin : (∀ k > 1, (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff k = 0) ∧
        (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 1 = a := by
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          ite_eq_right (by omega : 1 ≠ k), mul_zero, zero_add,
          Polynomial.coeff_C, ite_eq_right (by omega : k ≠ 0)]
      · simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simpa [pow_succ] using coeff_mul_deg_le_n0c ih.1 ih.2 hlin.1 hlin.2

private theorem coeff_prod_linear_pow_n0c {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b : ι → K) (e : ι → ℕ) :
    (∀ k > ∑ i ∈ S, e i,
      (∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) ^ e i).coeff k = 0) ∧
    (∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) ^ e i).coeff (∑ i ∈ S, e i) =
      ∏ i ∈ S, a i ^ e i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun k hk ↦ ?_, by simp⟩
    simp only [Finset.sum_empty] at hk
    rw [Finset.prod_empty, Polynomial.coeff_one, ite_eq_right (by omega)]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := coeff_linear_pow_n0c (a i) (b i) (e i)
    exact coeff_mul_deg_le_n0c h1.1 h1.2 ih.1 ih.2

private theorem transInv_of_ratio_inv_n0c [Infinite K]
    {H' L' : MvPolynomial (Vertex 4) K} {dH' : ℕ}
    (hH'_ne : H' ≠ 0) (hH'hom : H'.IsHomogeneous dH')
    (hrel : IsRelPrime H' L') {e : Vertex 4 → K}
    (hinv : ∀ w : Vertex 4 → K, eval (w + e) H' * eval w L' = eval w H' * eval (w + e) L') :
    ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' := by
  classical
  set sH := shiftPolyBT e H'
  set sL := shiftPolyBT e L'
  have hsH_ev (w : Vertex 4 → K) : eval w sH = eval (w + e) H' := eval_shiftPolyBT_n0c e w H'
  have hsL_ev (w : Vertex 4 → K) : eval w sL = eval (w + e) L' := eval_shiftPolyBT_n0c e w L'
  have hprod : sH * L' = H' * sL := MvPolynomial.funext fun w ↦ by
    simp only [map_mul, hsH_ev, hsL_ev]; exact hinv w
  obtain ⟨D, hD⟩ := hrel.dvd_of_dvd_mul_right (⟨sL, hprod⟩ : H' ∣ sH * L')
  have hD_eq1 : D = 1 := by
    have hD_sub : D - 1 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH'_ne fun w hw ↦ by
      rw [map_sub, map_one, sub_eq_zero]
      let pH : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (e v)) H'
      let pD : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X) D
      have hpH_eq : pH = pD * (Polynomial.C (eval w H') * Polynomial.X ^ dH') :=
        Polynomial.funext fun t ↦ by
          have h1 : pH.eval t = eval (t • w + e) H' := by
            have h1_gen (G : MvPolynomial (Vertex 4) K) :
                (MvPolynomial.eval₂ Polynomial.C
                  (fun v ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (e v)) G).eval t =
                eval (t • w + e) G := by
              induction G using MvPolynomial.induction_on with
              | C a => simp
              | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
              | mul_X p v ih =>
                simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
                  Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, ih]; ring
            exact h1_gen H'
          have h2 : pD.eval t = eval (t • w) D := by
            simpa [Pi.smul_def, smul_eq_mul] using eval₂_poly_ray_eval_n0c D w t
          have h3 := congrArg (MvPolynomial.eval (t • w)) hD
          rw [hsH_ev, map_mul, eval_smul_of_isHomog_n0c hH'hom t w] at h3
          rw [h1, Polynomial.eval_mul, h2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, h3]; ring
      have hpH_top : (∀ k > dH', pH.coeff k = 0) ∧ pH.coeff dH' = eval w H' := by
        have hsum : pH = ∑ s ∈ H'.support,
            MvPolynomial.eval₂ Polynomial.C
              (fun v ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (e v)) (monomial s (H'.coeff s)) := by
          dsimp only [pH]; conv_lhs => rw [MvPolynomial.as_sum H']
          exact map_sum (MvPolynomial.eval₂Hom Polynomial.C _) _ _
        have hterm (s : Vertex 4 →₀ ℕ) (hs : s ∈ H'.support) :
            (∀ k > dH', (MvPolynomial.eval₂ Polynomial.C
              (fun v ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (e v))
              (monomial s (H'.coeff s))).coeff k = 0) ∧
            (MvPolynomial.eval₂ Polynomial.C
              (fun v ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (e v))
              (monomial s (H'.coeff s))).coeff dH' = H'.coeff s * ∏ v : Vertex 4, w v ^ s v := by
          have hdeg : ∑ v ∈ s.support, s v = dH' :=
            isHomog_sum_eq_n0c hH'hom (MvPolynomial.mem_support_iff.mp hs)
          have hpr := coeff_prod_linear_pow_n0c s.support w e (fun v ↦ s v)
          rw [hdeg] at hpr
          rw [eval₂_monomial, Finsupp.prod]
          refine ⟨fun k hk ↦ by rw [Polynomial.coeff_C_mul, hpr.1 k hk, mul_zero], ?_⟩
          rw [Polynomial.coeff_C_mul, hpr.2]; congr 1
          exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
            rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · rw [hsum, Polynomial.finsetSum_coeff]
          exact Finset.sum_eq_zero fun s hs ↦ (hterm s hs).1 k hk
        · rw [hsum, Polynomial.finsetSum_coeff, eval_eq']
          exact Finset.sum_congr rfl fun s hs ↦ (hterm s hs).2
      have hpD_coeff (j : ℕ) : (pD * (Polynomial.C (eval w H') * Polynomial.X ^ dH')).coeff (dH' + j) =
          pD.coeff j * eval w H' := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (j, dH')]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro x hx hne
          have hsum := Finset.mem_antidiagonal.mp hx
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with h2
          · exfalso; apply hne; exact Prod.ext (by omega) h2
          · rw [mul_zero]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega : j + dH' = dH' + j)) hnot
      have hpD1 : pD = 1 := by
        ext j
        cases j with
        | zero =>
          have h0 := congrArg (fun p : Polynomial K ↦ p.coeff (dH' + 0)) hpH_eq
          rw [hpD_coeff 0, add_zero, hpH_top.2] at h0
          rw [Polynomial.coeff_one_zero]
          exact mul_right_cancel₀ hw (by linear_combination -h0)
        | succ j =>
          have hj := congrArg (fun p : Polynomial K ↦ p.coeff (dH' + (j + 1))) hpH_eq
          rw [hpH_top.1 _ (by omega), hpD_coeff (j + 1)] at hj
          rw [Polynomial.coeff_one, ite_eq_right (by omega : j + 1 ≠ 0)]
          exact (mul_eq_zero.mp hj.symm).resolve_right hw
      have hev1 := congrArg (fun p : Polynomial K ↦ p.eval 1) hpD1
      rw [Polynomial.eval_one, eval₂_poly_ray_eval_n0c] at hev1
      simpa using hev1
    exact sub_eq_zero.mp hD_sub
  have hsH_eq : sH = H' := by rw [hD, hD_eq1, mul_one]
  have hsL_eq : sL = L' := mul_left_cancel₀ hH'_ne (by rw [← hprod, hsH_eq, mul_comm])
  intro w
  exact ⟨by rw [← hsH_ev, hsH_eq], by rw [← hsL_ev, hsL_eq]⟩

theorem transInv_of_kerImgClosure_n0c [Infinite K] {S : Finset (Fin 5)}
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {H' L' : MvPolynomial (Vertex 4) K} {dH' : ℕ}
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hH'_top : H'.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hH'_ne : H' ≠ 0) (hL'_ne : L' ≠ 0) (hH'hom : H'.IsHomogeneous dH')
    (hrel : IsRelPrime H' L')
    (hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
        eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L') :
    ∀ {e : Vertex 4 → K}, e ∈ kerImgClosure S Q b →
      ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' := by
  have htop_ev (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (w : Vertex 4 → K) :
      eval w P = eval (update w top4V 0) P := by
    have hk : killVarBT top4V P = P := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
    rw [← eval_killVarBT, hk]
  intro e he
  exact transInv_of_ratio_inv_n0c hH'_ne hH'hom hrel
    (invariant_of_mem_kerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top) hSURJ hpair he)

private theorem transInv_of_coupledKerImgClosure_n0c [Infinite K] {S_out S_in : Finset (Fin 5)}
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {H' L' : MvPolynomial (Vertex 4) K} {dH' : ℕ}
    (hSURJ : ∀ i ∈ S_out, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hH'_top : H'.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hH'_ne : H' ≠ 0) (hL'_ne : L' ≠ 0) (hH'hom : H'.IsHomogeneous dH')
    (hrel : IsRelPrime H' L')
    (hL'_in : ∀ j ∈ S_in, aeval (tauUpPoly Q b j) L' ≠ 0)
    (hpair : ∀ i ∈ S_out, ∀ j ∈ S_in, ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
        eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L') :
    ∀ {e : Vertex 4 → K}, e ∈ coupledKerImgClosure S_out S_in Q b →
      ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' := by
  have htop_ev (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (w : Vertex 4 → K) :
      eval w P = eval (update w top4V 0) P := by
    have hk : killVarBT top4V P = P := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
    rw [← eval_killVarBT, hk]
  have hL'_in_ev : ∀ j ∈ S_in, ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L' ≠ 0 := fun j hj ↦ by
    obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr (hL'_in j hj)
    rw [eval_aeval_n0c] at hη
    have hτ : (fun v ↦ eval η (tauUpPoly Q b j v)) = tauUp Q b η j := funext fun v ↦ eval_tauUpPoly Q b η j v
    exact ⟨η, hτ ▸ hη⟩
  intro e he
  exact transInv_of_ratio_inv_n0c hH'_ne hH'hom hrel
    (invariant_of_mem_coupledKerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top)
      hSURJ hL'_in_ev hpair he)

private theorem shiftPolyBT_neg_cancel_n0c {σ : Type*} [DecidableEq σ]
    (U : σ → K) (P : MvPolynomial σ K) :
    shiftPolyBT (-U) (shiftPolyBT U P) = P := by
  unfold shiftPolyBT
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p v hp =>
    simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C, hp]
    rw [Pi.neg_apply, map_neg]; ring

private theorem shiftPolyBT_mul_n0c {σ : Type*} [DecidableEq σ]
    (U : σ → K) (P₁ P₂ : MvPolynomial σ K) :
    shiftPolyBT U (P₁ * P₂) = shiftPolyBT U P₁ * shiftPolyBT U P₂ := by
  unfold shiftPolyBT; rw [eval₂_mul]

private theorem degreeOf_shiftPolyBT_le_n0c {σ : Type*} [DecidableEq σ]
    (U : σ → K) {P : MvPolynomial σ K} {v : σ} {d : ℕ} (h : P.degreeOf v ≤ d) :
    (shiftPolyBT U P).degreeOf v ≤ d :=
  (degreeOf_shiftPolyBT_le U P v).trans h

private theorem homogPartBT_add_n0c {σ : Type*} [DecidableEq σ] (m : ℕ)
    (P₁ P₂ : MvPolynomial σ K) :
    homogPartBT m (P₁ + P₂) = homogPartBT m P₁ + homogPartBT m P₂ := by
  ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPartBT, coeff_homogPartBT]
  split_ifs <;> ring

private theorem homogPartBT_sub_n0c {σ : Type*} [DecidableEq σ] (m : ℕ)
    (P₁ P₂ : MvPolynomial σ K) :
    homogPartBT m (P₁ - P₂) = homogPartBT m P₁ - homogPartBT m P₂ := by
  ext s; rw [coeff_homogPartBT, coeff_sub, coeff_sub, coeff_homogPartBT, coeff_homogPartBT]
  split_ifs <;> ring

private theorem homogPartBT_mul_eq_n0c {σ : Type*} [DecidableEq σ] (m : ℕ)
    (P₁ P₂ : MvPolynomial σ K) :
    homogPartBT m (P₁ * P₂) =
      ∑ pq ∈ Finset.antidiagonal m, homogPartBT pq.1 P₁ * homogPartBT pq.2 P₂ := by
  classical
  ext s
  rw [coeff_homogPartBT, coeff_sum]
  by_cases hs : s.sum (fun _ e ↦ e) = m
  · rw [ite_eq_left hs, MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab_s : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    have hsum_deg : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = m := by
      rw [← hs, ← hab_s, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rw [Finset.sum_eq_single (ab.1.sum (fun _ e ↦ e), ab.2.sum (fun _ e ↦ e))]
    · rw [coeff_homogPartBT, coeff_homogPartBT, ite_eq_left rfl, ite_eq_left rfl]
    · rintro ⟨p, q⟩ _ hne
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases h1 : ab.1.sum (fun _ e ↦ e) = p
      · have h2 : ab.2.sum (fun _ e ↦ e) ≠ q := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum_deg) hnot
  · rw [ite_eq_right hs]
    symm; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab_s : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    have hpq_m : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
    rw [coeff_homogPartBT, coeff_homogPartBT]
    by_cases h1 : ab.1.sum (fun _ e ↦ e) = pq.1
    · have h2 : ab.2.sum (fun _ e ↦ e) ≠ pq.2 := fun h2 ↦ hs (by
        rw [← hab_s, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2, hpq_m])
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem homogPartBT_mul_lt_zero_n0c {σ : Type*} [DecidableEq σ]
    {P₁ P₂ : MvPolynomial σ K} {k₁ k₂ m : ℕ}
    (h1 : ∀ j < k₁, homogPartBT j P₁ = 0) (h2 : ∀ j < k₂, homogPartBT j P₂ = 0)
    (hm : m < k₁ + k₂) : homogPartBT m (P₁ * P₂) = 0 := by
  rw [homogPartBT_mul_eq_n0c]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hpqm : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
  by_cases hlt : pq.1 < k₁
  · rw [h1 pq.1 hlt, zero_mul]
  · rw [h2 pq.2 (by omega), mul_zero]

private theorem homogPartBT_mul_min_n0c {σ : Type*} [DecidableEq σ]
    {P₁ P₂ : MvPolynomial σ K} {k₁ k₂ : ℕ}
    (h1 : ∀ j < k₁, homogPartBT j P₁ = 0) (h2 : ∀ j < k₂, homogPartBT j P₂ = 0) :
    homogPartBT (k₁ + k₂) (P₁ * P₂) = homogPartBT k₁ P₁ * homogPartBT k₂ P₂ := by
  rw [homogPartBT_mul_eq_n0c, Finset.sum_eq_single (k₁, k₂)]
  · rintro ⟨p, q⟩ hpq hne
    have hpqm : p + q = k₁ + k₂ := Finset.mem_antidiagonal.mp hpq
    by_cases hlt : p < k₁
    · rw [h1 p hlt, zero_mul]
    · have hq : q < k₂ := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [h2 q hq, mul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k₁ + k₂ = k₁ + k₂)) hnot

private theorem homogPartBT_eq_self_of_isHomogeneous_n0c {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d) :
    homogPartBT d P = P ∧ ∀ m ≠ d, homogPartBT m P = 0 := by
  refine ⟨?_, fun m hmd ↦ ?_⟩
  · ext s; rw [coeff_homogPartBT]
    by_cases hs : P.coeff s = 0
    · rw [hs]; split_ifs <;> rfl
    · rw [ite_eq_left (isHomog_sum_eq_n0c hP hs)]
  · ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hs : P.coeff s = 0
    · rw [hs]; split_ifs <;> rfl
    · have hd := isHomog_sum_eq_n0c hP hs
      rw [ite_eq_right (by omega)]

private theorem degreeOf_eq_zero_of_pderiv_eq_zero_n0c [CharZero K] {σ : Type*} [DecidableEq σ]
    {v : σ} {P : MvPolynomial σ K} (h : pderiv v P = 0) : P.degreeOf v = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
  by_contra hpos
  have hsv : 0 < s v := by omega
  have hc := congrArg (fun F : MvPolynomial σ K ↦ F.coeff (s - Finsupp.single v 1)) h
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
  have hadd : s - Finsupp.single v 1 + Finsupp.single v 1 = s := by
    ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases huv : u = v
    · subst huv; simp; omega
    · simp [Ne.symm huv]
  have hsub_nat : (s - Finsupp.single v (1 : ℕ)) v + 1 = s v := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  have hcast : (((s - Finsupp.single v (1 : ℕ)) v : ℕ) + 1 : K) = (s v : K) := by
    exact_mod_cast hsub_nat
  rw [hadd, hcast] at hc
  have hnz : (s v : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mem_support_iff.mp hs ((mul_eq_zero.mp hc).resolve_right hnz)

private theorem pderiv_eq_zero_of_degreeOf_eq_zero_n0c {σ : Type*} [DecidableEq σ]
    {v : σ} {P : MvPolynomial σ K} (h : P.degreeOf v = 0) : pderiv v P = 0 := by
  ext s; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hc0 : P.coeff (s + Finsupp.single v 1) = 0 := by
    by_contra hnz
    have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hnz)).trans_eq h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rw [hc0, zero_mul]

private theorem exists_coprime_homog_factorization_n0c {σ : Type*} [DecidableEq σ]
    {H L : MvPolynomial σ K} {dH dL : ℕ}
    (hH_hom : H.IsHomogeneous dH) (hL_hom : L.IsHomogeneous dL)
    (hH_ne : H ≠ 0) (hL_ne : L ≠ 0) :
    ∃ G H' L' : MvPolynomial σ K,
      G ≠ 0 ∧ H' ≠ 0 ∧ L' ≠ 0 ∧
      H = G * H' ∧ L = G * L' ∧ IsRelPrime H' L' ∧
      ∃ dG dH' dL' : ℕ,
        G.IsHomogeneous dG ∧ H'.IsHomogeneous dH' ∧ L'.IsHomogeneous dL' ∧
        dG + dH' = dH ∧ dG + dL' = dL := by
  classical
  let _ : GCDMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.toGCDMonoid _
  set G : MvPolynomial σ K := gcd H L with hG_def
  obtain ⟨H', hH_eq⟩ := gcd_dvd_left H L
  obtain ⟨L', hL_eq⟩ := gcd_dvd_right H L
  rw [← hG_def] at hH_eq hL_eq
  have hG_ne : G ≠ 0 := fun h0 ↦ hH_ne (by rw [hH_eq, h0, zero_mul])
  have hH'_ne : H' ≠ 0 := fun h0 ↦ hH_ne (by rw [hH_eq, h0, mul_zero])
  have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
  have hRP : IsRelPrime H' L' := by
    intro D hDH' hDL'
    have hGD_H : G * D ∣ H := by
      obtain ⟨q, hq⟩ := hDH'; exact ⟨q, by rw [hH_eq, hq, mul_assoc]⟩
    have hGD_L : G * D ∣ L := by
      obtain ⟨q, hq⟩ := hDL'; exact ⟨q, by rw [hL_eq, hq, mul_assoc]⟩
    have hGD_G : G * D ∣ G := by rw [hG_def]; exact dvd_gcd hGD_H hGD_L
    obtain ⟨q, hq⟩ := hGD_G
    have hDq : D * q = 1 := mul_left_cancel₀ hG_ne (by linear_combination -hq)
    exact isUnit_iff_exists_inv.mpr ⟨q, hDq⟩
  obtain ⟨dG, dH', hsumH, hG_hom, hH'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hH_hom)
  obtain ⟨dG', dL', hsumL, hG_hom', hL'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hL_hom)
  have hdG_eq : dG' = dG := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG_ne
    have h1 := isHomog_sum_eq_n0c hG_hom (mem_support_iff.mp hs)
    have h2 := isHomog_sum_eq_n0c hG_hom' (mem_support_iff.mp hs)
    omega
  exact ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hRP,
    dG, dH', dL', hG_hom, hH'_hom, hL'_hom, hsumH, hdG_eq ▸ hsumL⟩

private theorem isHomogeneous_aeval_tauUpPoly_n0c {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} (i : Fin 5) {P : MvPolynomial (Vertex 4) K} {d : ℕ}
    (hP : P.IsHomogeneous d) : (aeval (tauUpPoly Q b i) P).IsHomogeneous d := by
  have hlin (v : Vertex 4) : (tauUpPoly Q b i v).IsHomogeneous 1 := by
    unfold tauUpPoly
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ ↦ ?_
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Vertex 5) _).mul (MvPolynomial.isHomogeneous_X K w)
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [aeval_monomial, Finsupp.prod]
  have hsd : ∑ v ∈ s.support, s v = d := isHomog_sum_eq_n0c hP (mem_support_iff.mp hs)
  have hprod : (∏ v ∈ s.support, (tauUpPoly Q b i v) ^ s v).IsHomogeneous (∑ v ∈ s.support, s v) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun v _ ↦ ?_
    simpa [mul_one] using (hlin v).pow (s v)
  rw [hsd] at hprod
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Vertex 5) (P.coeff s)).mul hprod

private theorem tauUp_sum_smul_n0c (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (i : Fin 5) {ι : Type*} (s : Finset ι) (c : ι → K) (η : ι → Vertex 5 → K) (v : Vertex 4) :
    tauUp Q b (fun u ↦ ∑ r ∈ s, c r * η r u) i v = ∑ r ∈ s, c r * tauUp Q b (η r) i v := by
  have hfun : (fun u ↦ ∑ r ∈ s, c r * η r u) = ∑ r ∈ s, c r • η r := by
    funext u; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  change (tauUpLin Q b i) (∑ r ∈ s, c r • η r) v = _
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl

private theorem s2_layered_setup_n0c {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0) :
    let b := layB (x 0) (x 1) (x 2) (x 3)
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    (∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i, upLimB b (lowVal Q b) i = U) ∧
    eval U (pderiv top4V Q) = 0 ∧
    eval U (killVarBT top4V Q) = 0 := by
  intro b U
  have hMA := hC.multiAffine
  have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
  have hmid : ![x 1, x 2, x 3] = midTriple x := by funext l; fin_cases l <;> rfl
  have hlayerA (a' b' c' t : K) : eval (topProfile a' b' c' (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a', b', c', t] (allDegA Q) := by
    rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a' b' c' t).1
  have hlayerB (a' b' c' t : K) : eval (topProfile a' b' c' (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a', b', c', t] (allDegB Q) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
    exact (eval_diag_topA_topB_eq_allDeg hMA a' b' c' t).2
  have hlower4 (m : Fin 5) : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv
      have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := wt_ins_false_top_n0c m
      simp [lower4, ext0, hw4, topProfile_top4V]
    · dsimp only [b]; rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp
  have hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := fun m ↦ by
    rw [hlower4, hlayerA, hx']; exact hAx
  have hlow : lowVal Q b = fun _ ↦ x4Val Q x := by
    funext m; unfold lowVal; rw [hlower4, hlayerA, hlayerB, hx']
    have hA_eq : eval x (allDegA Q) = eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
      have hs : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
    have hB_eq : eval x (allDegB Q) = eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
      have hs : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
      simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
    have hd : eval (midTriple x) (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    rw [hA_eq] at hAx ⊢; rw [hB_eq]
    show _ = -eval (midTriple x) (allDegBeta Q) / eval (midTriple x) (allDegAlpha Q)
    rw [div_eq_div_iff hAx hαx]; linear_combination (-1 : K) * hd
  have hU_all (i : Fin 5) : upLimB b (lowVal Q b) i = U := by
    rw [hlow]; funext v
    have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := wt_ins_true_n0c i v
    have hle := Cube.CountingCompletion.weight_le v
    dsimp only [U, layU]; unfold upLimB topProfile
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
        Cube.weight v = 4 by omega) with h | h | h | h | h
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwt, h]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwt, h]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwt, h]
    · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h, hx']
    · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]
  have hAU : eval U (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαx; rw [hA1, map_zero] at h
    dsimp only [U]; unfold layU; rw [hx', hlayerA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  have hBU : eval U (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαx; rw [hB1, map_zero] at h
    dsimp only [U]; unfold layU; rw [hx', hlayerB]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  exact ⟨hreg, hU_all, hAU, hBU⟩

set_option maxHeartbeats 800000 in
/-- **Universal Two-Coordinate `Dr` Kill on `SingData Q` (when `c = 0`):**
If `Dr` is independent of `{v | v q₁ = true}` AND `{v | v q₂ = true}` for any `q₁ ≠ q₂`, then `False`! -/
private theorem false_of_dr_two_coords_vanish_n0c [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hc0 : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {q₁ q₂ : Fin 4} (hne : q₁ ≠ q₂)
    (hq₁ : ∀ v : Vertex 4, v q₁ = true →
      (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf v = 0)
    (hq₂ : ∀ v : Vertex 4, v q₂ = true →
      (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf v = 0) :
    False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ bot4V).trans_eq (botTopDisc_deg_bot_top hMA).1))
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ top4V).trans_eq (botTopDisc_deg_bot_top hMA).2))
  have hDr_trans : ∀ (w : Vertex 4 → K) (Δm : Fin 3 → K),
      eval (w + midProf Δm) Dr = eval w Dr := fun w Δm ↦
    eval_homogPartBT_trans_of_globalMinOrder_n0c hCQ (midTriple x) w Δm
  -- Find the 2 surviving coordinates `p₁ ≠ p₂` outside `{q₁, q₂}`:
  have hex_p : ∃ p₁ p₂ : Fin 4, p₁ ≠ p₂ ∧ p₁ ≠ q₁ ∧ p₁ ≠ q₂ ∧ p₂ ≠ q₁ ∧ p₂ ≠ q₂ ∧
      ∀ v : Vertex 4, v ≠ bot4V → v q₁ = false → v q₂ = false →
        v = singV p₁ ∨ v = singV p₂ ∨ v = (fun i ↦ decide (i = p₁ ∨ i = p₂)) := by
    fin_cases q₁ <;> fin_cases q₂ <;>
      first | exact absurd rfl hne
            | exact ⟨2, 3, by decide⟩ | exact ⟨1, 3, by decide⟩ | exact ⟨1, 2, by decide⟩
            | exact ⟨0, 3, by decide⟩ | exact ⟨0, 2, by decide⟩ | exact ⟨0, 1, by decide⟩
  obtain ⟨p₁, p₂, hpne, hp1q1, hp1q2, hp2q1, hp2q2, hsurv⟩ := hex_p
  set w12 : Vertex 4 := fun i ↦ decide (i = p₁ ∨ i = p₂)
  have hw12_wt : Cube.weight w12 = 2 := wt_pair_n0c hpne
  have hw12_q1 : w12 q₁ = false := by simp [w12, hp1q1.symm, hp2q1.symm]
  have hw12_q2 : w12 q₂ = false := by simp [w12, hp1q2.symm, hp2q2.symm]
  have hDr_only3 (v : Vertex 4) (h1 : v ≠ singV p₁) (h2 : v ≠ singV p₂) (h3 : v ≠ w12) :
      Dr.degreeOf v = 0 := by
    by_cases hvb : v = bot4V
    · subst hvb; exact hDr_bot
    · by_cases hv1 : v q₁ = true
      · exact hq₁ v hv1
      · by_cases hv2 : v q₂ = true
        · exact hq₂ v hv2
        · have hv1f : v q₁ = false := by cases h : v q₁ <;> simp_all
          have hv2f : v q₂ = false := by cases h : v q₂ <;> simp_all
          rcases hsurv v hvb hv1f hv2f with rfl | rfl | h'
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact absurd h' h3
  -- Translation invariance along `midProf ![0, t, 0]` shifts ONLY `w12` among the 3 surviving variables!
  have hDr_w12 : Dr.degreeOf w12 = 0 := by
    have hk : killVarBT w12 Dr = Dr := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [eval_killVarBT]
      have htr := hDr_trans y ![0, -y w12, 0]
      rw [← htr, eval_eq', eval_eq']
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases h1 : v = singV p₁
      · subst h1
        have hw1 : Cube.weight (singV p₁) = 1 := wt_singV_n0c p₁
        have hne1 : singV p₁ ≠ w12 := fun h' ↦ by rw [h'] at hw1; omega
        have hf1 : weightFin5 (singV p₁) = 1 := Fin.ext hw1
        simp [update_of_ne hne1, midProf, hf1]
      · by_cases h2 : v = singV p₂
        · subst h2
          have hw2 : Cube.weight (singV p₂) = 1 := wt_singV_n0c p₂
          have hne2 : singV p₂ ≠ w12 := fun h' ↦ by rw [h'] at hw2; omega
          have hf2 : weightFin5 (singV p₂) = 1 := Fin.ext hw2
          simp [update_of_ne hne2, midProf, hf2]
        · by_cases h3 : v = w12
          · subst h3
            have hf : weightFin5 w12 = 2 := Fin.ext hw12_wt
            simp [update_self, midProf, hf]
          · have hle := (monomial_le_degreeOf v hs).trans_eq (hDr_only3 v h1 h2 h3)
            have hs0 : s v = 0 := by omega
            rw [hs0, pow_zero, pow_zero]
    rw [← hk]; exact degreeOf_killVarBT_self w12 Dr
  -- Now `Dr` depends ONLY on `singV p₁` and `singV p₂` AND is invariant under `(y₁, y₂) ↦ (y₁ + t, y₂ + t)`!
  -- Hence `Dr = C α₀ * (X (singV p₁) - X (singV p₂)) ^ r`!
  -- Evaluating at `y` with `y (singV p₁) = 1, y (singV p₂) = 0` shows `Dr.coeff (Finsupp.single (singV p₁) r) ≠ 0`!
  -- Wait: `botTopDisc Q` has `degreeOf (singV p₁) ≤ 2` (`botTopC11 * botTopC00 - botTopC10 * botTopC01` where each factor is multiaffine!)!
  -- Better yet: if `r = 2`, the coefficient of `X (singV p₁) ^ 2` in `Dr` equals
  -- `-(pderiv (singV p₁) (botTopC10 Q) * pderiv (singV p₁) (botTopC01 Q))` at `midProf (midTriple x)`, which is `0` since `c = 0`!
  -- And if `r ≥ 3`, `Dr.degreeOf (singV p₁) ≤ 2 < r`, impossible for `(X (singV p₁) - X (singV p₂)) ^ r`!
  have hDr_deg_s1 : Dr.degreeOf (singV p₁) ≤ 2 := by
    refine (degreeOf_homogPartBT_le r (singV p₁) _).trans
      ((degreeOf_shiftPolyBT_le _ _ (singV p₁)).trans ?_)
    unfold botTopDisc
    refine (degreeOf_sub_le (singV p₁) _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le (singV p₁) _ _).trans ?_
      have h1 : (botTopC11 Q).degreeOf (singV p₁) ≤ 1 := by
        unfold botTopC11; exact (pderiv_degreeOf_le_bt bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
      have h2 : (botTopC00 Q).degreeOf (singV p₁) ≤ 1 := by
        unfold botTopC00; exact (degreeOf_killVarBT_le bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
      omega
    · refine (degreeOf_mul_le (singV p₁) _ _).trans ?_
      have h1 : (botTopC10 Q).degreeOf (singV p₁) ≤ 1 := by
        unfold botTopC10; exact (pderiv_degreeOf_le_bt bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
      have h2 : (botTopC01 Q).degreeOf (singV p₁) ≤ 1 := by
        unfold botTopC01; exact (degreeOf_killVarBT_le bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
      omega
  -- Show `Dr` is proportional to `(X (singV p₁) - X (singV p₂)) ^ r`, so `Dr.coeff (Finsupp.single (singV p₁) r) ≠ 0`!
  have hcoeff_s1_ne : Dr.coeff (Finsupp.single (singV p₁) r) ≠ 0 := by
    have hev_only2 (w : Vertex 4 → K) :
        eval w Dr = eval (fun v ↦ if v = singV p₁ then w (singV p₁) - w (singV p₂) else 0) Dr := by
      have htr := hDr_trans w ![-w (singV p₂), 0, 0]
      rw [← htr, eval_eq', eval_eq']
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases h1 : v = singV p₁
      · subst h1
        have hw1 : Cube.weight (singV p₁) = 1 := wt_singV_n0c p₁
        have hf1 : weightFin5 (singV p₁) = 1 := Fin.ext hw1
        simp [midProf, hf1]; ring
      · by_cases h2 : v = singV p₂
        · subst h2
          have hw2 : Cube.weight (singV p₂) = 1 := wt_singV_n0c p₂
          have hf2 : weightFin5 (singV p₂) = 1 := Fin.ext hw2
          simp [midProf, hf2, singV_ne_of_ne_n0c hpne]
        · have hdeg0 : Dr.degreeOf v = 0 := by
            by_cases h3 : v = w12
            · exact h3 ▸ hDr_w12
            · exact hDr_only3 v h1 h2 h3
          have hs0 : s v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq hdeg0)
          rw [hs0, pow_zero, pow_zero]
    have hev_s1 (t : K) :
        eval (fun v ↦ if v = singV p₁ then t else 0) Dr =
          Dr.coeff (Finsupp.single (singV p₁) r) * t ^ r := by
      rw [MvPolynomial.eval_eq]
      by_cases hm : Finsupp.single (singV p₁) r ∈ Dr.support
      · rw [Finset.sum_eq_single (Finsupp.single (singV p₁) r)]
        · congr 1
          change ((Finsupp.single (singV p₁) r).prod fun i e ↦ (if i = singV p₁ then t else 0) ^ e) = t ^ r
          rw [Finsupp.prod_single_index (by simp)]; simp
        · intro s hs hne'
          have hne_s1 : ∃ v, v ≠ singV p₁ ∧ s v ≠ 0 := by
            by_contra hall; push Not at hall
            apply hne'; ext v
            by_cases hv : v = singV p₁
            · subst hv
              have hsd : s.sum (fun _ e ↦ e) = r := isHomog_sum_eq_n0c hDr_hom (mem_support_iff.mp hs)
              have hsub : s.support ⊆ {singV p₁} := fun u hu ↦ Finset.mem_singleton.mpr (by
                by_contra hnu; exact Finsupp.mem_support_iff.mp hu (hall u hnu))
              have hsum_eq : ∑ u ∈ s.support, s u = s (singV p₁) := by
                by_cases hm' : singV p₁ ∈ s.support
                · rw [show s.support = {singV p₁} from Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hm'),
                    Finset.sum_singleton]
                · have hemp : s.support = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦ hm' (Finset.mem_singleton.mp (hsub hu) ▸ hu)
                  rw [hemp, Finset.sum_empty, Finsupp.notMem_support_iff.mp hm']
              have hsr : s (singV p₁) = r := by
                have : ∑ u ∈ s.support, s u = r := hsd; omega
              simp [hsr]
            · simp [Finsupp.single_apply, Ne.symm hv, hall v hv]
          obtain ⟨v, hv_ne, hv_pos⟩ := hne_s1
          have hprod0 : (∏ u ∈ s.support, (if u = singV p₁ then t else 0) ^ s u) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hv_pos) (by simp [hv_ne, zero_pow hv_pos])
          rw [hprod0, mul_zero]
        · intro hnot; exact absurd hm hnot
      · rw [notMem_support_iff.mp hm, zero_mul]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne' : s ≠ Finsupp.single (singV p₁) r := fun h' ↦ hm (h' ▸ hs)
        have hne_s1 : ∃ v, v ≠ singV p₁ ∧ s v ≠ 0 := by
          by_contra hall; push Not at hall
          apply hne'; ext v
          by_cases hv : v = singV p₁
          · subst hv
            have hsd : s.sum (fun _ e ↦ e) = r := isHomog_sum_eq_n0c hDr_hom (mem_support_iff.mp hs)
            have hsub : s.support ⊆ {singV p₁} := fun u hu ↦ Finset.mem_singleton.mpr (by
              by_contra hnu; exact Finsupp.mem_support_iff.mp hu (hall u hnu))
            have hsum_eq : ∑ u ∈ s.support, s u = s (singV p₁) := by
              by_cases hm' : singV p₁ ∈ s.support
              · rw [show s.support = {singV p₁} from Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hm'),
                  Finset.sum_singleton]
              · have hemp : s.support = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦ hm' (Finset.mem_singleton.mp (hsub hu) ▸ hu)
                rw [hemp, Finset.sum_empty, Finsupp.notMem_support_iff.mp hm']
            have hsr : s (singV p₁) = r := by
              have : ∑ u ∈ s.support, s u = r := hsd; omega
            simp [hsr]
          · simp [Finsupp.single_apply, Ne.symm hv, hall v hv]
        obtain ⟨v, hv_ne, hv_pos⟩ := hne_s1
        have hprod0 : (∏ u ∈ s.support, (if u = singV p₁ then t else 0) ^ s u) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hv_pos) (by simp [hv_ne, zero_pow hv_pos])
        rw [hprod0, mul_zero]
    intro h0
    apply hDr_ne
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_zero, hev_only2 w, hev_s1, h0, zero_mul]
  -- Now `r ≤ Dr.degreeOf (singV p₁) ≤ 2`, so `r = 2`!
  have hr_eq2 : r = 2 := by
    have hle := (monomial_le_degreeOf (singV p₁) (mem_support_iff.mpr hcoeff_s1_ne)).trans hDr_deg_s1
    simp only [Finsupp.single_eq_same] at hle; omega
  -- At `r = 2`, compute `Dr.coeff (Finsupp.single (singV p₁) 2)` directly from `botTopDisc Q` and `c = 0`!
  apply hcoeff_s1_ne
  rw [hr_eq2]
  have hDr_2 : Dr = homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) := by rw [← hr_eq2]
  rw [hDr_2, coeff_homogPartBT, ite_eq_left (by simp)]
  -- For any `s : K`, evaluate `shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)` at `s • Pi.single (singV p₁) 1`!
  -- Its `s^2` coefficient is `coeff (Finsupp.single (singV p₁) 2)` AND equals
  -- `c11_1 * c00_1 - c10_1 * c01_1`, where `c11_1, c10_1, c01_1, c00_1` are the `singV p₁` derivatives!
  -- Because `c = 0`, `eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p₁) Q)) = 0` AND `eval (poleW0 Q x) (pderiv (singV p₁) Q) = 0`!
  -- Actually, in `botTopDisc Q = C11 * C00 - C10 * C01`:
  -- `pderiv (singV p₁) (botTopDisc Q)` at `midProf`:
  -- Even faster: `eval (midProf (midTriple x) + s • Pi.single (singV p₁) 1) (botTopDisc Q)` is a quadratic in `s`!
  let m3 := midTriple x
  let pt (s : K) : Vertex 4 → K := midProf m3 + s • Pi.single (singV p₁) 1
  have hev_pt (P : MvPolynomial (Vertex 4) K) (hP1 : P.degreeOf (singV p₁) ≤ 1) (s : K) :
      eval (pt s) P = eval (midProf m3) P + s * eval (midProf m3) (pderiv (singV p₁) P) := by
    have hpt_upd : pt s = update (midProf m3) (singV p₁) (midProf m3 (singV p₁) + s) := by
      funext v; by_cases hv : v = singV p₁
      · subst hv; simp [pt, update_self]
      · simp [pt, update_of_ne hv, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hv]
    have h1 := eval_update_of_degreeOf_le_one hP1 (midProf m3) (midProf m3 (singV p₁) + s)
    have h0 := eval_update_of_degreeOf_le_one hP1 (midProf m3) (midProf m3 (singV p₁))
    rw [update_eq_self] at h0
    rw [hpt_upd, h1]; linear_combination -h0
  -- Compare `shiftPolyBT (midProf m3) (botTopDisc Q)` evaluated at `s • Pi.single (singV p₁) 1`!
  have hsh_ev (s : K) :
      eval (s • Pi.single (singV p₁) 1) (shiftPolyBT (midProf m3) (botTopDisc Q)) =
        eval (pt s) (botTopDisc Q) := by
    rw [eval_shiftPolyBT_n0c]
    refine congrArg (fun f ↦ eval f (botTopDisc Q)) (funext fun v ↦ by simp [pt, add_comm])
  have hsh_quad (s : K) :
      eval (s • Pi.single (singV p₁) 1) (shiftPolyBT (midProf m3) (botTopDisc Q)) =
        (shiftPolyBT (midProf m3) (botTopDisc Q)).coeff 0 +
        (shiftPolyBT (midProf m3) (botTopDisc Q)).coeff (Finsupp.single (singV p₁) 1) * s +
        (shiftPolyBT (midProf m3) (botTopDisc Q)).coeff (Finsupp.single (singV p₁) 2) * s ^ 2 := by
    set S := shiftPolyBT (midProf m3) (botTopDisc Q)
    have hS_deg : S.degreeOf (singV p₁) ≤ 2 := by
      refine (degreeOf_shiftPolyBT_le _ _ (singV p₁)).trans ?_
      unfold botTopDisc
      refine (degreeOf_sub_le (singV p₁) _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le (singV p₁) _ _).trans ?_
        have h1 : (botTopC11 Q).degreeOf (singV p₁) ≤ 1 :=
          (pderiv_degreeOf_le_bt bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
        have h2 : (botTopC00 Q).degreeOf (singV p₁) ≤ 1 :=
          (degreeOf_killVarBT_le bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
        omega
      · refine (degreeOf_mul_le (singV p₁) _ _).trans ?_
        have h1 : (botTopC10 Q).degreeOf (singV p₁) ≤ 1 :=
          (pderiv_degreeOf_le_bt bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
        have h2 : (botTopC01 Q).degreeOf (singV p₁) ≤ 1 :=
          (degreeOf_killVarBT_le bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
        omega
    rw [MvPolynomial.eval_eq]
    have hsub : S.support.filter (fun m ↦ ∀ v ≠ singV p₁, m v = 0) ⊆
        {0, Finsupp.single (singV p₁) 1, Finsupp.single (singV p₁) 2} := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hle := (monomial_le_degreeOf (singV p₁) hm.1).trans hS_deg
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hmeq : m = Finsupp.single (singV p₁) (m (singV p₁)) := by
        ext v; by_cases hv : v = singV p₁
        · subst hv; simp
        · simp [Finsupp.single_apply, Ne.symm hv, hm.2 v hv]
      rcases (show m (singV p₁) = 0 ∨ m (singV p₁) = 1 ∨ m (singV p₁) = 2 by omega) with h | h | h
      · left; rw [hmeq, h]; simp
      · right; left; rw [hmeq, h]
      · right; right; rw [hmeq, h]
    have hfilt_eq :
        (∑ m ∈ S.support, S.coeff m * ∏ v ∈ m.support, (s • (Pi.single (singV p₁) 1 : Vertex 4 → K)) v ^ m v) =
        ∑ m ∈ S.support.filter (fun m ↦ ∀ v ≠ singV p₁, m v = 0),
          S.coeff m * ∏ v ∈ m.support, (s • (Pi.single (singV p₁) 1 : Vertex 4 → K)) v ^ m v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : ∀ v ≠ singV p₁, m v = 0
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm]
        push Not at hm; obtain ⟨v, hv_ne, hv_pos⟩ := hm
        have hprod0 : (∏ u ∈ m.support, (s • (Pi.single (singV p₁) 1 : Vertex 4 → K)) u ^ m u) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hv_pos)
            (by simp [Pi.smul_apply, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hv_ne, zero_pow hv_pos])
        rw [hprod0, mul_zero]
    rw [hfilt_eq]
    rw [Finset.sum_subset hsub (fun m hm_mem hm_not ↦ by
      have hm0 : m ∉ S.support := fun hs ↦ hm_not (Finset.mem_filter.mpr ⟨hs, fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
        rcases hm_mem with rfl | rfl | rfl <;> simp [Finsupp.single_apply, Ne.symm hv]⟩)
      rw [notMem_support_iff.mp hm0, zero_mul])]
    rw [Finset.sum_insert (by simp [show (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (singV p₁) 1 by
        intro h; have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (singV p₁)) h; simp at this,
      show (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (singV p₁) 2 by
        intro h; have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (singV p₁)) h; simp at this]),
      Finset.sum_pair (by
        intro h; have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (singV p₁)) h; simp at this)]
    have hsp1 : (∏ i ∈ (Finsupp.single (singV p₁) 1).support,
        (s • (Pi.single (singV p₁) 1 : Vertex 4 → K)) i ^ (Finsupp.single (singV p₁) 1) i) = s := by
      change ((Finsupp.single (singV p₁) 1).prod fun i e ↦ (s • (Pi.single (singV p₁) 1 : Vertex 4 → K)) i ^ e) = s
      rw [Finsupp.prod_single_index (by simp)]; simp
    have hsp2 : (∏ i ∈ (Finsupp.single (singV p₁) 2).support,
        (s • (Pi.single (singV p₁) 1 : Vertex 4 → K)) i ^ (Finsupp.single (singV p₁) 2) i) = s ^ 2 := by
      change ((Finsupp.single (singV p₁) 2).prod fun i e ↦ (s • (Pi.single (singV p₁) 1 : Vertex 4 → K)) i ^ e) = s ^ 2
      rw [Finsupp.prod_single_index (by simp)]; simp
    rw [hsp1, hsp2]; simp; ring
  -- Now compute the `s^2` coefficient of `eval (pt s) (botTopDisc Q)` and prove it equals `0`!
  have hC11_ma : (botTopC11 Q).degreeOf (singV p₁) ≤ 1 :=
    (pderiv_degreeOf_le_bt bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
  have hC00_ma : (botTopC00 Q).degreeOf (singV p₁) ≤ 1 :=
    (degreeOf_killVarBT_le bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
  have hC10_ma : (botTopC10 Q).degreeOf (singV p₁) ≤ 1 :=
    (pderiv_degreeOf_le_bt bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
  have hC01_ma : (botTopC01 Q).degreeOf (singV p₁) ≤ 1 :=
    (degreeOf_killVarBT_le bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
  have hdisc_s (s : K) :
      eval (pt s) (botTopDisc Q) =
        (eval (midProf m3) (botTopC11 Q) + s * eval (midProf m3) (pderiv (singV p₁) (botTopC11 Q))) *
        (eval (midProf m3) (botTopC00 Q) + s * eval (midProf m3) (pderiv (singV p₁) (botTopC00 Q))) -
        (eval (midProf m3) (botTopC10 Q) + s * eval (midProf m3) (pderiv (singV p₁) (botTopC10 Q))) *
        (eval (midProf m3) (botTopC01 Q) + s * eval (midProf m3) (pderiv (singV p₁) (botTopC01 Q))) := by
    unfold botTopDisc; simp only [map_sub, map_mul, hev_pt _ hC11_ma, hev_pt _ hC00_ma,
      hev_pt _ hC10_ma, hev_pt _ hC01_ma]
  -- Extract the `s^2` coefficient via `f(2) - 2 f(1) + f(0)`:
  have hcoeff2_eq : (shiftPolyBT (midProf m3) (botTopDisc Q)).coeff (Finsupp.single (singV p₁) 2) =
      eval (midProf m3) (pderiv (singV p₁) (botTopC11 Q)) * eval (midProf m3) (pderiv (singV p₁) (botTopC00 Q)) -
      eval (midProf m3) (pderiv (singV p₁) (botTopC10 Q)) * eval (midProf m3) (pderiv (singV p₁) (botTopC01 Q)) := by
    have h0 := (hsh_ev 0).symm.trans (hsh_quad 0); rw [hdisc_s 0] at h0
    have h1 := (hsh_ev 1).symm.trans (hsh_quad 1); rw [hdisc_s 1] at h1
    have h2 := (hsh_ev 2).symm.trans (hsh_quad 2); rw [hdisc_s 2] at h2
    have hcomb : (2 : K) * (shiftPolyBT (midProf m3) (botTopDisc Q)).coeff (Finsupp.single (singV p₁) 2) =
        (2 : K) * (eval (midProf m3) (pderiv (singV p₁) (botTopC11 Q)) * eval (midProf m3) (pderiv (singV p₁) (botTopC00 Q)) -
          eval (midProf m3) (pderiv (singV p₁) (botTopC10 Q)) * eval (midProf m3) (pderiv (singV p₁) (botTopC01 Q))) := by
      linear_combination -(h2 - 2 * h1 + h0)
    exact mul_left_cancel₀ two_ne_zero hcomb
  rw [hcoeff2_eq]
  -- Show `pderiv (singV p₁) (botTopC11 Q)` AND `pderiv (singV p₁) (botTopC10 Q)` BOTH vanish at `midProf m3`!
  -- Because `eval (splitProfX Q x) (pderiv (singV p₁) Q) = 0` AND `eval (poleW0 Q x) (pderiv (singV p₁) Q) = 0`
  -- implies `eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p₁) Q)) = 0`!
  -- Wait: `pderiv bot4V (pderiv (singV p₁) Q) = pderiv (singV p₁) (botTopC10 Q) + X top4V * pderiv (singV p₁) (botTopC11 Q)`!
  -- Even better: BOTH `pderiv (singV p₁) (pderiv bot4V (pderiv top4V Q))` AND `pderiv (singV p₁) (pderiv bot4V (killVarBT top4V Q))`?
  -- Wait: `eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p₁) Q)) = 0` only gives ONE linear combination `C10_s1 + x4Val * C11_s1 = 0`!
  -- AND `eval (midProf m3) (pderiv (singV p₁) (botTopC00 Q)) + x4Val * eval (midProf m3) (pderiv (singV p₁) (botTopC01 Q))` is ALSO tied!
  -- Let's check: `poleW0 Q x` has `bot4V ↦ x₀ = -γ/α`, `top4V ↦ f = -β/α`, and middle layers `midProf m3`!
  -- 1. `eval (poleW0 Q x) (pderiv (singV p₁) Q) = 0` (by `eval_poleW0_pderiv_eq_zero_of_sing`):
  --    `C00' + x₀ * C10' + f * C01' + x₀ * f * C11' = 0`!
  -- 2. `eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p₁) Q)) = 0` (from `hc0 p₁`!):
  --    `C10' + f * C11' = 0`!
  -- 3. Plug (2) into (1): `C00' + f * C01' = 0`!!
  -- 4. THEREFORE `C11' * C00' - C10' * C01' = C11' * (-f * C01') - (-f * C11') * C01' = 0`!!
  set f : K := x4Val Q x
  set x₀ : K := -eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)
  have hmid_eq (F : MvPolynomial (Vertex 4) K) (hFb : F.degreeOf bot4V = 0) (hFt : F.degreeOf top4V = 0) :
      eval (poleW0 Q x) F = eval (midProf m3) F := by
    rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvb : v = bot4V
    · subst hvb; have hs0 : s bot4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hFb)
      rw [hs0, pow_zero, pow_zero]
    · by_cases hvt : v = top4V
      · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hFt)
        rw [hs0, pow_zero, pow_zero]
      · congr 1
        unfold poleW0 midProf; rw [splitProfX_eq_weightFin5]
        have hle := Cube.CountingCompletion.weight_le v
        have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb ((by decide : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V) v h0)
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt ((by decide : ∀ u : Vertex 4, Cube.weight u = 4 → u = top4V) v h4)
        rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with h | h | h
        · have hf : weightFin5 v = 1 := Fin.ext h; simp [hf, xShift0, m3, midTriple]
        · have hf : weightFin5 v = 2 := Fin.ext h; simp [hf, xShift0, m3, midTriple]
        · have hf : weightFin5 v = 3 := Fin.ext h; simp [hf, xShift0, m3, midTriple]
  have hpd_decomp : pderiv (singV p₁) Q =
      pderiv (singV p₁) (botTopC00 Q) + X bot4V * pderiv (singV p₁) (botTopC10 Q) +
      X top4V * pderiv (singV p₁) (botTopC01 Q) + X bot4V * X top4V * pderiv (singV p₁) (botTopC11 Q) := by
    have hQdec : Q = botTopC00 Q + X bot4V * botTopC10 Q + X top4V * botTopC01 Q +
        X bot4V * X top4V * botTopC11 Q := by
      have h1 := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
      rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA] at h1
      linear_combination h1
    conv_lhs => rw [hQdec]
    simp only [map_add, pderiv_mul, pderiv_X_of_ne (bot4V_ne_singV_n0c p₁).symm,
      pderiv_X_of_ne (top4V_ne_singV_n0c p₁).symm, zero_mul, zero_add]
    ring
  have hpd_bot_decomp : pderiv bot4V (pderiv (singV p₁) Q) =
      pderiv (singV p₁) (botTopC10 Q) + X top4V * pderiv (singV p₁) (botTopC11 Q) := by
    rw [hpd_decomp]
    have h00b : pderiv bot4V (pderiv (singV p₁) (botTopC00 Q)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero_n0c (Nat.eq_zero_of_le_zero
        ((pderiv_degreeOf_le_bt (singV p₁) bot4V _).trans_eq (botTopC00_deg_bot_top Q).1))
    have h10b : pderiv bot4V (pderiv (singV p₁) (botTopC10 Q)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero_n0c (Nat.eq_zero_of_le_zero
        ((pderiv_degreeOf_le_bt (singV p₁) bot4V _).trans_eq (botTopC10_deg_bot_top hMA).1))
    have h01b : pderiv bot4V (pderiv (singV p₁) (botTopC01 Q)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero_n0c (Nat.eq_zero_of_le_zero
        ((pderiv_degreeOf_le_bt (singV p₁) bot4V _).trans_eq (botTopC01_deg_bot_top hMA).1))
    have h11b : pderiv bot4V (pderiv (singV p₁) (botTopC11 Q)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero_n0c (Nat.eq_zero_of_le_zero
        ((pderiv_degreeOf_le_bt (singV p₁) bot4V _).trans_eq (botTopC11_deg_bot_top hMA).1))
    simp only [map_add, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide : bot4V ≠ top4V), h00b, h10b, h01b, h11b]
    ring
  have hbot_p : poleW0 Q x bot4V = x₀ := by
    unfold poleW0; rw [splitProfX_eq_weightFin5]
    have hf : weightFin5 bot4V = 0 := by decide
    simp [hf, xShift0, x₀, m3, neg_div]
  have htop_p : poleW0 Q x top4V = f := by
    unfold poleW0; rw [splitProfX_eq_weightFin5]
    have hf : weightFin5 top4V = 4 := by decide
    simp [hf, f, m3, x4Val, midTriple_xShift0]
  have heq1 : eval (midProf m3) (pderiv (singV p₁) (botTopC00 Q)) +
      x₀ * eval (midProf m3) (pderiv (singV p₁) (botTopC10 Q)) +
      f * eval (midProf m3) (pderiv (singV p₁) (botTopC01 Q)) +
      x₀ * f * eval (midProf m3) (pderiv (singV p₁) (botTopC11 Q)) = 0 := by
    have hp := eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx (singV p₁)
    rw [hpd_decomp] at hp
    simp only [map_add, map_mul, eval_X, hbot_p, htop_p] at hp
    rw [hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC00_deg_bot_top Q).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC00_deg_bot_top Q).2)),
        hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC10_deg_bot_top hMA).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC10_deg_bot_top hMA).2)),
        hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC01_deg_bot_top hMA).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC01_deg_bot_top hMA).2)),
        hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC11_deg_bot_top hMA).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC11_deg_bot_top hMA).2))] at hp
    exact hp
  have heq2 : eval (midProf m3) (pderiv (singV p₁) (botTopC10 Q)) +
      f * eval (midProf m3) (pderiv (singV p₁) (botTopC11 Q)) = 0 := by
    have hxs : x = xShift0 Q x (x 0 + eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)) := by
      funext l; fin_cases l <;> simp [xShift0, m3]
    set t₀ := x 0 + eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)
    have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 Q hαx t₀, h0, mul_zero])
    have hsp : splitProfX Q x = update (poleW0 Q x) bot4V (poleW0 Q x bot4V + t₀) := by
      conv_lhs => rw [hxs]; exact splitProfX_xShift0 Q x t₀
    have hdeg : (pderiv (singV p₁) Q).degreeOf bot4V ≤ 1 :=
      (pderiv_degreeOf_le_bt (singV p₁) bot4V Q).trans (hMA bot4V)
    have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V + t₀)
    have h0 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V)
    rw [update_eq_self] at h0
    have hp0 := eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx (singV p₁)
    have hmul0 : t₀ * eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p₁) Q)) = 0 := by
      rw [← hsp, hc0 p₁] at h1; linear_combination -h1 + h0 - hp0
    have hbot0 := (mul_eq_zero.mp hmul0).resolve_left ht₀
    rw [hpd_bot_decomp] at hbot0
    simp only [map_add, map_mul, eval_X, htop_p] at hbot0
    rw [hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC10_deg_bot_top hMA).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC10_deg_bot_top hMA).2)),
        hmid_eq _ (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC11_deg_bot_top hMA).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC11_deg_bot_top hMA).2))] at hbot0
    exact hbot0
  linear_combination
    eval (midProf m3) (pderiv (singV p₁) (botTopC11 Q)) * heq1 -
    (x₀ * eval (midProf m3) (pderiv (singV p₁) (botTopC11 Q)) +
      eval (midProf m3) (pderiv (singV p₁) (botTopC01 Q))) * heq2

/-- **Unbounded excess order in ANY fixed variable set `F` (`top4V ∉ F`, `v₀ ∉ F`, `v₀ ≠ top4V`)
contradicts `Irreducible Q` + `fullSupport Q`!** -/
theorem false_of_unbounded_excess_F_n0c [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) (U : Vertex 4 → K)
    (F : Finset (Vertex 4)) (htop_notF : top4V ∉ F)
    (v₀ : Vertex 4) (hv₀_notF : v₀ ∉ F) (hv₀_top : v₀ ≠ top4V)
    (hEx : ∀ n : ℕ, ∃ S P : MvPolynomial (Vertex 4) K, ∃ dS : ℕ,
      S ≠ 0 ∧ homogPartBT dS S ≠ 0 ∧ (∀ m < dS, homogPartBT m S = 0) ∧
      (∀ v : Vertex 4, v ∉ F → S.degreeOf v = 0 ∧ P.degreeOf v = 0) ∧
      ∀ m < dS + n,
        homogPartBT m (S * shiftPolyBT U (killVarBT top4V Q) -
          P * shiftPolyBT U (pderiv top4V Q)) = 0) :
    False := by
  classical
  set A := shiftPolyBT U (pderiv top4V Q)
  set B := shiftPolyBT U (killVarBT top4V Q)
  have hA_ne : A ≠ 0 := by
    refine shiftPolyBT_ne_zero U ?_
    intro h0
    have hmem : top4V ∈ Q.vars := hC.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hC.multiAffine top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun G : MvPolynomial (Vertex 4) K ↦ G.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V
      · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0 : (m - Finsupp.single top4V (1 : ℕ)) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc
    exact mem_support_iff.mp hm_supp hc
  let specF (y : Vertex 4 → K) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun v ↦ if v ∈ F then X v else C (y v))
  have hspecF_deg (y : Vertex 4 → K) (R : MvPolynomial (Vertex 4) K) {v : Vertex 4} (hv : v ∉ F) :
      (specF y R).degreeOf v = 0 := by
    dsimp only [specF]
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le (le_of_eq hp) (le_of_eq hq)))
    | mul_X p u hp =>
      rw [map_mul, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans ?_)
      rw [hp, zero_add]
      by_cases hu : u ∈ F
      · have huv : v ≠ u := fun h ↦ hv (h.symm ▸ hu)
        rw [ite_eq_left hu, degreeOf_X, ite_eq_right huv]
      · rw [ite_eq_right hu, degreeOf_C]
  have hspecF_mul_eq (y : Vertex 4 → K) : specF y B * A = specF y A * B := by
    let inL : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4 ⊕ Vertex 4) K :=
      aeval (fun v ↦ X (Sum.inl v))
    let inR : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4 ⊕ Vertex 4) K :=
      aeval (fun v ↦ if v ∈ F then X (Sum.inl v) else X (Sum.inr v))
    have hin_hom (φ : Vertex 4 → Vertex 4 ⊕ Vertex 4) (R : MvPolynomial (Vertex 4) K) (m : ℕ) :
        homogPartBT m (aeval (fun v ↦ (X (φ v) : MvPolynomial (Vertex 4 ⊕ Vertex 4) K)) R) =
          aeval (fun v ↦ (X (φ v) : MvPolynomial (Vertex 4 ⊕ Vertex 4) K)) (homogPartBT m R) := by
      have hmon_hom (s : Vertex 4 →₀ ℕ) (c : K) :
          homogPartBT m (aeval (fun v ↦ (X (φ v) : MvPolynomial (Vertex 4 ⊕ Vertex 4) K)) (monomial s c)) =
            aeval (fun v ↦ (X (φ v) : MvPolynomial (Vertex 4 ⊕ Vertex 4) K)) (homogPartBT m (monomial s c)) := by
        have hmon_eq : aeval (fun v ↦ (X (φ v) : MvPolynomial (Vertex 4 ⊕ Vertex 4) K)) (monomial s c) =
            monomial (Finsupp.mapDomain φ s) c := by
          rw [aeval_monomial, Finsupp.prod, monomial_eq, Finsupp.prod_mapDomain_index
            (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rfl
        have hdeg_eq : (Finsupp.mapDomain φ s).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) :=
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        by_cases hs : s.sum (fun _ e ↦ e) = m
        · have h1 : homogPartBT m (monomial s c) = monomial s c := by
            ext t; rw [coeff_homogPartBT, coeff_monomial]
            by_cases hts : s = t
            · subst hts; simp [hs]
            · simp [hts]
          have h2 : homogPartBT m (monomial (Finsupp.mapDomain φ s) c) = monomial (Finsupp.mapDomain φ s) c := by
            ext t; rw [coeff_homogPartBT, coeff_monomial]
            by_cases hts : Finsupp.mapDomain φ s = t
            · subst hts; simp [hdeg_eq, hs]
            · simp [hts]
          rw [hmon_eq, h1, h2, hmon_eq]
        · have h1 : homogPartBT m (monomial s c) = 0 := by
            ext t; rw [coeff_homogPartBT, coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hts : s = t
            · subst hts; simp [hs]
            · simp [hts]
          have h2 : homogPartBT m (monomial (Finsupp.mapDomain φ s) c) = 0 := by
            ext t; rw [coeff_homogPartBT, coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hts : Finsupp.mapDomain φ s = t
            · subst hts; simp [hdeg_eq, hs]
            · simp [hts]
          rw [hmon_eq, h1, h2, map_zero]
      conv_lhs => rw [R.as_sum, map_sum]
      conv_rhs => rw [R.as_sum]
      have hsum_hom {σ : Type} [DecidableEq σ] {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) :
          homogPartBT m (∑ i ∈ s, f i) = ∑ i ∈ s, homogPartBT m (f i) := by
        induction s using Finset.induction_on with
        | empty => simp [homogPartBT_zero_n0c]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogPartBT_add_n0c, ih]
      have h1 := hsum_hom R.support (fun x ↦ (aeval (fun v ↦ (X (φ v) : MvPolynomial (Vertex 4 ⊕ Vertex 4) K))) (monomial x (R.coeff x)))
      have h2 := hsum_hom R.support (fun x ↦ monomial x (R.coeff x))
      rw [h1, h2, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ hmon_hom s (R.coeff s)
    have hinR_eq_inL {R : MvPolynomial (Vertex 4) K} (hR : ∀ v, v ∉ F → R.degreeOf v = 0) :
        inR R = inL R := by
      dsimp only [inR, inL]
      conv_lhs => rw [R.as_sum, map_sum]
      conv_rhs => rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
      congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv0 : v ∈ F := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hv
          (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq (hR v hne)))
      rw [ite_eq_left hv0]
    have hinL_inj {R : MvPolynomial (Vertex 4) K} (h : inL R = 0) : R = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_
      have hev := congrArg (MvPolynomial.eval (Sum.elim x x)) h
      rw [map_zero, eval_aeval_n0c] at hev
      simpa only [inL, eval_X, Sum.elim_inl, map_zero] using hev
    have hLR : inL B * inR A = inR B * inL A := by
      by_contra hne_LR
      set W2 := inL B * inR A - inR B * inL A
      have hW2_ne : W2 ≠ 0 := sub_ne_zero.mpr hne_LR
      have hexW2 : ∃ m, homogPartBT m W2 ≠ 0 := exists_homogPartBT_ne_zero hW2_ne
      set dW2 := Nat.find hexW2
      have hW2d_ne : homogPartBT dW2 W2 ≠ 0 := Nat.find_spec hexW2
      have hW2_lt : ∀ m < dW2, homogPartBT m W2 = 0 := fun m hm ↦ by
        by_contra h0; exact Nat.find_min hexW2 hm h0
      obtain ⟨S, P, dS, _, hSd_ne, hS_lt, hSP_F, hRem_lt⟩ := hEx (dW2 + 1)
      set Rem := S * B - P * A
      have hid : inL S * W2 = inL Rem * inR A - inR Rem * inL A := by
        have hS_eq : inR S = inL S := hinR_eq_inL (fun v hv ↦ (hSP_F v hv).1)
        have hP_eq : inR P = inL P := hinR_eq_inL (fun v hv ↦ (hSP_F v hv).2)
        dsimp only [W2, Rem]; rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hS_eq, hP_eq]; ring
      have hLHS : homogPartBT (dS + dW2) (inL S * W2) = homogPartBT dS (inL S) * homogPartBT dW2 W2 :=
        homogPartBT_mul_min_n0c
          (fun j hj ↦ by rw [hin_hom Sum.inl, hS_lt j hj, map_zero]) hW2_lt
      have hLHS_ne : homogPartBT (dS + dW2) (inL S * W2) ≠ 0 := by
        rw [hLHS]; refine mul_ne_zero ?_ hW2d_ne
        rw [hin_hom Sum.inl]; exact fun h0 ↦ hSd_ne (hinL_inj h0)
      have hRHS_0 : homogPartBT (dS + dW2) (inL Rem * inR A - inR Rem * inL A) = 0 := by
        have hinR_def : inR = aeval (fun v ↦ (X (if v ∈ F then Sum.inl v else Sum.inr v) : MvPolynomial (Vertex 4 ⊕ Vertex 4) K)) := by
          ext v; simp only [inR, aeval_X]; split_ifs <;> rfl
        rw [homogPartBT_sub_n0c,
          homogPartBT_mul_lt_zero_n0c (k₁ := dS + dW2 + 1) (k₂ := 0)
            (fun j hj ↦ by rw [hin_hom Sum.inl, hRem_lt j hj, map_zero]) (fun _ hj ↦ by omega) (by omega),
          homogPartBT_mul_lt_zero_n0c (k₁ := dS + dW2 + 1) (k₂ := 0)
            (fun j hj ↦ by rw [hinR_def, hin_hom (fun v ↦ if v ∈ F then Sum.inl v else Sum.inr v) Rem j, hRem_lt j hj, map_zero])
            (fun _ hj ↦ by omega) (by omega),
          sub_self]
      exact hLHS_ne (by rw [hid]; exact hRHS_0)
    refine MvPolynomial.funext fun x ↦ ?_
    have hev := congrArg (MvPolynomial.eval (Sum.elim x y)) hLR
    dsimp only [inL, inR] at hev
    simp only [map_mul, eval_aeval_n0c] at hev
    have hevL (R : MvPolynomial (Vertex 4) K) :
        eval (fun s ↦ eval (Sum.elim x y) (X (Sum.inl s))) R = eval x R :=
      congrArg (fun f ↦ MvPolynomial.eval f R) (funext fun s ↦ by simp)
    have hevR (R : MvPolynomial (Vertex 4) K) :
        eval (fun s ↦ eval (Sum.elim x y) (if s ∈ F then X (Sum.inl s) else X (Sum.inr s))) R =
          eval x (specF y R) := by
      rw [show eval x (specF y R) = eval (fun s ↦ eval x (if s ∈ F then X s else C (y s))) R from
        eval_aeval_n0c _ R x]
      refine congrArg (fun f ↦ MvPolynomial.eval f R) (funext fun s ↦ ?_)
      by_cases hs : s ∈ F <;> simp [hs]
    rw [hevL, hevL, hevR, hevR] at hev
    simp only [map_mul]
    linear_combination -hev
  obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA_ne
  have hAy_ne : specF y A ≠ 0 := fun h0 ↦ hy (by
    have h1 := congrArg (MvPolynomial.eval y) h0
    rw [map_zero, eval_aeval_n0c] at h1
    have hfun : (fun v ↦ eval y (if v ∈ F then X v else C (y v))) = y := by
      funext v; by_cases hv : v ∈ F <;> simp [hv]
    rwa [hfun] at h1)
  set S' := shiftPolyBT (-U) (specF y A)
  set P' := shiftPolyBT (-U) (specF y B)
  have hS'_ne : S' ≠ 0 := shiftPolyBT_ne_zero (-U) hAy_ne
  have hS'_deg (v : Vertex 4) (hv : v ∉ F) : S'.degreeOf v = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_shiftPolyBT_le_n0c (-U) (le_of_eq (hspecF_deg y A hv)))
  have hP'_deg (v : Vertex 4) (hv : v ∉ F) : P'.degreeOf v = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_shiftPolyBT_le_n0c (-U) (le_of_eq (hspecF_deg y B hv)))
  have hrel : P' * pderiv top4V Q = S' * killVarBT top4V Q := by
    have h := congrArg (shiftPolyBT (-U)) (hspecF_mul_eq y)
    rw [shiftPolyBT_mul_n0c, shiftPolyBT_mul_n0c, shiftPolyBT_neg_cancel_n0c, shiftPolyBT_neg_cancel_n0c] at h
    exact h
  have hQ_mul : S' * Q = (P' + X top4V * S') * pderiv top4V Q := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (hC.multiAffine top4V)
    calc S' * Q = S' * (killVarBT top4V Q + X top4V * pderiv top4V Q) := by rw [← hdec]
      _ = S' * killVarBT top4V Q + X top4V * S' * pderiv top4V Q := by ring
      _ = P' * pderiv top4V Q + X top4V * S' * pderiv top4V Q := by rw [hrel]
      _ = (P' + X top4V * S') * pderiv top4V Q := by ring
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hC.irreducible
  have hQ_dvd : Q ∣ (P' + X top4V * S') * pderiv top4V Q := ⟨S', by linear_combination -hQ_mul⟩
  rcases hQ_prime.dvd_or_dvd hQ_dvd with hQ_PS | hQ_pd
  · have hPS_ne : P' + X top4V * S' ≠ 0 := by
      intro h0
      have hpd := congrArg (pderiv top4V) h0
      simp only [map_zero, map_add, pderiv_mul, pderiv_X_self,
        pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hP'_deg top4V htop_notF),
        pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hS'_deg top4V htop_notF),
        mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero] at hpd
      exact hS'_ne hpd
    have hPS_v0 : (P' + X top4V * S').degreeOf v₀ = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_add_le v₀ _ _).trans (max_le (le_of_eq (hP'_deg v₀ hv₀_notF)) ?_)
      refine (degreeOf_mul_le v₀ _ _).trans ?_
      rw [degreeOf_X, ite_eq_right hv₀_top, hS'_deg v₀ hv₀_notF]
    obtain ⟨R, hR⟩ := hQ_PS
    have hR_ne : R ≠ 0 := fun h0 ↦ hPS_ne (by rw [hR, h0, mul_zero])
    have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := v₀) hC.irreducible.ne_zero hR_ne
    rw [← hR, hPS_v0] at hdeg_mul
    have hQv0 : Q.degreeOf v₀ = 0 := by omega
    have hmem : v₀ ∈ Q.vars := hC.fullSupport v₀
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    exact Finsupp.mem_support_iff.mp hm_pos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v₀ hm_supp).trans_eq hQv0))
  · obtain ⟨R, hR⟩ := hQ_pd
    have hpd_ne : pderiv top4V Q ≠ 0 := fun h0 ↦ hA_ne (by rw [show A = shiftPolyBT U (pderiv top4V Q) from rfl, h0]; simp [shiftPolyBT])
    have hR_ne : R ≠ 0 := fun h0 ↦ hpd_ne (by rw [hR, h0, mul_zero])
    have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := top4V) hC.irreducible.ne_zero hR_ne
    rw [← hR, degreeOf_pderiv_self_eq_zero_bt (hC.multiAffine top4V)] at hdeg_mul
    have hQt0 : Q.degreeOf top4V = 0 := by omega
    have hmem : top4V ∈ Q.vars := hC.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    exact Finsupp.mem_support_iff.mp hm_pos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hm_supp).trans_eq hQt0))

/-- **Unbounded excess order in `F = {lagW3 0}` contradicts `Irreducible Q` + `fullSupport Q`!** -/
private theorem false_of_unbounded_excess_n0c [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) (U : Vertex 4 → K)
    (hEx : ∀ n : ℕ, ∃ S P : MvPolynomial (Vertex 4) K, ∃ dS : ℕ,
      S ≠ 0 ∧ homogPartBT dS S ≠ 0 ∧ (∀ m < dS, homogPartBT m S = 0) ∧
      (∀ v : Vertex 4, v ≠ lagW3 0 → S.degreeOf v = 0 ∧ P.degreeOf v = 0) ∧
      ∀ m < dS + n,
        homogPartBT m (S * shiftPolyBT U (killVarBT top4V Q) -
          P * shiftPolyBT U (pderiv top4V Q)) = 0) :
    False :=
  false_of_unbounded_excess_F_n0c hC U {lagW3 0} (by decide) (lagW3 1) (by decide) (by decide)
    fun n ↦ by
      obtain ⟨S, P, dS, h1, h2, h3, h4, h5⟩ := hEx n
      exact ⟨S, P, dS, h1, h2, h3, fun v hv ↦ h4 v (by simpa using hv), h5⟩

private theorem eval₂_PS_eq_of_deg_zero_F_n0c
    {F : Finset (Vertex 4)} {R : MvPolynomial (Vertex 4) K}
    (hR : ∀ v : Vertex 4, v ∉ F → R.degreeOf v = 0)
    {f₁ f₂ : Vertex 4 → PowerSeries K} (hf : ∀ v ∈ F, f₁ v = f₂ v) :
    eval₂ PowerSeries.C f₁ R = eval₂ PowerSeries.C f₂ R := by
  rw [R.as_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]; congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  have hv0 : v ∈ F := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hv
      (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq (hR v hne)))
  rw [hf v hv0]

set_option maxHeartbeats 1200000 in
/-- Exact first-order cross-identity AND `s = 1` vs `s = -1` `Dr`-identity for
`Rem = S_p * shiftPolyBT U (killVarBT top4V Q) - P_p * shiftPolyBT U (pderiv top4V Q)`
with `S_p, P_p` supported ONLY on ANY fixed set `F : Finset (Vertex 4)` (`∀ v ∈ F, insertNth i true v = insertNth j true v`)! -/
theorem pair_and_dr_of_sing_polyCombo_F_n0c [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {i j : Fin 5} (F : Finset (Vertex 4))
    (hF_fix : ∀ v ∈ F, (Fin.insertNth i true v : Vertex 5) = Fin.insertNth j true v)
    {S_p P_p : MvPolynomial (Vertex 4) K}
    (hSP_F : ∀ v : Vertex 4, v ∉ F → S_p.degreeOf v = 0 ∧ P_p.degreeOf v = 0)
    {a k : ℕ} (ha1 : 1 ≤ a) (hk1 : 1 ≤ k)
    (ha_lt : ∀ m < a, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0)
    (hk_lt : ∀ m < k,
      homogPartBT m (S_p * shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q) -
        P_p * shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0)
    (η : Vertex 5 → K) :
    let b := layB (x 0) (x 1) (x 2) (x 3)
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let L := homogPartBT a (shiftPolyBT U (pderiv top4V Q))
    let H := homogPartBT k (S_p * shiftPolyBT U (killVarBT top4V Q) - P_p * shiftPolyBT U (pderiv top4V Q))
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    (eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
      eval (tauUp Q b η j) H * eval (tauUp Q b η i) L) ∧
    (∑ q : Fin 4,
      (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
      eval (lowEta η (i.succAbove q)) Dr =
    ∑ q : Fin 4,
      (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
      eval (lowEta η (j.succAbove q)) Dr) := by
  classical
  intro b U L H r Dr
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCQ hn (midTriple x)
  have hY_eq : oneStepProfY Q x 0 = U := by
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
    funext v; have hle := Cube.CountingCompletion.weight_le v
    unfold oneStepProfY U layU topProfile; rw [hx']
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [hw, h]
  have hAs_ne (s : K) (hs : s ≠ 0) : eval (xShift0 Q x s) (allDegA Q) ≠ 0 := by
    rw [eval_allDegA_xShift0 Q hαx s]; exact mul_ne_zero hαx hs
  have hαs_ne (s : K) : eval (midTriple (xShift0 Q x s)) (allDegAlpha Q) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hYs (s : K) : oneStepProfY Q (xShift0 Q x s) 0 = U := by rw [oneStepProfY_xShift0, hY_eq]
  have hth_s (s : K) (hs : s ≠ 0) (m : Fin 5) :
      theta1 Q (xShift0 Q x s) η m =
        ∑ v : Vertex 4, if v = top4V then 0 else
          (-eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) *
            η (Fin.insertNth m false v) := by
    have hL0_eq (v : Vertex 4) :
        -eval (poleW0 Q x) (pderiv bot4V (pderiv v Q)) / eval (midTriple x) (allDegAlpha Q) =
          -eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q) := by
      have hxs : x = xShift0 Q x (x 0 + eval (midTriple x) (allDegGamma Q) /
          eval (midTriple x) (allDegAlpha Q)) := by funext l; fin_cases l <;> simp [xShift0]
      set t₀ := x 0 + eval (midTriple x) (allDegGamma Q) / eval (midTriple x) (allDegAlpha Q)
      have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 Q hαx t₀, h0, mul_zero])
      have hAx_eq : eval x (allDegA Q) = eval (midTriple x) (allDegAlpha Q) * t₀ := by
        conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 Q hαx t₀
      have hdeg : (pderiv v Q).degreeOf bot4V ≤ 1 :=
        (pderiv_degreeOf_le_bt v bot4V Q).trans (hMA bot4V)
      have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V + t₀)
      have h2 := eval_update_of_degreeOf_le_one hdeg (poleW0 Q x) (poleW0 Q x bot4V)
      rw [update_eq_self] at h2
      have hsp : splitProfX Q x = update (poleW0 Q x) bot4V (poleW0 Q x bot4V + t₀) := by
        conv_lhs => rw [hxs]; exact splitProfX_xShift0 Q x t₀
      have hp0 := eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v
      have hsp_val : eval (splitProfX Q x) (pderiv v Q) =
          t₀ * eval (poleW0 Q x) (pderiv bot4V (pderiv v Q)) := by
        rw [hsp, h1]; linear_combination -h2 + hp0
      rw [hsp_val, hAx_eq]; field_simp [hαx, ht₀]
    rw [theta1_xShift0 hMA hΔ hαx hs η m]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v = top4V
    · simp [hv]
    · rw [ite_eq_right hv, ite_eq_right hv, eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx v,
        neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
  have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
  let d_s (s : K) (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    genUpSer Q (xShift0 Q x s) (etaSer η) m 0 v - PowerSeries.C (U v)
  let d_inf (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
    infUpSer Q x (etaSer η) m 0 v - PowerSeries.C (U v)
  have hd_coeff0 (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) :
      PowerSeries.coeff 0 (d_s s m v) = 0 := by
    dsimp only [d_s]
    rw [map_sub, coeff_zero_genUpSer hMA hΔ (hαs_ne s) (hAs_ne s hs) hu0, hYs s,
      PowerSeries.coeff_zero_C, sub_self]
  have hd_coeff1 (s : K) (hs : s ≠ 0) (m : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1 (d_s s m v)) = tauUp Q b η m := by
    funext v; dsimp only [d_s]; rw [coeff_one_genUpSer_sub]
    unfold PoleJetGood.mt
    have hle := Cube.CountingCompletion.weight_le v
    by_cases hv2 : Cube.weight v ≤ 2
    · have hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by
        rw [wt_ins_true_n0c]; omega
      have hv_top : v ≠ PoleJetGood.top4 := by
        rw [top4_eq_n0c]; intro h; subst h
        have : Cube.weight top4V = 4 := by decide
        omega
      rw [ite_eq_right hv_top, ite_eq_right (show Cube.weight v ≠ 3 by omega), up_eq_n0c]
      unfold tauUp; rw [ite_eq_left hlt4]
    · by_cases hv3 : Cube.weight v = 3
      · obtain ⟨q, rfl⟩ := exists_lagW3_of_wt3_n0c hv3
        have hv_top : lagW3 q ≠ PoleJetGood.top4 := by
          rw [top4_eq_n0c]; exact lagW3_ne_top4V_n0c q
        rw [ite_eq_right hv_top, ite_eq_left hv3, lagIdx_lagW3_n0c]
        dsimp only [b]
        rw [hth_s s hs, tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx η m q]
      · have hvt : v = top4V := eq_top4V_of_wt_gt3_n0c hv2 hv3
        subst hvt; rw [ite_eq_left top4_eq_n0c.symm, tauUp_top]
  set Rem : MvPolynomial (Vertex 4) K :=
    S_p * shiftPolyBT U (killVarBT top4V Q) - P_p * shiftPolyBT U (pderiv top4V Q)
  have hd_s_eq_F (s : K) (v : Vertex 4) (hv : v ∈ F) : d_s s i v = d_s s j v := by
    dsimp only [d_s]; congr 1; unfold genUpSer; rw [hF_fix v hv]
  have hcross_rem (s : K) (hs : s ≠ 0) :
      eval₂ PowerSeries.C (d_s s i) Rem *
        eval₂ PowerSeries.C (d_s s j) (shiftPolyBT U (pderiv top4V Q)) =
      eval₂ PowerSeries.C (d_s s j) Rem *
        eval₂ PowerSeries.C (d_s s i) (shiftPolyBT U (pderiv top4V Q)) := by
    have hcr := allDeg_oneStep_general_series_cross_eq hMA hCQ.consistent (hAs_ne s hs)
      (etaSer η) hu0 i j 0
    unfold genUpBSer genUpASer at hcr
    have hdU (m : Fin 5) : genUpSer Q (xShift0 Q x s) (etaSer η) m 0 =
        fun v ↦ PowerSeries.C (U v) + d_s s m v := by funext v; simp [d_s]
    have htop_s (m : Fin 5) : genUpSer Q (xShift0 Q x s) (etaSer η) m 0 top4V = 0 := by
      unfold genUpSer
      have hw := wt_ins_true_top_n0c m
      rw [dite_eq_right (by omega), ite_eq_right (by omega), map_zero]
    have hB (m : Fin 5) : eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) Q =
        eval₂ PowerSeries.C (d_s s m) (shiftPolyBT U (killVarBT top4V Q)) := by
      have h1 : eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) (killVarBT top4V Q) =
          eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) Q := by
        rw [eval₂_killVarBT]; congr 1; funext v
        by_cases hv : v = top4V
        · subst hv; rw [update_self, htop_s]
        · rw [update_of_ne hv]
      rw [← h1, ← eval₂_PS_eq_shiftPolyBT, ← hdU]
    have hA (m : Fin 5) :
        eval₂ PowerSeries.C (genUpSer Q (xShift0 Q x s) (etaSer η) m 0) (pderiv top4V Q) =
        eval₂ PowerSeries.C (d_s s m) (shiftPolyBT U (pderiv top4V Q)) := by
      rw [← eval₂_PS_eq_shiftPolyBT, ← hdU]
    rw [hB i, hB j, hA i, hA j] at hcr
    have hSeq : eval₂ PowerSeries.C (d_s s i) S_p = eval₂ PowerSeries.C (d_s s j) S_p :=
      eval₂_PS_eq_of_deg_zero_F_n0c (fun v hv ↦ (hSP_F v hv).1) (hd_s_eq_F s)
    have hPeq : eval₂ PowerSeries.C (d_s s i) P_p = eval₂ PowerSeries.C (d_s s j) P_p :=
      eval₂_PS_eq_of_deg_zero_F_n0c (fun v hv ↦ (hSP_F v hv).2) (hd_s_eq_F s)
    dsimp only [Rem]; simp only [eval₂_sub, eval₂_mul, hSeq, hPeq]
    linear_combination eval₂ PowerSeries.C (d_s s j) S_p * hcr
  -- Part 1: Leading order `k + a` of `hcross_rem 1` gives `hpair`!
  have hpair_out : eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
      eval (tauUp Q b η j) H * eval (tauUp Q b η i) L := by
    have hprod_ka (i₁ i₂ : Fin 5) :
        PowerSeries.coeff (k + a)
          (eval₂ PowerSeries.C (d_s 1 i₁) Rem *
            eval₂ PowerSeries.C (d_s 1 i₂) (shiftPolyBT U (pderiv top4V Q))) =
        eval (tauUp Q b η i₁) H * eval (tauUp Q b η i₂) L := by
      obtain ⟨hH_low, hH_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 1 one_ne_zero i₁)
      obtain ⟨hL_low, hL_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_coeff0 1 one_ne_zero i₂)
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
      · rw [hH_k, hL_a, hd_coeff1 1 one_ne_zero i₁, hd_coeff1 1 one_ne_zero i₂]
      · rintro ⟨p₁, p₂⟩ hp hne
        have hsum : p₁ + p₂ = k + a := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p₁ < k
        · rw [hH_low p₁ hp1, zero_mul]
        · have hp2 : p₂ < a := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [hL_low p₂ hp2, mul_zero]
      · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
    have hc := congrArg (PowerSeries.coeff (k + a)) (hcross_rem 1 one_ne_zero)
    rw [hprod_ka i j, hprod_ka j i] at hc
    exact hc
  -- Part 2: Order `k + a + r - 1` (`s = 1` vs `s = -1`) gives `hDr_pair`!
  have hlow_eq (m : Fin 5) :
      (fun v : Vertex 4 ↦ if hv : v ≠ top4V then
        PowerSeries.coeff 1 (etaSer η ⟨Fin.insertNth m false v, lower4_of_ne_top m hv⟩) else 0) =
      lowEta η m := by
    funext v; unfold lowEta etaSer; by_cases hv : v = top4V <;> simp [hv]
  have hd_lt (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) (n : ℕ) (hn : n < r) :
      PowerSeries.coeff n (d_s s m v) = PowerSeries.coeff n (d_inf m v) := by
    dsimp only [d_s, d_inf]; rw [map_sub, map_sub]; congr 1
    unfold genUpSer infUpSer
    split_ifs with hlt4 heq4
    · have hne0 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 0 := by rw [wt_ins_true_n0c]; omega
      rw [oneStepBg5_xShift0_eq Q x s ⟨Fin.insertNth m true v, hlt4⟩ hne0]
    · exact (coeff_genLowerZ_xShift0_le_r hMA hαx hDr_van hs hu0 _).1 n hn
    · rfl
  have hd_inf0 (m : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_inf m v) = 0 := by
    rw [← hd_lt 1 one_ne_zero m v 0 (by omega)]; exact hd_coeff0 1 one_ne_zero m v
  have hd_inf1 (m : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_inf m v)) = tauUp Q b η m := by
    funext v; rw [← hd_lt 1 one_ne_zero m v 1 (by omega)]
    exact congrFun (hd_coeff1 1 one_ne_zero m) v
  have hd_r (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) :
      PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v) =
        if Cube.weight v = 3 then
          -(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
            eval (lowEta η (missCoord (Fin.insertNth m true v))) Dr)
        else 0 := by
    dsimp only [d_s, d_inf]
    have hsub : PowerSeries.coeff r (genUpSer Q (xShift0 Q x s) (etaSer η) m 0 v - PowerSeries.C (U v)) -
        PowerSeries.coeff r (infUpSer Q x (etaSer η) m 0 v - PowerSeries.C (U v)) =
        PowerSeries.coeff r (genUpSer Q (xShift0 Q x s) (etaSer η) m 0 v) -
        PowerSeries.coeff r (infUpSer Q x (etaSer η) m 0 v) := by simp only [map_sub]; ring
    rw [hsub]; unfold genUpSer infUpSer
    have hwt := wt_ins_true_n0c m v
    by_cases hw3 : Cube.weight v = 3
    · have hlt4 : ¬ Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by omega
      have heq4 : Cube.weight (Fin.insertNth m true v : Vertex 5) = 4 := by omega
      rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, ite_eq_left hw3]
      have hcr := (coeff_genLowerZ_xShift0_le_r hMA hαx hDr_van hs hu0
        (missCoord (Fin.insertNth m true v))).2
      rw [hlow_eq] at hcr; linear_combination hcr
    · rw [ite_eq_right hw3]
      have hle4 := Cube.CountingCompletion.weight_le v
      by_cases hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4
      · have hne0 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 0 := by omega
        rw [dite_eq_left hlt4, dite_eq_left hlt4,
          oneStepBg5_xShift0_eq Q x s ⟨Fin.insertNth m true v, hlt4⟩ hne0, sub_self]
      · have heq4 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
  let SH (m : Fin 5) : K :=
    ∑ q : Fin 4, eval (tauUp Q b η m) (pderiv (lagW3 q) H) * eval (lowEta η (m.succAbove q)) Dr
  let SL (m : Fin 5) : K :=
    ∑ q : Fin 4, eval (tauUp Q b η m) (pderiv (lagW3 q) L) * eval (lowEta η (m.succAbove q)) Dr
  have hsum_w3 (m : Fin 5) (s : K) (hs : s ≠ 0) (F0 : MvPolynomial (Vertex 4) K) :
      (∑ v : Vertex 4, eval (tauUp Q b η m) (pderiv v F0) *
        (PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v))) =
      -(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
        ∑ q : Fin 4, eval (tauUp Q b η m) (pderiv (lagW3 q) F0) *
          eval (lowEta η (m.succAbove q)) Dr) := by
    have hfilt :
        (∑ v : Vertex 4, eval (tauUp Q b η m) (pderiv v F0) *
          (PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v))) =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
          eval (tauUp Q b η m) (pderiv v F0) *
            (-(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
              eval (lowEta η (missCoord (Fin.insertNth m true v))) Dr)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hd_r s hs m v]; split_ifs <;> simp
    rw [hfilt, filter_wt3_eq_image_lagW3_n0c,
      Finset.sum_image (fun _ _ _ _ hab ↦ lagW3_inj_n0c hab), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [missCoord_ins_true_lagW3_n0c m q]; ring
  have hprod_diff (s : K) (hs : s ≠ 0) (i₁ i₂ : Fin 5) :
      PowerSeries.coeff (k + a + r - 1)
        (eval₂ PowerSeries.C (d_s s i₁) Rem *
          eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V Q))) -
      PowerSeries.coeff (k + a + r - 1)
        (eval₂ PowerSeries.C (d_inf i₁) Rem *
          eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V Q))) =
      -(s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
        (SH i₁ * eval (tauUp Q b η i₂) L + eval (tauUp Q b η i₁) H * SL i₂)) := by
    obtain ⟨hH_lt, hH_top_d⟩ := coeff_eval₂_PS_diff_minOrder Rem hk1 hr2 hk_lt
      (hd_coeff0 s hs i₁) (hd_inf0 i₁) (hd_lt s hs i₁)
    obtain ⟨hL_lt, hL_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V Q)) ha1 hr2 ha_lt
      (hd_coeff0 s hs i₂) (hd_inf0 i₂) (hd_lt s hs i₂)
    obtain ⟨hHs_low, hHs_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 s hs i₁)
    obtain ⟨hHi_low, hHi_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_inf0 i₁)
    obtain ⟨hLs_low, hLs_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_coeff0 s hs i₂)
    obtain ⟨hLi_low, hLi_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_inf0 i₂)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
    have hpair_mem1 : (k + r - 1, a) ∈ Finset.antidiagonal (k + a + r - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_mem2 : (k, a + r - 1) ∈ Finset.antidiagonal (k + a + r - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_ne : (k + r - 1, a) ≠ (k, a + r - 1) := fun h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega
    have hsub_pair : ({(k + r - 1, a), (k, a + r - 1)} : Finset (ℕ × ℕ)) ⊆
        Finset.antidiagonal (k + a + r - 1) := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hpair_mem1
      · rw [Finset.mem_singleton.mp hp]; exact hpair_mem2
    rw [← Finset.sum_sdiff hsub_pair]
    have hsdiff0 : ∑ p ∈ Finset.antidiagonal (k + a + r - 1) \ {(k + r - 1, a), (k, a + r - 1)},
        (PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_s s i₁) Rem) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V Q))) -
          PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_inf i₁) Rem) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V Q)))) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rcases p with ⟨p₁, p₂⟩; dsimp only at hp ⊢
      by_cases hp1 : p₁ < k
      · rw [hHs_low p₁ hp1, hHi_low p₁ hp1, zero_mul, zero_mul, sub_self]
      · by_cases hp2 : p₂ < a
        · rw [hLs_low p₂ hp2, hLi_low p₂ hp2, mul_zero, mul_zero, sub_self]
        · have hp1_lt : p₁ < k + r - 1 := by by_contra hge; exact hp.2.1 (Prod.ext (by omega) (by omega))
          have hp2_lt : p₂ < a + r - 1 := by by_contra hge; exact hp.2.2 (Prod.ext (by omega) (by omega))
          rw [hH_lt p₁ hp1_lt, hL_lt p₂ hp2_lt, sub_self]
    rw [hsdiff0, zero_add, Finset.sum_pair hpair_ne, hLs_a, hLi_a, hHs_k, hHi_k,
      hd_coeff1 s hs i₁, hd_coeff1 s hs i₂, hd_inf1 i₁, hd_inf1 i₂,
      ← sub_mul, ← mul_sub, hH_top_d, hL_top_d, hd_inf1 i₁, hd_inf1 i₂,
      hsum_w3 i₁ s hs H, hsum_w3 i₂ s hs L]
    dsimp only [SH, SL]; ring
  have hdiff_s (s : K) (hs : s ≠ 0) :
      PowerSeries.coeff (k + a + r - 1)
          (eval₂ PowerSeries.C (d_inf i) Rem *
            eval₂ PowerSeries.C (d_inf j) (shiftPolyBT U (pderiv top4V Q))) -
        PowerSeries.coeff (k + a + r - 1)
          (eval₂ PowerSeries.C (d_inf j) Rem *
            eval₂ PowerSeries.C (d_inf i) (shiftPolyBT U (pderiv top4V Q))) =
      s⁻¹ * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
        ((SH i * eval (tauUp Q b η j) L + eval (tauUp Q b η i) H * SL j) -
          (SH j * eval (tauUp Q b η i) L + eval (tauUp Q b η j) H * SL i)) := by
    have hcr := congrArg (PowerSeries.coeff (k + a + r - 1)) (hcross_rem s hs)
    have h1 := hprod_diff s hs i j
    have h2 := hprod_diff s hs j i
    linear_combination h2 - h1 + hcr
  have hp1 := hdiff_s 1 one_ne_zero
  have hm1 := hdiff_s (-1) (neg_ne_zero.mpr one_ne_zero)
  have h2mul : (2 : K) * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ *
      ((SH i * eval (tauUp Q b η j) L + eval (tauUp Q b η i) H * SL j) -
        (SH j * eval (tauUp Q b η i) L + eval (tauUp Q b η j) H * SL i)) = 0 := by
    simp only [inv_one, inv_neg, one_mul, neg_mul] at hp1 hm1
    linear_combination hm1 - hp1
  have hnz : (2 : K) * (eval (midTriple x) (allDegAlpha Q) ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hαx))
  have hzero := (mul_eq_zero.mp h2mul).resolve_left hnz
  refine ⟨hpair_out, ?_⟩
  have hrearr (m₁ m₂ : Fin 5) :
      ∑ q : Fin 4,
        (eval (tauUp Q b η m₂) L * eval (tauUp Q b η m₁) (pderiv (lagW3 q) H) -
          eval (tauUp Q b η m₂) H * eval (tauUp Q b η m₁) (pderiv (lagW3 q) L)) *
        eval (lowEta η (m₁.succAbove q)) Dr =
      eval (tauUp Q b η m₂) L * SH m₁ - eval (tauUp Q b η m₂) H * SL m₁ := by
    dsimp only [SH, SL]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrearr i j, hrearr j i]
  linear_combination hzero

private theorem pair_and_dr_of_sing_polyCombo_n0c [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {i j : Fin 5} (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)
    {S_p P_p : MvPolynomial (Vertex 4) K}
    (hSP_F : ∀ v : Vertex 4, v ≠ lagW3 0 → S_p.degreeOf v = 0 ∧ P_p.degreeOf v = 0)
    {a k : ℕ} (ha1 : 1 ≤ a) (hk1 : 1 ≤ k)
    (ha_lt : ∀ m < a, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0)
    (hk_lt : ∀ m < k,
      homogPartBT m (S_p * shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q) -
        P_p * shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0)
    (η : Vertex 5 → K) :
    let b := layB (x 0) (x 1) (x 2) (x 3)
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    let L := homogPartBT a (shiftPolyBT U (pderiv top4V Q))
    let H := homogPartBT k (S_p * shiftPolyBT U (killVarBT top4V Q) - P_p * shiftPolyBT U (pderiv top4V Q))
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    (eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
      eval (tauUp Q b η j) H * eval (tauUp Q b η i) L) ∧
    (∑ q : Fin 4,
      (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
      eval (lowEta η (i.succAbove q)) Dr =
    ∑ q : Fin 4,
      (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
      eval (lowEta η (j.succAbove q)) Dr) :=
  pair_and_dr_of_sing_polyCombo_F_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx {lagW3 0}
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv]
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> decide)
    (fun v hv ↦ hSP_F v (by simpa using hv)) ha1 hk1 ha_lt hk_lt η

/-- **Universal Fixed-`F` Codimension-`|F|` Kill (`false_of_perp_fixed_F_n0c`):**
if `kerImgClosure S Q b` contains every `w` with `w top4V = 0` and `∀ v ∈ F, w v = 0`,
where `F` is fixed across `S` (`∀ i j ∈ S, ∀ v ∈ F, insertNth i true v = insertNth j true v`),
then unbounded excess order in `F` yields `False`! -/
private theorem false_of_perp_fixed_F_n0c [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {S : Finset (Fin 5)} {F : Finset (Vertex 4)}
    (htop_notF : top4V ∉ F) (v₀ : Vertex 4) (hv₀_notF : v₀ ∉ F) (hv₀_top : v₀ ≠ top4V)
    (hF_fix : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ F,
      (Fin.insertNth i true v : Vertex 5) = Fin.insertNth j true v)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i v = w v)
    (hPerp : ∀ w : Vertex 4 → K, w top4V = 0 → (∀ v ∈ F, w v = 0) →
      w ∈ kerImgClosure S Q (layB (x 0) (x 1) (x 2) (x 3))) :
    False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  obtain ⟨_, _, hAU, hBU⟩ := s2_layered_setup_n0c hCQ hΔ hA1 hB1 hαx hAx
  set A := shiftPolyBT U (pderiv top4V Q)
  set B := shiftPolyBT U (killVarBT top4V Q)
  have hA_ne : A ≠ 0 := by
    refine shiftPolyBT_ne_zero U fun h0 ↦ ?_
    have hmem : top4V ∈ Q.vars := hCQ.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hMA top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun G : MvPolynomial (Vertex 4) K ↦ G.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V; · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0 : (m - Finsupp.single top4V (1 : ℕ)) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hexA : ∃ m, homogPartBT m A ≠ 0 := exists_homogPartBT_ne_zero hA_ne
  set a_ord := Nat.find hexA
  set L := homogPartBT a_ord A
  have hL_ne : L ≠ 0 := Nat.find_spec hexA
  have ha_lt : ∀ m < a_ord, homogPartBT m A = 0 := fun m hm ↦ by by_contra h0; exact Nat.find_min hexA hm h0
  have ha1 : 1 ≤ a_ord := by
    by_contra hlt; have ha0 : a_ord = 0 := by omega
    dsimp only [L] at hL_ne; rw [ha0] at hL_ne; exact hL_ne (homogPart_zero_shift_eq_zero _ U hAU)
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord A
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V A).trans
      (degreeOf_shiftPolyBT_le_n0c U (Nat.le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))))
  refine false_of_unbounded_excess_F_n0c hCQ U F htop_notF v₀ hv₀_notF hv₀_top fun n ↦ ?_
  induction n with
  | zero =>
    refine ⟨1, 0, 0, one_ne_zero, ?_, fun m hm ↦ by omega,
      fun v _ ↦ ⟨by simp, by simp⟩, fun m hm ↦ by omega⟩
    rw [homogPartBT_zero_eq_C_n0c, coeff_zero_one, map_one]; exact one_ne_zero
  | succ n ih =>
    obtain ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, hRem_lt⟩ := ih
    set Rem := S_p * B - P_p * A
    set k := dS + n
    by_cases hk0 : homogPartBT k Rem = 0
    · refine ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, fun m hm ↦ ?_⟩
      by_cases hlt : m < k; · exact hRem_lt m hlt
      · have heq : m = k := by omega
        exact heq ▸ hk0
    · set H := homogPartBT k Rem
      have hk1 : 1 ≤ k := by
        by_contra hlt; have hk0' : k = 0 := by omega
        apply hk0; dsimp only [H]; rw [hk0']
        have hRem0 : eval (0 : Vertex 4 → K) Rem = 0 := by
          dsimp only [Rem, A, B]
          rw [map_sub, map_mul, map_mul, eval_shiftPolyBT_n0c, eval_shiftPolyBT_n0c,
            show (fun v ↦ (0 : Vertex 4 → K) v + U v) = U from funext fun v ↦ zero_add (U v),
            hBU, hAU, mul_zero, mul_zero, sub_self]
        ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_cases hs : s.sum (fun _ e ↦ e) = 0
        · have hs0 : s = 0 := Finsupp.ext fun v ↦ by
            by_contra hne
            have hmem : v ∈ s.support := Finsupp.mem_support_iff.mpr hne
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
            have hle := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hmem
            have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
          subst hs0; rw [ite_eq_left Finsupp.sum_zero_index, ← eval_zero_eq_coeff_zero_n0c, hRem0]
        · rw [ite_eq_right hs]
      have hH_hom : H.IsHomogeneous k := homogPartBT_isHomogeneous k Rem
      have hH_top : H.degreeOf top4V = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V Rem).trans ?_)
        dsimp only [Rem, A, B]
        refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le top4V _ _).trans (by
            rw [(hSP_F top4V htop_notF).1, zero_add]
            exact degreeOf_shiftPolyBT_le_n0c U (Nat.le_of_eq (degreeOf_killVarBT_self top4V Q)))
        · exact (degreeOf_mul_le top4V _ _).trans (by
            rw [(hSP_F top4V htop_notF).2, zero_add]
            exact degreeOf_shiftPolyBT_le_n0c U (Nat.le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
      let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
      set G := gcd H L with hG_def
      obtain ⟨H', hH_eq⟩ := gcd_dvd_left H L
      obtain ⟨L', hL_eq⟩ := gcd_dvd_right H L
      rw [← hG_def] at hH_eq hL_eq
      have hG_ne : G ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, zero_mul])
      have hH'_ne : H' ≠ 0 := fun h0 ↦ hk0 (by rw [hH_eq, h0, mul_zero])
      have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
      have hrel : IsRelPrime H' L' := by
        intro d hd1 hd2
        obtain ⟨q, hq⟩ := dvd_gcd (hH_eq ▸ mul_dvd_mul_left G hd1) (hL_eq ▸ mul_dvd_mul_left G hd2)
        exact isUnit_iff_exists_inv.mpr ⟨q, mul_left_cancel₀ hG_ne (by rw [← mul_assoc, ← hq, mul_one])⟩
      obtain ⟨dG1, dH', hdH_sum, hG_hom1, hH'_hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hH_hom)
      obtain ⟨dG2, dL', hdL_sum, hG_hom2, hL'_hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hL_hom)
      have hdG_eq : dG1 = dG2 := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG_ne
        have h1 := isHomog_sum_eq_n0c hG_hom1 (mem_support_iff.mp hs)
        have h2 := isHomog_sum_eq_n0c hG_hom2 (mem_support_iff.mp hs)
        omega
      have hG_top : G.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
      have hH'_top : H'.degreeOf top4V = 0 := by
        have h1 := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at h1; omega
      have hL'_top : L'.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
      have hpoly_ne (P : MvPolynomial (Vertex 4) K) (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0)
          (m' : Fin 5) (hm' : m' ∈ S) : aeval (tauUpPoly Q b m') P ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
        obtain ⟨η, hη⟩ := hSURJ m' hm' w
        intro h0; have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, eval_aeval_n0c] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' := funext fun v ↦ eval_tauUpPoly Q b η m' v
        rw [hτ] at hev; apply hw; rw [← hev, eval_eq', eval_eq']
        refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v = top4V
        · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hP_top)
          rw [h0', pow_zero, pow_zero]
        · rw [hη v hv]
      have hpair_S (i : Fin 5) (hi : i ∈ S) (j : Fin 5) (hj : j ∈ S) (η : Vertex 5 → K) :
          eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
            eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L' := by
        have hpoly0 : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
            (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' -
              aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L') = 0 := by
          refine MvPolynomial.funext fun η' ↦ ?_
          simp only [map_mul, map_sub, map_zero, eval_aeval_n0c]
          have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
            funext fun v ↦ eval_tauUpPoly Q b η' m' v
          simp only [hτ]
          have h1 : eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) L =
              eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) L :=
            (pair_and_dr_of_sing_polyCombo_F_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx F
              (hF_fix i hi j hj) hSP_F ha1 hk1 ha_lt hRem_lt η').1
          rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
          linear_combination h1
        have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left
          (mul_ne_zero (hpoly_ne G hG_ne hG_top i hi) (hpoly_ne G hG_ne hG_top j hj))
        have hev := congrArg (MvPolynomial.eval η) hdiff0
        simp only [map_sub, map_mul, map_zero, eval_aeval_n0c] at hev
        have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
          funext fun v ↦ eval_tauUpPoly Q b η m' v
        simp only [hτ] at hev; exact sub_eq_zero.mp hev
      have htrans : ∀ {e : Vertex 4 → K}, e ∈ kerImgClosure S Q b →
          ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' :=
        transInv_of_kerImgClosure_n0c hSURJ hH'_top hL'_top hH'_ne hL'_ne hH'_hom hrel hpair_S
      have hHL_F (v : Vertex 4) (hv : v ∉ F) : H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
        by_cases hvt : v = top4V
        · subst hvt; exact ⟨hH'_top, hL'_top⟩
        have hmem : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b :=
          hPerp _ (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hvt) (1 : K)) fun u hu ↦
            Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (fun (heq : u = v) ↦ hv (heq ▸ hu)) (1 : K)
        have hkill (P : MvPolynomial (Vertex 4) K)
            (hPtr : ∀ w, eval (w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K)) P = eval w P) :
            P.degreeOf v = 0 := by
          have hk : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
            rw [eval_killVarBT]
            have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
              funext u; by_cases hu : u = v; · subst hu; simp [update_self]
              · simp [hu]
            rw [← hupd]; exact hPtr w
          rw [← hk]; exact degreeOf_killVarBT_self v P
        exact ⟨hkill H' fun w ↦ (htrans (Submodule.smul_mem _ (-w v) hmem) w).1,
               hkill L' fun w ↦ (htrans (Submodule.smul_mem _ (-w v) hmem) w).2⟩
      let S_new := L' * S_p
      let P_new := L' * P_p + H'
      have hL'_part := homogPartBT_eq_self_of_isHomogeneous_n0c hL'_hom
      have hH'_part := homogPartBT_eq_self_of_isHomogeneous_n0c hH'_hom
      have hS_new_lt : ∀ m < dL' + dS, homogPartBT m S_new = 0 := fun m hm ↦
        homogPartBT_mul_lt_zero_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt hm
      have hS_new_d : homogPartBT (dL' + dS) S_new = L' * homogPartBT dS S_p := by
        rw [homogPartBT_mul_min_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt, hL'_part.1]
      have hS_new_d_ne : homogPartBT (dL' + dS) S_new ≠ 0 := by
        rw [hS_new_d]; exact mul_ne_zero hL'_ne hSd_ne
      have hSP_new_F (v : Vertex 4) (hv : v ∉ F) : S_new.degreeOf v = 0 ∧ P_new.degreeOf v = 0 := by
        constructor
        · exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [(hHL_F v hv).2, (hSP_F v hv).1]))
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le ?_ (le_of_eq (hHL_F v hv).1)))
          exact (degreeOf_mul_le v _ _).trans (by rw [(hHL_F v hv).2, (hSP_F v hv).2])
      refine ⟨S_new, P_new, dL' + dS, mul_ne_zero hL'_ne hS_ne, hS_new_d_ne, hS_new_lt, hSP_new_F, fun m hm ↦ ?_⟩
      have hRem_new : S_new * B - P_new * A = L' * Rem - H' * A := by dsimp only [S_new, P_new, Rem]; ring
      rw [hRem_new, homogPartBT_sub_n0c]
      have hdeg_eq : dL' + k = dH' + a_ord := by omega
      by_cases hlt : m < dL' + k
      · rw [homogPartBT_mul_lt_zero_n0c (k₁ := dL') (k₂ := k) (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt hlt,
          homogPartBT_mul_lt_zero_n0c (k₁ := dH') (k₂ := a_ord) (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt (by omega), sub_self]
      · have heq : m = dL' + k := by omega
        subst heq
        rw [homogPartBT_mul_min_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt,
          hdeg_eq, homogPartBT_mul_min_n0c (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt,
          hL'_part.1, hH'_part.1]
        change L' * H - H' * L = 0
        rw [hH_eq, hL_eq]; ring

set_option maxHeartbeats 1200000 in
/-- **Universal Fixed-`F` + Invariant Linear Form `uCov` `Dr`-Sum Theorem (`dr_sum_of_perp_fixed_F_and_uCov_n0c`):**
if `kerImgClosure S Q b` contains every `w` with `w top4V = 0`, `∀ v ∈ F, w v = 0`, and `uCov · w = 0`,
where `F` is fixed across `S`, `uCov` is invariant across `S`, and `uCov v₀ ≠ 0` for some `v₀ ∉ F, v₀ ≠ top4V`,
then `∑ q, uCov (lagW3 q) * Dr(i.succAbove q) = ∑ q, uCov (lagW3 q) * Dr(j.succAbove q)` for ALL `i, j ∈ S`! -/
theorem dr_sum_of_perp_fixed_F_and_uCov_n0c [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {S : Finset (Fin 5)} {F : Finset (Vertex 4)}
    (htop_notF : top4V ∉ F) (v₀ : Vertex 4) (hv₀_notF : v₀ ∉ F) (hv₀_top : v₀ ≠ top4V)
    (hF_fix : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ F,
      (Fin.insertNth i true v : Vertex 5) = Fin.insertNth j true v)
    (hF_w3_succ : ∀ i ∈ S, ∀ j ∈ S, ∀ q : Fin 4, lagW3 q ∈ F → i.succAbove q = j.succAbove q)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i v = w v)
    (uCov : Vertex 4 → K) (hu_top : uCov top4V = 0)
    (hu_F : ∀ v ∈ F, uCov v = 0) (hu_v0 : uCov v₀ ≠ 0)
    (hu_inv : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
      ∑ v : Vertex 4, uCov v * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i v =
        ∑ v : Vertex 4, uCov v * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j v)
    (hPerp : ∀ w : Vertex 4 → K, w top4V = 0 → (∀ v ∈ F, w v = 0) →
      (∑ v : Vertex 4, uCov v * w v = 0) →
      w ∈ kerImgClosure S Q (layB (x 0) (x 1) (x 2) (x 3))) :
    ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
      ∑ q : Fin 4, uCov (lagW3 q) *
        eval (lowEta η (i.succAbove q))
          (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
            (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      ∑ q : Fin 4, uCov (lagW3 q) *
        eval (lowEta η (j.succAbove q))
          (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
            (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
  classical
  by_contra hnot_sum
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  obtain ⟨_, _, hAU, hBU⟩ := s2_layered_setup_n0c hCQ hΔ hA1 hB1 hαx hAx
  set A := shiftPolyBT U (pderiv top4V Q)
  set B := shiftPolyBT U (killVarBT top4V Q)
  have hA_ne : A ≠ 0 := by
    refine shiftPolyBT_ne_zero U fun h0 ↦ ?_
    have hmem : top4V ∈ Q.vars := hCQ.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hMA top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun G : MvPolynomial (Vertex 4) K ↦ G.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V; · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0 : (m - Finsupp.single top4V (1 : ℕ)) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hexA : ∃ m, homogPartBT m A ≠ 0 := exists_homogPartBT_ne_zero hA_ne
  set a_ord := Nat.find hexA
  set L := homogPartBT a_ord A
  have hL_ne : L ≠ 0 := Nat.find_spec hexA
  have ha_lt : ∀ m < a_ord, homogPartBT m A = 0 := fun m hm ↦ by by_contra h0; exact Nat.find_min hexA hm h0
  have ha1 : 1 ≤ a_ord := by
    by_contra hlt; have ha0 : a_ord = 0 := by omega
    dsimp only [L] at hL_ne; rw [ha0] at hL_ne; exact hL_ne (homogPart_zero_shift_eq_zero _ U hAU)
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord A
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V A).trans
      (degreeOf_shiftPolyBT_le_n0c U (Nat.le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))))
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v A).trans (degreeOf_shiftPolyBT_le_n0c U ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  set Λ : MvPolynomial (Vertex 4) K := linFormV uCov
  have hΛ_ev (w : Vertex 4 → K) : eval w Λ = ∑ v : Vertex 4, uCov v * w v := eval_linFormV uCov w
  have hΛ_pd (v : Vertex 4) : pderiv v Λ = C (uCov v) := by
    dsimp only [Λ, linFormV]; rw [map_sum, Finset.sum_eq_single v]
    · rw [pderiv_C_mul, pderiv_X_self, mul_one]
    · intro u _ huv; rw [pderiv_C_mul, pderiv_X_of_ne huv.symm, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ v) h'
  have htau_F_eq (i : Fin 5) (hi : i ∈ S) (j : Fin 5) (hj : j ∈ S) (η : Vertex 5 → K)
      (v : Vertex 4) (hv : v ∈ F) : tauUp Q b η i v = tauUp Q b η j v := by
    have hvt : v ≠ top4V := fun h ↦ htop_notF (h ▸ hv)
    by_cases hw3 : Cube.weight v = 3
    · obtain ⟨q, rfl⟩ := exists_lagW3_of_wt3_n0c hw3
      have hsucc := hF_w3_succ i hi j hj q hv
      have h1 := tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx η i q
      have h2 := tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx η j q
      dsimp only [b]; rw [h1, h2, hsucc]
    · have hle := Cube.CountingCompletion.weight_le v
      have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
        rw [wt_ins_true_n0c]; have hv4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_wt_gt3_n0c (by omega) hw3); omega
      have hlt' : Cube.weight (Fin.insertNth j true v : Vertex 5) < 4 := by
        rw [wt_ins_true_n0c]; have hv4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_wt_gt3_n0c (by omega) hw3); omega
      unfold tauUp; rw [ite_eq_left hlt, ite_eq_left hlt', hF_fix i hi j hj v hv]
  refine false_of_unbounded_excess_F_n0c hCQ U F htop_notF v₀ hv₀_notF hv₀_top fun n ↦ ?_
  induction n with
  | zero =>
    refine ⟨1, 0, 0, one_ne_zero, ?_, fun m hm ↦ by omega,
      fun v _ ↦ ⟨by simp, by simp⟩, fun m hm ↦ by omega⟩
    rw [homogPartBT_zero_eq_C_n0c, coeff_zero_one, map_one]; exact one_ne_zero
  | succ n ih =>
    obtain ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, hRem_lt⟩ := ih
    set Rem := S_p * B - P_p * A
    set k := dS + n
    by_cases hk0 : homogPartBT k Rem = 0
    · refine ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, fun m hm ↦ ?_⟩
      by_cases hlt : m < k; · exact hRem_lt m hlt
      · have heq : m = k := by omega
        exact heq ▸ hk0
    · set H := homogPartBT k Rem
      have hk1 : 1 ≤ k := by
        by_contra hlt; have hk0' : k = 0 := by omega
        apply hk0; dsimp only [H]; rw [hk0']
        have hRem0 : eval (0 : Vertex 4 → K) Rem = 0 := by
          dsimp only [Rem, A, B]
          rw [map_sub, map_mul, map_mul, eval_shiftPolyBT_n0c, eval_shiftPolyBT_n0c,
            show (fun v ↦ (0 : Vertex 4 → K) v + U v) = U from funext fun v ↦ zero_add (U v),
            hBU, hAU, mul_zero, mul_zero, sub_self]
        ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_cases hs : s.sum (fun _ e ↦ e) = 0
        · have hs0 : s = 0 := Finsupp.ext fun v ↦ by
            by_contra hne
            have hmem : v ∈ s.support := Finsupp.mem_support_iff.mpr hne
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
            have hle := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hmem
            have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
          subst hs0; rw [ite_eq_left Finsupp.sum_zero_index, ← eval_zero_eq_coeff_zero_n0c, hRem0]
        · rw [ite_eq_right hs]
      have hH_hom : H.IsHomogeneous k := homogPartBT_isHomogeneous k Rem
      have hH_top : H.degreeOf top4V = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V Rem).trans ?_)
        dsimp only [Rem, A, B]
        refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le top4V _ _).trans (by
            rw [(hSP_F top4V htop_notF).1, zero_add]
            exact degreeOf_shiftPolyBT_le_n0c U (Nat.le_of_eq (degreeOf_killVarBT_self top4V Q)))
        · exact (degreeOf_mul_le top4V _ _).trans (by
            rw [(hSP_F top4V htop_notF).2, zero_add]
            exact degreeOf_shiftPolyBT_le_n0c U (Nat.le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
      have hH_MA_v0 : H.degreeOf v₀ ≤ 1 := by
        refine (degreeOf_homogPartBT_le k v₀ Rem).trans ?_
        dsimp only [Rem, A, B]
        refine (degreeOf_sub_le v₀ _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le v₀ _ _).trans (by
            rw [(hSP_F v₀ hv₀_notF).1, zero_add]
            exact degreeOf_shiftPolyBT_le_n0c U ((degreeOf_killVarBT_le top4V v₀ Q).trans (hMA v₀)))
        · exact (degreeOf_mul_le v₀ _ _).trans (by
            rw [(hSP_F v₀ hv₀_notF).2, zero_add]
            exact degreeOf_shiftPolyBT_le_n0c U ((pderiv_degreeOf_le_bt top4V v₀ Q).trans (hMA v₀)))
      let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
      set G := gcd H L with hG_def
      obtain ⟨H', hH_eq⟩ := gcd_dvd_left H L
      obtain ⟨L', hL_eq⟩ := gcd_dvd_right H L
      rw [← hG_def] at hH_eq hL_eq
      have hG_ne : G ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, zero_mul])
      have hH'_ne : H' ≠ 0 := fun h0 ↦ hk0 (by rw [hH_eq, h0, mul_zero])
      have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
      have hrel : IsRelPrime H' L' := by
        intro d hd1 hd2
        obtain ⟨q, hq⟩ := dvd_gcd (hH_eq ▸ mul_dvd_mul_left G hd1) (hL_eq ▸ mul_dvd_mul_left G hd2)
        exact isUnit_iff_exists_inv.mpr ⟨q, mul_left_cancel₀ hG_ne (by rw [← mul_assoc, ← hq, mul_one])⟩
      obtain ⟨dG1, dH', hdH_sum, hG_hom1, hH'_hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hH_hom)
      obtain ⟨dG2, dL', hdL_sum, hG_hom2, hL'_hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hL_hom)
      have hdG_eq : dG1 = dG2 := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG_ne
        have h1 := isHomog_sum_eq_n0c hG_hom1 (mem_support_iff.mp hs)
        have h2 := isHomog_sum_eq_n0c hG_hom2 (mem_support_iff.mp hs)
        omega
      have hG_top : G.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
      have hH'_top : H'.degreeOf top4V = 0 := by
        have h1 := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at h1; omega
      have hL'_top : L'.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
      have hH'_v0 : H'.degreeOf v₀ ≤ 1 := by
        have h1 := hH_MA_v0; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at h1; omega
      have hL'_v0 : L'.degreeOf v₀ ≤ 1 := by
        have h1 := hL_MA v₀; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
      have hpoly_ne (P : MvPolynomial (Vertex 4) K) (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0)
          (m' : Fin 5) (hm' : m' ∈ S) : aeval (tauUpPoly Q b m') P ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
        obtain ⟨η, hη⟩ := hSURJ m' hm' w
        intro h0; have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, eval_aeval_n0c] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' := funext fun v ↦ eval_tauUpPoly Q b η m' v
        rw [hτ] at hev; apply hw; rw [← hev, eval_eq', eval_eq']
        refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v = top4V
        · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hP_top)
          rw [h0', pow_zero, pow_zero]
        · rw [hη v hv]
      have hpair_S (i : Fin 5) (hi : i ∈ S) (j : Fin 5) (hj : j ∈ S) (η : Vertex 5 → K) :
          eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
            eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L' := by
        have hpoly0 : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
            (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' -
              aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L') = 0 := by
          refine MvPolynomial.funext fun η' ↦ ?_
          simp only [map_mul, map_sub, map_zero, eval_aeval_n0c]
          have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
            funext fun v ↦ eval_tauUpPoly Q b η' m' v
          simp only [hτ]
          have h1 : eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) L =
              eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) L :=
            (pair_and_dr_of_sing_polyCombo_F_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx F
              (hF_fix i hi j hj) hSP_F ha1 hk1 ha_lt hRem_lt η').1
          rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
          linear_combination h1
        have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left
          (mul_ne_zero (hpoly_ne G hG_ne hG_top i hi) (hpoly_ne G hG_ne hG_top j hj))
        have hev := congrArg (MvPolynomial.eval η) hdiff0
        simp only [map_sub, map_mul, map_zero, eval_aeval_n0c] at hev
        have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
          funext fun v ↦ eval_tauUpPoly Q b η m' v
        simp only [hτ] at hev; exact sub_eq_zero.mp hev
      have htrans : ∀ {e : Vertex 4 → K}, e ∈ kerImgClosure S Q b →
          ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' :=
        transInv_of_kerImgClosure_n0c hSURJ hH'_top hL'_top hH'_ne hL'_ne hH'_hom hrel hpair_S
      -- Every `P` invariant under `kerImgClosure S Q b` with `deg_top = 0, deg_{v₀} ≤ 1` splits as `P_A + Λ * P_B` (`P_A, P_B ∈ K[F]`)!
      have hdecomp_Λ (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (hPv0 : P.degreeOf v₀ ≤ 1)
          (hPtr : ∀ e ∈ kerImgClosure S Q b, ∀ w, eval (w + e) P = eval w P) :
          ∃ P_A P_B : MvPolynomial (Vertex 4) K,
            (∀ v ∉ F, P_A.degreeOf v = 0 ∧ P_B.degreeOf v = 0) ∧ P = P_A + Λ * P_B := by
        let projF : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
          aeval fun v ↦ if v ∈ F then X v else 0
        have hproj_deg (R : MvPolynomial (Vertex 4) K) (v : Vertex 4) (hv : v ∉ F) :
            (projF R).degreeOf v = 0 := by
          dsimp only [projF]
          induction R using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq =>
            rw [map_add]
            exact Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le (le_of_eq hp) (le_of_eq hq)))
          | mul_X p u hp =>
            rw [map_mul, aeval_X]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans ?_)
            rw [hp, zero_add]
            by_cases hu : u ∈ F
            · rw [ite_eq_left hu, degreeOf_X, ite_eq_right (fun (h : v = u) ↦ hv (h ▸ hu))]
            · rw [ite_eq_right hu, degreeOf_zero]
        refine ⟨projF (killVarBT v₀ P), C (uCov v₀)⁻¹ * projF (pderiv v₀ P), fun v hv ↦
          ⟨hproj_deg _ v hv, Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by
            rw [degreeOf_C, zero_add, hproj_deg _ v hv]))⟩, MvPolynomial.funext fun w ↦ ?_⟩
        set wF : Vertex 4 → K := fun v ↦ if v ∈ F then w v else 0
        set lam : K := eval w Λ / uCov v₀
        set w0 : Vertex 4 → K := update wF v₀ lam
        have hdiff_mem : update w top4V 0 - w0 ∈ kerImgClosure S Q b := by
          refine hPerp _ ?_ ?_ ?_
          · simp [w0, wF, htop_notF, hv₀_top.symm]
          · intro v hv
            have hvt : v ≠ top4V := fun h ↦ htop_notF (h ▸ hv)
            have hvv0 : v ≠ v₀ := fun h ↦ hv₀_notF (h ▸ hv)
            simp [w0, wF, hvt, hvv0, hv]
          · have hsum_w : ∑ v : Vertex 4, uCov v * (update w top4V 0 v) = eval w Λ := by
              rw [hΛ_ev]; refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases hvt : v = top4V; · subst hvt; simp [hu_top]
              · rw [update_of_ne hvt]
            have hsum_w0 : ∑ v : Vertex 4, uCov v * w0 v = eval w Λ := by
              rw [Finset.sum_eq_single v₀]
              · simp [w0, lam, mul_div_cancel₀ _ hu_v0]
              · intro v _ hvv0
                by_cases hvF : v ∈ F
                · rw [hu_F v hvF, zero_mul]
                · simp [w0, wF, hvv0, hvF]
              · intro h'; exact absurd (Finset.mem_univ v₀) h'
            simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum_w, hsum_w0, sub_self]
        have htop_ev : eval (update w top4V 0) P = eval w P := by
          have hk : killVarBT top4V P = P := by
            ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
            by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hPt; omega
          rw [← eval_killVarBT, hk]
        have heq_w : eval w P = eval w0 P := by
          rw [← htop_ev, show update w top4V 0 = w0 + (update w top4V 0 - w0) by abel]
          exact hPtr _ hdiff_mem w0
        have hsplit := eq_killVarBT_add_X_mul_pderiv (v := v₀) hPv0
        rw [heq_w]; conv_lhs => rw [hsplit]
        rw [map_add, map_mul, eval_X, map_add, map_mul, map_mul, eval_C]
        have hev_proj (R : MvPolynomial (Vertex 4) K) : eval w (projF R) = eval wF R := by
          dsimp only [projF]; rw [eval_aeval_n0c]
          refine congrArg (fun f ↦ eval f R) (funext fun v ↦ ?_)
          by_cases hv : v ∈ F <;> simp [wF, hv]
        have hkv_eq : eval w0 (killVarBT v₀ P) = eval wF (killVarBT v₀ P) := by
          rw [eval_killVarBT, eval_killVarBT]
          refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
          by_cases hv : v = v₀; · subst hv; simp
          · simp [w0, hv]
        have hpd_eq : eval w0 (pderiv v₀ P) = eval wF (pderiv v₀ P) := by
          have hpd0 : (pderiv v₀ P).degreeOf v₀ = 0 := by
            rw [MvPolynomial.degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
            rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hs
            have hne : P.coeff (s + Finsupp.single v₀ 1) ≠ 0 := fun h0 ↦ hs (by rw [h0, zero_mul])
            have hle := (monomial_le_degreeOf v₀ (mem_support_iff.mpr hne)).trans hPv0
            rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
          have hk : killVarBT v₀ (pderiv v₀ P) = pderiv v₀ P := by
            ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
            by_contra hne; have := (monomial_le_degreeOf v₀ (mem_support_iff.mpr (Ne.symm hne))).trans_eq hpd0; omega
          rw [← hk, eval_killVarBT, eval_killVarBT]
          refine congrArg (fun f ↦ eval f (pderiv v₀ P)) (funext fun v ↦ ?_)
          by_cases hv : v = v₀; · subst hv; simp
          · simp [w0, hv]
        rw [hkv_eq, hpd_eq, hev_proj, hev_proj, show w0 v₀ = lam from update_self _ _ _]
        dsimp only [lam]; ring
      obtain ⟨H_A, H_B, hH_F, hH'_dec⟩ := hdecomp_Λ H' hH'_top hH'_v0 fun e he w ↦ (htrans he w).1
      obtain ⟨L_A, L_B, hL_F, hL'_dec⟩ := hdecomp_Λ L' hL'_top hL'_v0 fun e he w ↦ (htrans he w).2
      set W := H_B * L_A - H_A * L_B
      by_cases hW0' : W = 0
      · -- `H_B * L_A = H_A * L_B` forces `L_B = 0` and `H_B = 0`, so `H', L' ∈ K[F]`!
        have hLB0 : L_B = 0 := by
          by_contra hLB_ne
          have hmul_eq : H' * L_B = H_B * L' := by
            dsimp only [W] at hW0'
            rw [hH'_dec, hL'_dec]; linear_combination -hW0'
          obtain ⟨q, hq⟩ := hrel.symm.dvd_of_dvd_mul_left (⟨H_B, by rw [hmul_eq, mul_comm]⟩ : L' ∣ H' * L_B)
          have hL'_v0_0 : L'.degreeOf v₀ = 0 := by
            have hLB_v0 : L_B.degreeOf v₀ = 0 := (hL_F v₀ hv₀_notF).2
            have hq_ne : q ≠ 0 := fun h0 ↦ hLB_ne (by rw [hq, h0, mul_zero])
            rw [hq, MvPolynomial.degreeOf_mul_eq hL'_ne hq_ne] at hLB_v0; omega
          have hpdL := congrArg (pderiv v₀) hL'_dec
          rw [pderiv_eq_zero_of_degreeOf_eq_zero_n0c hL'_v0_0, map_add, pderiv_mul, hΛ_pd,
            pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hL_F v₀ hv₀_notF).1,
            pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hL_F v₀ hv₀_notF).2,
            mul_zero, add_zero, zero_add] at hpdL
          exact hLB_ne ((mul_eq_zero.mp hpdL.symm).resolve_left (C_ne_zero.mpr hu_v0))
        have hHB0 : H_B = 0 := by
          dsimp only [W] at hW0'
          rw [hLB0, mul_zero, sub_zero] at hW0'
          have hLA_ne : L_A ≠ 0 := fun h0 ↦ hL'_ne (by rw [hL'_dec, h0, hLB0, mul_zero, add_zero])
          exact (mul_eq_zero.mp hW0').resolve_right hLA_ne
        have hHL_F (v : Vertex 4) (hv : v ∉ F) : H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
          simp only [hH'_dec, hL'_dec, hHB0, hLB0, mul_zero, add_zero]
          exact ⟨(hH_F v hv).1, (hL_F v hv).1⟩
        let S_new := L' * S_p
        let P_new := L' * P_p + H'
        have hL'_part := homogPartBT_eq_self_of_isHomogeneous_n0c hL'_hom
        have hH'_part := homogPartBT_eq_self_of_isHomogeneous_n0c hH'_hom
        have hS_new_lt : ∀ m < dL' + dS, homogPartBT m S_new = 0 := fun m hm ↦
          homogPartBT_mul_lt_zero_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt hm
        have hS_new_d : homogPartBT (dL' + dS) S_new = L' * homogPartBT dS S_p := by
          rw [homogPartBT_mul_min_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt, hL'_part.1]
        have hS_new_d_ne : homogPartBT (dL' + dS) S_new ≠ 0 := by
          rw [hS_new_d]; exact mul_ne_zero hL'_ne hSd_ne
        have hSP_new_F (v : Vertex 4) (hv : v ∉ F) : S_new.degreeOf v = 0 ∧ P_new.degreeOf v = 0 := by
          constructor
          · exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [(hHL_F v hv).2, (hSP_F v hv).1]))
          · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le ?_ (le_of_eq (hHL_F v hv).1)))
            exact (degreeOf_mul_le v _ _).trans (by rw [(hHL_F v hv).2, (hSP_F v hv).2])
        refine ⟨S_new, P_new, dL' + dS, mul_ne_zero hL'_ne hS_ne, hS_new_d_ne, hS_new_lt, hSP_new_F, fun m hm ↦ ?_⟩
        have hRem_new : S_new * B - P_new * A = L' * Rem - H' * A := by dsimp only [S_new, P_new, Rem]; ring
        rw [hRem_new, homogPartBT_sub_n0c]
        have hdeg_eq : dL' + k = dH' + a_ord := by omega
        by_cases hlt : m < dL' + k
        · rw [homogPartBT_mul_lt_zero_n0c (k₁ := dL') (k₂ := k) (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt hlt,
            homogPartBT_mul_lt_zero_n0c (k₁ := dH') (k₂ := a_ord) (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt (by omega), sub_self]
        · have heq : m = dL' + k := by omega
          subst heq
          rw [homogPartBT_mul_min_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt,
            hdeg_eq, homogPartBT_mul_min_n0c (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt,
            hL'_part.1, hH'_part.1]
          change L' * H - H' * L = 0
          rw [hH_eq, hL_eq]; ring
      · -- `W ≠ 0`: `pair_and_dr_of_sing_polyCombo_F_n0c` immediately yields the `uCov` `Dr`-sum identity, contradicting `hnot_sum`!
        exfalso; apply hnot_sum
        intro i hi j hj η
        have hW_top : W.degreeOf top4V = 0 := by
          dsimp only [W]
          refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
          · exact (degreeOf_mul_le top4V _ _).trans (by rw [(hH_F top4V htop_notF).2, (hL_F top4V htop_notF).1])
          · exact (degreeOf_mul_le top4V _ _).trans (by rw [(hH_F top4V htop_notF).1, (hL_F top4V htop_notF).2])
        have hF_ev_eq (R : MvPolynomial (Vertex 4) K) (hRF : ∀ v ∉ F, R.degreeOf v = 0) (η' : Vertex 5 → K) :
            eval (tauUp Q b η' i) R = eval (tauUp Q b η' j) R := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hv : v ∈ F
          · rw [htau_F_eq i hi j hj η' v hv]
          · have hs0 : s v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq (hRF v hv))
            rw [hs0, pow_zero, pow_zero]
        let lowPoly (m' : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
          if v = top4V then 0 else X (Fin.insertNth m' false v)
        have hev_low (m' : Fin 5) (η' : Vertex 5 → K) : eval η' (aeval (lowPoly m') Dr) = eval (lowEta η' m') Dr := by
          rw [eval_aeval_n0c]; refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
          unfold lowEta; dsimp only [lowPoly]; split_ifs <;> simp
        let Dpoly : MvPolynomial (Vertex 5) K :=
          (∑ q : Fin 4, C (uCov (lagW3 q)) * aeval (lowPoly (i.succAbove q)) Dr) -
          (∑ q : Fin 4, C (uCov (lagW3 q)) * aeval (lowPoly (j.succAbove q)) Dr)
        have hmul0 : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G * aeval (tauUpPoly Q b i) W) * Dpoly = 0 := by
          refine MvPolynomial.funext fun η' ↦ ?_
          rw [map_zero, map_mul, map_mul, map_mul, eval_aeval_n0c, eval_aeval_n0c, eval_aeval_n0c]
          have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
            funext fun v ↦ eval_tauUpPoly Q b η' m' v
          simp only [hτ]
          have hDr_eq := (pair_and_dr_of_sing_polyCombo_F_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx F
            (hF_fix i hi j hj) hSP_F ha1 hk1 ha_lt hRem_lt η').2
          have hΛ_ij : eval (tauUp Q b η' i) Λ = eval (tauUp Q b η' j) Λ := by
            rw [hΛ_ev, hΛ_ev]; exact hu_inv i hi j hj η'
          have hHA_ij := hF_ev_eq H_A (fun v hv ↦ (hH_F v hv).1) η'
          have hHB_ij := hF_ev_eq H_B (fun v hv ↦ (hH_F v hv).2) η'
          have hLA_ij := hF_ev_eq L_A (fun v hv ↦ (hL_F v hv).1) η'
          have hLB_ij := hF_ev_eq L_B (fun v hv ↦ (hL_F v hv).2) η'
          have hH'_ij : eval (tauUp Q b η' i) H' = eval (tauUp Q b η' j) H' := by
            rw [hH'_dec, map_add, map_mul, map_add, map_mul, hHA_ij, hHB_ij, hΛ_ij]
          have hL'_ij : eval (tauUp Q b η' i) L' = eval (tauUp Q b η' j) L' := by
            rw [hL'_dec, map_add, map_mul, map_add, map_mul, hLA_ij, hLB_ij, hΛ_ij]
          have hcoeff_q (m₁ m₂ : Fin 5) (hm1 : m₁ = i ∧ m₂ = j ∨ m₁ = j ∧ m₂ = i) (q : Fin 4) :
              eval (tauUp Q b η' m₂) L * eval (tauUp Q b η' m₁) (pderiv (lagW3 q) H) -
                eval (tauUp Q b η' m₂) H * eval (tauUp Q b η' m₁) (pderiv (lagW3 q) L) =
              eval (tauUp Q b η' i) G * eval (tauUp Q b η' j) G *
                (eval (tauUp Q b η' i) L' * eval (tauUp Q b η' m₁) (pderiv (lagW3 q) H') -
                 eval (tauUp Q b η' i) H' * eval (tauUp Q b η' m₁) (pderiv (lagW3 q) L')) := by
            rw [hH_eq, hL_eq, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
              map_mul, map_mul, map_mul, map_mul]
            rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [← hH'_ij, ← hL'_ij]; ring
            · rw [← hH'_ij, ← hL'_ij]; ring
          have hterm_q (q : Fin 4) :
              (eval (tauUp Q b η' j) L * eval (tauUp Q b η' i) (pderiv (lagW3 q) H) -
                eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) (pderiv (lagW3 q) L)) *
                eval (lowEta η' (i.succAbove q)) Dr -
              (eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) (pderiv (lagW3 q) H) -
                eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) (pderiv (lagW3 q) L)) *
                eval (lowEta η' (j.succAbove q)) Dr =
              eval (tauUp Q b η' i) G * eval (tauUp Q b η' j) G * eval (tauUp Q b η' i) W *
                (uCov (lagW3 q) * eval (lowEta η' (i.succAbove q)) Dr -
                  uCov (lagW3 q) * eval (lowEta η' (j.succAbove q)) Dr) := by
            rw [hcoeff_q i j (Or.inl ⟨rfl, rfl⟩) q, hcoeff_q j i (Or.inr ⟨rfl, rfl⟩) q]
            by_cases hqF : lagW3 q ∈ F
            · rw [hu_F _ hqF, hF_w3_succ i hi j hj q hqF]
              have hpdF (R : MvPolynomial (Vertex 4) K) (hRF : ∀ v ∉ F, R.degreeOf v = 0) :
                  eval (tauUp Q b η' i) (pderiv (lagW3 q) R) = eval (tauUp Q b η' j) (pderiv (lagW3 q) R) :=
                hF_ev_eq (pderiv (lagW3 q) R) (fun v hv ↦ Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (lagW3 q) v R).trans_eq (hRF v hv))) η'
              have hpdH_eq : eval (tauUp Q b η' i) (pderiv (lagW3 q) H') = eval (tauUp Q b η' j) (pderiv (lagW3 q) H') := by
                rw [hH'_dec, map_add, pderiv_mul, hΛ_pd]
                simp only [map_add, map_mul, eval_C, hpdF H_A (fun v hv ↦ (hH_F v hv).1),
                  hpdF H_B (fun v hv ↦ (hH_F v hv).2), hHB_ij, hΛ_ij]
              have hpdL_eq : eval (tauUp Q b η' i) (pderiv (lagW3 q) L') = eval (tauUp Q b η' j) (pderiv (lagW3 q) L') := by
                rw [hL'_dec, map_add, pderiv_mul, hΛ_pd]
                simp only [map_add, map_mul, eval_C, hpdF L_A (fun v hv ↦ (hL_F v hv).1),
                  hpdF L_B (fun v hv ↦ (hL_F v hv).2), hLB_ij, hΛ_ij]
              rw [hpdH_eq, hpdL_eq]; ring
            · have hpdH : pderiv (lagW3 q) H' = C (uCov (lagW3 q)) * H_B := by
                rw [hH'_dec, map_add, pderiv_mul, hΛ_pd,
                  pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hH_F _ hqF).1,
                  pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hH_F _ hqF).2]; ring
              have hpdL : pderiv (lagW3 q) L' = C (uCov (lagW3 q)) * L_B := by
                rw [hL'_dec, map_add, pderiv_mul, hΛ_pd,
                  pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hL_F _ hqF).1,
                  pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hL_F _ hqF).2]; ring
              rw [hpdH, hpdL, hH'_dec, hL'_dec]
              simp only [W, map_sub, map_add, map_mul, eval_C, hHA_ij, hHB_ij, hLA_ij, hLB_ij]
              ring
          have hsum_diff : ∑ q : Fin 4,
              eval (tauUp Q b η' i) G * eval (tauUp Q b η' j) G * eval (tauUp Q b η' i) W *
                (uCov (lagW3 q) * eval (lowEta η' (i.succAbove q)) Dr -
                  uCov (lagW3 q) * eval (lowEta η' (j.succAbove q)) Dr) = 0 := by
            simp_rw [← hterm_q, Finset.sum_sub_distrib, sub_eq_zero]; exact hDr_eq
          rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_diff
          dsimp only [Dpoly]; simp only [map_sub, map_sum, map_mul, eval_C, hev_low]
          exact hsum_diff
        have hD0 : Dpoly = 0 := (mul_eq_zero.mp hmul0).resolve_left
          (mul_ne_zero (mul_ne_zero (hpoly_ne G hG_ne hG_top i hi) (hpoly_ne G hG_ne hG_top j hj))
            (hpoly_ne W hW0' hW_top i hi))
        have hev := congrArg (MvPolynomial.eval η) hD0
        dsimp only [Dpoly] at hev
        simp only [map_zero, map_sub, map_sum, map_mul, eval_C, hev_low] at hev
        exact sub_eq_zero.mp hev


/-! ### Section 2: Arbitrary-`deg₆` `{1, 2, 3, 4}`-Invariant Classification -/

private theorem degreeOf_le_one_of_pderiv_pderiv_zero_n0c [CharZero K] {σ : Type*} [DecidableEq σ]
    {k : σ} {P : MvPolynomial σ K} (h : pderiv k (pderiv k P) = 0) : P.degreeOf k ≤ 1 := by
  classical
  have h1 : (pderiv k P).degreeOf k = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_n0c h
  rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
  by_contra hgt
  have hge2 : 2 ≤ s k := by omega
  have hmem : s - Finsupp.single k 1 ∈ (pderiv k P).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv]
    have hadd : s - Finsupp.single k 1 + Finsupp.single k 1 = s := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = k; · subst hu; simp; omega
      · simp [Ne.symm hu]
    have hsub_nat : (s - Finsupp.single k (1 : ℕ)) k + 1 = s k := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    have hcast : (((s - Finsupp.single k (1 : ℕ)) k : ℕ) + 1 : K) = (s k : K) := by
      exact_mod_cast hsub_nat
    rw [hadd, hcast]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hs) (Nat.cast_ne_zero.mpr (by omega))
  have hle := (monomial_le_degreeOf k hmem).trans_eq h1
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hle; omega

private theorem aeval_linPoly10_isHomogeneous_n0c (M : (Fin 10 → K) → (Fin 10 → K))
    {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval (linPoly10 M) P).IsHomogeneous d := by
  have hlin (k : Fin 10) : (linPoly10 M k).IsHomogeneous 1 := by
    unfold linPoly10
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 10) (M (e10 j) k)).mul
      (MvPolynomial.isHomogeneous_X K j)
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [aeval_monomial, Finsupp.prod]
  have hsd : ∑ k ∈ s.support, s k = d := isHomog_sum_eq_n0c hP (MvPolynomial.mem_support_iff.mp hs)
  have hprod : (∏ k ∈ s.support, (linPoly10 M k) ^ s k).IsHomogeneous (∑ k ∈ s.support, s k) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ ↦ ?_
    simpa [mul_one] using (hlin k).pow (s k)
  rw [hsd] at hprod
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 10) (P.coeff s)).mul hprod

/-- **4-Variable `W₃`-Only Semi-Invariant Kill (`semiInv_w3_only_1234_n0c`):**
if `P : MvPolynomial (Vertex 4) K` depends ONLY on `{lagW3 0, lagW3 1, lagW3 2, lagW3 3}`,
is multiaffine in `lagW3 1, lagW3 2, lagW3 3`, and satisfies `aeval (tauUpPoly Q b i) P = C c_i * aeval (tauUpPoly Q b 2) P`
for `i ∈ {1, 3, 4}` (`c_1, c_3, c_4 ≠ 0`) on `{1, 2, 3}`, then `P` depends ONLY on `lagW3 0`! -/
theorem semiInv_w3_only_1234_n0c [CharZero K] {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {P : MvPolynomial (Vertex 4) K}
    (hP_supp : ∀ v : Vertex 4, v ≠ lagW3 0 → v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 → P.degreeOf v = 0)
    (hP_ma1 : P.degreeOf (lagW3 1) ≤ 1) (hP_ma2 : P.degreeOf (lagW3 2) ≤ 1) (hP_ma3 : P.degreeOf (lagW3 3) ≤ 1)
    {c1 c3 c4 : K} (hc1 : c1 ≠ 0) (hc3 : c3 ≠ 0) (hc4 : c4 ≠ 0)
    (h12 : aeval (tauUpPoly Q b 1) P = C c1 * aeval (tauUpPoly Q b 2) P)
    (h32 : aeval (tauUpPoly Q b 3) P = C c3 * aeval (tauUpPoly Q b 2) P)
    (h42 : aeval (tauUpPoly Q b 4) P = C c4 * aeval (tauUpPoly Q b 2) P) :
    ∀ v : Vertex 4, v ≠ lagW3 0 → P.degreeOf v = 0 := by
  classical
  set x1 := lagW3 (1 : Fin 4)
  set x2 := lagW3 (2 : Fin 4)
  set x3 := lagW3 (3 : Fin 4)
  let mkCoeff (b1 b2 b3 : Bool) : MvPolynomial (Vertex 4) K :=
    let f1 := if b1 then pderiv x1 P else killVarBT x1 P
    let f2 := if b2 then pderiv x2 f1 else killVarBT x2 f1
    if b3 then pderiv x3 f2 else killVarBT x3 f2
  set P0   := mkCoeff false false false
  set P1   := mkCoeff true  false false
  set P2   := mkCoeff false true  false
  set P3   := mkCoeff false false true
  set P12  := mkCoeff true  true  false
  set P13  := mkCoeff true  false true
  set P23  := mkCoeff false true  true
  set P123 := mkCoeff true  true  true
  have hdeg0_only (b1 b2 b3 : Bool) (v : Vertex 4) (hv : v ≠ lagW3 0) :
      (mkCoeff b1 b2 b3).degreeOf v = 0 := by
    have hstep_deg (u : Vertex 4) (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf u ≤ 1) (hb : Bool) :
        (if hb then pderiv u F else killVarBT u F).degreeOf u = 0 := by
      cases hb
      · exact degreeOf_killVarBT_self u F
      · simp only [↓reduceIte]
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
        have hne : F.coeff (s + Finsupp.single u 1) ≠ 0 := fun h0 ↦ hs (by rw [h0, zero_mul])
        have hle := (monomial_le_degreeOf u (MvPolynomial.mem_support_iff.mpr hne)).trans hF
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hpres (u v' : Vertex 4) (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf v' = 0) (hb : Bool) :
        (if hb then pderiv u F else killVarBT u F).degreeOf v' = 0 := by
      cases hb
      · exact Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le u v' F).trans (Nat.le_of_eq hF))
      · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u v' F).trans_eq hF)
    have hpres_le (u v' : Vertex 4) (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf v' ≤ 1) (hb : Bool) :
        (if hb then pderiv u F else killVarBT u F).degreeOf v' ≤ 1 := by
      cases hb
      · exact (degreeOf_killVarBT_le u v' F).trans hF
      · exact (pderiv_degreeOf_le_bt u v' F).trans hF
    dsimp only [mkCoeff]
    by_cases hv1 : v = x1
    · subst hv1; exact hpres x3 x1 _ (hpres x2 x1 _ (hstep_deg x1 P hP_ma1 b1) b2) b3
    · by_cases hv2 : v = x2
      · subst hv2; exact hpres x3 x2 _ (hstep_deg x2 _ (hpres_le x1 x2 P hP_ma2 b1) b2) b3
      · by_cases hv3 : v = x3
        · subst hv3; exact hstep_deg x3 _ (hpres_le x2 x3 _ (hpres_le x1 x3 P hP_ma3 b1) b2) b3
        · exact hpres x3 v _ (hpres x2 v _ (hpres x1 v P (hP_supp v hv hv1 hv2 hv3) b1) b2) b3
  have hP_decomp : P = P0 + X x1 * P1 + X x2 * P2 + X x3 * P3 +
      X x1 * X x2 * P12 + X x1 * X x3 * P13 + X x2 * X x3 * P23 + X x1 * X x2 * X x3 * P123 := by
    have h1 := eq_killVarBT_add_X_mul_pderiv (v := x1) hP_ma1
    have h2a := eq_killVarBT_add_X_mul_pderiv (v := x2) ((degreeOf_killVarBT_le x1 x2 P).trans hP_ma2)
    have h2b := eq_killVarBT_add_X_mul_pderiv (v := x2) ((pderiv_degreeOf_le_bt x1 x2 P).trans hP_ma2)
    have h3aa := eq_killVarBT_add_X_mul_pderiv (v := x3) ((degreeOf_killVarBT_le x2 x3 _).trans ((degreeOf_killVarBT_le x1 x3 P).trans hP_ma3))
    have h3ab := eq_killVarBT_add_X_mul_pderiv (v := x3) ((pderiv_degreeOf_le_bt x2 x3 _).trans ((degreeOf_killVarBT_le x1 x3 P).trans hP_ma3))
    have h3ba := eq_killVarBT_add_X_mul_pderiv (v := x3) ((degreeOf_killVarBT_le x2 x3 _).trans ((pderiv_degreeOf_le_bt x1 x3 P).trans hP_ma3))
    have h3bb := eq_killVarBT_add_X_mul_pderiv (v := x3) ((pderiv_degreeOf_le_bt x2 x3 _).trans ((pderiv_degreeOf_le_bt x1 x3 P).trans hP_ma3))
    dsimp only [P0, P1, P2, P3, P12, P13, P23, P123, mkCoeff]
    simp only [Bool.false_eq_true, ↓reduceIte]
    conv_lhs => rw [h1, h2a, h2b, h3aa, h3ab, h3ba, h3bb]
    ring
  let ev0 (w : K) (F : MvPolynomial (Vertex 4) K) : K := eval (Pi.single (lagW3 0) w) F
  have hev_only (b1 b2 b3 : Bool) (u : Vertex 4 → K) :
      eval u (mkCoeff b1 b2 b3) = ev0 (u (lagW3 0)) (mkCoeff b1 b2 b3) := by
    dsimp only [ev0]; rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v = lagW3 0
    · subst hv; simp
    · have h0' : s v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq (hdeg0_only b1 b2 b3 v hv))
      rw [h0', pow_zero, pow_zero]
  have hzero_of_ev0 (b1 b2 b3 : Bool) (h : ∀ w : K, ev0 w (mkCoeff b1 b2 b3) = 0) :
      mkCoeff b1 b2 b3 = 0 :=
    MvPolynomial.funext fun u ↦ by rw [hev_only b1 b2 b3 u, h (u (lagW3 0)), map_zero]
  let mkEta6 (w z16 z17 z18 z19 z20 z21 : K) : Vertex 5 → K :=
    embedV5 (fun idx : Fin 26 ↦
      if idx = 16 then z16 else if idx = 17 then z17 else if idx = 18 then z18
      else if idx = 19 then z19 else if idx = 20 then z20 else if idx = 21 then z21
      else if idx = 24 then w / g 1 else 0)
  have hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec c a g) m *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 hW123
  have htau_eval (w z16 z17 z18 z19 z20 z21 : K) (i : Fin 5) (q : Fin 4) :
      tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i (lagW3 q) =
        (tauMat (fun _ ↦ cagVec c a g) i *ᵥ (fun idx : Fin 26 ↦
          if idx = 16 then z16 else if idx = 17 then z17 else if idx = 18 then z18
          else if idx = 19 then z19 else if idx = 20 then z20 else if idx = 21 then z21
          else if idx = 24 then w / g 1 else 0)) ⟨q.1 + 11, by omega⟩ := by
    have hr := congrFun (hG (mkEta6 w z16 z17 z18 z19 z20 z21) i) ⟨q.1 + 11, by omega⟩
    dsimp only [restrictV4, mkEta6] at hr
    rw [restrictV5_embedV5, v4Low_lagW3] at hr; exact hr
  have hev_P (w a1 a2 a3 : K) (u : Vertex 4 → K)
      (h0 : u (lagW3 0) = w) (h1 : u x1 = a1) (h2 : u x2 = a2) (h3 : u x3 = a3) :
      eval u P = ev0 w P0 + a1 * ev0 w P1 + a2 * ev0 w P2 + a3 * ev0 w P3 +
        a1 * a2 * ev0 w P12 + a1 * a3 * ev0 w P13 + a2 * a3 * ev0 w P23 + a1 * a2 * a3 * ev0 w P123 := by
    conv_lhs => rw [hP_decomp]
    simp only [map_add, map_mul, eval_X, h1, h2, h3]
    dsimp only [P0, P1, P2, P3, P12, P13, P23, P123]
    simp only [hev_only, h0]
  have hrel_eval (i : Fin 5) (ci : K) (hi : aeval (tauUpPoly Q b i) P = C ci * aeval (tauUpPoly Q b 2) P)
      (w z16 z17 z18 z19 z20 z21 : K) :
      eval (tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i) P =
        ci * eval (tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 2) P := by
    have h := congrArg (MvPolynomial.eval (mkEta6 w z16 z17 z18 z19 z20 z21)) hi
    simp only [map_mul, eval_C, eval_aeval_n0c] at h
    have hτ (m : Fin 5) : (fun v ↦ eval (mkEta6 w z16 z17 z18 z19 z20 z21) (tauUpPoly Q b m v)) =
        tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) m := funext fun v ↦ eval_tauUpPoly Q b _ m v
    rwa [hτ i, hτ 2] at h
  have htau_row (w z16 z17 z18 z19 z20 z21 : K) (i : Fin 5) (q : Fin 4) :
      tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i (lagW3 q) =
        let m := i.succAbove q
        (tauW3Src m 16).elim 0 (cagVec c a g) * z16 +
        (tauW3Src m 17).elim 0 (cagVec c a g) * z17 +
        (tauW3Src m 18).elim 0 (cagVec c a g) * z18 +
        (tauW3Src m 19).elim 0 (cagVec c a g) * z19 +
        (tauW3Src m 20).elim 0 (cagVec c a g) * z20 +
        (tauW3Src m 21).elim 0 (cagVec c a g) * z21 +
        (tauW3Src m 24).elim 0 (cagVec c a g) * (w / g 1) := by
    rw [htau_eval, Matrix.mulVec, dotProduct]
    have hfr26 : (List.finRange 26 : List (Fin 26)) =
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] := by decide
    rw [Fin.sum_univ_def, hfr26]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add]
    have hmt (idx : Fin 26) :
        tauMat (fun _ ↦ cagVec c a g) i ⟨q.1 + 11, by omega⟩ idx =
          (tauW3Src (i.succAbove q) idx).elim 0 (cagVec c a g) := by
      unfold tauMat
      have hlt : ¬ (q.1 + 11 < 11) := by omega
      simp only [Matrix.of_apply, dite_eq_right hlt]
      have hq : (⟨q.1 + 11 - 11, by omega⟩ : Fin 4) = q := Fin.ext (by simp)
      rw [hq]
    simp only [hmt]; ring
  have hm0_val (w z16 z17 z18 z19 z20 z21 : K) (i : Fin 5) (q : Fin 4) (hm : i.succAbove q = 0) :
      tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i (lagW3 q) = w := by
    rw [htau_row]; dsimp only; rw [hm]
    rw [show tauW3Src 0 16 = none by decide, show tauW3Src 0 17 = none by decide,
      show tauW3Src 0 18 = none by decide, show tauW3Src 0 19 = none by decide,
      show tauW3Src 0 20 = none by decide, show tauW3Src 0 21 = none by decide,
      show tauW3Src 0 24 = some 12 by decide]
    simp [cagVec]; field_simp [hg1]
  have hm1_val (w z16 z17 z18 z19 z20 z21 : K) (i : Fin 5) (q : Fin 4) (hm : i.succAbove q = 1) :
      tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i (lagW3 q) = g 1 * z21 + g 2 * z20 + g 3 * z19 := by
    rw [htau_row]; dsimp only; rw [hm]
    rw [show tauW3Src 1 16 = none by decide, show tauW3Src 1 17 = none by decide,
      show tauW3Src 1 18 = none by decide, show tauW3Src 1 19 = some 14 by decide,
      show tauW3Src 1 20 = some 13 by decide, show tauW3Src 1 21 = some 12 by decide,
      show tauW3Src 1 24 = none by decide]
    simp [cagVec]; ring
  have hm2_val (w z16 z17 z18 z19 z20 z21 : K) (i : Fin 5) (q : Fin 4) (hm : i.succAbove q = 2) :
      tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i (lagW3 q) = g 1 * z21 + g 2 * z18 + g 3 * z17 := by
    rw [htau_row]; dsimp only; rw [hm]
    rw [show tauW3Src 2 16 = none by decide, show tauW3Src 2 17 = some 14 by decide,
      show tauW3Src 2 18 = some 13 by decide, show tauW3Src 2 19 = none by decide,
      show tauW3Src 2 20 = none by decide, show tauW3Src 2 21 = some 12 by decide,
      show tauW3Src 2 24 = some 11 by decide]
    simp [cagVec, hg0]; ring
  have hm3_val (w z16 z17 z18 z19 z20 z21 : K) (i : Fin 5) (q : Fin 4) (hm : i.succAbove q = 3) :
      tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i (lagW3 q) = g 1 * z20 + g 2 * z18 + g 3 * z16 := by
    rw [htau_row]; dsimp only; rw [hm]
    rw [show tauW3Src 3 16 = some 14 by decide, show tauW3Src 3 17 = none by decide,
      show tauW3Src 3 18 = some 13 by decide, show tauW3Src 3 19 = none by decide,
      show tauW3Src 3 20 = some 12 by decide, show tauW3Src 3 21 = none by decide,
      show tauW3Src 3 24 = none by decide]
    simp [cagVec]; ring
  have hm4_val (w z16 z17 z18 z19 z20 z21 : K) (i : Fin 5) (q : Fin 4) (hm : i.succAbove q = 4) :
      tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) i (lagW3 q) = g 1 * z19 + g 2 * z17 + g 3 * z16 := by
    rw [htau_row]; dsimp only; rw [hm]
    rw [show tauW3Src 4 16 = some 14 by decide, show tauW3Src 4 17 = some 13 by decide,
      show tauW3Src 4 18 = none by decide, show tauW3Src 4 19 = some 12 by decide,
      show tauW3Src 4 20 = none by decide, show tauW3Src 4 21 = none by decide,
      show tauW3Src 4 24 = none by decide]
    simp [cagVec]; ring
  have hτ_val (w z16 z17 z18 z19 z20 z21 : K) :
      (tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 1 (lagW3 0) = w ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 1 x1 = g 1 * z21 + g 2 * z18 + g 3 * z17 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 1 x2 = g 1 * z20 + g 2 * z18 + g 3 * z16 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 1 x3 = g 1 * z19 + g 2 * z17 + g 3 * z16) ∧
      (tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 2 (lagW3 0) = w ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 2 x1 = g 1 * z21 + g 2 * z20 + g 3 * z19 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 2 x2 = g 1 * z20 + g 2 * z18 + g 3 * z16 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 2 x3 = g 1 * z19 + g 2 * z17 + g 3 * z16) ∧
      (tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 3 (lagW3 0) = w ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 3 x1 = g 1 * z21 + g 2 * z20 + g 3 * z19 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 3 x2 = g 1 * z21 + g 2 * z18 + g 3 * z17 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 3 x3 = g 1 * z19 + g 2 * z17 + g 3 * z16) ∧
      (tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 4 (lagW3 0) = w ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 4 x1 = g 1 * z21 + g 2 * z20 + g 3 * z19 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 4 x2 = g 1 * z21 + g 2 * z18 + g 3 * z17 ∧
       tauUp Q b (mkEta6 w z16 z17 z18 z19 z20 z21) 4 x3 = g 1 * z20 + g 2 * z18 + g 3 * z16) :=
    ⟨⟨hm0_val _ _ _ _ _ _ _ 1 0 (by decide), hm2_val _ _ _ _ _ _ _ 1 1 (by decide),
      hm3_val _ _ _ _ _ _ _ 1 2 (by decide), hm4_val _ _ _ _ _ _ _ 1 3 (by decide)⟩,
     ⟨hm0_val _ _ _ _ _ _ _ 2 0 (by decide), hm1_val _ _ _ _ _ _ _ 2 1 (by decide),
      hm3_val _ _ _ _ _ _ _ 2 2 (by decide), hm4_val _ _ _ _ _ _ _ 2 3 (by decide)⟩,
     ⟨hm0_val _ _ _ _ _ _ _ 3 0 (by decide), hm1_val _ _ _ _ _ _ _ 3 1 (by decide),
      hm2_val _ _ _ _ _ _ _ 3 2 (by decide), hm4_val _ _ _ _ _ _ _ 3 3 (by decide)⟩,
     ⟨hm0_val _ _ _ _ _ _ _ 4 0 (by decide), hm1_val _ _ _ _ _ _ _ 4 1 (by decide),
      hm2_val _ _ _ _ _ _ _ 4 2 (by decide), hm3_val _ _ _ _ _ _ _ 4 3 (by decide)⟩⟩
  have hall_w (w : K) :
      ev0 w P1 = 0 ∧ ev0 w P2 = 0 ∧ ev0 w P3 = 0 ∧
      ev0 w P12 = 0 ∧ ev0 w P13 = 0 ∧ ev0 w P23 = 0 ∧ ev0 w P123 = 0 := by
    have hE1 (z16 z17 z18 z19 z20 z21 : K) := hrel_eval 1 c1 h12 w z16 z17 z18 z19 z20 z21
    have hE3 (z16 z17 z18 z19 z20 z21 : K) := hrel_eval 3 c3 h32 w z16 z17 z18 z19 z20 z21
    have hE4 (z16 z17 z18 z19 z20 z21 : K) := hrel_eval 4 c4 h42 w z16 z17 z18 z19 z20 z21
    have hre1 (z16 z17 z18 z19 z20 z21 : K) := by
      have h := hE1 z16 z17 z18 z19 z20 z21
      have hv := hτ_val w z16 z17 z18 z19 z20 z21
      rw [hev_P w _ _ _ _ hv.1.1 hv.1.2.1 hv.1.2.2.1 hv.1.2.2.2,
          hev_P w _ _ _ _ hv.2.1.1 hv.2.1.2.1 hv.2.1.2.2.1 hv.2.1.2.2.2] at h; exact h
    have hre3 (z16 z17 z18 z19 z20 z21 : K) := by
      have h := hE3 z16 z17 z18 z19 z20 z21
      have hv := hτ_val w z16 z17 z18 z19 z20 z21
      rw [hev_P w _ _ _ _ hv.2.2.1.1 hv.2.2.1.2.1 hv.2.2.1.2.2.1 hv.2.2.1.2.2.2,
          hev_P w _ _ _ _ hv.2.1.1 hv.2.1.2.1 hv.2.1.2.2.1 hv.2.1.2.2.2] at h; exact h
    have hre4 (z16 z17 z18 z19 z20 z21 : K) := by
      have h := hE4 z16 z17 z18 z19 z20 z21
      have hv := hτ_val w z16 z17 z18 z19 z20 z21
      rw [hev_P w _ _ _ _ hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2,
          hev_P w _ _ _ _ hv.2.1.1 hv.2.1.2.1 hv.2.1.2.2.1 hv.2.1.2.2.2] at h; exact h
    generalize ev0 w P0 = p0, ev0 w P1 = p1, ev0 w P2 = p2, ev0 w P3 = p3,
      ev0 w P12 = p12, ev0 w P13 = p13, ev0 w P23 = p23, ev0 w P123 = p123 at hre1 hre3 hre4 ⊢
    have h12_0 : p12 = 0 := by
      have a0 := hre3 0 0 0 0 0 0; have a1 := hre3 0 0 0 0 0 1; have am1 := hre3 0 0 0 0 0 (-1)
      have hc : (2 * g 1 ^ 2) * p12 = 0 := by linear_combination a1 + am1 - 2 * a0
      exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hg1))
    have h23_0 : p23 = 0 := by
      have a0 := hre3 0 0 0 0 0 0; have a1 := hre3 0 1 0 0 0 0; have am1 := hre3 0 (-1) 0 0 0 0
      have hc : (2 * g 3 * g 2) * p23 = 0 := by linear_combination a1 + am1 - 2 * a0
      exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hg3) hg2)
    have h13_0 : p13 = 0 := by
      have a0 := hre1 0 0 0 0 0 0; have a1 := hre1 0 1 0 0 0 0; have am1 := hre1 0 (-1) 0 0 0 0
      have hc : (2 * g 3 * g 2) * p13 = 0 := by linear_combination a1 + am1 - 2 * a0
      exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hg3) hg2)
    have h123_0 : p123 = 0 := by
      have a0 := hre4 1 0 0 0 0 0; have a1 := hre4 1 0 0 0 0 1; have am1 := hre4 1 0 0 0 0 (-1)
      have hc : (2 * g 1 ^ 2 * g 3) * p123 = 0 := by
        linear_combination a1 + am1 - 2 * a0 - (2 * g 1 ^ 2) * h12_0
      exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hg1)) hg3)
    have h0_eq3 := hre3 0 0 0 0 0 0
    have h0_eq4 := hre4 0 0 0 0 0 0
    have h0_eq1 := hre1 0 0 0 0 0 0
    have hz18_3 : g 2 * p2 = c3 * (g 2 * p2) := by
      have a1 := hre3 0 0 1 0 0 0; linear_combination a1 - h0_eq3
    have hz16_3 : g 3 * p3 = c3 * (g 3 * p2 + g 3 * p3) := by
      have a1 := hre3 1 0 0 0 0 0
      linear_combination a1 - h0_eq3 - (-(c3 * g 3 ^ 2)) * h23_0
    have hP2 : p2 = 0 := by
      by_contra hne
      have hc3_1 : c3 = 1 := by
        have h1 : (c3 - 1) * (g 2 * p2) = 0 := by linear_combination -hz18_3
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero hg2 hne))
      rw [hc3_1, one_mul] at hz16_3
      exact hne ((mul_eq_zero.mp (by linear_combination -hz16_3)).resolve_left hg3)
    have hP3 : p3 = 0 := by
      have a1 := hre4 0 1 0 0 0 0
      have h1 : g 3 * p2 = c4 * (g 2 * p3) := by linear_combination a1 - h0_eq4
      rw [hP2, mul_zero] at h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hc4)).resolve_left hg2
    have hP1 : p1 = 0 := by
      have a1 := hre1 0 0 0 0 1 0
      have h1 : g 1 * p2 = c1 * (g 2 * p1 + g 1 * p2) := by
        linear_combination a1 - h0_eq1 - (-(c1 * g 2 * g 1)) * h12_0
      rw [hP2, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hc1)).resolve_left hg2
    exact ⟨hP1, hP2, hP3, h12_0, h13_0, h23_0, h123_0⟩
  have hP_eq_P0 : P = P0 := by
    rw [hP_decomp]
    dsimp only [P1, P2, P3, P12, P13, P23, P123]
    rw [hzero_of_ev0 true false false (fun w ↦ (hall_w w).1),
      hzero_of_ev0 false true false (fun w ↦ (hall_w w).2.1),
      hzero_of_ev0 false false true (fun w ↦ (hall_w w).2.2.1),
      hzero_of_ev0 true true false (fun w ↦ (hall_w w).2.2.2.1),
      hzero_of_ev0 true false true (fun w ↦ (hall_w w).2.2.2.2.1),
      hzero_of_ev0 false true true (fun w ↦ (hall_w w).2.2.2.2.2.1),
      hzero_of_ev0 true true true (fun w ↦ (hall_w w).2.2.2.2.2.2)]
    ring
  intro v hv; rw [hP_eq_P0]; exact hdeg0_only false false false v hv

private theorem hessian_T10_pullback_n0c [CharZero K] {g : Fin 4 → K}
    {i j : Fin 5} (hi : A10FaceInv g i) (hj : A10FaceInv g j)
    {P : MvPolynomial (Fin 10) K}
    (hTMA : ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1)
    (k : Fin 10) :
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) = 0 := by
  have h2 : pderiv k (pderiv k (aeval (T10Poly g i j) P)) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hTMA k)
  rw [T10Poly, pderiv_aeval_linPoly10, map_sum] at h2
  have hterm (a : Fin 10) :
      pderiv k (C (T10 g i j (e10 k) a) * aeval (linPoly10 (T10 g i j)) (pderiv a P)) =
      ∑ b : Fin 10, C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) *
        aeval (T10Poly g i j) (pderiv b (pderiv a P)) := by
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_linPoly10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [T10Poly, map_mul]; ring
  simp_rw [hterm] at h2
  have hTinv (F : MvPolynomial (Fin 10) K) :
      aeval (T10Poly g j i) (aeval (T10Poly g i j) F) = F := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [eval_aeval_T10Poly, eval_aeval_T10Poly]
    unfold T10
    rw [A10MatInv_A10Mat_of_face hj, A10Mat_A10MatInv_of_face hi]
  have hpull := congrArg (aeval (T10Poly g j i)) h2
  rw [map_zero, map_sum] at hpull
  have hpull_eq :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv b (pderiv a P) = 0 := by
    refine Eq.trans ?_ hpull
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul (aeval (T10Poly g j i)), aeval_C, MvPolynomial.algebraMap_eq, hTinv]
  have hpull_comm :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) =
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv b (pderiv a P) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [pderiv_comm_s1b a b]
  exact hpull_comm.trans hpull_eq

private theorem hessian_T10_n0_face1_n0c [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) {j : Fin 5} (hj : A10FaceInv g j)
    {P : MvPolynomial (Fin 10) K}
    (hsupp : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P.degreeOf k = 0)
    (hTMA : ∀ k : Fin 10, (aeval (T10Poly g 1 j) P).degreeOf k ≤ 1)
    (k : Fin 10) :
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g 1 j (e10 k) a * T10 g 1 j (e10 k) b) * pderiv a (pderiv b P) = 0 := by
  have h2 : pderiv k (pderiv k (aeval (T10Poly g 1 j) P)) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hTMA k)
  rw [T10Poly, pderiv_aeval_linPoly10, map_sum] at h2
  have hterm (a : Fin 10) :
      pderiv k (C (T10 g 1 j (e10 k) a) * aeval (linPoly10 (T10 g 1 j)) (pderiv a P)) =
      ∑ b : Fin 10, C (T10 g 1 j (e10 k) a * T10 g 1 j (e10 k) b) *
        aeval (T10Poly g 1 j) (pderiv b (pderiv a P)) := by
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_linPoly10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [T10Poly, map_mul]; ring
  simp_rw [hterm] at h2
  set F : MvPolynomial (Fin 10) K :=
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g 1 j (e10 k) a * T10 g 1 j (e10 k) b) * pderiv a (pderiv b P)
  have hF_supp : ∀ m : Fin 10, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 6 → F.degreeOf m = 0 := by
    intro m hm
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sum_le m _ _).trans (Finset.sup_le fun a _ ↦
      (degreeOf_sum_le m _ _).trans (Finset.sup_le fun b _ ↦
        (degreeOf_mul_le m _ _).trans ?_))
    rw [degreeOf_C, zero_add]
    exact ((pderiv_degreeOf_le_bt a m _).trans (pderiv_degreeOf_le_bt b m P)).trans_eq (hsupp m hm)
  have hF_A1 : aeval (A10Poly g 1) F = 0 := by
    have hT : aeval (T10Poly g 1 j) F = 0 := by
      dsimp only [F]; rw [map_sum]
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, pderiv_comm_s1b a b]
    rw [aeval_T10Poly_eq_of_face] at hT
    have := congrArg (aeval (A10Poly g j)) hT
    rwa [aeval_A10Poly_A10InvPoly_of_face hj, map_zero] at this
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  let x : Fin 10 → K := ![0, 0, 0, 0,
    (w 7 - g 2 * w 3 - g 3 * w 4) / g 1,
    (w 8 - g 2 * w 3 - g 3 * w 5) / g 1,
    (w 9 - g 2 * w 4 - g 3 * w 5) / g 1,
    w 3, w 4, w 5]
  have hev := congrArg (MvPolynomial.eval x) hF_A1
  rw [eval_aeval_A10Poly, map_zero] at hev
  rw [← hev, eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6
  · have hle := (monomial_le_degreeOf r hs).trans_eq (hF_supp r hr)
    rw [Nat.eq_zero_of_le_zero hle, pow_zero, pow_zero]
  · have hr' : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by fin_cases r <;> simp at hr ⊢
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · congr 1; all_goals (dsimp [A10Mat, x]; (try rw [hg0]); (try field_simp [h1]); all_goals ring)

set_option maxHeartbeats 600000 in
private theorem pderiv_w3_w3_eq_zero_n0_n0c [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K}
    (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    (hsupp : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P.degreeOf k = 0)
    (hTMA : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
      ∀ j : Fin 5, j = 2 ∨ j = 3 ∨ j = 4 →
      ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1) :
    pderiv 7 (pderiv 8 P) = 0 ∧ pderiv 7 (pderiv 9 P) = 0 ∧ pderiv 8 (pderiv 9 P) = 0 := by
  have hdiag (a : Fin 10) : pderiv a (pderiv a P) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA a)
  have hkill (a : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 6) : pderiv a P = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hsupp a ha)
  have hkill2 (a b : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 6) : pderiv a (pderiv b P) = 0 := by
    rw [pderiv_comm_s1b a b, hkill a ha, map_zero]
  have hkill2' (a b : Fin 10) (hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 6) : pderiv a (pderiv b P) = 0 := by
    rw [hkill b hb, map_zero]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hcancel {c : K} (hc : c ≠ 0) {F : MvPolynomial (Fin 10) K} (h : C c * F = 0) : F = 0 :=
    (mul_eq_zero.mp h).resolve_left (mt C_eq_zero.mp hc)
  have hinv2 : A10FaceInv g 2 := ⟨h1, h2⟩
  have hinv3 : A10FaceInv g 3 := ⟨h2, h3⟩
  have hinv4 : A10FaceInv g 4 := h3
  have heq_of (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4)
      (k : Fin 10) :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) = 0 := by
    have hj_inv : A10FaceInv g j := by rcases hj with rfl | rfl | rfl <;> assumption
    rcases hi with rfl | rfl | rfl | rfl
    · exact hessian_T10_n0_face1_n0c hg0 h1 hj_inv hsupp (hTMA 1 (Or.inl rfl) j hj) k
    · exact hessian_T10_pullback_n0c hinv2 hj_inv (hTMA 2 (Or.inr (Or.inl rfl)) j hj) k
    · exact hessian_T10_pullback_n0c hinv3 hj_inv (hTMA 3 (Or.inr (Or.inr (Or.inl rfl))) j hj) k
    · exact hessian_T10_pullback_n0c hinv4 hj_inv (hTMA 4 (Or.inr (Or.inr (Or.inr rfl))) j hj) k
  have h3term (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4)
      (k a b d : Fin 10) (cab cad cbd : K)
      (hsuppT : ∀ r : Fin 10, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 →
        T10 g i j (e10 k) r ≠ 0 → r = a ∨ r = b ∨ r = d)
      (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
      (h1' : T10 g i j (e10 k) a * T10 g i j (e10 k) b = cab)
      (h2' : T10 g i j (e10 k) a * T10 g i j (e10 k) d = cad)
      (h3' : T10 g i j (e10 k) b * T10 g i j (e10 k) d = cbd) :
      C cab * pderiv a (pderiv b P) + C cad * pderiv a (pderiv d P) +
        C cbd * pderiv b (pderiv d P) = 0 := by
    have hsum := heq_of i j hi hj k
    have hsub : ∀ r : Fin 10, r ∉ ({a, b, d} : Finset (Fin 10)) →
        ∀ s : Fin 10, C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r hr s
      by_cases hk : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6
      · rw [hkill2 r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) r = 0 := by
          by_contra hne
          rcases hsuppT r hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl | rfl <;> exact hr (by simp)
        rw [h0, zero_mul, map_zero, zero_mul]
    have hsub2 : ∀ r s : Fin 10, s ∉ ({a, b, d} : Finset (Fin 10)) →
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r s hs
      by_cases hk : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 6
      · rw [hkill2' r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) s = 0 := by
          by_contra hne
          rcases hsuppT s hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl | rfl <;> exact hs (by simp)
        rw [h0, mul_zero, map_zero, zero_mul]
    have houter : ∑ r : Fin 10, ∑ s : Fin 10,
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) =
        ∑ r ∈ ({a, b, d} : Finset (Fin 10)), ∑ s ∈ ({a, b, d} : Finset (Fin 10)),
          C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b, d} : Finset (Fin 10)))
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ hsub r hr s)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ _) (fun s _ hs ↦ hsub2 r s hs)).symm
    rw [houter] at hsum
    have habd : a ∉ ({b, d} : Finset (Fin 10)) := by simp [hab, had]
    have hbd' : b ∉ ({d} : Finset (Fin 10)) := by simp [hbd]
    simp only [Finset.sum_insert habd, Finset.sum_insert hbd',
      Finset.sum_singleton, hdiag, mul_zero, zero_add, add_zero] at hsum
    rw [pderiv_comm_s1b b a P, pderiv_comm_s1b d a P, pderiv_comm_s1b d b P,
      mul_comm (T10 g i j (e10 k) b) (T10 g i j (e10 k) a),
      mul_comm (T10 g i j (e10 k) d) (T10 g i j (e10 k) a),
      mul_comm (T10 g i j (e10 k) d) (T10 g i j (e10 k) b), h1', h2', h3'] at hsum
    refine hcancel htwo ?_
    rw [← hsum, map_ofNat]; ring
  have h1term (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4)
      (k a b : Fin 10) (cab : K) (hcab : cab ≠ 0)
      (hsuppT : ∀ r : Fin 10, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 →
        T10 g i j (e10 k) r ≠ 0 → r = a ∨ r = b)
      (hab : a ≠ b)
      (h1' : T10 g i j (e10 k) a * T10 g i j (e10 k) b = cab) :
      pderiv a (pderiv b P) = 0 := by
    have hsum := heq_of i j hi hj k
    have hsub : ∀ r : Fin 10, r ∉ ({a, b} : Finset (Fin 10)) →
        ∀ s : Fin 10, C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r hr s
      by_cases hk : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6
      · rw [hkill2 r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) r = 0 := by
          by_contra hne
          rcases hsuppT r hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl <;> exact hr (by simp)
        rw [h0, zero_mul, map_zero, zero_mul]
    have hsub2 : ∀ r s : Fin 10, s ∉ ({a, b} : Finset (Fin 10)) →
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) = 0 := by
      intro r s hs
      by_cases hk : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 6
      · rw [hkill2' r s hk, mul_zero]
      · push Not at hk
        have h0 : T10 g i j (e10 k) s = 0 := by
          by_contra hne
          rcases hsuppT s hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 hne with rfl | rfl <;> exact hs (by simp)
        rw [h0, mul_zero, map_zero, zero_mul]
    have houter : ∑ r : Fin 10, ∑ s : Fin 10,
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) =
        ∑ r ∈ ({a, b} : Finset (Fin 10)), ∑ s ∈ ({a, b} : Finset (Fin 10)),
          C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 10)))
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ hsub r hr s)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ _) (fun s _ hs ↦ hsub2 r s hs)).symm
    rw [houter, Finset.sum_pair hab] at hsum
    simp only [Finset.sum_pair hab, hdiag, mul_zero, zero_add, add_zero] at hsum
    rw [pderiv_comm_s1b b a P, mul_comm (T10 g i j (e10 k) b) (T10 g i j (e10 k) a), h1'] at hsum
    refine hcancel (mul_ne_zero htwo hcab) ?_
    rw [map_mul, map_ofNat]; linear_combination hsum
  have h78 : pderiv 7 (pderiv 8 P) = 0 := by
    have e1 := h3term 1 2 (Or.inl rfl) (Or.inl rfl) 8 3 7 8 (1 / g 2) (1 / g 2) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
    have e2 := h3term 3 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) 7 3 7 8 (1 / g 1) (1 / g 1) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
    by_cases h12 : g 1 = g 2
    · have h37 : pderiv 3 (pderiv 7 P) = 0 :=
        h1term 1 2 (Or.inl rfl) (Or.inl rfl) 3 3 7 (g 1 * (g 1 + g 2) / g 2)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero h2 (by rw [← two_mul]; exact mul_ne_zero htwo h2)) h2)
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      have h38 : pderiv 3 (pderiv 8 P) = 0 :=
        h1term 3 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) 3 3 8 (g 2 * (g 1 + g 2) / g 1)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero h2 (by rw [← two_mul]; exact mul_ne_zero htwo h2)) h2)
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      simp only [h37, h38, mul_zero, zero_add, map_one, one_mul] at e1
      exact e1
    · refine hcancel (sub_ne_zero.mpr (Ne.symm h12)) ?_
      have s1 := congrArg (fun p ↦ C (g 2) * p) e1
      have s2 := congrArg (fun p ↦ C (g 1) * p) e2
      simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero, mul_one] at s1 s2
      rw [show g 2 * (1 / g 2) = 1 by field_simp [h2], map_one, one_mul] at s1
      rw [show g 1 * (1 / g 1) = 1 by field_simp [h1], map_one, one_mul] at s2
      rw [map_sub]; linear_combination s1 - s2
  have h89 : pderiv 8 (pderiv 9 P) = 0 := by
    have e1 := h3term 1 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) 9 5 8 9 (1 / g 3) (1 / g 3) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
    have e2 := h3term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 8 5 8 9 (1 / g 2) (1 / g 2) 1
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
    by_cases h23 : g 2 = g 3
    · have h58 : pderiv 5 (pderiv 8 P) = 0 :=
        h1term 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) 5 5 8 (g 2 * (g 2 + g 3) / g 3)
          (by rw [h23]; exact div_ne_zero (mul_ne_zero h3 (by rw [← two_mul]; exact mul_ne_zero htwo h3)) h3)
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      have h59 : pderiv 5 (pderiv 9 P) = 0 :=
        h1term 2 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 5 5 9 (g 2 ^ 2 * (g 2 + g 3) / g 3 ^ 2)
          (by rw [h23]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h3))
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      simp only [h58, h59, mul_zero, zero_add, map_one, one_mul] at e1
      exact e1
    · refine hcancel (sub_ne_zero.mpr (Ne.symm h23)) ?_
      have s1 := congrArg (fun p ↦ C (g 3) * p) e1
      have s2 := congrArg (fun p ↦ C (g 2) * p) e2
      simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero, mul_one] at s1 s2
      rw [show g 3 * (1 / g 3) = 1 by field_simp [h3], map_one, one_mul] at s1
      rw [show g 2 * (1 / g 2) = 1 by field_simp [h2], map_one, one_mul] at s2
      rw [map_sub]; linear_combination s1 - s2
  have h79 : pderiv 7 (pderiv 9 P) = 0 := by
    have e1 := h3term 1 2 (Or.inl rfl) (Or.inl rfl) 9 4 7 9 (g 3 / g 2 ^ 2) (1 / g 2) (g 3 / g 2)
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
    have e2 := h3term 2 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 7 4 7 9 (1 / g 3) (g 1 / g 3 ^ 2) (g 1 / g 3)
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h3]; ring)
    have e3 := h3term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 7 4 7 9 (1 / g 2) (g 1 / g 2 ^ 2) (g 1 / g 2)
      (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; simp [hg0]))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
    by_cases h12 : g 1 = g 2
    · have h47 : pderiv 4 (pderiv 7 P) = 0 :=
        h1term 1 2 (Or.inl rfl) (Or.inl rfl) 4 4 7 (g 1 * g 3 * (g 1 + g 2) / g 2 ^ 2)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (pow_ne_zero 2 h2))
          (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
          (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h1, h2]; ring)
      have h49 : pderiv 4 (pderiv 9 P) = 0 := by
        by_cases h23 : g 2 + g 3 = 0
        · have h23_ne : g 2 ≠ g 3 := fun heq ↦ mul_ne_zero htwo h3 (by linear_combination h23 - heq)
          have f2 : C (g 1) * pderiv 4 (pderiv 9 P) + C (g 1 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
            have s := congrArg (fun p ↦ C (g 3 ^ 2) * p) e2
            simp only [h47, mul_zero, zero_add, mul_add, ← mul_assoc, ← map_mul] at s
            rw [show g 3 ^ 2 * (g 1 / g 3 ^ 2) = g 1 by field_simp [h3],
              show g 3 ^ 2 * (g 1 / g 3) = g 1 * g 3 by field_simp [h3]] at s
            exact s
          have f3 : C (g 1) * pderiv 4 (pderiv 9 P) + C (g 1 * g 2) * pderiv 7 (pderiv 9 P) = 0 := by
            have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e3
            simp only [h47, mul_zero, zero_add, mul_add, ← mul_assoc, ← map_mul] at s
            rw [show g 2 ^ 2 * (g 1 / g 2 ^ 2) = g 1 by field_simp [h2],
              show g 2 ^ 2 * (g 1 / g 2) = g 1 * g 2 by field_simp [h2]] at s
            exact s
          have h79' : pderiv 7 (pderiv 9 P) = 0 := by
            refine hcancel (mul_ne_zero h1 (sub_ne_zero.mpr (Ne.symm h23_ne))) ?_
            rw [map_mul, map_sub]; rw [map_mul] at f2 f3; linear_combination f2 - f3
          rw [h79', mul_zero, add_zero] at f2
          exact hcancel h1 f2
        · exact h1term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 4 4 9
            (g 1 * g 3 * (g 2 + g 3) / g 2 ^ 2)
            (div_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) h23) (pow_ne_zero 2 h2))
            (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
            (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
      simp only [h47, h49, mul_zero, zero_add] at e1
      exact hcancel (div_ne_zero h3 h2) e1
    · by_cases h23 : g 2 = g 3
      · have h49 : pderiv 4 (pderiv 9 P) = 0 :=
          h1term 4 3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) 4 4 9
            (g 1 * g 3 * (g 2 + g 3) / g 2 ^ 2)
            (by rw [h23]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h3))
            (fun r h0' h1' h2' h6' hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact absurd rfl h0' | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h6' | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; (try rw [hg0]); (try field_simp [h1, h2, h3]); all_goals ring))
            (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; rw [hg0]; field_simp [h2, h3]; ring)
        have f1 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 2 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e1
          simp only [h49, mul_zero, add_zero, mul_add, ← mul_assoc, ← map_mul] at s
          rw [show g 2 ^ 2 * (g 3 / g 2 ^ 2) = g 3 by field_simp [h2],
            show g 2 ^ 2 * (g 3 / g 2) = g 2 * g 3 by field_simp [h2]] at s
          exact s
        have f3 : C (g 2) * pderiv 4 (pderiv 7 P) + C (g 1 * g 2) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e3
          simp only [h49, mul_zero, add_zero, mul_add, ← mul_assoc, ← map_mul] at s
          rw [show g 2 ^ 2 * (1 / g 2) = g 2 by field_simp [h2],
            show g 2 ^ 2 * (g 1 / g 2) = g 1 * g 2 by field_simp [h2]] at s
          exact s
        rw [h23] at f1 f3
        refine hcancel (mul_ne_zero h3 (sub_ne_zero.mpr (Ne.symm (h23 ▸ h12)))) ?_
        rw [map_mul, map_sub]; rw [map_mul] at f1 f3; linear_combination f1 - f3
      · have f1 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 2) * pderiv 4 (pderiv 9 P) +
            C (g 2 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e1
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 2 ^ 2 * (g 3 / g 2 ^ 2) = g 3 by field_simp [h2],
            show g 2 ^ 2 * (1 / g 2) = g 2 by field_simp [h2],
            show g 2 ^ 2 * (g 3 / g 2) = g 2 * g 3 by field_simp [h2]] at s
          exact s
        have f2 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 4 (pderiv 9 P) +
            C (g 1 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 3 ^ 2) * p) e2
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 3 ^ 2 * (1 / g 3) = g 3 by field_simp [h3],
            show g 3 ^ 2 * (g 1 / g 3 ^ 2) = g 1 by field_simp [h3],
            show g 3 ^ 2 * (g 1 / g 3) = g 1 * g 3 by field_simp [h3]] at s
          exact s
        have f3 : C (g 2) * pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 4 (pderiv 9 P) +
            C (g 1 * g 2) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e3
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 2 ^ 2 * (1 / g 2) = g 2 by field_simp [h2],
            show g 2 ^ 2 * (g 1 / g 2 ^ 2) = g 1 by field_simp [h2],
            show g 2 ^ 2 * (g 1 / g 2) = g 1 * g 2 by field_simp [h2]] at s
          exact s
        have h49_eq : pderiv 4 (pderiv 9 P) = -C (g 3) * pderiv 7 (pderiv 9 P) := by
          have hd : C (g 2 - g 1) * (pderiv 4 (pderiv 9 P) + C (g 3) * pderiv 7 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f1 f2; linear_combination f1 - f2
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h12)) hd
        have h47_eq : pderiv 4 (pderiv 7 P) = -C (g 1) * pderiv 7 (pderiv 9 P) := by
          have hd : C (g 3 - g 2) * (pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 7 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f2 f3; linear_combination f2 - f3
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h23)) hd
        rw [h47_eq, h49_eq] at f1
        refine hcancel (neg_ne_zero.mpr (mul_ne_zero h1 h3)) ?_
        rw [map_neg, map_mul]; rw [map_mul] at f1; linear_combination f1
  exact ⟨h78, h79, h89⟩

private theorem k4_matching_classify_n0c
    (S : Finset (Fin 10))
    (hsub : ∀ a ∈ S, a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false)) :
    S.card ≤ 2 ∧ (S.card = 2 → S = {4, 9} ∨ S = {5, 8} ∨ S = {6, 7}) := by
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (a = 4 ∧ b = 9) ∨ (a = 9 ∧ b = 4) ∨ (a = 5 ∧ b = 8) ∨
      (a = 8 ∧ b = 5) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) := by
    intro a ha b hb hab
    have hd := hdisj a ha b hb hab
    rcases hsub a ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hsub b hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | decide
      | exact absurd (by decide) (hd 0)
      | exact absurd (by decide) (hd 1)
      | exact absurd (by decide) (hd 2)
      | exact absurd (by decide) (hd 3)
      | exact absurd (by decide) (hd 4)
  have htwo (hgt : 1 < S.card) : S = {4, 9} ∨ S = {5, 8} ∨ S = {6, 7} := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hS_eq : S = {a, b} := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        by_cases hca : c = a
        · exact Or.inl hca
        · right
          have h1 := hpair a ha b hb hab
          have h2 := hpair a ha c hc (Ne.symm hca)
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
            first | rfl | exact absurd h (by decide)
      · rintro (rfl | rfl) <;> assumption
    rw [hS_eq]
    rcases hpair a ha b hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl (Finset.pair_comm 9 4)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm 8 5))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (Finset.pair_comm 7 6))
  refine ⟨?_, fun hc2 ↦ htwo (by omega)⟩
  by_cases hgt : 1 < S.card
  · rcases htwo hgt with rfl | rfl | rfl <;> decide
  · omega

private theorem pderiv_aeval_A10Poly_n0c (g : Fin 4 → K) (i : Fin 5) (k : Fin 10)
    (P : MvPolynomial (Fin 10) K) :
    pderiv k (aeval (A10Poly g i) P) =
      ∑ r : Fin 10, C (A10Mat g i (Pi.single k 1) r) * aeval (A10Poly g i) (pderiv r P) := by
  have hA10_pd (k' r : Fin 10) : pderiv k' (A10Poly g i r) = C (A10Mat g i (Pi.single k' 1) r) := by
    have he10 : e10 k' = Pi.single k' (1 : K) := by
      ext j; fin_cases k' <;> fin_cases j <;> simp [e10]
    unfold A10Poly linPoly10
    rw [map_sum, Finset.sum_eq_single k']
    · rw [he10, pderiv_C_mul, pderiv_X_self, mul_one]
    · intro b _ hb; simp [pderiv_C_mul, pderiv_X_of_ne (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_univ k') h
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p r ih =>
    simp only [map_add, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ih, hA10_pd,
      Finset.sum_mul, Finset.mul_sum]
    have hsingle : ∑ s : Fin 10, C (A10Mat g i (Pi.single k 1) s) *
        (aeval (A10Poly g i) p * aeval (A10Poly g i) (pderiv s (X r : MvPolynomial (Fin 10) K))) =
        C (A10Mat g i (Pi.single k 1) r) * aeval (A10Poly g i) p := by
      rw [Finset.sum_eq_single r]
      · simp [pderiv_X_self]
      · intro s _ hs; rw [pderiv_X_of_ne (K := K) hs, map_zero, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hsplit : ∑ s : Fin 10, C (A10Mat g i (Pi.single k 1) s) *
        (aeval (A10Poly g i) p * aeval (A10Poly g i) (pderiv s (X r : MvPolynomial (Fin 10) K)) +
          A10Poly g i r * aeval (A10Poly g i) (pderiv s p)) =
        (∑ s : Fin 10, C (A10Mat g i (Pi.single k 1) s) *
          (aeval (A10Poly g i) p * aeval (A10Poly g i) (pderiv s (X r : MvPolynomial (Fin 10) K)))) +
        (∑ s : Fin 10, C (A10Mat g i (Pi.single k 1) s) *
          (A10Poly g i r * aeval (A10Poly g i) (pderiv s p))) := by
      simp_rw [mul_add]; exact Finset.sum_add_distrib
    rw [hsplit, hsingle]
    have hmul : ∑ s : Fin 10, C (A10Mat g i (Pi.single k 1) s) *
        (A10Poly g i r * aeval (A10Poly g i) (pderiv s p)) =
        ∑ s : Fin 10, A10Poly g i r *
          (C (A10Mat g i (Pi.single k 1) s) * aeval (A10Poly g i) (pderiv s p)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]; ring

private theorem aeval_A10Poly_inj_n0c [Infinite K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {i : Fin 5} (hi : i ∈ S1N0) {F : MvPolynomial (Fin 10) K}
    (h0 : aeval (A10Poly g i) F = 0) : F = 0 := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  have hev := congrArg (MvPolynomial.eval (A10MatInv g i w)) h0
  rw [map_zero, eval_aeval_A10Poly, A10Mat_A10MatInv_n0 hg0 h1 h2 h3 hi] at hev
  exact hev

set_option maxHeartbeats 800000 in
/-- **Complete 10-Variable `{1, 2, 3, 4}`-Semi-Invariant Classification for `{1, 2, 3}` `a = 0`
(`semiInv_123_a0_classify_n0c`):** pure self-contained reduction to committed `semiInv_6var_A1234_n0`! -/
private theorem semiInv_123_a0_classify_n0c [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {c1 c3 c4 : K} (hc1 : c1 ≠ 0) (hc3 : c3 ≠ 0) (hc4 : c4 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hPne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    (h12 : aeval (A10Poly g 1) P = C c1 * aeval (A10Poly g 2) P)
    (h32 : aeval (A10Poly g 3) P = C c3 * aeval (A10Poly g 2) P)
    (h42 : aeval (A10Poly g 4) P = C c4 * aeval (A10Poly g 2) P) :
    c1 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧ P.degreeOf 2 = 0 ∧
      ((d = 0 ∧ ∃ α : K, P = C α) ∨
       (d = 1 ∧ ∃ α β : K, P = C α * X 6 + C β * P1Poly g) ∨
       (d = 2 ∧ ∃ α β ε : K, (β ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1) ∧
          P = C α * (X 6 * P1Poly g) + C β * E2PolyN0 (g 1) ε) ∨
       (d = 3 ∧ ∃ β ε : K, (β ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1) ∧
          P = C β * (X 6 * E2PolyN0 (g 1) ε))) := by
  have hinv2 : A10FaceInv g 2 := ⟨h1, h2⟩
  have hinv3 : A10FaceInv g 3 := ⟨h2, h3⟩
  have hinv4 : A10FaceInv g 4 := h3
  have hA_inj (j : Fin 5) (hj : A10FaceInv g j) {F : MvPolynomial (Fin 10) K}
      (h0 : aeval (A10Poly g j) F = 0) : F = 0 := by
    have := congrArg (aeval (A10InvPoly g j)) h0
    rwa [aeval_A10InvPoly_A10Poly_of_face hj, map_zero] at this
  have hpd_self {F : MvPolynomial (Fin 10) K} (hF : ∀ k, F.degreeOf k ≤ 1) (k : Fin 10) :
      pderiv k (pderiv k F) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hF k)
  have hcancel {c : K} (hc : c ≠ 0) {F : MvPolynomial (Fin 10) K} (h0 : C c * F = 0) : F = 0 :=
    (mul_eq_zero.mp h0).resolve_left (mt C_eq_zero.mp hc)
  have hdeg0 : P.degreeOf 0 = 0 := by
    have hd := congrArg (pderiv 0) h12
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_aeval_A10Poly_n0c, pderiv_aeval_A10Poly_n0c] at hd
    have hL : ∑ r : Fin 10, C (A10Mat g 1 (Pi.single 0 1) r) * aeval (A10Poly g 1) (pderiv r P) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp [A10Mat, hg0]
    have hR : ∑ r : Fin 10, C (A10Mat g 2 (Pi.single 0 1) r) * aeval (A10Poly g 2) (pderiv r P) =
        aeval (A10Poly g 2) (pderiv 0 P) := by
      rw [Finset.sum_eq_single 0]
      · simp [A10Mat, hg0]
      · intro r _ hr; fin_cases r
        · exact absurd rfl hr
        all_goals simp [A10Mat, hg0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hL, hR] at hd
    exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c (hA_inj 2 hinv2 (hcancel hc1 hd.symm))
  have hpd_e (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (k : Fin 10) (hk : k = 1 ∨ k = 2 ∨ k = 3)
      {F : MvPolynomial (Fin 10) K} (hF0 : F.degreeOf 0 = 0) :
      pderiv k (aeval (A10Poly g i) F) =
        (if k = 1 then
          (if i = 3 ∨ i = 4 then aeval (A10Poly g i) (pderiv 1 F) else 0) +
            C (g 1) * aeval (A10Poly g i) (pderiv 6 F)
         else if k = 2 then
          (if i = 1 ∨ i = 2 then aeval (A10Poly g i) (pderiv 1 F) else if i = 4 then aeval (A10Poly g i) (pderiv 2 F) else 0) +
            C (g 2) * aeval (A10Poly g i) (pderiv 6 F)
         else
          (if i = 1 ∨ i = 2 ∨ i = 3 then aeval (A10Poly g i) (pderiv 2 F) else 0) +
            C (g 3) * aeval (A10Poly g i) (pderiv 6 F)) := by
    rw [pderiv_aeval_A10Poly_n0c]
    have hp0 : pderiv 0 F = 0 := pderiv_eq_zero_of_degreeOf_eq_zero_n0c hF0
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    rw [Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
      simp [A10Mat, hg0, hp0]
  have hdeg0_pd (k : Fin 10) : (pderiv k P).degreeOf 0 = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt k 0 P).trans_eq hdeg0)
  have h16 : pderiv 1 (pderiv 6 P) = 0 := by
    have h := congrArg (fun Q ↦ pderiv 1 (pderiv 1 Q)) h32
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 1 (Or.inl rfl) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 1 (Or.inl rfl) hdeg0] at h
    simp only [↓reduceIte, true_or, Fin.reduceEq, or_self, zero_add, map_add, pderiv_mul, pderiv_C,
      zero_mul, hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 1 (Or.inl rfl) (hdeg0_pd 1),
      hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 1 (Or.inl rfl) (hdeg0_pd 6),
      hpd_e 2 (Or.inr (Or.inl rfl)) 1 (Or.inl rfl) (hdeg0_pd 6),
      hpd_self hMA 1, hpd_self hMA 6, map_zero, mul_zero, add_zero, pderiv_comm_s1b 6 1 P] at h
    have h2g : C (2 * g 1) * aeval (A10Poly g 3) (pderiv 1 (pderiv 6 P)) = 0 := by
      rw [map_mul, map_ofNat]; linear_combination h
    exact hA_inj 3 hinv3 (hcancel (mul_ne_zero two_ne_zero h1) h2g)
  have h43 : aeval (A10Poly g 4) P = C (c4 / c3) * aeval (A10Poly g 3) P := by
    have h0 : C c3 * aeval (A10Poly g 4) P = C c4 * aeval (A10Poly g 3) P := by rw [h42, h32]; ring
    have h1' := congrArg (C c3⁻¹ * ·) h0
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc3, map_one, one_mul, mul_comm c3⁻¹, ← div_eq_mul_inv] at h1'
    exact h1'
  have h26 : pderiv 2 (pderiv 6 P) = 0 := by
    have h := congrArg (fun Q ↦ pderiv 2 (pderiv 2 Q)) h43
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 2 (Or.inr (Or.inl rfl)) hdeg0,
      hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 2 (Or.inr (Or.inl rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, zero_add, map_add, pderiv_mul, pderiv_C,
      zero_mul, hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 2 (Or.inr (Or.inl rfl)) (hdeg0_pd 2),
      hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 2 (Or.inr (Or.inl rfl)) (hdeg0_pd 6),
      hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 2 (Or.inr (Or.inl rfl)) (hdeg0_pd 6),
      hpd_self hMA 2, hpd_self hMA 6, map_zero, mul_zero, add_zero, pderiv_comm_s1b 6 2 P] at h
    have h2g : C (2 * g 2) * aeval (A10Poly g 4) (pderiv 2 (pderiv 6 P)) = 0 := by
      rw [map_mul, map_ofNat]; linear_combination h
    exact hA_inj 4 hinv4 (hcancel (mul_ne_zero two_ne_zero h2) h2g)
  have h12_pd : pderiv 1 (pderiv 2 P) = 0 := by
    have h := congrArg (fun Q ↦ pderiv 2 (pderiv 3 Q)) h42
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 3 (Or.inr (Or.inr rfl)) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 3 (Or.inr (Or.inr rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, true_or, zero_add, map_add, pderiv_mul, pderiv_C,
      zero_mul, hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 2 (Or.inr (Or.inl rfl)) (hdeg0_pd 6),
      hpd_e 2 (Or.inr (Or.inl rfl)) 2 (Or.inr (Or.inl rfl)) (hdeg0_pd 2),
      hpd_e 2 (Or.inr (Or.inl rfl)) 2 (Or.inr (Or.inl rfl)) (hdeg0_pd 6),
      hpd_self hMA 6, h16, h26, pderiv_comm_s1b 6 2 P, map_zero, mul_zero, add_zero] at h
    exact hA_inj 2 hinv2 (hcancel hc4 h.symm)
  set P1 := pderiv 1 P
  set P2 := pderiv 2 P
  set P6 := pderiv 6 P
  set P0 := P - X 1 * P1 - X 2 * P2 - X 6 * P6
  have hP_decomp : P = P0 + X 6 * P6 + X 1 * P1 + X 2 * P2 := by dsimp only [P0]; ring
  have hMA_pd (k : Fin 10) : ∀ r : Fin 10, (pderiv k P).degreeOf r ≤ 1 := fun r ↦
    (pderiv_degreeOf_le_bt k r P).trans (hMA r)
  have hsupp_P1 : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P1.degreeOf k = 0 := by
    rintro k (rfl | rfl | rfl | rfl)
    · exact hdeg0_pd 1
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c (hpd_self hMA 1)
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by rw [pderiv_comm_s1b 2 1, h12_pd])
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by rw [pderiv_comm_s1b 6 1, h16])
  have hsupp_P2 : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P2.degreeOf k = 0 := by
    rintro k (rfl | rfl | rfl | rfl)
    · exact hdeg0_pd 2
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c h12_pd
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c (hpd_self hMA 2)
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by rw [pderiv_comm_s1b 6 2, h26])
  have hsupp_P6 : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P6.degreeOf k = 0 := by
    rintro k (rfl | rfl | rfl | rfl)
    · exact hdeg0_pd 6
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c h16
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c h26
    · exact degreeOf_eq_zero_of_pderiv_eq_zero_n0c (hpd_self hMA 6)
  have h1_P6 : aeval (A10Poly g 1) P6 = C c1 * aeval (A10Poly g 2) P6 := by
    have h := congrArg (pderiv 1) h12
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 1 (Or.inl rfl) 1 (Or.inl rfl) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 1 (Or.inl rfl) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, zero_add] at h
    exact sub_eq_zero.mp (hcancel h1 (by linear_combination h))
  have h1_P1 : aeval (A10Poly g 1) P1 = C c1 * aeval (A10Poly g 2) P1 := by
    have h := congrArg (pderiv 2) h12
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 1 (Or.inl rfl) 2 (Or.inr (Or.inl rfl)) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 2 (Or.inr (Or.inl rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, true_or] at h
    linear_combination h - C (g 2) * h1_P6
  have h1_P2 : aeval (A10Poly g 1) P2 = C c1 * aeval (A10Poly g 2) P2 := by
    have h := congrArg (pderiv 3) h12
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 1 (Or.inl rfl) 3 (Or.inr (Or.inr rfl)) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 3 (Or.inr (Or.inr rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, true_or] at h
    linear_combination h - C (g 3) * h1_P6
  have h3_P6 : C (g 2) * aeval (A10Poly g 3) P6 =
      C c3 * (aeval (A10Poly g 2) P1 + C (g 2) * aeval (A10Poly g 2) P6) := by
    have h := congrArg (pderiv 2) h32
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 2 (Or.inr (Or.inl rfl)) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 2 (Or.inr (Or.inl rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, zero_add] at h
    exact h
  have h3_P1 : aeval (A10Poly g 3) P1 = C (-(g 1 / g 2) * c3) * aeval (A10Poly g 2) P1 := by
    have h := congrArg (pderiv 1) h32
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 1 (Or.inl rfl) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 1 (Or.inl rfl) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, true_or, zero_add] at h
    refine sub_eq_zero.mp (hcancel h2 ?_)
    have hm : (C (g 2) : MvPolynomial (Fin 10) K) * C (-(g 1 / g 2) * c3) = C (-(g 1 * c3)) := by
      rw [← map_mul]; congr 1; field_simp [h2]
    rw [mul_sub, ← mul_assoc, hm, map_neg, map_mul]
    linear_combination C (g 2) * h - C (g 1) * h3_P6
  have h3_P2 : aeval (A10Poly g 3) P2 =
      C c3 * aeval (A10Poly g 2) P2 - C ((g 3 / g 2) * c3) * aeval (A10Poly g 2) P1 := by
    have h := congrArg (pderiv 3) h32
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 3 (Or.inr (Or.inr (Or.inl rfl))) 3 (Or.inr (Or.inr rfl)) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 3 (Or.inr (Or.inr rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, true_or] at h
    refine sub_eq_zero.mp (hcancel h2 ?_)
    have hm : (C (g 2) : MvPolynomial (Fin 10) K) * C ((g 3 / g 2) * c3) = C (g 3 * c3) := by
      rw [← map_mul]; congr 1; field_simp [h2]
    rw [mul_sub, mul_sub]; simp_rw [← mul_assoc]; rw [hm, map_mul]
    linear_combination C (g 2) * h - C (g 3) * h3_P6
  have h4_P6 : C (g 3) * aeval (A10Poly g 4) P6 =
      C c4 * (aeval (A10Poly g 2) P2 + C (g 3) * aeval (A10Poly g 2) P6) := by
    have h := congrArg (pderiv 3) h42
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 3 (Or.inr (Or.inr rfl)) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 3 (Or.inr (Or.inr rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, zero_add] at h
    exact h
  have h4_P1 : aeval (A10Poly g 4) P1 = C (-(g 1 / g 3) * c4) * aeval (A10Poly g 2) P2 := by
    have h := congrArg (pderiv 1) h42
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 1 (Or.inl rfl) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 1 (Or.inl rfl) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, zero_add] at h
    refine sub_eq_zero.mp (hcancel h3 ?_)
    have hm : (C (g 3) : MvPolynomial (Fin 10) K) * C (-(g 1 / g 3) * c4) = C (-(g 1 * c4)) := by
      rw [← map_mul]; congr 1; field_simp [h3]
    rw [mul_sub, ← mul_assoc, hm, map_neg, map_mul]
    linear_combination C (g 3) * h - C (g 1) * h4_P6
  have h4_P2 : aeval (A10Poly g 4) P2 =
      C c4 * aeval (A10Poly g 2) P1 - C ((g 2 / g 3) * c4) * aeval (A10Poly g 2) P2 := by
    have h := congrArg (pderiv 2) h42
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add,
      hpd_e 4 (Or.inr (Or.inr (Or.inr rfl))) 2 (Or.inr (Or.inl rfl)) hdeg0,
      hpd_e 2 (Or.inr (Or.inl rfl)) 2 (Or.inr (Or.inl rfl)) hdeg0] at h
    simp only [↓reduceIte, Fin.reduceEq, or_self, or_true, true_or] at h
    refine sub_eq_zero.mp (hcancel h3 ?_)
    have hm : (C (g 3) : MvPolynomial (Fin 10) K) * C ((g 2 / g 3) * c4) = C (g 2 * c4) := by
      rw [← map_mul]; congr 1; field_simp [h3]
    rw [mul_sub, mul_sub]; simp_rw [← mul_assoc]; rw [hm, map_mul]
    linear_combination C (g 3) * h - C (g 2) * h4_P6
  have hP12_zero : P1 = 0 ∧ P2 = 0 := by
    suffices hP1_0 : P1 = 0 by
      refine ⟨hP1_0, ?_⟩
      have h0 := h4_P1; rw [hP1_0, map_zero] at h0
      exact hA_inj 2 hinv2 (hcancel (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero h1 h3)) hc4) h0.symm)
    by_contra hP1_ne
    have hd_pos : 1 ≤ d := by
      by_contra hlt
      have hd0 : d = 0 := by omega
      rw [hd0] at hPhom
      have hP_C : P = C (P.coeff 0) := by
        ext s; rw [coeff_C]; by_cases hs : s = 0
        · subst hs; simp
        · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
          have hsd := isHomog_sum_eq_n0c hPhom hne
          obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
          have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
          have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
      exact hP1_ne (by dsimp only [P1]; rw [hP_C, pderiv_C])
    set d1 : ℕ := d - 1
    have hP1_hom : P1.IsHomogeneous d1 := isHomogeneous_pderiv_n0c (1 : Fin 10) hPhom
    have hP2_hom : P2.IsHomogeneous d1 := isHomogeneous_pderiv_n0c (2 : Fin 10) hPhom
    have hP6_hom : P6.IsHomogeneous d1 := isHomogeneous_pderiv_n0c (6 : Fin 10) hPhom
    set Q1 := aeval (A10Poly g 2) P1
    set Q2 := aeval (A10Poly g 2) P2
    set Q6 := aeval (A10Poly g 2) P6
    have hQ1_ne : Q1 ≠ 0 := fun h0 ↦ hP1_ne (hA_inj 2 hinv2 h0)
    have hspan_in (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (r : MvPolynomial (Fin 10) K)
        (hr : r = P1 ∨ r = P2) :
        ∃ a b : K, aeval (A10Poly g i) r = C a * Q1 + C b * Q2 := by
      rcases hr with rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨c1, 0, by rw [h1_P1, map_zero, zero_mul, add_zero]⟩
      · exact ⟨1, 0, by simp [Q1]⟩
      · exact ⟨-(g 1 / g 2) * c3, 0, by rw [h3_P1, map_zero, zero_mul, add_zero]⟩
      · exact ⟨0, -(g 1 / g 3) * c4, by rw [h4_P1, map_zero, zero_mul, zero_add]⟩
      · exact ⟨0, c1, by rw [h1_P2, map_zero, zero_mul, zero_add]⟩
      · exact ⟨0, 1, by simp [Q2]⟩
      · exact ⟨-((g 3 / g 2) * c3), c3, by rw [h3_P2, map_neg]; ring⟩
      · exact ⟨c4, -((g 2 / g 3) * c4), by rw [h4_P2, map_neg]; ring⟩
    have hQ_from_j (j : Fin 5) (hj : j = 2 ∨ j = 3 ∨ j = 4) :
        (∃ a b : K, Q1 = C a * aeval (A10Poly g j) P1 + C b * aeval (A10Poly g j) P2) ∧
        (∃ a b : K, Q2 = C a * aeval (A10Poly g j) P1 + C b * aeval (A10Poly g j) P2) := by
      rcases hj with rfl | rfl | rfl
      · exact ⟨⟨1, 0, by simp [Q1]⟩, ⟨0, 1, by simp [Q2]⟩⟩
      · refine ⟨⟨-(g 2 / (g 1 * c3)), 0, ?_⟩, ⟨-(g 3 / (g 1 * c3)), c3⁻¹, ?_⟩⟩
        · rw [h3_P1, map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul]
          rw [show -(g 2 / (g 1 * c3)) * (-(g 1 / g 2) * c3) = 1 by field_simp [h1, h2, hc3], map_one, one_mul]
        · rw [h3_P1, h3_P2, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
          rw [show -(g 3 / (g 1 * c3)) * (-(g 1 / g 2) * c3) = g 3 / g 2 by field_simp [h1, h2, hc3],
            show c3⁻¹ * c3 = 1 by field_simp [hc3],
            show c3⁻¹ * ((g 3 / g 2) * c3) = g 3 / g 2 by field_simp [h2, hc3], map_one, one_mul]
          ring
      · refine ⟨⟨-(g 2 / (g 1 * c4)), c4⁻¹, ?_⟩, ⟨-(g 3 / (g 1 * c4)), 0, ?_⟩⟩
        · rw [h4_P1, h4_P2, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
          rw [show -(g 2 / (g 1 * c4)) * (-(g 1 / g 3) * c4) = g 2 / g 3 by field_simp [h1, h3, hc4],
            show c4⁻¹ * c4 = 1 by field_simp [hc4],
            show c4⁻¹ * ((g 2 / g 3) * c4) = g 2 / g 3 by field_simp [h3, hc4], map_one, one_mul]
          ring
        · rw [h4_P1, map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul]
          rw [show -(g 3 / (g 1 * c4)) * (-(g 1 / g 3) * c4) = 1 by field_simp [h1, h3, hc4], map_one, one_mul]
    have hTMA_r {r : MvPolynomial (Fin 10) K} (hr : r = P1 ∨ r = P2) :
        ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
        ∀ j : Fin 5, j = 2 ∨ j = 3 ∨ j = 4 →
        ∀ k : Fin 10, (aeval (T10Poly g i j) r).degreeOf k ≤ 1 := by
      intro i hi j hj k
      have hj_inv : A10FaceInv g j := by rcases hj with rfl | rfl | rfl <;> assumption
      obtain ⟨u, v, huv⟩ := hspan_in i hi r hr
      obtain ⟨⟨a1, b1, h1'⟩, ⟨a2, b2, h2'⟩⟩ := hQ_from_j j hj
      rw [aeval_T10Poly_eq_of_face, huv, h1', h2']
      simp only [map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        aeval_A10InvPoly_A10Poly_of_face hj_inv]
      refine (degreeOf_add_le k _ _).trans (max_le ?_ ?_) <;>
        exact (degreeOf_mul_le k _ _).trans (by
          rw [degreeOf_C, zero_add]
          exact (degreeOf_add_le k _ _).trans (max_le
            ((degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_pd 1 k))
            ((degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_pd 2 k))))
    obtain ⟨h1_78, h1_79, h1_89⟩ :=
      pderiv_w3_w3_eq_zero_n0_n0c hg0 h1 h2 h3 (hMA_pd 1) hsupp_P1 (hTMA_r (Or.inl rfl))
    obtain ⟨h2_78, h2_79, h2_89⟩ :=
      pderiv_w3_w3_eq_zero_n0_n0c hg0 h1 h2 h3 (hMA_pd 2) hsupp_P2 (hTMA_r (Or.inr rfl))
    have hQ1_supp (a : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) : Q1.degreeOf a = 0 := by
      refine degreeOf_eq_zero_of_pderiv_eq_zero_n0c ?_
      rw [pderiv_aeval_A10Poly_n0c]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 6
      · rw [pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hsupp_P1 b hb), map_zero, mul_zero]
      · have hb' : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by fin_cases b <;> simp at hb ⊢
        have h0 : A10Mat g 2 (Pi.single a 1) b = 0 := by
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [A10Mat, hg0]
        rw [h0, map_zero, zero_mul]
    have hQ1_on (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
        ∃ F : MvPolynomial (Fin 10) K, Q1 = aeval (A10Poly g i) F ∧
          (∀ k, F.degreeOf k ≤ 1) ∧
          pderiv 7 (pderiv 8 F) = 0 ∧ pderiv 7 (pderiv 9 F) = 0 ∧ pderiv 8 (pderiv 9 F) = 0 := by
      rcases hi with rfl | rfl | rfl | rfl
      · refine ⟨C c1⁻¹ * P1, by rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, h1_P1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul],
          fun k ↦ (degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_pd 1 k),
          by simp only [P1, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_78, mul_zero],
          by simp only [P1, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_79, mul_zero],
          by simp only [P1, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_89, mul_zero]⟩
      · exact ⟨P1, rfl, hMA_pd 1, h1_78, h1_79, h1_89⟩
      · obtain ⟨a, b, hab⟩ := (hQ_from_j 3 (Or.inr (Or.inl rfl))).1
        refine ⟨C a * P1 + C b * P2, by simp [hab],
          fun k ↦ (degreeOf_add_le k _ _).trans (max_le
            ((degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_pd 1 k))
            ((degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_pd 2 k))),
          by simp only [P1, P2, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_78, h2_78, mul_zero, add_zero],
          by simp only [P1, P2, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_79, h2_79, mul_zero, add_zero],
          by simp only [P1, P2, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_89, h2_89, mul_zero, add_zero]⟩
      · obtain ⟨a, b, hab⟩ := (hQ_from_j 4 (Or.inr (Or.inr rfl))).1
        refine ⟨C a * P1 + C b * P2, by simp [hab],
          fun k ↦ (degreeOf_add_le k _ _).trans (max_le
            ((degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_pd 1 k))
            ((degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_pd 2 k))),
          by simp only [P1, P2, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_78, h2_78, mul_zero, add_zero],
          by simp only [P1, P2, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_79, h2_79, mul_zero, add_zero],
          by simp only [P1, P2, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, h1_89, h2_89, mul_zero, add_zero]⟩
    have hstar_k4 (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (a : Fin 10)
        (ha : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) (hai : edgeV a i = false) :
        ∃ (r : Fin 10) (coef : K), (r = 7 ∨ r = 8 ∨ r = 9) ∧
          ∀ F : MvPolynomial (Fin 10) K,
            pderiv a (aeval (A10Poly g i) F) = C coef * aeval (A10Poly g i) (pderiv r F) := by
      rcases hi with rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [edgeV] at hai
      · exact ⟨7, g 1, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 4 F⟩
      · exact ⟨8, g 1, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 5 F⟩
      · exact ⟨9, g 1, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 6 F⟩
      · exact ⟨7, g 1, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 4 F⟩
      · exact ⟨8, g 2, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 7 F⟩
      · exact ⟨9, g 2, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 8 F⟩
      · exact ⟨7, g 2, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 5 F⟩
      · exact ⟨8, g 2, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 7 F⟩
      · exact ⟨9, g 3, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeU g 9 F⟩
      · exact ⟨7, g 3, Or.inl rfl, fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 6 F⟩
      · exact ⟨8, g 3, Or.inr (Or.inl rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 8 F⟩
      · exact ⟨9, g 3, Or.inr (Or.inr rfl), fun F ↦ by simpa [edgeU, edgeVPred] using pderiv_aeval_A10Poly_edgeV g 9 F⟩
    have hQ1_MA (a : Fin 10) : Q1.degreeOf a ≤ 1 := by
      by_cases ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3
      · rw [hQ1_supp a ha]; omega
      · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by fin_cases a <;> simp at ha ⊢
        have hex : ∃ i : Fin 5, (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) ∧ edgeV a i = false := by
          rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, Or.inl rfl, rfl⟩
          · exact ⟨1, Or.inl rfl, rfl⟩
          · exact ⟨1, Or.inl rfl, rfl⟩
          · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        obtain ⟨i, hi, hai⟩ := hex
        obtain ⟨F, hQF, hFMA, _, _, _⟩ := hQ1_on i hi
        obtain ⟨r, coef, _, hst⟩ := hstar_k4 i hi a ha' hai
        refine degreeOf_le_one_of_pderiv_pderiv_zero_n0c ?_
        rw [hQF, hst F, pderiv_mul, pderiv_C, zero_mul, zero_add, hst (pderiv r F), hpd_self hFMA r,
          map_zero, mul_zero, mul_zero]
    have hQ1_adj {a b : Fin 10} (hab : a ≠ b) {i : Fin 5}
        (hai : edgeV a i = false) (hbi : edgeV b i = false) :
        pderiv a (pderiv b Q1) = 0 := by
      by_cases ha0 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3
      · rw [pderiv_comm_s1b a b, pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hQ1_supp a ha0), map_zero]
      · by_cases hb0 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3
        · rw [pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hQ1_supp b hb0), map_zero]
        · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by fin_cases a <;> simp at ha0 ⊢
          have hb' : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by fin_cases b <;> simp at hb0 ⊢
          have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
            fin_cases i
            · exfalso; rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [edgeV] at hai
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          obtain ⟨F, hQF, hFMA, h78, h79, h89⟩ := hQ1_on i hi
          obtain ⟨ra, ca, hra, hsta⟩ := hstar_k4 i hi a ha' hai
          obtain ⟨rb, cb, hrb, hstb⟩ := hstar_k4 i hi b hb' hbi
          rw [hQF, hstb F, pderiv_mul, pderiv_C, zero_mul, zero_add, hsta (pderiv rb F)]
          have h0 : pderiv ra (pderiv rb F) = 0 := by
            rcases hra with rfl | rfl | rfl <;> rcases hrb with rfl | rfl | rfl
            · exact hpd_self hFMA 7
            · exact h78
            · exact h79
            · rw [pderiv_comm_s1b 8 7]; exact h78
            · exact hpd_self hFMA 8
            · exact h89
            · rw [pderiv_comm_s1b 9 7]; exact h79
            · rw [pderiv_comm_s1b 9 8]; exact h89
            · exact hpd_self hFMA 9
          rw [h0, map_zero, mul_zero, mul_zero]
    have hQ1_hom : Q1.IsHomogeneous d1 := aeval_linPoly10_isHomogeneous_n0c (A10Mat g 2) hP1_hom
    have hQ1_mon (m : Fin 10 →₀ ℕ) (hm : m ∈ Q1.support) :
        (∀ a ∈ m.support, m a = 1) ∧
        (m.support.card = d1) ∧
        (d1 ≤ 2) ∧
        (d1 = 2 → m = Finsupp.single 4 1 + Finsupp.single 9 1 ∨
                  m = Finsupp.single 5 1 + Finsupp.single 8 1 ∨
                  m = Finsupp.single 6 1 + Finsupp.single 7 1) := by
      have hma (a : Fin 10) : m a ≤ 1 := (monomial_le_degreeOf a hm).trans (hQ1_MA a)
      have h1_eq (a : Fin 10) (ha : a ∈ m.support) : m a = 1 := by
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
        have := hma a; omega
      have hcard : m.support.card = d1 := by
        have hsum := isHomog_sum_eq_n0c hQ1_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.sum] at hsum
        rw [Finset.sum_congr rfl (fun a ha ↦ h1_eq a ha), Finset.sum_const, smul_eq_mul, mul_one] at hsum
        exact hsum
      have hsub : ∀ a ∈ m.support, a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := fun a ha ↦ by
        by_contra hnot
        have h03 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp at hnot ⊢
        have hle := monomial_le_degreeOf a hm
        rw [hQ1_supp a h03] at hle
        exact Finsupp.mem_support_iff.mp ha (by omega)
      have hdisj : ∀ a ∈ m.support, ∀ b ∈ m.support, a ≠ b →
          ∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false) := by
        intro a ha b hb hab i ⟨hai, hbi⟩
        have h0 := congrArg (fun F : MvPolynomial (Fin 10) K ↦ F.coeff (m - Finsupp.single a (1 : ℕ) - Finsupp.single b (1 : ℕ)))
          (hQ1_adj hab hai hbi)
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at h0
        have ha1 := h1_eq a ha; have hb1 := h1_eq b hb
        have hadd : m - Finsupp.single a (1 : ℕ) - Finsupp.single b (1 : ℕ) + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) = m := by
          ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hka : a = k
          · subst hka; simp only [ite_true, Ne.symm hab, ite_false, ha1]; omega
          · by_cases hkb : b = k
            · subst hkb; simp only [ite_true, hka, ite_false, hb1]; omega
            · simp only [hka, hkb, ite_false]; omega
        have hca : (m - Finsupp.single a (1 : ℕ) - Finsupp.single b (1 : ℕ)) a = 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true, Ne.symm hab, ite_false]; omega
        have hcb : (m - Finsupp.single a (1 : ℕ) - Finsupp.single b (1 : ℕ) + Finsupp.single a (1 : ℕ)) b = 0 := by
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ite_true, hab, ite_false]; omega
        rw [hadd, hcb, hca] at h0; simp at h0
        exact MvPolynomial.mem_support_iff.mp hm h0
      obtain ⟨hle2, h2eq⟩ := k4_matching_classify_n0c m.support hsub hdisj
      refine ⟨h1_eq, hcard, hcard ▸ hle2, fun hd2 ↦ ?_⟩
      have hmeq (u v : Fin 10) (huv : u ≠ v) (hs : m.support = {u, v}) :
          m = Finsupp.single u 1 + Finsupp.single v 1 := by
        ext k; simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hku : k = u
        · subst hku; rw [ite_eq_left rfl, ite_eq_right huv.symm, add_zero]; exact h1_eq k (by rw [hs]; simp)
        · by_cases hkv : k = v
          · subst hkv; rw [ite_eq_right huv, ite_eq_left rfl, zero_add]; exact h1_eq k (by rw [hs]; simp)
          · have hnot : k ∉ m.support := by rw [hs]; simp [hku, hkv]
            rw [Finsupp.notMem_support_iff.mp hnot, ite_eq_right (Ne.symm hku), ite_eq_right (Ne.symm hkv), add_zero]
      rcases h2eq (hcard.trans hd2) with hs | hs | hs
      · exact Or.inl (hmeq 4 9 (by decide) hs)
      · exact Or.inr (Or.inl (hmeq 5 8 (by decide) hs))
      · exact Or.inr (Or.inr (hmeq 6 7 (by decide) hs))
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ1_ne
    have hd1_le2 : d1 ≤ 2 := (hQ1_mon m₀ hm₀).2.2.1
    have hev_act (i : Fin 5) (Q : MvPolynomial (Fin 10) K) (x : Fin 10 → K) :
        eval x (aeval (A10Poly g i) (aeval (A10InvPoly g 2) Q)) =
          eval (A10MatInv g 2 (A10Mat g i x)) Q := by
      rw [eval_aeval_A10Poly, eval_aeval_n0c]
      refine congrArg (fun f ↦ eval f Q) (funext fun k ↦ ?_)
      unfold A10InvPoly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
      have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
      rw [Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      fin_cases k <;> dsimp [A10MatInv, e10] <;> ring
    have hP1_from_Q1 : P1 = aeval (A10InvPoly g 2) Q1 := (aeval_A10InvPoly_A10Poly_of_face hinv2 P1).symm
    have hP2_from_Q2 : P2 = aeval (A10InvPoly g 2) Q2 := (aeval_A10InvPoly_A10Poly_of_face hinv2 P2).symm
    have hP6_from_Q6 : P6 = aeval (A10InvPoly g 2) Q6 := (aeval_A10InvPoly_A10Poly_of_face hinv2 P6).symm
    rcases (show d1 = 0 ∨ d1 = 1 ∨ d1 = 2 by omega) with hd0 | hd1 | hd2
    · have hC_of {F : MvPolynomial (Fin 10) K} (hF : F.IsHomogeneous 0) : F = C (F.coeff 0) := by
        ext s; rw [coeff_C]; by_cases hs : s = 0
        · subst hs; simp
        · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
          have hsd := isHomog_sum_eq_n0c hF hne
          obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
          have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
          have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
      set β := P1.coeff 0; set γ := P2.coeff 0; set α := P6.coeff 0
      have hP1C : P1 = C β := hC_of (hd0 ▸ hP1_hom)
      have hP2C : P2 = C γ := hC_of (hd0 ▸ hP2_hom)
      have hP6C : P6 = C α := hC_of (hd0 ▸ hP6_hom)
      have hQ1C : Q1 = C β := by dsimp only [Q1]; rw [hP1C, aeval_C, MvPolynomial.algebraMap_eq]
      have hQ2C : Q2 = C γ := by dsimp only [Q2]; rw [hP2C, aeval_C, MvPolynomial.algebraMap_eq]
      have hQ6C : Q6 = C α := by dsimp only [Q6]; rw [hP6C, aeval_C, MvPolynomial.algebraMap_eq]
      have hβ_ne : β ≠ 0 := fun h0 ↦ hP1_ne (by rw [hP1C, h0, map_zero])
      have e36 : g 2 * α = c3 * (β + g 2 * α) := by
        have h := congrArg (eval 0) h3_P6; rw [hP6C, hQ1C, hQ6C] at h; simpa using h
      have e32 : γ = c3 * γ - (g 3 / g 2) * c3 * β := by
        have h := congrArg (eval 0) h3_P2; rw [hP2C, hQ1C, hQ2C] at h; simpa using h
      have e46 : g 3 * α = c4 * (γ + g 3 * α) := by
        have h := congrArg (eval 0) h4_P6; rw [hP6C, hQ2C, hQ6C] at h; simpa using h
      have e41 : β = -(g 1 / g 3) * c4 * γ := by
        have h := congrArg (eval 0) h4_P1; rw [hP1C, hQ2C] at h; simpa using h
      by_cases hc3_1 : c3 = 1
      · rw [hc3_1, one_mul] at e36; exact hβ_ne (by linear_combination -e36)
      · have hga : (1 - c3) * g 2 * (g 3 * α + γ) = 0 := by
          field_simp [h2] at e32; linear_combination g 3 * e36 + e32
        have hga0 : g 3 * α + γ = 0 :=
          (mul_eq_zero.mp hga).resolve_left (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hc3_1)) h2)
        rw [add_comm γ (g 3 * α), hga0, mul_zero] at e46
        have hγ0 : γ = 0 := by linear_combination hga0 - e46
        rw [hγ0, mul_zero] at e41; exact hβ_ne e41
    · have hQ_lin {F : MvPolynomial (Fin 10) K} (hFh : F.IsHomogeneous 1)
          (hFs : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → F.degreeOf k = 0) :
          aeval (A10Poly g 2) F = ∑ k ∈ ({4, 5, 6, 7, 8, 9} : Finset (Fin 10)),
            C ((aeval (A10Poly g 2) F).coeff (Finsupp.single k 1)) * X k := by
        set Q := aeval (A10Poly g 2) F
        have hQh : Q.IsHomogeneous 1 := aeval_linPoly10_isHomogeneous_n0c (A10Mat g 2) hFh
        have hQs (a : Fin 10) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) : Q.degreeOf a = 0 := by
          refine degreeOf_eq_zero_of_pderiv_eq_zero_n0c ?_
          rw [pderiv_aeval_A10Poly_n0c]; refine Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 6
          · rw [pderiv_eq_zero_of_degreeOf_eq_zero_n0c (hFs b hb), map_zero, mul_zero]
          · have hb' : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by fin_cases b <;> simp at hb ⊢
            have h0 : A10Mat g 2 (Pi.single a 1) b = 0 := by
              rcases ha with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [A10Mat, hg0]
            rw [h0, map_zero, zero_mul]
        ext s; rw [MvPolynomial.coeff_sum]
        by_cases hs : s.sum (fun _ e ↦ e) = 1
        · obtain ⟨k, rfl⟩ : ∃ k : Fin 10, s = Finsupp.single k 1 := by
            have hsne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs
            obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hsne
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
            have hle : s k ≤ 1 := by
              rw [← hs, Finsupp.sum]; exact Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk
            refine ⟨k, Finsupp.ext fun j ↦ ?_⟩
            by_cases hjk : j = k
            · subst hjk; simp; omega
            · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hjk)]
              by_contra hne
              have hjs := Finsupp.mem_support_iff.mpr hne
              have hsub : ({k, j} : Finset (Fin 10)) ⊆ s.support := by
                intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
                · exact hk
                · rw [Finset.mem_singleton.mp hy]; exact hjs
              have h2' := Finset.sum_le_sum_of_subset (f := fun y ↦ s y) hsub
              rw [Finset.sum_pair (Ne.symm hjk)] at h2'
              have : ∑ y ∈ s.support, s y = s.sum (fun _ e ↦ e) := rfl; omega
          by_cases hk : k ∈ ({4, 5, 6, 7, 8, 9} : Finset (Fin 10))
          · rw [Finset.sum_eq_single k]
            · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            · intro j _ hjk; simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hjk]
            · intro h; exact absurd hk h
          · have h03 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp at hk ⊢
            have hq0 : Q.coeff (Finsupp.single k 1) = 0 := by
              by_contra hne
              have hle := monomial_le_degreeOf k (MvPolynomial.mem_support_iff.mpr hne)
              rw [hQs k h03, Finsupp.single_eq_same] at hle; omega
            rw [hq0]; symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjk : j ≠ k := fun heq ↦ hk (heq ▸ hj)
            simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hjk]
        · have hq0 : Q.coeff s = 0 := by
            by_contra hne; exact hs (isHomog_sum_eq_n0c hQh hne)
          rw [hq0]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : Finsupp.single j 1 ≠ s := fun heq ↦ hs (by rw [← heq]; simp)
          simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
      let u (k : Fin 10) : K := Q1.coeff (Finsupp.single k 1)
      let v (k : Fin 10) : K := Q2.coeff (Finsupp.single k 1)
      let w (k : Fin 10) : K := Q6.coeff (Finsupp.single k 1)
      have hQ1_eq : Q1 = C (u 4) * X 4 + C (u 5) * X 5 + C (u 6) * X 6 + C (u 7) * X 7 + C (u 8) * X 8 + C (u 9) * X 9 := by
        have h := hQ_lin (hd1 ▸ hP1_hom) hsupp_P1
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at h
        dsimp only [Q1, u]; linear_combination h
      have hQ2_eq : Q2 = C (v 4) * X 4 + C (v 5) * X 5 + C (v 6) * X 6 + C (v 7) * X 7 + C (v 8) * X 8 + C (v 9) * X 9 := by
        have h := hQ_lin (hd1 ▸ hP2_hom) hsupp_P2
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at h
        dsimp only [Q2, v]; linear_combination h
      have hQ6_eq : Q6 = C (w 4) * X 4 + C (w 5) * X 5 + C (w 6) * X 6 + C (w 7) * X 7 + C (w 8) * X 8 + C (w 9) * X 9 := by
        have h := hQ_lin (hd1 ▸ hP6_hom) hsupp_P6
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at h
        dsimp only [Q6, w]; linear_combination h
      have h1_u (k : Fin 10) : eval (A10MatInv g 2 (A10Mat g 1 (e10 k))) Q1 = c1 * eval (e10 k) Q1 := by
        have h := congrArg (eval (e10 k)) h1_P1; rw [hP1_from_Q1, hev_act] at h; simpa [Q1] using h
      have h1_v (k : Fin 10) : eval (A10MatInv g 2 (A10Mat g 1 (e10 k))) Q2 = c1 * eval (e10 k) Q2 := by
        have h := congrArg (eval (e10 k)) h1_P2; rw [hP2_from_Q2, hev_act] at h; simpa [Q2] using h
      have h1_w (k : Fin 10) : eval (A10MatInv g 2 (A10Mat g 1 (e10 k))) Q6 = c1 * eval (e10 k) Q6 := by
        have h := congrArg (eval (e10 k)) h1_P6; rw [hP6_from_Q6, hev_act] at h; simpa [Q6] using h
      have h3_u (k : Fin 10) : eval (A10MatInv g 2 (A10Mat g 3 (e10 k))) Q1 = -(g 1 / g 2) * c3 * eval (e10 k) Q1 := by
        have h := congrArg (eval (e10 k)) h3_P1; rw [hP1_from_Q1, hev_act] at h; simpa [Q1] using h
      have h3_v (k : Fin 10) : eval (A10MatInv g 2 (A10Mat g 3 (e10 k))) Q2 =
          c3 * eval (e10 k) Q2 - (g 3 / g 2) * c3 * eval (e10 k) Q1 := by
        have h := congrArg (eval (e10 k)) h3_P2; rw [hP2_from_Q2, hev_act] at h; simpa [Q1, Q2] using h
      have h3_w (k : Fin 10) : g 2 * eval (A10MatInv g 2 (A10Mat g 3 (e10 k))) Q6 =
          c3 * (eval (e10 k) Q1 + g 2 * eval (e10 k) Q6) := by
        have h := congrArg (eval (e10 k)) h3_P6
        simp only [map_mul, map_add, eval_C] at h
        rw [hP6_from_Q6, hev_act] at h; simpa [Q1, Q6] using h
      have h4_u (k : Fin 10) : eval (A10MatInv g 2 (A10Mat g 4 (e10 k))) Q1 = -(g 1 / g 3) * c4 * eval (e10 k) Q2 := by
        have h := congrArg (eval (e10 k)) h4_P1; rw [hP1_from_Q1, hev_act] at h; simpa [Q2] using h
      have h4_v (k : Fin 10) : eval (A10MatInv g 2 (A10Mat g 4 (e10 k))) Q2 =
          c4 * eval (e10 k) Q1 - (g 2 / g 3) * c4 * eval (e10 k) Q2 := by
        have h := congrArg (eval (e10 k)) h4_P2; rw [hP2_from_Q2, hev_act] at h; simpa [Q1, Q2] using h
      have h4_w (k : Fin 10) : g 3 * eval (A10MatInv g 2 (A10Mat g 4 (e10 k))) Q6 =
          c4 * (eval (e10 k) Q2 + g 3 * eval (e10 k) Q6) := by
        have h := congrArg (eval (e10 k)) h4_P6
        simp only [map_mul, map_add, eval_C] at h
        rw [hP6_from_Q6, hev_act] at h; simpa [Q2, Q6] using h
      have hu1_4 := h1_u 4; have hu1_5 := h1_u 5; have hu1_6 := h1_u 6
      have hu1_7 := h1_u 7; have hu1_8 := h1_u 8; have hu1_9 := h1_u 9
      simp [hQ1_eq, A10Mat, A10MatInv, e10, hg0, mul_inv_cancel₀ h1, inv_mul_cancel₀ h1,
        mul_inv_cancel₀ h2, inv_mul_cancel₀ h2] at hu1_4 hu1_5 hu1_6 hu1_7 hu1_8 hu1_9
      have hc1_cases : c1 = 1 ∨ c1 = -(g 1 / g 2) := by
        by_contra hnot; push Not at hnot
        have hu4 : u 4 = 0 := (mul_eq_zero.mp (by field_simp [h1] at hu1_4; linear_combination -hu1_4)).resolve_left (sub_ne_zero.mpr hnot.1)
        have hu9 : u 9 = 0 := (mul_eq_zero.mp (by field_simp [h1] at hu1_9; linear_combination -hu1_9)).resolve_left (sub_ne_zero.mpr hnot.1)
        have hfac : g 2 * (1 - c1) * (g 1 + c1 * g 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero h2 (sub_ne_zero.mpr (Ne.symm hnot.1)))
            (fun h0 ↦ hnot.2 (by field_simp [h2]; linear_combination h0))
        have hu5 : u 5 = 0 := by
          field_simp [h2] at hu1_5 hu1_7
          have h0 : g 2 * (1 - c1) * (g 1 + c1 * g 2) * u 5 = 0 := by
            linear_combination g 1 * hu1_7 + (c1 * g 2 - g 2 + g 1) * hu1_5
          exact (mul_eq_zero.mp h0).resolve_left hfac
        have hu7 : u 7 = 0 := by
          field_simp [h2] at hu1_5; rw [hu5] at hu1_5
          exact (mul_eq_zero.mp (by linear_combination hu1_5)).resolve_left h1
        have hu6 : u 6 = 0 := by
          field_simp [h2] at hu1_6 hu1_8
          have h0 : g 2 * (1 - c1) * (g 1 + c1 * g 2) * u 6 = 0 := by
            linear_combination g 1 * hu1_8 + (c1 * g 2 - g 2 + g 1) * hu1_6
          exact (mul_eq_zero.mp h0).resolve_left hfac
        have hu8 : u 8 = 0 := by
          field_simp [h2] at hu1_6; rw [hu6] at hu1_6
          exact (mul_eq_zero.mp (by linear_combination hu1_6)).resolve_left h1
        exact hQ1_ne (by rw [hQ1_eq, hu4, hu5, hu6, hu7, hu8, hu9]; simp)
      by_cases hc1_eq : c1 = 1
      · rw [hc1_eq] at hu1_5 hu1_6
        have hu57 : g 2 * u 5 = g 1 * u 7 := by field_simp [h2] at hu1_5; linear_combination -hu1_5
        have hu68 : g 2 * u 6 = g 1 * u 8 := by field_simp [h2] at hu1_6; linear_combination -hu1_6
        set l3 : K := -(g 1 / g 2) * c3
        have hu3_5 := h3_u 5; have hu3_6 := h3_u 6; have hu3_7 := h3_u 7; have hu3_8 := h3_u 8; have hu3_9 := h3_u 9
        simp [hQ1_eq, A10Mat, A10MatInv, e10, hg0, mul_inv_cancel₀ h1, inv_mul_cancel₀ h1,
          mul_inv_cancel₀ h2, inv_mul_cancel₀ h2] at hu3_5 hu3_6 hu3_7 hu3_8 hu3_9
        have hl3_1 : l3 = 1 := by
          by_contra hne
          have hu6 : u 6 = 0 := (mul_eq_zero.mp (by field_simp [h2] at hu3_6; linear_combination -hu3_6)).resolve_left (sub_ne_zero.mpr hne)
          have hu7 : u 7 = 0 := (mul_eq_zero.mp (by field_simp [h2] at hu3_7; linear_combination -hu3_7)).resolve_left (sub_ne_zero.mpr hne)
          have hu5 : u 5 = 0 := (mul_eq_zero.mp (by rw [hu7, mul_zero] at hu57; exact hu57)).resolve_left h2
          have hu8 : u 8 = 0 := (mul_eq_zero.mp (by rw [hu6, mul_zero] at hu68; exact hu68.symm)).resolve_left h1
          have hu4 : u 4 = 0 := by
            rw [hu5] at hu3_5; field_simp [h1] at hu3_5
            exact (mul_eq_zero.mp (by linear_combination hu3_5)).resolve_left h2
          have hu9 : u 9 = 0 := by rw [hu8] at hu3_8; linear_combination hu3_8
          exact hQ1_ne (by rw [hQ1_eq, hu4, hu5, hu6, hu7, hu8, hu9]; simp)
        have hc3_eq : c3 = -(g 2 / g 1) := by dsimp only [l3] at hl3_1; field_simp [h1, h2] at hl3_1 ⊢; linear_combination -hl3_1
        have hu45 : g 2 * u 4 = g 1 * u 5 := by rw [hl3_1] at hu3_5; field_simp [h1, h2] at hu3_5; linear_combination hu3_5
        have hu89 : g 3 * u 8 = g 2 * u 9 := by rw [hl3_1] at hu3_9; field_simp [h1, h2] at hu3_9; linear_combination hu3_9
        have hu47 : g 2 ^ 2 * u 4 = g 1 ^ 2 * u 7 := by linear_combination g 2 * hu45 + g 1 * hu57
        have hu69 : g 3 * u 6 = g 1 * u 9 := mul_left_cancel₀ h2 (by linear_combination g 3 * hu68 + g 1 * hu89)
        have hu4_6 := h4_u 6; have hu4_8 := h4_u 8; have hu4_9 := h4_u 9
        have hv3_6 := h3_v 6; have hv3_9 := h3_v 9; have hv4_9 := h4_v 9
        rw [hc3_eq] at hv3_6 hv3_9
        simp [hQ1_eq, hQ2_eq, A10Mat, A10MatInv, e10, hg0] at hu4_6 hu4_8 hu4_9 hv3_6 hv3_9 hv4_9
        have hu4_6' : g 3 ^ 2 * u 4 = -(g 1 ^ 2 * c4 * v 6) := by field_simp [h1, h3] at hu4_6; linear_combination hu4_6
        have hu4_8' : g 3 ^ 2 * u 7 = -(g 1 * g 2 * c4 * v 8) := by field_simp [h2, h3] at hu4_8; linear_combination hu4_8
        have hu4_9' : g 3 ^ 2 * u 8 = -(g 1 * g 2 * c4 * v 9) := by field_simp [h2, h3] at hu4_9; linear_combination hu4_9
        have hv3_6' : (g 1 + g 2) * v 6 = g 3 * u 6 := by field_simp [h1, h2] at hv3_6; linear_combination hv3_6
        have hv3_9' : g 1 * g 3 * v 8 = -(g 2 ^ 2 * v 9) + g 2 * g 3 * u 9 := by field_simp [h1, h2] at hv3_9; linear_combination hv3_9
        have hv4_9' : g 3 ^ 2 * v 8 = g 2 * g 3 * c4 * u 9 - g 2 ^ 2 * c4 * v 9 := by field_simp [h2, h3] at hv4_9; linear_combination hv4_9
        have hEqA : c4 * g 1 * g 2 ^ 2 * u 9 + g 3 ^ 2 * (g 1 + g 2) * u 7 = 0 := by
          have h0 : g 1 ^ 2 * (c4 * g 1 * g 2 ^ 2 * u 9 + g 3 ^ 2 * (g 1 + g 2) * u 7) = 0 := by
            linear_combination -(g 1 ^ 2 * g 2 ^ 2 * c4 * hv3_6') + g 2 ^ 2 * (g 1 + g 2) * hu4_6' -
              g 3 ^ 2 * (g 1 + g 2) * hu47 - g 1 ^ 2 * g 2 ^ 2 * c4 * hu69
          exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 h1)
        have hEqB : g 1 * g 3 ^ 2 * u 7 + g 2 ^ 2 * (g 2 + g 1 * c4) * u 9 = 0 := by
          have h0 : g 3 * (g 1 * g 3 ^ 2 * u 7 + g 2 ^ 2 * (g 2 + g 1 * c4) * u 9) = 0 := by
            linear_combination -(g 1 * g 2 * c4 * hv3_9') + g 1 * g 3 * hu4_8' + g 2 ^ 2 * hu4_9' - g 2 ^ 2 * g 3 * hu89
          exact (mul_eq_zero.mp h0).resolve_left h3
        have hu79 : g 3 ^ 2 * u 7 = g 2 ^ 2 * u 9 := by
          have h0 : g 2 * (g 3 ^ 2 * u 7 - g 2 ^ 2 * u 9) = 0 := by linear_combination hEqA - hEqB
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2)
        have hu9_ne : u 9 ≠ 0 := fun hu9 ↦ by
          rw [hu9, mul_zero] at hu79 hu89 hu69
          have hu7 : u 7 = 0 := (mul_eq_zero.mp hu79).resolve_left (pow_ne_zero 2 h3)
          have hu8 : u 8 = 0 := (mul_eq_zero.mp hu89).resolve_left h3
          have hu6 : u 6 = 0 := (mul_eq_zero.mp hu69).resolve_left h3
          have hu5 : u 5 = 0 := (mul_eq_zero.mp (by rw [hu7, mul_zero] at hu57; exact hu57)).resolve_left h2
          have hu4 : u 4 = 0 := (mul_eq_zero.mp (by rw [hu5, mul_zero] at hu45; exact hu45)).resolve_left h2
          exact hQ1_ne (by rw [hQ1_eq, hu4, hu5, hu6, hu7, hu8, hu9]; simp)
        have hc4_rel : g 1 * c4 + g 1 + g 2 = 0 := by
          have h0 : g 2 ^ 2 * (g 1 * c4 + g 1 + g 2) * u 9 = 0 := by linear_combination hEqA - (g 1 + g 2) * hu79
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu9_ne)).resolve_left (pow_ne_zero 2 h2)
        have hsum0 : g 1 + g 2 + g 3 = 0 := by
          have h0 : g 3 * g 2 ^ 2 * (g 1 + g 2 + g 3) * u 9 = 0 := by
            linear_combination -(g 1 * g 2 * c4 * hv4_9') + g 3 ^ 2 * hu4_8' + g 2 ^ 2 * c4 * hu4_9' -
              g 2 ^ 2 * c4 * g 3 * hu89 - g 3 ^ 2 * hu79 - g 2 ^ 2 * g 3 * (c4 - 1) * u 9 * hc4_rel
          have h1' := (mul_eq_zero.mp h0).resolve_right hu9_ne
          exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero h3 (pow_ne_zero 2 h2))
        have hc4_g3 : g 1 * c4 = g 3 := by linear_combination hc4_rel - hsum0
        have hv8_eq : v 8 = -u 8 := by
          have h0 : g 2 * g 3 * (v 8 + u 8) = 0 := by
            linear_combination hu4_8' - hu79 + g 2 * hu89 - g 2 * v 8 * hc4_g3
          linear_combination (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 h3)
        have hw1_6 := h1_w 6; have hw3_6 := h3_w 6; have hw3_7 := h3_w 7; have hw4_8 := h4_w 8
        rw [hc1_eq] at hw1_6; rw [hc3_eq] at hw3_6 hw3_7
        simp [hQ1_eq, hQ2_eq, hQ6_eq, A10Mat, A10MatInv, e10, hg0] at hw1_6 hw3_6 hw3_7 hw4_8
        have hw68 : g 1 * w 8 = g 2 * w 6 := by field_simp [h2] at hw1_6; linear_combination hw1_6
        have hw6 : g 3 * w 6 = u 6 := by
          field_simp [h1, h2] at hw3_6
          linear_combination w 6 * hsum0 - hw3_6
        have hw7 : g 3 * w 7 = u 7 := by
          field_simp [h1, h2] at hw3_7
          linear_combination w 7 * hsum0 - hw3_7
        have hw8 : g 3 * w 8 = u 8 := mul_left_cancel₀ h1 (by linear_combination g 3 * hw68 + g 2 * hw6 + hu68)
        rw [hv8_eq, hw8, neg_add_cancel, mul_zero] at hw4_8
        field_simp [h2] at hw4_8
        have hw7_0 : w 7 = 0 := (mul_eq_zero.mp (by linear_combination hw4_8)).resolve_left (pow_ne_zero 2 h3)
        rw [hw7_0, mul_zero] at hw7
        rw [← hw7, mul_zero] at hu79
        exact hu9_ne ((mul_eq_zero.mp hu79.symm).resolve_left (pow_ne_zero 2 h2))
      · have hc1_ne1 : c1 ≠ 1 := hc1_eq
        have hc1_eq' : c1 = -(g 1 / g 2) := hc1_cases.resolve_left hc1_ne1
        have hu4 : u 4 = 0 := (mul_eq_zero.mp (by field_simp [h1] at hu1_4; linear_combination -hu1_4)).resolve_left (sub_ne_zero.mpr hc1_ne1)
        have hu9 : u 9 = 0 := (mul_eq_zero.mp (by field_simp [h1] at hu1_9; linear_combination -hu1_9)).resolve_left (sub_ne_zero.mpr hc1_ne1)
        have hu7 : u 7 = -u 5 := by
          rw [hc1_eq'] at hu1_5
          have h0 : (g 1 / g 2) * (u 7 + u 5) = 0 := by linear_combination hu1_5
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left (div_ne_zero h1 h2))
        have hu8 : u 8 = -u 6 := by
          rw [hc1_eq'] at hu1_6
          have h0 : (g 1 / g 2) * (u 8 + u 6) = 0 := by linear_combination hu1_6
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left (div_ne_zero h1 h2))
        have hu3_4 := h3_u 4; have hu3_9 := h3_u 9
        simp [hQ1_eq, A10Mat, A10MatInv, e10, hg0, hu4, hu9] at hu3_4 hu3_9
        have hu5 : u 5 = 0 := hu3_4
        have hu8_0 : u 8 = 0 := by simp [h2, h3] at hu3_9; exact hu3_9
        have hu6 : u 6 = 0 := by rw [hu8_0] at hu8; exact neg_eq_zero.mp hu8.symm
        rw [hu5, neg_zero] at hu7
        exact hQ1_ne (by rw [hQ1_eq, hu4, hu5, hu6, hu7, hu8_0, hu9]; simp)
    · let a' := Q1.coeff (Finsupp.single 4 1 + Finsupp.single 9 1)
      let b' := Q1.coeff (Finsupp.single 5 1 + Finsupp.single 8 1)
      let c' := Q1.coeff (Finsupp.single 6 1 + Finsupp.single 7 1)
      have hQ1_eq : Q1 = C a' * X 4 * X 9 + C b' * X 5 * X 8 + C c' * X 6 * X 7 := by
        ext s; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
        have hcX (p q : Fin 10) (hpq : p ≠ q) (r : K) :
            (C r * X p * X q : MvPolynomial (Fin 10) K).coeff s =
              if s = Finsupp.single p 1 + Finsupp.single q 1 then r else 0 := by
          rw [mul_assoc, MvPolynomial.coeff_C_mul, show X p * X q = monomial (Finsupp.single p 1 + Finsupp.single q 1) (1 : K) by
            rw [X, X, monomial_mul, one_mul], coeff_monomial]
          by_cases h : Finsupp.single p 1 + Finsupp.single q 1 = s
          · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
        rw [hcX 4 9 (by decide), hcX 5 8 (by decide), hcX 6 7 (by decide)]
        by_cases h1' : s = Finsupp.single 4 1 + Finsupp.single 9 1
        · subst h1'
          have h45 : Finsupp.single (4 : Fin 10) 1 + Finsupp.single 9 1 ≠ Finsupp.single 5 1 + Finsupp.single 8 1 := by
            intro h; have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 4) h; simp at this
          have h46 : Finsupp.single (4 : Fin 10) 1 + Finsupp.single 9 1 ≠ Finsupp.single 6 1 + Finsupp.single 7 1 := by
            intro h; have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 4) h; simp at this
          simp [a', h45, h46]
        · by_cases h2' : s = Finsupp.single 5 1 + Finsupp.single 8 1
          · subst h2'
            have h56 : Finsupp.single (5 : Fin 10) 1 + Finsupp.single 8 1 ≠ Finsupp.single 6 1 + Finsupp.single 7 1 := by
              intro h; have := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 5) h; simp at this
            simp [b', h1', h56]
          · by_cases h3' : s = Finsupp.single 6 1 + Finsupp.single 7 1
            · subst h3'; simp [c', h1', h2']
            · simp only [h1', h2', h3', ↓reduceIte, add_zero]
              by_contra hne
              rcases (hQ1_mon s (MvPolynomial.mem_support_iff.mpr hne)).2.2.2 hd2 with rfl | rfl | rfl
              · exact h1' rfl
              · exact h2' rfl
              · exact h3' rfl
      set l3 : K := -(g 1 / g 2) * c3
      have h1_ev (x : Fin 10 → K) : eval (A10MatInv g 2 (A10Mat g 1 x)) Q1 = c1 * eval x Q1 := by
        have h := congrArg (eval x) h1_P1; rw [hP1_from_Q1, hev_act] at h; simpa [Q1] using h
      have h3_ev (x : Fin 10 → K) : eval (A10MatInv g 2 (A10Mat g 3 x)) Q1 = l3 * eval x Q1 := by
        have h := congrArg (eval x) h3_P1; rw [hP1_from_Q1, hev_act] at h; simpa [Q1, l3] using h
      have e1_49 := h1_ev (e10 4 + e10 9)
      have e1_58 := h1_ev (e10 5 + e10 8)
      have e1_67 := h1_ev (e10 6 + e10 7)
      have e3_49 := h3_ev (e10 4 + e10 9)
      have e3_58 := h3_ev (e10 5 + e10 8)
      have e3_67 := h3_ev (e10 6 + e10 7)
      simp [hQ1_eq, A10Mat, A10MatInv, e10, Pi.add_apply, hg0] at e1_49 e1_58 e1_67 e3_49 e3_58 e3_67
      have ha_ne : a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 := by
        have hbc : b' = 0 ↔ c' = 0 := by
          constructor
          · intro hb0; rw [hb0] at e1_58; field_simp [h2] at e1_58
            exact (mul_eq_zero.mp (by linear_combination e1_58)).resolve_left h1
          · intro hc0; rw [hc0] at e1_67; field_simp [h2] at e1_67
            exact (mul_eq_zero.mp (by linear_combination e1_67)).resolve_left h1
        have hab : a' = 0 ↔ b' = 0 := by
          constructor
          · intro ha0; rw [ha0] at e3_49; field_simp [h2] at e3_49
            exact (mul_eq_zero.mp (by linear_combination e3_49)).resolve_left h3
          · intro hb0; rw [hb0] at e3_58; field_simp [h1] at e3_58
            exact (mul_eq_zero.mp (by linear_combination e3_58)).resolve_left h2
        by_contra hnot
        have ha0 : a' = 0 := by
          rcases not_and_or.mp hnot with ha | hbc'
          · exact not_not.mp ha
          · rcases not_and_or.mp hbc' with hb | hc
            · exact hab.mpr (not_not.mp hb)
            · exact hab.mpr (hbc.mpr (not_not.mp hc))
        have hb0 : b' = 0 := hab.mp ha0
        have hc0 : c' = 0 := hbc.mp hb0
        exact hQ1_ne (by rw [hQ1_eq, ha0, hb0, hc0]; simp)
      have hc1_1 : c1 = 1 := by
        field_simp [h1] at e1_49
        have h0 : (c1 - 1) * a' = 0 := by linear_combination -e1_49
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right ha_ne.1)
      have hl3_1 : l3 = 1 := by
        field_simp [h2] at e3_67
        have h0 : (l3 - 1) * c' = 0 := by linear_combination -e3_67
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right ha_ne.2.2)
      rw [hc1_1] at e1_58 e1_67; rw [hl3_1] at e3_49 e3_58
      have hbc1 : c' * g 1 = b' * g 2 := by field_simp [h2] at e1_58; linear_combination e1_58
      have hbc2 : b' * g 1 = c' * g 2 := by field_simp [h2] at e1_67; linear_combination e1_67
      have hab1 : b' * g 3 = a' * g 2 := by field_simp [h2] at e3_49; linear_combination e3_49
      have hab2 : a' * g 2 = b' * g 1 := by field_simp [h1] at e3_58; linear_combination e3_58
      have hg3_eq : g 3 = g 1 := mul_left_cancel₀ ha_ne.2.1 (by linear_combination hab1 + hab2)
      have hg2_sq : (g 2 - g 1) * (g 2 + g 1) = 0 := by
        have h0 : (g 2 - g 1) * (g 2 + g 1) * b' = 0 := by linear_combination -(g 2 * hbc1) - g 1 * hbc2
        exact (mul_eq_zero.mp h0).resolve_right ha_ne.2.1
      have hε_ex : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ b' = ε * a' ∧ c' = a' := by
        rcases mul_eq_zero.mp hg2_sq with hsub | hadd
        · have hg21 : g 2 = g 1 := by linear_combination hsub
          have hb : b' = a' := mul_right_cancel₀ h1 (by rw [hg21] at hab2; linear_combination -hab2)
          have hc : c' = a' := mul_right_cancel₀ h1 (by rw [hg21, hb] at hbc1; exact hbc1)
          exact ⟨1, Or.inl rfl, by rw [hg21]; ring, by rw [hb]; ring, hc⟩
        · have hg21 : g 2 = -g 1 := by linear_combination hadd
          have hb : b' = -a' := mul_right_cancel₀ h1 (by rw [hg21] at hab2; linear_combination -hab2)
          have hc : c' = a' := mul_right_cancel₀ h1 (by rw [hg21, hb] at hbc1; linear_combination hbc1)
          exact ⟨-1, Or.inr rfl, by rw [hg21]; ring, by rw [hb]; ring, hc⟩
      obtain ⟨ε, hε, hg2_eq, hb_eq, hc_eq⟩ := hε_ex
      have hQ1_E2 : Q1 = C (a' / g 1) * aeval (A10Poly g 2) (E2PolyN0 (g 1) ε) := by
        refine MvPolynomial.funext fun x ↦ ?_
        rw [hQ1_eq, hb_eq, hc_eq]
        simp only [map_add, map_mul, eval_C, eval_X, eval_aeval_A10Poly,
          eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε 2 x]
        field_simp [h1]
      have hP1_E2 : P1 = C (a' / g 1) * E2PolyN0 (g 1) ε := by
        refine sub_eq_zero.mp (hA_inj 2 hinv2 ?_)
        rw [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        exact sub_eq_zero.mpr hQ1_E2
      have hA4_P1 : aeval (A10Poly g 4) P1 = Q1 := by
        rw [hP1_E2, hQ1_E2]; refine MvPolynomial.funext fun x ↦ ?_
        simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_aeval_A10Poly,
          eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε 4 x,
          eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε 2 x]
      have hQ2_eq : Q2 = C (-c4⁻¹) * Q1 := by
        have h := h4_P1; rw [hA4_P1, hg3_eq, div_self h1, neg_one_mul] at h
        have h' := congrArg (C (-c4⁻¹) * ·) h
        simp only [← mul_assoc, ← map_mul, neg_mul_neg, inv_mul_cancel₀ hc4, map_one, one_mul] at h'
        exact h'.symm
      have hP2_E2 : P2 = C (-c4⁻¹ * (a' / g 1)) * E2PolyN0 (g 1) ε := by
        refine sub_eq_zero.mp (hA_inj 2 hinv2 ?_)
        rw [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        exact sub_eq_zero.mpr (by change Q2 = _; rw [hQ2_eq, hQ1_E2, ← mul_assoc, ← map_mul])
      have hA3_P2 : aeval (A10Poly g 3) P2 = Q2 := by
        rw [hP2_E2, hQ2_eq, hQ1_E2, ← mul_assoc, ← map_mul]; refine MvPolynomial.funext fun x ↦ ?_
        simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_aeval_A10Poly,
          eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε 3 x,
          eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε 2 x]
      have hA4_P2 : aeval (A10Poly g 4) P2 = Q2 := by
        rw [hP2_E2, hQ2_eq, hQ1_E2, ← mul_assoc, ← map_mul]; refine MvPolynomial.funext fun x ↦ ?_
        simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_aeval_A10Poly,
          eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε 4 x,
          eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε 2 x]
      have hc3_eq : c3 = -ε := by
        dsimp only [l3] at hl3_1; rw [hg2_eq] at hl3_1
        rcases hε with rfl | rfl <;> (field_simp [h1] at hl3_1; first | linear_combination hl3_1 | linear_combination -hl3_1)
      have h32_sc : C ((-c4⁻¹) * (1 - c3) + (g 3 / g 2) * c3) * Q1 = 0 := by
        have h := h3_P2; rw [hA3_P2, hQ2_eq] at h
        rw [map_add, map_mul, map_sub, map_one]; linear_combination h
      have h42_sc : C (-c4⁻¹ - c4 + (g 2 / g 3) * c4 * (-c4⁻¹)) * Q1 = 0 := by
        have h := h4_P2; rw [hA4_P2, hQ2_eq] at h
        simp only [map_add, map_sub, map_mul, map_neg] at h ⊢; linear_combination h
      have hsc1 : (-c4⁻¹) * (1 - c3) + (g 3 / g 2) * c3 = 0 :=
        by_contra fun hne ↦ hQ1_ne (hcancel hne h32_sc)
      have hsc2 : -c4⁻¹ - c4 + (g 2 / g 3) * c4 * (-c4⁻¹) = 0 :=
        by_contra fun hne ↦ hQ1_ne (hcancel hne h42_sc)
      rw [hg2_eq, hg3_eq, hc3_eq] at hsc1
      rw [hg2_eq, hg3_eq] at hsc2
      rcases hε with rfl | rfl
      · field_simp [h1, hc4] at hsc1 hsc2
        have hboom : (3 : K) = 0 := by linear_combination -hsc2 + (c4 - 1) * hsc1
        exact absurd hboom (by norm_num)
      · field_simp [h1, hc4] at hsc1
        exact hc4 (by linear_combination -hsc1)
  obtain ⟨hP1_0, hP2_0⟩ := hP12_zero
  have hdeg1 : P.degreeOf 1 = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_n0c hP1_0
  have hdeg2 : P.degreeOf 2 = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_n0c hP2_0
  have hP_eq : P = P0 + X 6 * P6 := by rw [hP_decomp, hP1_0, hP2_0, mul_zero, mul_zero, add_zero, add_zero]
  have hsupp_P0 : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 → P0.degreeOf k = 0 := by
    have hP0_eq : P0 = P - X 6 * P6 := by dsimp only [P0]; rw [hP1_0, hP2_0]; ring
    rintro k (rfl | rfl | rfl | rfl)
    · rw [hP0_eq]; exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le 0 _ _).trans (max_le (by rw [hdeg0])
        ((degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_X_of_ne_n0c (by decide), zero_add, hsupp_P6 0 (Or.inl rfl)]))))
    · rw [hP0_eq]; exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le 1 _ _).trans (max_le (by rw [hdeg1])
        ((degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_X_of_ne_n0c (by decide), zero_add, hsupp_P6 1 (Or.inr (Or.inl rfl))]))))
    · rw [hP0_eq]; exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le 2 _ _).trans (max_le (by rw [hdeg2])
        ((degreeOf_mul_le 2 _ _).trans (by rw [degreeOf_X_of_ne_n0c (by decide), zero_add, hsupp_P6 2 (Or.inr (Or.inr (Or.inl rfl)))]))))
    · refine degreeOf_eq_zero_of_pderiv_eq_zero_n0c ?_
      rw [hP0_eq, map_sub, pderiv_mul, pderiv_X_self, one_mul, hpd_self hMA 6, mul_zero, add_zero, sub_self]
  have h3_P6' : aeval (A10Poly g 3) P6 = C c3 * aeval (A10Poly g 2) P6 := by
    rw [hP1_0, map_zero, zero_add] at h3_P6
    exact sub_eq_zero.mp (hcancel h2 (by linear_combination h3_P6))
  have h4_P6' : aeval (A10Poly g 4) P6 = C c4 * aeval (A10Poly g 2) P6 := by
    rw [hP2_0, map_zero, zero_add] at h4_P6
    exact sub_eq_zero.mp (hcancel h3 (by linear_combination h4_P6))
  have hA6_eq (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
      A10Poly g i 6 = A10Poly g 2 6 := by
    refine MvPolynomial.funext fun x ↦ ?_
    simp only [A10Poly, linPoly10, map_sum, map_mul, eval_C, eval_X]
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    rw [Fin.sum_univ_def, hfr10, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases hi with rfl | rfl | rfl | rfl <;> simp [A10Mat, e10, hg0]
  have h1_P0 : aeval (A10Poly g 1) P0 = C c1 * aeval (A10Poly g 2) P0 := by
    have h := h12; rw [hP_eq, map_add, map_add, map_mul, map_mul, aeval_X, aeval_X,
      hA6_eq 1 (Or.inl rfl), h1_P6] at h
    linear_combination h
  have h3_P0 : aeval (A10Poly g 3) P0 = C c3 * aeval (A10Poly g 2) P0 := by
    have h := h32; rw [hP_eq, map_add, map_add, map_mul, map_mul, aeval_X, aeval_X,
      hA6_eq 3 (Or.inr (Or.inr (Or.inl rfl))), h3_P6'] at h
    linear_combination h
  have h4_P0 : aeval (A10Poly g 4) P0 = C c4 * aeval (A10Poly g 2) P0 := by
    have h := h42; rw [hP_eq, map_add, map_add, map_mul, map_mul, aeval_X, aeval_X,
      hA6_eq 4 (Or.inr (Or.inr (Or.inr rfl))), h4_P6'] at h
    linear_combination h
  have hP0_hom : P0.IsHomogeneous d := by
    have hP0_eq : P0 = P - X 6 * P6 := by dsimp only [P0]; rw [hP1_0, hP2_0]; ring
    rw [hP0_eq]; by_cases hd0 : d = 0
    · subst hd0
      have hP6_0 : P6 = 0 := by
        have hC : P = C (P.coeff 0) := by
          ext s; rw [coeff_C]; by_cases hs : s = 0
          · subst hs; simp
          · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
            have hsd := isHomog_sum_eq_n0c hPhom hne
            obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
            have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
            have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
        dsimp only [P6]; rw [hC, pderiv_C]
      rw [hP6_0, mul_zero, sub_zero]; exact hPhom
    · have hX6P6 : (X 6 * P6).IsHomogeneous d := by
        have h1' := (MvPolynomial.isHomogeneous_X K (6 : Fin 10)).mul
          (isHomogeneous_pderiv_n0c (6 : Fin 10) hPhom)
        rwa [show 1 + (d - 1) = d by omega] at h1'
      exact hPhom.sub hX6P6
  have hP0_MA (k : Fin 10) : P0.degreeOf k ≤ 1 := by
    by_cases hk : k = 6
    · subst hk; rw [hsupp_P0 6 (Or.inr (Or.inr (Or.inr rfl)))]; omega
    · have hP0_eq : P0 = P - X 6 * P6 := by dsimp only [P0]; rw [hP1_0, hP2_0]; ring
      rw [hP0_eq]
      exact (degreeOf_sub_le k _ _).trans (max_le (hMA k) ((degreeOf_mul_le k _ _).trans (by
        rw [degreeOf_X_of_ne_n0c hk, zero_add]; exact hMA_pd 6 k)))
  by_cases hP0_0 : P0 = 0
  · have hP6_ne : P6 ≠ 0 := fun h0 ↦ hPne (by rw [hP_eq, hP0_0, h0, mul_zero, add_zero])
    have hd_pos : 1 ≤ d := by
      by_contra hlt; have hd0 : d = 0 := by omega
      subst hd0; apply hP6_ne
      have hC : P = C (P.coeff 0) := by
        ext s; rw [coeff_C]; by_cases hs : s = 0
        · subst hs; simp
        · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
          have hsd := isHomog_sum_eq_n0c hPhom hne
          obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
          have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
          have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
      dsimp only [P6]; rw [hC, pderiv_C]
    obtain ⟨hc1', hc3', hc4', hcl6⟩ := semiInv_6var_A1234_n0 hg0 h1 h2 h3 hP6_ne
      (isHomogeneous_pderiv_n0c (6 : Fin 10) hPhom) (hMA_pd 6) hsupp_P6
      hc1 hc3 hc4 h1_P6 h3_P6' h4_P6'
    refine ⟨hc1', hc3', hc4', hdeg0, hdeg1, hdeg2, ?_⟩
    rw [hP_eq, hP0_0, zero_add]
    rcases hcl6 with ⟨hd6, α, _, h6⟩ | ⟨hd6, α, _, h6⟩ | ⟨hd6, ε, hε, hg2', hg3', α, _, h6⟩
    · exact Or.inr (Or.inl ⟨by omega, α, 0, by rw [h6, map_zero, zero_mul, add_zero]; ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, α, 0, 1, fun h ↦ absurd rfl h, by rw [h6, map_zero, zero_mul, add_zero]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, α, ε, fun _ ↦ ⟨hε, hg2', hg3'⟩, by rw [h6]; ring⟩))
  · obtain ⟨hc1', hc3', hc4', hcl0⟩ := semiInv_6var_A1234_n0 hg0 h1 h2 h3 hP0_0
      hP0_hom hP0_MA hsupp_P0 hc1 hc3 hc4 h1_P0 h3_P0 h4_P0
    refine ⟨hc1', hc3', hc4', hdeg0, hdeg1, hdeg2, ?_⟩
    by_cases hP6_0 : P6 = 0
    · rw [hP_eq, hP6_0, mul_zero, add_zero]
      rcases hcl0 with ⟨rfl, α, _, h0⟩ | ⟨rfl, α, _, h0⟩ | ⟨rfl, ε, hε, hg2', hg3', α, _, h0⟩
      · exact Or.inl ⟨rfl, α, h0⟩
      · exact Or.inr (Or.inl ⟨rfl, 0, α, by rw [h0, map_zero, zero_mul, zero_add]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, 0, α, ε, fun _ ↦ ⟨hε, hg2', hg3'⟩, by rw [h0, map_zero, zero_mul, zero_add]⟩))
    · obtain ⟨_, _, _, hcl6⟩ := semiInv_6var_A1234_n0 hg0 h1 h2 h3 hP6_0
        (isHomogeneous_pderiv_n0c (6 : Fin 10) hPhom) (hMA_pd 6) hsupp_P6
        hc1 hc3 hc4 h1_P6 h3_P6' h4_P6'
      rw [hP_eq]
      rcases hcl0 with ⟨rfl, α0, _, h0⟩ | ⟨rfl, α0, _, h0⟩ | ⟨rfl, ε, hε, hg2', hg3', α0, _, h0⟩
      · exfalso
        have hC : P = C (P.coeff 0) := by
          ext s; rw [coeff_C]; by_cases hs : s = 0
          · subst hs; simp
          · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
            have hsd := isHomog_sum_eq_n0c hPhom hne
            obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
            have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
            have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
        exact hP6_0 (by dsimp only [P6]; rw [hC, pderiv_C])
      · rcases hcl6 with ⟨_, α6, _, h6⟩ | ⟨hd6, _⟩ | ⟨hd6, _⟩
        · exact Or.inr (Or.inl ⟨rfl, α6, α0, by rw [h0, h6]; ring⟩)
        · omega
        · omega
      · rcases hcl6 with ⟨hd6, _⟩ | ⟨_, α6, _, h6⟩ | ⟨hd6, _⟩
        · omega
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, α6, α0, ε, fun _ ↦ ⟨hε, hg2', hg3'⟩, by rw [h0, h6]; ring⟩))
        · omega

set_option maxHeartbeats 800000 in
/-- **Complete Arbitrary-`deg₆` `{1, 2, 3, 4}`-Invariant Classification (`semiInv_123_a0_classify_any_deg6`):**
For ANY homogeneous `P : MvPolynomial (Fin 10) K` of degree `d` with `P.degreeOf 0 = 0`,
`∀ k ≠ 6, P.degreeOf k ≤ 1` (arbitrary degree in `X 6`), and `aeval (A10Poly g i) P = aeval (A10Poly g 2) P`
for `i ∈ {1, 3, 4}`, `P` is a linear combination of `X 6^d`, `X 6^(d-1) * P1Poly g`, and
`X 6^(d-2) * E2PolyN0 (g 1) (g 2 / g 1)`! -/
private theorem semiInv_123_a0_classify_any_deg6 [CharZero K] {g : Fin 4 → K}
    (hg0 : g 0 = 0) (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hPhom : P.IsHomogeneous d) (hP0 : P.degreeOf 0 = 0)
    (hMA_ne6 : ∀ k : Fin 10, k ≠ 6 → P.degreeOf k ≤ 1)
    (h12 : aeval (A10Poly g 1) P = aeval (A10Poly g 2) P)
    (h32 : aeval (A10Poly g 3) P = aeval (A10Poly g 2) P)
    (h42 : aeval (A10Poly g 4) P = aeval (A10Poly g 2) P) :
    let ε := g 2 / g 1
    ∃ α β γ : K,
      (γ ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1) ∧
      P = C α * X 6 ^ d +
        (if 1 ≤ d then C β * X 6 ^ (d - 1) * P1Poly g else 0) +
        (if 2 ≤ d then C γ * X 6 ^ (d - 2) * E2PolyN0 (g 1) ε else 0) := by
  classical
  intro ε
  let deg126 (s : Fin 10 →₀ ℕ) : ℕ := s 1 + s 2 + s 6
  let comp126 (M : ℕ) (F : MvPolynomial (Fin 10) K) : MvPolynomial (Fin 10) K :=
    ∑ s ∈ F.support.filter (fun s ↦ deg126 s = M), monomial s (F.coeff s)
  have hcomp_coeff (M : ℕ) (F : MvPolynomial (Fin 10) K) (s : Fin 10 →₀ ℕ) :
      (comp126 M F).coeff s = if deg126 s = M then F.coeff s else 0 := by
    dsimp only [comp126]; rw [coeff_sum]
    by_cases hs : s ∈ F.support.filter (fun s ↦ deg126 s = M)
    · rw [Finset.sum_eq_single s]
      · rw [coeff_monomial, ite_eq_left rfl, ite_eq_left (Finset.mem_filter.mp hs).2]
      · intro t _ ht; rw [coeff_monomial, ite_eq_right ht]
      · intro hnot; exact absurd hs hnot
    · rw [Finset.sum_eq_zero fun t ht ↦ by
        rw [coeff_monomial, ite_eq_right (fun (heq : t = s) ↦ hs (heq ▸ ht))]]
      rw [Finset.mem_filter, not_and] at hs
      by_cases hM : deg126 s = M
      · rw [ite_eq_left hM]
        have hns : s ∉ F.support := fun h' ↦ hs h' hM
        exact (notMem_support_iff.mp hns).symm
      · rw [ite_eq_right hM]
  have hP_sum : P = ∑ M ∈ Finset.range (d + 1), comp126 M P := by
    ext s; rw [coeff_sum]
    by_cases hs : P.coeff s = 0
    · rw [hs]; symm; refine Finset.sum_eq_zero fun M _ ↦ ?_
      rw [hcomp_coeff, hs]; split_ifs <;> rfl
    · have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_n0c hPhom hs
      have hle : deg126 s ≤ d := by
        dsimp only [deg126]
        have hsub : ({1, 2, 6} : Finset (Fin 10)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_all : ∑ k : Fin 10, s k = d := by
          rw [← hsd, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin 10 ↦ s k) hsub (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hsum_all] at hle'
        omega
      rw [Finset.sum_eq_single (deg126 s)]
      · rw [hcomp_coeff, ite_eq_left rfl]
      · intro M _ hne; rw [hcomp_coeff, ite_eq_right (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  -- Step 1: Scaling trick proves `aeval (A10Poly g i) (comp126 M P) = aeval (A10Poly g 2) (comp126 M P)` for ALL `M`!
  have hcomp_inv (i : Fin 5) (hi : i = 1 ∨ i = 3 ∨ i = 4) (M : ℕ) (hM : M ≤ d) :
      aeval (A10Poly g i) (comp126 M P) = aeval (A10Poly g 2) (comp126 M P) := by
    let scale126 (t : K) : Fin 10 → MvPolynomial (Fin 10) K :=
      fun k ↦ if k = 1 ∨ k = 2 ∨ k = 6 then C t * X k else X k
    let scale123 (t : K) : Fin 10 → MvPolynomial (Fin 10) K :=
      fun k ↦ if k = 1 ∨ k = 2 ∨ k = 3 then C t * X k else X k
    have hcomm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) (t : K) (F : MvPolynomial (Fin 10) K)
        (hF0 : F.degreeOf 0 = 0) :
        aeval (scale123 t) (aeval (A10Poly g m) F) = aeval (A10Poly g m) (aeval (scale126 t) F) := by
      have hgen (k : Fin 10) (hk : k ≠ 0) :
          aeval (scale123 t) (A10Poly g m k) = aeval (A10Poly g m) (scale126 t k) := by
        have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        rcases hm with rfl | rfl | rfl | rfl <;> fin_cases k <;>
          first | exact absurd rfl hk |
            (simp only [scale123, scale126, ↓reduceIte, Fin.reduceEq, or_self, or_true, true_or,
              map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq];
             simp [A10Poly, linPoly10, Fin.sum_univ_def, hfr10, A10Mat, e10, hg0,
               MvPolynomial.algebraMap_eq]; try ring)
      conv_lhs => rw [F.as_sum, map_sum, map_sum]
      conv_rhs => rw [F.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [aeval_monomial, aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, aeval_C,
        MvPolynomial.algebraMap_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod, Finsupp.prod, map_prod, map_prod]
      congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := fun h0 ↦ by
        subst h0; exact Finsupp.mem_support_iff.mp hk
          (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 0 hs).trans_eq hF0))
      rw [map_pow, map_pow, hgen k hk0]
    have hscale_comp (t : K) (N : ℕ) :
        aeval (scale126 t) (comp126 N P) = C (t ^ N) * comp126 N P := by
      dsimp only [comp126]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hdegN : deg126 s = N := (Finset.mem_filter.mp hs).2
      rw [aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
      have hprod : ∏ k ∈ s.support, scale126 t k ^ s k =
          C (t ^ N) * ∏ k ∈ s.support, X k ^ s k := by
        have hfac (k : Fin 10) : scale126 t k ^ s k =
            C (t ^ (if k = 1 ∨ k = 2 ∨ k = 6 then s k else 0)) * X k ^ s k := by
          dsimp only [scale126]; split_ifs
          · rw [mul_pow, ← map_pow]
          · simp
        simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
        congr 2
        have hsum_eq : ∑ k ∈ s.support, (if k = 1 ∨ k = 2 ∨ k = 6 then s k else 0) = deg126 s := by
          rw [Finset.sum_subset (Finset.subset_univ s.support) (fun k _ hk ↦ by
            have hk0 : s k = 0 := Finsupp.notMem_support_iff.mp hk
            split_ifs <;> simp [hk0])]
          have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
          rw [Fin.sum_univ_def, hfr10]; dsimp only [deg126]; simp; omega
        rw [hsum_eq, hdegN]
      rw [hprod]; ring
    have hpoly_t (t : K) :
        ∑ N ∈ Finset.range (d + 1), C (t ^ N) *
          (aeval (A10Poly g i) (comp126 N P) - aeval (A10Poly g 2) (comp126 N P)) = 0 := by
      have hi_eq : aeval (A10Poly g i) P = aeval (A10Poly g 2) P := by
        rcases hi with rfl | rfl | rfl; exacts [h12, h32, h42]
      have h1' := congrArg (aeval (scale123 t)) hi_eq
      rw [hcomm i (by rcases hi with rfl | rfl | rfl <;> simp) t P hP0,
        hcomm 2 (Or.inr (Or.inl rfl)) t P hP0] at h1'
      conv at h1' =>
        lhs; arg 2; arg 2; rw [hP_sum]
      conv at h1' =>
        rhs; arg 2; arg 2; rw [hP_sum]
      simp only [map_sum, hscale_comp, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h1'
      rw [← sub_eq_zero] at h1'
      rw [← Finset.sum_sub_distrib] at h1'
      simpa only [← mul_sub] using h1'
    ext s
    let q : Polynomial K := ∑ N ∈ Finset.range (d + 1),
      Polynomial.C ((aeval (A10Poly g i) (comp126 N P) - aeval (A10Poly g 2) (comp126 N P)).coeff s) *
        Polynomial.X ^ N
    have hq0 : q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot q (Set.infinite_univ.mono fun t _ ↦ ?_)
      change q.eval t = 0
      dsimp only [q]
      rw [Polynomial.eval_finsetSum]
      have hc := congrArg (fun F : MvPolynomial (Fin 10) K ↦ F.coeff s) (hpoly_t t)
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum] at hc
      rw [← hc]; refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        MvPolynomial.coeff_C_mul, mul_comm]
    have hqM := congrArg (fun p : Polynomial K ↦ p.coeff M) hq0
    rw [Polynomial.coeff_zero] at hqM
    dsimp only [q] at hqM
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single M] at hqM
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, coeff_sub] at hqM
      exact sub_eq_zero.mp hqM
    · intro N _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  -- Step 2: Classify each `comp126 M P` (`M ≤ d`)!
  have hcomp_class (M : ℕ) (hM : M ≤ d) :
      ∃ α β γ : K,
        (γ ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1) ∧
        comp126 M P = C α * X 6 ^ d +
          (if 1 ≤ d then C β * X 6 ^ (d - 1) * P1Poly g else 0) +
          (if 2 ≤ d then C γ * X 6 ^ (d - 2) * E2PolyN0 (g 1) ε else 0) := by
    set PM := comp126 M P
    have hPM_hom : PM.IsHomogeneous d := fun s hs ↦ by
      rw [hcomp_coeff] at hs
      split_ifs at hs with hdeg
      · exact hPhom hs
      · exact absurd rfl hs
    have hPM_deg (k : Fin 10) : PM.degreeOf k ≤ P.degreeOf k := by
      rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
      have hmem : s ∈ P.support := by
        rw [mem_support_iff] at hs ⊢; rw [hcomp_coeff] at hs
        split_ifs at hs with hdeg; exacts [hs, absurd rfl hs]
      exact monomial_le_degreeOf k hmem
    have hPM0 : PM.degreeOf 0 = 0 := Nat.eq_zero_of_le_zero ((hPM_deg 0).trans_eq hP0)
    have hPM_ne6 (k : Fin 10) (hk : k ≠ 6) : PM.degreeOf k ≤ 1 := (hPM_deg k).trans (hMA_ne6 k hk)
    have hPM_126 (s : Fin 10 →₀ ℕ) (hs : s ∈ PM.support) : deg126 s = M := by
      rw [mem_support_iff, hcomp_coeff] at hs; split_ifs at hs with hdeg; exacts [hdeg, absurd rfl hs]
    by_cases hPM_zero : PM = 0
    · refine ⟨0, 0, 0, fun h ↦ absurd rfl h, ?_⟩
      rw [hPM_zero]; split_ifs <;> simp
    -- Helper: convert `semiInv_123_a0_classify` output on any multiaffine `Q'` (`PM = X 6^shift * Q'`) to target form!
    have hfrom_ma (shift : ℕ) (Q' : MvPolynomial (Fin 10) K) (hsh_le : shift ≤ d)
        (hPM_eq : PM = X 6 ^ shift * Q')
        (hQ'_ne : Q' ≠ 0) (hQ'_hom : Q'.IsHomogeneous (d - shift))
        (hQ'_MA : ∀ k : Fin 10, Q'.degreeOf k ≤ 1)
        (hQ'_12 : aeval (A10Poly g 1) Q' = aeval (A10Poly g 2) Q')
        (hQ'_32 : aeval (A10Poly g 3) Q' = aeval (A10Poly g 2) Q')
        (hQ'_42 : aeval (A10Poly g 4) Q' = aeval (A10Poly g 2) Q') :
        ∃ α β γ : K,
          (γ ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1) ∧
          PM = C α * X 6 ^ d +
            (if 1 ≤ d then C β * X 6 ^ (d - 1) * P1Poly g else 0) +
            (if 2 ≤ d then C γ * X 6 ^ (d - 2) * E2PolyN0 (g 1) ε else 0) := by
      obtain ⟨_, _, _, _, _, _, hcl⟩ := semiInv_123_a0_classify_n0c hg0 h1 h2 h3
        one_ne_zero one_ne_zero one_ne_zero hQ'_ne hQ'_hom hQ'_MA
        (by simpa using hQ'_12) (by simpa using hQ'_32) (by simpa using hQ'_42)
      rcases hcl with ⟨hd0, α, hQ'⟩ | ⟨hd1, α, β, hQ'⟩ | ⟨hd2, α, β, ε', hε', hQ'⟩ | ⟨hd3, β, ε', hε', hQ'⟩
      · have hds : shift = d := by omega
        refine ⟨α, 0, 0, fun h ↦ absurd rfl h, ?_⟩
        rw [hPM_eq, hQ', hds]; split_ifs <;> simp [mul_comm]
      · have h1d : 1 ≤ d := by omega
        have hsh : shift = d - 1 := by omega
        refine ⟨α, β, 0, fun h ↦ absurd rfl h, ?_⟩
        rw [hPM_eq, hQ', hsh, ite_eq_left h1d]
        have hpow : X 6 ^ (d - 1) * X 6 = (X 6 : MvPolynomial (Fin 10) K) ^ d := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
        split_ifs <;> simp only [map_zero, zero_mul, add_zero] <;> linear_combination C α * hpow
      · have h2d : 2 ≤ d := by omega
        have h1d : 1 ≤ d := by omega
        have hsh : shift = d - 2 := by omega
        have hε_eq : β ≠ 0 → ε' = ε ∧ (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1 := fun hβ ↦ by
          obtain ⟨hpm, hg2', hg3'⟩ := hε' hβ
          have heq : ε' = ε := by dsimp only [ε]; rw [hg2', mul_div_cancel_right₀ _ h1]
          exact ⟨heq, heq ▸ hpm, heq ▸ hg2', hg3'⟩
        refine ⟨0, α, β, fun hβ ↦ (hε_eq hβ).2, ?_⟩
        rw [hPM_eq, hQ', hsh, ite_eq_left h1d, ite_eq_left h2d]
        have hpow : X 6 ^ (d - 2) * X 6 = (X 6 : MvPolynomial (Fin 10) K) ^ (d - 1) := by
          rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
        by_cases hβ : β = 0
        · subst hβ; simp only [map_zero, zero_mul, add_zero, zero_add]; linear_combination C α * P1Poly g * hpow
        · rw [(hε_eq hβ).1]; simp only [map_zero, zero_mul, zero_add]; linear_combination C α * P1Poly g * hpow
      · have h2d : 2 ≤ d := by omega
        have h1d : 1 ≤ d := by omega
        have hsh : shift = d - 3 := by omega
        have hε_eq : β ≠ 0 → ε' = ε ∧ (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1 := fun hβ ↦ by
          obtain ⟨hpm, hg2', hg3'⟩ := hε' hβ
          have heq : ε' = ε := by dsimp only [ε]; rw [hg2', mul_div_cancel_right₀ _ h1]
          exact ⟨heq, heq ▸ hpm, heq ▸ hg2', hg3'⟩
        refine ⟨0, 0, β, fun hβ ↦ (hε_eq hβ).2, ?_⟩
        rw [hPM_eq, hQ', hsh, ite_eq_left h1d, ite_eq_left h2d]
        have hpow : X 6 ^ (d - 3) * X 6 = (X 6 : MvPolynomial (Fin 10) K) ^ (d - 2) := by
          rw [← pow_succ, show d - 3 + 1 = d - 2 by omega]
        by_cases hβ : β = 0
        · subst hβ; simp
        · rw [(hε_eq hβ).1]; simp only [map_zero, zero_mul, zero_add]; linear_combination C β * E2PolyN0 (g 1) ε * hpow
    by_cases hM1 : M ≤ 1
    · -- `M ≤ 1`: `PM.degreeOf 6 ≤ 1`, so `PM` is ALREADY multiaffine in ALL 10 variables!
      have hPM_MA : ∀ k : Fin 10, PM.degreeOf k ≤ 1 := fun k ↦ by
        by_cases hk : k = 6
        · subst hk; rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun s hs ↦ ?_
          have := hPM_126 s hs; dsimp only [deg126] at this; omega
        · exact hPM_ne6 k hk
      exact hfrom_ma 0 PM (Nat.zero_le d) (by simp) hPM_zero (by simpa using hPM_hom) hPM_MA
        (hcomp_inv 1 (Or.inl rfl) M hM) (hcomp_inv 3 (Or.inr (Or.inl rfl)) M hM)
        (hcomp_inv 4 (Or.inr (Or.inr rfl)) M hM)
    · -- `M ≥ 2`: factor out `X 6 ^ (M - 2)`, prove `X 1 * X 2` coeff is `0`, then factor out one more `X 6`!
      have hM2 : 2 ≤ M := by omega
      let Q : MvPolynomial (Fin 10) K :=
        ∑ s ∈ PM.support, monomial (s - Finsupp.single 6 (M - 2)) (PM.coeff s)
      have hs6_ge (s : Fin 10 →₀ ℕ) (hs : s ∈ PM.support) : M - 2 ≤ s 6 := by
        have h126 := hPM_126 s hs; dsimp only [deg126] at h126
        have h1' := (monomial_le_degreeOf 1 hs).trans (hPM_ne6 1 (by decide))
        have h2' := (monomial_le_degreeOf 2 hs).trans (hPM_ne6 2 (by decide))
        omega
      have hPM_fac : PM = X 6 ^ (M - 2) * Q := by
        dsimp only [Q]; rw [Finset.mul_sum]; conv_lhs => rw [PM.as_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [X_pow_eq_monomial, monomial_mul, one_mul]
        refine congrArg (fun t ↦ monomial t (PM.coeff s)) ?_
        ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hk : k = 6
        · subst hk; simp; have := hs6_ge s hs; omega
        · simp [Ne.symm hk]
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hPM_zero (by rw [hPM_fac, h0, mul_zero])
      have hQ_coeff (t : Fin 10 →₀ ℕ) : Q.coeff t = PM.coeff (t + Finsupp.single 6 (M - 2)) := by
        dsimp only [Q]; rw [coeff_sum]
        by_cases hm : t + Finsupp.single 6 (M - 2) ∈ PM.support
        · rw [Finset.sum_eq_single (t + Finsupp.single 6 (M - 2))]
          · rw [coeff_monomial, ite_eq_left (by
              ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              split_ifs <;> omega)]
          · intro s hs hne
            rw [coeff_monomial, ite_eq_right fun heq ↦ hne ?_]
            ext k; have hk := congrArg (fun f : Fin 10 →₀ ℕ ↦ f k) heq
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hk ⊢
            by_cases hk6 : k = 6
            · subst hk6; simp only [ite_true] at hk ⊢; have := hs6_ge s hs; omega
            · simp only [Ne.symm hk6, ite_false, tsub_zero, add_zero] at hk ⊢; exact hk
          · intro hnot; exact absurd hm hnot
        · rw [notMem_support_iff.mp hm]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [coeff_monomial, ite_eq_right fun heq ↦ hm ?_]
          have hseq : s = t + Finsupp.single 6 (M - 2) := by
            ext k; have hk := congrArg (fun f : Fin 10 →₀ ℕ ↦ f k) heq
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hk ⊢
            by_cases hk6 : k = 6
            · subst hk6; simp only [ite_true] at hk ⊢; have := hs6_ge s hs; omega
            · simp only [Ne.symm hk6, ite_false, tsub_zero, add_zero] at hk ⊢; exact hk
          rwa [← hseq]
      have hQ_deg126 (t : Fin 10 →₀ ℕ) (ht : t ∈ Q.support) : deg126 t = 2 := by
        rw [mem_support_iff, hQ_coeff] at ht
        have h126 := hPM_126 _ (mem_support_iff.mpr ht)
        dsimp only [deg126] at h126 ⊢
        simp only [Finsupp.add_apply, Finsupp.single_apply, show (6 : Fin 10) ≠ 1 by decide,
          show (6 : Fin 10) ≠ 2 by decide, ite_false, ite_true, add_zero] at h126
        omega
      have hQ_hom : Q.IsHomogeneous (d - (M - 2)) := fun t ht ↦ by
        rw [hQ_coeff] at ht
        have hsd := isHomog_sum_eq_n0c hPM_hom ht
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hsd
        simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]; omega
      have hQ0 : Q.degreeOf 0 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht ↦ ?_)
        rw [mem_support_iff, hQ_coeff] at ht
        have hle := (monomial_le_degreeOf 0 (mem_support_iff.mpr ht)).trans_eq hPM0
        simp only [Finsupp.add_apply, Finsupp.single_apply, show (6 : Fin 10) ≠ 0 by decide, ite_false, add_zero] at hle
        exact hle
      have hQ_ne6 (k : Fin 10) (hk : k ≠ 6) : Q.degreeOf k ≤ 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun t ht ↦ ?_
        rw [mem_support_iff, hQ_coeff] at ht
        have hle := (monomial_le_degreeOf k (mem_support_iff.mpr ht)).trans (hPM_ne6 k hk)
        simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hk, ite_false, add_zero] at hle
        exact hle
      -- `A10Poly g i 6 = A10Poly g 2 6 ≠ 0` for all `i ∈ {1, 2, 3, 4}`!
      have hU_eq (i : Fin 5) (hi : i = 1 ∨ i = 3 ∨ i = 4) : A10Poly g i 6 = A10Poly g 2 6 := by
        have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        rcases hi with rfl | rfl | rfl <;>
          (simp only [A10Poly, linPoly10, Fin.sum_univ_def, hfr10, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, A10Mat, e10, hg0]; simp)
      have hU_ne : A10Poly g 2 6 ≠ 0 := by
        intro h0; have hev := congrArg (MvPolynomial.eval (e10 1)) h0
        have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        simp only [A10Poly, linPoly10, Fin.sum_univ_def, hfr10, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, A10Mat, e10, hg0] at hev
        simp at hev; exact h1 hev
      have hQ_inv (i : Fin 5) (hi : i = 1 ∨ i = 3 ∨ i = 4) :
          aeval (A10Poly g i) Q = aeval (A10Poly g 2) Q := by
        have hinv : aeval (A10Poly g i) PM = aeval (A10Poly g 2) PM := hcomp_inv i hi M hM
        rw [hPM_fac, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, hU_eq i hi] at hinv
        exact mul_left_cancel₀ (pow_ne_zero (M - 2) hU_ne) hinv
      -- One-line second-derivative kill of `C_12 := pderiv 1 (pderiv 2 Q)` from `hQ_inv 3`!
      have hC12_zero : pderiv 1 (pderiv 2 Q) = 0 := by
        have hpd_e (m : Fin 5) (hm : m = 2 ∨ m = 3) (k : Fin 10) (hk : k = 1 ∨ k = 3)
            {F : MvPolynomial (Fin 10) K} (hF0 : F.degreeOf 0 = 0) :
            pderiv k (aeval (A10Poly g m) F) =
              (if k = 1 then
                (if m = 3 then aeval (A10Poly g m) (pderiv 1 F) else 0) +
                  C (g 1) * aeval (A10Poly g m) (pderiv 6 F)
               else
                aeval (A10Poly g m) (pderiv 2 F) + C (g 3) * aeval (A10Poly g m) (pderiv 6 F)) := by
          rw [pderiv_aeval_A10Poly_n0c]
          have hp0 : pderiv 0 F = 0 := pderiv_eq_zero_of_degreeOf_eq_zero_n0c hF0
          have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
          rw [Fin.sum_univ_def, hfr10]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rcases hm with rfl | rfl <;> rcases hk with rfl | rfl <;>
            simp [A10Mat, Pi.single_apply, hg0, hp0]
        have hQ0_pd (k : Fin 10) : (pderiv k Q).degreeOf 0 = 0 :=
          Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt k 0 Q).trans_eq hQ0)
        have hpd11 : pderiv 1 (pderiv 1 Q) = 0 :=
          pderiv_eq_zero_of_degreeOf_eq_zero_n0c (degreeOf_pderiv_self_eq_zero_bt (hQ_ne6 1 (by decide)))
        have hpd22 : pderiv 2 (pderiv 2 Q) = 0 :=
          pderiv_eq_zero_of_degreeOf_eq_zero_n0c (degreeOf_pderiv_self_eq_zero_bt (hQ_ne6 2 (by decide)))
        have h11 := congrArg (fun F ↦ pderiv 1 (pderiv 1 F)) (hQ_inv 3 (Or.inr (Or.inl rfl)))
        have h33 := congrArg (fun F ↦ pderiv 3 (pderiv 3 F)) (hQ_inv 3 (Or.inr (Or.inl rfl)))
        have h13 := congrArg (fun F ↦ pderiv 1 (pderiv 3 F)) (hQ_inv 3 (Or.inr (Or.inl rfl)))
        rw [hpd_e 3 (Or.inr rfl) 1 (Or.inl rfl) hQ0, hpd_e 2 (Or.inl rfl) 1 (Or.inl rfl) hQ0] at h11
        simp only [↓reduceIte, Fin.reduceEq, zero_add, map_add, pderiv_mul, pderiv_C, zero_mul,
          hpd_e 3 (Or.inr rfl) 1 (Or.inl rfl) (hQ0_pd 1), hpd_e 3 (Or.inr rfl) 1 (Or.inl rfl) (hQ0_pd 6),
          hpd_e 2 (Or.inl rfl) 1 (Or.inl rfl) (hQ0_pd 6), hpd11, map_zero, pderiv_comm_bt 6 1 Q] at h11
        rw [hpd_e 3 (Or.inr rfl) 3 (Or.inr rfl) hQ0, hpd_e 2 (Or.inl rfl) 3 (Or.inr rfl) hQ0] at h33
        simp only [Fin.reduceEq, ↓reduceIte, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
          hpd_e 3 (Or.inr rfl) 3 (Or.inr rfl) (hQ0_pd 2), hpd_e 3 (Or.inr rfl) 3 (Or.inr rfl) (hQ0_pd 6),
          hpd_e 2 (Or.inl rfl) 3 (Or.inr rfl) (hQ0_pd 2), hpd_e 2 (Or.inl rfl) 3 (Or.inr rfl) (hQ0_pd 6),
          hpd22, map_zero, pderiv_comm_bt 6 2 Q] at h33
        rw [hpd_e 3 (Or.inr rfl) 3 (Or.inr rfl) hQ0, hpd_e 2 (Or.inl rfl) 3 (Or.inr rfl) hQ0] at h13
        simp only [Fin.reduceEq, ↓reduceIte, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
          hpd_e 3 (Or.inr rfl) 1 (Or.inl rfl) (hQ0_pd 2), hpd_e 3 (Or.inr rfl) 1 (Or.inl rfl) (hQ0_pd 6),
          hpd_e 2 (Or.inl rfl) 1 (Or.inl rfl) (hQ0_pd 2), hpd_e 2 (Or.inl rfl) 1 (Or.inl rfl) (hQ0_pd 6),
          pderiv_comm_bt 6 2 Q] at h13
        -- Since `deg126 = 2` on `Q`, `pderiv 1 (pderiv 6 Q)`, `pderiv 2 (pderiv 6 Q)`, `pderiv 6 (pderiv 6 Q)` have `deg126 = 0`!
        -- Wait: our identity DOES NOT EVEN NEED `deg126 = 0` — it cancels `pderiv 6 (pderiv 6 Q)`, `pderiv 1 (pderiv 6 Q)`, AND `pderiv 2 (pderiv 6 Q)` ALGEBRAICALLY!!
        have hcomb : C (2 * g 1 * g 3) * aeval (A10Poly g 3) (pderiv 1 (pderiv 2 Q)) = 0 := by
          simp only [map_mul, map_ofNat]
          linear_combination 2 * C (g 1) * C (g 3) * h13 - C (g 3) ^ 2 * h11 - C (g 1) ^ 2 * h33
        have hnz : (2 : K) * g 1 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1) h3
        exact aeval_A10Poly_inj_n0c hg0 h1 h2 h3 (by decide)
          ((mul_eq_zero.mp hcomb).resolve_left (mt C_eq_zero.mp hnz))
      -- Therefore every `t ∈ Q.support` has `t 6 ≥ 1` (since `t 1 + t 2 + t 6 = 2`, `t 1 ≤ 1`, `t 2 ≤ 1`, and NOT `t 1 = 1 ∧ t 2 = 1`)!
      have ht6_pos (t : Fin 10 →₀ ℕ) (ht : t ∈ Q.support) : 1 ≤ t 6 := by
        have h126 := hQ_deg126 t ht; dsimp only [deg126] at h126
        have ht1 := (monomial_le_degreeOf 1 ht).trans (hQ_ne6 1 (by decide))
        have ht2 := (monomial_le_degreeOf 2 ht).trans (hQ_ne6 2 (by decide))
        by_contra h0
        have ht60 : t 6 = 0 := by omega
        have ht11 : t 1 = 1 := by omega
        have ht21 : t 2 = 1 := by omega
        have hc := congrArg (fun F : MvPolynomial (Fin 10) K ↦
          F.coeff (t - Finsupp.single (1 : Fin 10) (1 : ℕ) - Finsupp.single (2 : Fin 10) (1 : ℕ))) hC12_zero
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hc
        have hadd : t - Finsupp.single (1 : Fin 10) (1 : ℕ) - Finsupp.single (2 : Fin 10) (1 : ℕ) +
            Finsupp.single (1 : Fin 10) (1 : ℕ) + Finsupp.single (2 : Fin 10) (1 : ℕ) = t := by
          ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hk1 : k = 1
          · subst hk1; simp [ht11]
          · by_cases hk2 : k = 2
            · subst hk2; simp [ht21]
            · simp [Ne.symm hk1, Ne.symm hk2]
        have h0_1 : (t - Finsupp.single (1 : Fin 10) (1 : ℕ) - Finsupp.single (2 : Fin 10) (1 : ℕ)) 1 = 0 := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, ht11]
        have h0_2 : (t - Finsupp.single (1 : Fin 10) (1 : ℕ) - Finsupp.single (2 : Fin 10) (1 : ℕ) +
            Finsupp.single (1 : Fin 10) (1 : ℕ)) 2 = 0 := by
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ht21]
        rw [hadd, h0_1, h0_2, Nat.cast_zero, zero_add, mul_one, mul_one] at hc
        exact mem_support_iff.mp ht hc
      -- Factor `Q = X 6 * Q'` where `Q'` has `deg126 = 1`, hence `Q'.degreeOf 6 ≤ 1` (100% multiaffine!)!
      let Q' : MvPolynomial (Fin 10) K :=
        ∑ t ∈ Q.support, monomial (t - Finsupp.single 6 1) (Q.coeff t)
      have hQ_fac : Q = X 6 * Q' := by
        dsimp only [Q']; rw [Finset.mul_sum]; conv_lhs => rw [Q.as_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [X, monomial_mul, one_mul]
        refine congrArg (fun u ↦ monomial u (Q.coeff t)) ?_
        ext k
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hk : k = 6
        · subst hk; simp; have := ht6_pos t ht; omega
        · simp [Ne.symm hk]
      have hQ'_ne : Q' ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_fac, h0, mul_zero])
      have hQ'_coeff (t : Fin 10 →₀ ℕ) : Q'.coeff t = Q.coeff (t + Finsupp.single 6 1) := by
        dsimp only [Q']; rw [coeff_sum]
        by_cases hm : t + Finsupp.single 6 1 ∈ Q.support
        · rw [Finset.sum_eq_single (t + Finsupp.single 6 1)]
          · rw [coeff_monomial, ite_eq_left (by
              ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega)]
          · intro s hs hne
            rw [coeff_monomial, ite_eq_right fun heq ↦ hne ?_]
            ext k; have hk := congrArg (fun f : Fin 10 →₀ ℕ ↦ f k) heq
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hk ⊢
            by_cases hk6 : k = 6
            · subst hk6; simp only [ite_true] at hk ⊢; have := ht6_pos s hs; omega
            · simp only [Ne.symm hk6, ite_false, tsub_zero, add_zero] at hk ⊢; exact hk
          · intro hnot; exact absurd hm hnot
        · rw [notMem_support_iff.mp hm]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [coeff_monomial, ite_eq_right fun heq ↦ hm ?_]
          have hseq : s = t + Finsupp.single 6 1 := by
            ext k; have hk := congrArg (fun f : Fin 10 →₀ ℕ ↦ f k) heq
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hk ⊢
            by_cases hk6 : k = 6
            · subst hk6; simp only [ite_true] at hk ⊢; have := ht6_pos s hs; omega
            · simp only [Ne.symm hk6, ite_false, tsub_zero, add_zero] at hk ⊢; exact hk
          rwa [← hseq]
      have hQ'_hom : Q'.IsHomogeneous (d - (M - 1)) := fun t ht ↦ by
        rw [hQ'_coeff] at ht
        have hsd := isHomog_sum_eq_n0c hQ_hom ht
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hsd
        simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]; omega
      have hQ'_MA (k : Fin 10) : Q'.degreeOf k ≤ 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun t ht ↦ ?_
        rw [mem_support_iff, hQ'_coeff] at ht
        by_cases hk6 : k = 6
        · subst hk6
          have h126 := hQ_deg126 _ (mem_support_iff.mpr ht)
          dsimp only [deg126] at h126
          simp only [Finsupp.add_apply, Finsupp.single_apply, show (6 : Fin 10) ≠ 1 by decide,
            show (6 : Fin 10) ≠ 2 by decide, ite_false, ite_true, add_zero] at h126
          omega
        · have hle := (monomial_le_degreeOf k (mem_support_iff.mpr ht)).trans (hQ_ne6 k hk6)
          simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hk6, ite_false, add_zero] at hle
          exact hle
      have hQ'_inv (i : Fin 5) (hi : i = 1 ∨ i = 3 ∨ i = 4) :
          aeval (A10Poly g i) Q' = aeval (A10Poly g 2) Q' := by
        have hinv := hQ_inv i hi
        rw [hQ_fac, map_mul, map_mul, aeval_X, aeval_X, hU_eq i hi] at hinv
        exact mul_left_cancel₀ hU_ne hinv
      have hPM_fac' : PM = X 6 ^ (M - 1) * Q' := by
        rw [hPM_fac, hQ_fac, ← mul_assoc, ← pow_succ, show M - 2 + 1 = M - 1 by omega]
      exact hfrom_ma (M - 1) Q' (by omega) hPM_fac' hQ'_ne hQ'_hom hQ'_MA
        (hQ'_inv 1 (Or.inl rfl)) (hQ'_inv 3 (Or.inr (Or.inl rfl))) (hQ'_inv 4 (Or.inr (Or.inr rfl)))
  -- Step 3: Sum `comp126 M P` over `M ∈ Finset.range (d + 1)`!
  choose αM βM γM hγM hPM using fun M : Fin (d + 1) ↦ hcomp_class M.1 (Nat.le_of_lt_succ M.2)
  refine ⟨∑ M : Fin (d + 1), αM M, ∑ M : Fin (d + 1), βM M, ∑ M : Fin (d + 1), γM M, ?_, ?_⟩
  · intro hne
    have hex : ∃ M : Fin (d + 1), γM M ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun M _ ↦ hall M)
    obtain ⟨M₀, hM₀⟩ := hex
    exact hγM M₀ hM₀
  · rw [hP_sum, ← Fin.sum_univ_eq_sum_range (fun M ↦ comp126 M P) (d + 1)]
    have hrew (M : Fin (d + 1)) := hPM M
    simp_rw [hrew, Finset.sum_add_distrib, map_sum, Finset.sum_mul]
    congr 1
    · congr 1
      by_cases h1d : 1 ≤ d
      · simp [h1d, Finset.sum_mul]
      · simp [h1d]
    · by_cases h2d : 2 ≤ d
      · simp [h2d, Finset.sum_mul]
      · simp [h2d]


/-! ### Section 3: `U`-Elimination Wrapper for `false_of_dr_E2PolyN0_234` -/

private theorem pderiv_w3_E2PolyN0_n0c (g1 ε : K) (q : Fin 4) (w : Fin 10 → K) :
    eval w (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) =
      match q with | 0 => 0 | 1 => w 5 | 2 => ε * w 4 | 3 => w 3 := by
  fin_cases q <;> · unfold E2PolyN0; simp [Derivation.leibniz, pderiv_X]; try ring

private theorem pderiv_w3_P1Poly_n0c (g : Fin 4 → K) (q : Fin 4) (w : Fin 10 → K) :
    eval w (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) = g q := by
  unfold P1Poly; rw [map_sum, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
  · simp [Derivation.leibniz, pderiv_X]; fin_cases q <;> rfl
  · intro k _ hk; simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 10) K) hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private def freeE_234_n0c : Fin 4 → Vertex 5
  | 2 => edgeV 6
  | _ => edgeV 4

private theorem v4_eq_iff (a b : Vertex 4) :
    a = b ↔ (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption

private theorem v5_eq_iff (a b : Vertex 5) :
    a = b ↔ (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩; funext i; fin_cases i <;> assumption

private theorem vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
private theorem vec5_0 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 0 = a := rfl
private theorem vec5_1 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 1 = b := rfl
private theorem vec5_2 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl
private theorem vec5_3 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl
private theorem vec5_4 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl

private theorem ins5_0 (i : Fin 5) (b : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i b v 0 = if i = 0 then b else v 0 := by revert i b v; decide
private theorem ins5_1 (i : Fin 5) (b : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i b v 1 = if i = 1 then b else if i = 0 then v 0 else v 1 := by revert i b v; decide
private theorem ins5_2 (i : Fin 5) (b : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i b v 2 = if i = 2 then b else if i = 0 ∨ i = 1 then v 1 else v 2 := by revert i b v; decide
private theorem ins5_3 (i : Fin 5) (b : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i b v 3 = if i = 3 then b else if i = 4 then v 3 else v 2 := by revert i b v; decide
private theorem ins5_4 (i : Fin 5) (b : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i b v 4 = if i = 4 then b else v 3 := by revert i b v; decide

private theorem rem5_0 (i : Fin 5) (u : Vertex 5) :
    Fin.removeNth (α := fun _ ↦ Bool) i u 0 = if i = 0 then u 1 else u 0 := by revert i u; decide
private theorem rem5_1 (i : Fin 5) (u : Vertex 5) :
    Fin.removeNth (α := fun _ ↦ Bool) i u 1 = if i = 0 ∨ i = 1 then u 2 else u 1 := by revert i u; decide
private theorem rem5_2 (i : Fin 5) (u : Vertex 5) :
    Fin.removeNth (α := fun _ ↦ Bool) i u 2 = if i = 3 ∨ i = 4 then u 2 else u 3 := by revert i u; decide
private theorem rem5_3 (i : Fin 5) (u : Vertex 5) :
    Fin.removeNth (α := fun _ ↦ Bool) i u 3 = if i = 4 then u 3 else u 4 := by revert i u; decide

private def w23VIdx (v : Vertex 4) : Option (Fin 10) :=
  if v = w2V 0 then some 0
  else if v = w2V 1 then some 1
  else if v = w2V 2 then some 2
  else if v = w2V 3 then some 3
  else if v = w2V 4 then some 4
  else if v = w2V 5 then some 5
  else if v = lagW3 0 then some 6
  else if v = lagW3 1 then some 7
  else if v = lagW3 2 then some 8
  else if v = lagW3 3 then some 9
  else none

private theorem w23VIdx_w23V (k : Fin 10) : w23VIdx (w23V k) = some k := by revert k; decide

private theorem w23V_of_w23VIdx {v : Vertex 4} {k : Fin 10} (h : w23VIdx v = some k) :
    w23V k = v := by
  revert v k; decide

private theorem bot4V_apply_n0c (i : Fin 4) : bot4V i = false := rfl
private theorem top4V_apply_n0c (i : Fin 4) : top4V i = true := rfl

private theorem v_split_n0c : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V →
    v ≠ singV 0 → v ≠ singV 1 → v ≠ w2V 5 → v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 →
    (v 2 = true ∧ v ≠ lagW3 1 ∧ v ≠ lagW3 3) ∨ (v 3 = true ∧ v ≠ lagW3 1 ∧ v ≠ lagW3 2) := by
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp [bot4V_apply_n0c, top4V_apply_n0c, singV, w2V, lagW3,
      v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3, Function.update_apply, h0, h1, h2, h3]

private theorem wt_ins1_v4Low_lt4_n0c (r' : Fin 11) :
    Cube.weight (Fin.insertNth (1 : Fin 5) true (v4Low ⟨r'.1, by omega⟩) : Vertex 5) < 4 := by
  revert r'; decide

private theorem ins2_false_bit3_of_bit2_n0c (u : Vertex 4) (hu : u 2 = true) :
    (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u) 3 = true := by
  revert u hu; decide

private theorem rem3_ins2_false_of_bit3_false_n0c (u : Vertex 4)
    (h3 : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u) 3 = false) :
    Fin.removeNth 3 (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u) = u := by
  revert u h3; decide

private theorem ins3_false_bit4_of_bit3_n0c (u : Vertex 4) (hu : u 3 = true) :
    (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u) 4 = true := by
  revert u hu; decide

private theorem rem4_ins3_false_of_bit4_false_n0c (u : Vertex 4)
    (h4 : (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u) 4 = false) :
    Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u) = u := by
  revert u h4; decide

private def insTrueW2Idx_n0c (i : Fin 5) (r : Fin 6) : Fin 10 :=
  match i.1, r.1 with
  | 0, 0 => 4 | 0, 1 => 5 | 0, 2 => 6 | 0, 3 => 7 | 0, 4 => 8 | 0, 5 => 9
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 7 | 1, 4 => 8 | 1, 5 => 9
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 9
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 6 | 3, 5 => 8
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 4 | 4, 4 => 5 | 4, 5 => 7
  | _, _ => 0

private def insFalseW3Idx_n0c (i : Fin 5) (p : Fin 4) : Fin 10 :=
  match i.1, p.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 6
  | 2, 0 => 1 | 2, 1 => 4 | 2, 2 => 7 | 2, 3 => 8
  | 3, 0 => 2 | 3, 1 => 5 | 3, 2 => 7 | 3, 3 => 9
  | 4, 0 => 3 | 4, 1 => 6 | 4, 2 => 8 | 4, 3 => 9
  | _, _ => 0

private def insTrueW1Idx_n0c (i : Fin 5) (q : Fin 4) : Fin 26 :=
  match i.1, q.1 with
  | 0, 0 => 6 | 0, 1 => 7 | 0, 2 => 8 | 0, 3 => 9
  | 1, 0 => 6 | 1, 1 => 10 | 1, 2 => 11 | 1, 3 => 12
  | 2, 0 => 7 | 2, 1 => 10 | 2, 2 => 13 | 2, 3 => 14
  | 3, 0 => 8 | 3, 1 => 11 | 3, 2 => 13 | 3, 3 => 15
  | 4, 0 => 9 | 4, 1 => 12 | 4, 2 => 14 | 4, 3 => 15
  | _, _ => 0

private def insFalseW2Idx_n0c (i : Fin 5) (r : Fin 6) : Fin 26 :=
  match i.1, r.1 with
  | 0, 0 => 15 | 0, 1 => 14 | 0, 2 => 13 | 0, 3 => 12 | 0, 4 => 11 | 0, 5 => 10
  | 1, 0 => 15 | 1, 1 => 14 | 1, 2 => 13 | 1, 3 => 9 | 1, 4 => 8 | 1, 5 => 7
  | 2, 0 => 15 | 2, 1 => 12 | 2, 2 => 11 | 2, 3 => 9 | 2, 4 => 8 | 2, 5 => 6
  | 3, 0 => 14 | 3, 1 => 12 | 3, 2 => 10 | 3, 3 => 9 | 3, 4 => 7 | 3, 5 => 6
  | 4, 0 => 13 | 4, 1 => 11 | 4, 2 => 10 | 4, 3 => 8 | 4, 4 => 7 | 4, 5 => 6
  | _, _ => 0

private theorem ins_true_w2V_eq_n0c (i : Fin 5) (r : Fin 6) :
    Fin.insertNth (α := fun _ ↦ Bool) i true (w2V r) = edgeV (insTrueW2Idx_n0c i r) := by
  revert i r; decide

private theorem ins_false_lagW3_eq_n0c (i : Fin 5) (p : Fin 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i false (lagW3 p) = edgeV (insFalseW3Idx_n0c i p) := by
  revert i p; decide

private theorem ins_true_singV_eq_n0c (i : Fin 5) (q : Fin 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i true (singV q) = v5Init (insTrueW1Idx_n0c i q) := by
  revert i q; decide

private theorem ins_false_w2V_eq_n0c (i : Fin 5) (r : Fin 6) :
    Fin.insertNth (α := fun _ ↦ Bool) i false (w2V r) = v5Init (insFalseW2Idx_n0c i r) := by
  revert i r; decide

private theorem wt_ins_true_w2V_lt4_n0c (i : Fin 5) (r : Fin 6) :
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) i true (w2V r) : Vertex 5) < 4 := by
  revert i r; decide

private theorem wt_ins_true_singV_lt4_n0c (i : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) i true (singV q) : Vertex 5) < 4 := by
  revert i q; decide

set_option maxHeartbeats 600000 in
/-- **Face-`{2, 3, 4}`-Only `E2PolyN0` Kill (`false_of_dr_E2PolyN0_234_n0c`):**
needs ONLY the two surjective adjacent pairs `(2, 3)` and `(3, 4)` to kill both `(E2, C)`
(`isP1 = false`) and `(E2, P1)` (`isP1 = true`) for ALL `r ≥ 2`! -/
private theorem false_of_dr_E2PolyN0_234_n0c [CharZero K] {g : Fin 4 → K} {g1 ε : K}
    (hg0 : g 0 = 0) (hg1 : g 1 = g1) (hg2 : g 2 = ε * g1) (hg3 : g 3 = g1)
    (hg1_ne : g1 ≠ 0) (hε : ε = 1 ∨ ε = -1)
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (isP1 : Bool)
    (hDr_id : ∀ (i j : Fin 5), (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) → ∀ (η : Vertex 5 → K),
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (E2PolyN0 g1 ε) *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (if isP1 then
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) (E2PolyN0 g1 ε) *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))
         else
          eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε))) *
        eval (lowEta η (j.succAbove q)) Dr) :
    False := by
  classical
  have hP1_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (P1Poly g) =
      g1 ^ 2 * (x 4 + ε * x 5 + x 6 + x 7 + ε * x 8 + x 9) := by
    rw [eval_P1Poly_eq]
    rcases hε with rfl | rfl <;> fin_cases i <;> simp [A10Mat, hg0, hg1, hg2, hg3] <;> ring
  have hE2_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (E2PolyN0 g1 ε) =
      g1 * (x 4 * x 9 + ε * x 5 * x 8 + x 6 * x 7) :=
    eval_E2PolyN0_A10Mat hg0 hg1 hg2 hg3 hε i x
  have heval_top (w : Vertex 4 → K) : eval (update w top4V 0) Dr = eval w Dr := by
    have hk : killVarBT top4V Dr = Dr := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne
        have := monomial_le_degreeOf top4V (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
        rw [hDr_top] at this; omega
    rw [← eval_killVarBT, hk]
  have hdeg0_of_eq {v₀ : Vertex 4} (hv_ne_top : v₀ ≠ top4V)
      (heq : ∀ y : Vertex 4 → K, eval (update y v₀ 0) Dr = eval y Dr) : Dr.degreeOf v₀ = 0 := by
    have hk : killVarBT v₀ Dr = Dr := MvPolynomial.funext fun y ↦ by rw [eval_killVarBT, heq y]
    rw [← hk]; exact degreeOf_killVarBT_self v₀ Dr
  have hkill_b (b : Fin 4) (hb : b = 2 ∨ b = 3) (v₀ : Vertex 4)
      (hv_bit : v₀ b = true) (hv_ne_top : v₀ ≠ top4V)
      (hv_untied : (b = 2 → v₀ ≠ lagW3 1 ∧ v₀ ≠ lagW3 3) ∧ (b = 3 → v₀ ≠ lagW3 1 ∧ v₀ ≠ lagW3 2)) :
      Dr.degreeOf v₀ = 0 := by
    refine hdeg0_of_eq hv_ne_top fun y ↦ ?_
    let η (t : K) : Vertex 5 → K := fun u ↦
      if u = freeE_234_n0c b then t
      else if u b.succ = false then y (Fin.removeNth b.succ u)
      else if u b.castSucc = false then
        if Fin.removeNth b.castSucc u = v₀ then 0 else y (Fin.removeNth b.castSucc u)
      else 0
    have hlow_succ (t : K) : lowEta (η t) b.succ = update y top4V 0 := by
      funext v; unfold lowEta
      by_cases hvt : v = top4V
      · simp [hvt]
      · rw [ite_eq_right hvt, update_of_ne hvt]
        have hne_free : Fin.insertNth b.succ false v ≠ freeE_234_n0c b := fun heq ↦ by
          have hbit := congrFun heq b.succ; rw [Fin.insertNth_apply_same] at hbit
          have htrue : freeE_234_n0c b b.succ = true := by rcases hb with rfl | rfl <;> decide
          rw [htrue] at hbit; exact Bool.false_ne_true hbit
        simp [η, hne_free]
    have hlow_castSucc (t : K) : lowEta (η t) b.castSucc = update (update y v₀ 0) top4V 0 := by
      funext v; unfold lowEta
      by_cases hvt : v = top4V
      · simp [hvt]
      · rw [ite_eq_right hvt, update_of_ne hvt]
        have hne_free : Fin.insertNth b.castSucc false v ≠ freeE_234_n0c b := fun heq ↦ by
          have hbit := congrFun heq b.castSucc; rw [Fin.insertNth_apply_same] at hbit
          have htrue : freeE_234_n0c b b.castSucc = true := by rcases hb with rfl | rfl <;> decide
          rw [htrue] at hbit; exact Bool.false_ne_true hbit
        by_cases hvv : v = v₀
        · rw [hvv] at hne_free ⊢
          have hbit_succ : (Fin.insertNth (α := fun _ ↦ Bool) b.castSucc false v₀) b.succ = true :=
            (by decide : ∀ (b' : Fin 4) (v' : Vertex 4), v' b' = true →
              (Fin.insertNth (α := fun _ ↦ Bool) b'.castSucc false v') b'.succ = true) b v₀ hv_bit
          simp [η, hne_free, hbit_succ]
        · rw [update_of_ne hvv]
          by_cases hvs : (Fin.insertNth (α := fun _ ↦ Bool) b.castSucc false v) b.succ = false
          · have hrem_eq := (by decide : ∀ (b' : Fin 4) (v' : Vertex 4),
              (Fin.insertNth (α := fun _ ↦ Bool) b'.castSucc false v') b'.succ = false →
              Fin.removeNth b'.succ (Fin.insertNth (α := fun _ ↦ Bool) b'.castSucc false v') = v') b v hvs
            simp [η, hne_free, hvs, hrem_eq]
          · simp [η, hne_free, hvs, hvv]
    have hspec_eq (t : K) :
        (if isP1 then
          g1 ^ 2 * (-(t ^ 2) - (1 + ε) * t * (if b = 2 then y (lagW3 1) + y (lagW3 3) else y (lagW3 1) + y (lagW3 2)) +
            (1 + ε) * (if b = 2 then y (lagW3 1) * y (lagW3 3) else y (lagW3 1) * y (lagW3 2)))
         else (if b = 2 then ε * t else -t)) *
        (eval (update y v₀ 0) Dr - eval y Dr) = 0 := by
      have hid := hDr_id b.castSucc b.succ (by rcases hb with rfl | rfl <;> simp) (η t)
      simp only [pderiv_w3_E2PolyN0_n0c, pderiv_w3_P1Poly_n0c, hP1_A, hE2_A] at hid
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      rcases hb with rfl | rfl
      · have hv1 : v₀ ≠ lagW3 1 := (hv_untied.1 rfl).1
        have hv3 : v₀ ≠ lagW3 3 := (hv_untied.1 rfl).2
        have he4 : η t (edgeV 4) = y (lagW3 1) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (2 : Fin 4).castSucc (edgeV 4) = lagW3 1 by decide, ite_eq_right hv1.symm]
        have he5 : η t (edgeV 5) = y (lagW3 1) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (2 : Fin 4).succ (edgeV 5) = lagW3 1 by decide]
        have he6 : η t (edgeV 6) = t := by simp [η, freeE_234_n0c]
        have he7 : η t (edgeV 7) = y (lagW3 2) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (2 : Fin 4).succ (edgeV 7) = lagW3 2 by decide]
        have he8 : η t (edgeV 8) = y (lagW3 3) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (2 : Fin 4).castSucc (edgeV 8) = lagW3 3 by decide, ite_eq_right hv3.symm]
        have he9 : η t (edgeV 9) = y (lagW3 3) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (2 : Fin 4).succ (edgeV 9) = lagW3 3 by decide]
        have hD2 : eval (lowEta (η t) 2) Dr = eval (update y v₀ 0) Dr := by
          rw [show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl, hlow_castSucc, heval_top]
        have hD3 : eval (lowEta (η t) 3) Dr = eval y Dr := by
          rw [show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hlow_succ, heval_top]
        cases isP1 <;> rcases hε with rfl | rfl <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hid ⊢;
           simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
             he4, he5, he6, he7, he8, he9, hD2, hD3] at hid;
           rcases hid with h | h <;>
             first | (rw [h]; ring)
                   | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
                   | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
      · have hv1 : v₀ ≠ lagW3 1 := (hv_untied.2 rfl).1
        have hv2 : v₀ ≠ lagW3 2 := (hv_untied.2 rfl).2
        have he4 : η t (edgeV 4) = t := by simp [η, freeE_234_n0c]
        have he5 : η t (edgeV 5) = y (lagW3 1) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (3 : Fin 4).castSucc (edgeV 5) = lagW3 1 by decide, ite_eq_right hv1.symm]
        have he6 : η t (edgeV 6) = y (lagW3 1) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (3 : Fin 4).succ (edgeV 6) = lagW3 1 by decide]
        have he7 : η t (edgeV 7) = y (lagW3 2) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (3 : Fin 4).castSucc (edgeV 7) = lagW3 2 by decide, ite_eq_right hv2.symm]
        have he8 : η t (edgeV 8) = y (lagW3 2) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (3 : Fin 4).succ (edgeV 8) = lagW3 2 by decide]
        have he9 : η t (edgeV 9) = y (lagW3 3) := by
          dsimp only [η]; rw [ite_eq_right (by decide), ite_eq_left (by decide),
            show Fin.removeNth (3 : Fin 4).succ (edgeV 9) = lagW3 3 by decide]
        have hD3 : eval (lowEta (η t) 3) Dr = eval (update y v₀ 0) Dr := by
          rw [show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl, hlow_castSucc, heval_top]
        have hD4 : eval (lowEta (η t) 4) Dr = eval y Dr := by
          rw [show (4 : Fin 5) = (3 : Fin 4).succ from rfl, hlow_succ, heval_top]
        cases isP1 <;> rcases hε with rfl | rfl <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, show (3 : Fin 4) ≠ 2 by decide] at hid ⊢;
           simp [A10Mat, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hg0, hg1, hg2, hg3,
             he4, he5, he6, he7, he8, he9, hD3, hD4] at hid;
           rcases hid with h | h <;>
             first | (rw [h]; ring)
                   | linear_combination (eval (update y v₀ 0) Dr - eval y Dr) * h
                   | linear_combination -(eval (update y v₀ 0) Dr - eval y Dr) * h)
    have hdiff0 : eval (update y v₀ 0) Dr - eval y Dr = 0 := by
      cases isP1
      · have h1 := hspec_eq 1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hnz : (if b = 2 then ε * (1 : K) else -1) ≠ 0 := by rcases hε with rfl | rfl <;> split_ifs <;> norm_num
        exact (mul_eq_zero.mp h1).resolve_left hnz
      · have h0' := hspec_eq 0; have h1' := hspec_eq 1; have h2' := hspec_eq 2
        simp only [↓reduceIte] at h0' h1' h2'
        have hcomb : (-2 * g1 ^ 2) * (eval (update y v₀ 0) Dr - eval y Dr) = 0 := by linear_combination h2' - 2 * h1' + h0'
        exact (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero 2 hg1_ne))
    exact sub_eq_zero.mp hdiff0
  have hsupp6 : ∀ v : Vertex 4, v ≠ singV 0 → v ≠ singV 1 → v ≠ w2V 5 →
      v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 → Dr.degreeOf v = 0 := by
    intro v hs0 hs1 hw5 hl1 hl2 hl3
    by_cases hbot : v = bot4V
    · subst hbot; exact hDr_bot
    · by_cases htop : v = top4V
      · subst htop; exact hDr_top
      · have hc := v_split_n0c v hbot htop hs0 hs1 hw5 hl1 hl2 hl3
        rcases hc with ⟨hbit, h1, h2⟩ | ⟨hbit, h1, h2⟩
        · exact hkill_b 2 (Or.inl rfl) v hbit htop ⟨fun _ ↦ ⟨h1, h2⟩, fun h ↦ absurd h (by decide)⟩
        · exact hkill_b 3 (Or.inr rfl) v hbit htop ⟨fun h ↦ absurd h (by decide), fun _ ↦ ⟨h1, h2⟩⟩
  have hkill_s1w5 (v₀ : Vertex 4) (hv₀ : v₀ = singV 1 ∨ v₀ = w2V 5) : Dr.degreeOf v₀ = 0 := by
    refine hdeg0_of_eq (by rcases hv₀ with rfl | rfl <;> decide) fun y ↦ ?_
    let u₀ : Vertex 5 := Fin.insertNth (1 : Fin 5) false v₀
    let η (s t : K) : Vertex 5 → K := fun u ↦
      if u = u₀ then s
      else if u = edgeV 9 then t
      else if u 1 = false then y (Fin.removeNth 1 u)
      else 0
    have hagree6 (w₁ w₂ : Vertex 4 → K)
        (h : w₁ (singV 0) = w₂ (singV 0) ∧ w₁ (singV 1) = w₂ (singV 1) ∧ w₁ (w2V 5) = w₂ (w2V 5) ∧
             w₁ (lagW3 1) = w₂ (lagW3 1) ∧ w₁ (lagW3 2) = w₂ (lagW3 2) ∧ w₁ (lagW3 3) = w₂ (lagW3 3)) :
        eval w₁ Dr = eval w₂ Dr := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases h0 : v = singV 0; · subst h0; rw [h.1]
      by_cases h1 : v = singV 1; · subst h1; rw [h.2.1]
      by_cases h5 : v = w2V 5; · subst h5; rw [h.2.2.1]
      by_cases hl1 : v = lagW3 1; · subst hl1; rw [h.2.2.2.1]
      by_cases hl2 : v = lagW3 2; · subst hl2; rw [h.2.2.2.2.1]
      by_cases hl3 : v = lagW3 3; · subst hl3; rw [h.2.2.2.2.2]
      have hle := monomial_le_degreeOf v hs; rw [hsupp6 v h0 h1 h5 hl1 hl2 hl3] at hle
      have : s v = 0 := by omega
      rw [this, pow_zero, pow_zero]
    have hD1_y (t : K) : eval (lowEta (η (y v₀) t) 1) Dr = eval y Dr := by
      refine (hagree6 _ (update y top4V 0) ?_).trans (heval_top y)
      rcases hv₀ with rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp [lowEta, η, u₀, edgeV, singV, w2V, lagW3, top4V,
          Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ,
          bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v4_eq_iff, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          rem5_0, rem5_1, rem5_2, rem5_3, vec4_0, vec4_1, vec4_2, vec4_3,
          vec5_0, vec5_1, vec5_2, vec5_3, vec5_4];
         try (congr 1; clear * -; decide))
    have hD1_0 (t : K) : eval (lowEta (η 0 t) 1) Dr = eval (update y v₀ 0) Dr := by
      refine (hagree6 _ (update (update y v₀ 0) top4V 0) ?_).trans (heval_top _)
      rcases hv₀ with rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp [lowEta, η, u₀, edgeV, singV, w2V, lagW3, top4V,
          Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ,
          bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v4_eq_iff, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          rem5_0, rem5_1, rem5_2, rem5_3, vec4_0, vec4_1, vec4_2, vec4_3,
          vec5_0, vec5_1, vec5_2, vec5_3, vec5_4];
         try (congr 1; clear * -; decide))
    have hD_same (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (s t : K) :
        eval (lowEta (η s t) m) Dr = eval (lowEta (η 0 t) m) Dr := by
      refine hagree6 _ _ ?_
      rcases hv₀ with rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp [lowEta, η, u₀, edgeV, singV, w2V, lagW3, top4V,
          Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ,
          bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v4_eq_iff, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          rem5_0, rem5_1, rem5_2, rem5_3, vec4_0, vec4_1, vec4_2, vec4_3,
          vec5_0, vec5_1, vec5_2, vec5_3, vec5_4];
         try (congr 1; clear * -; decide))
    have hedge_same (k : Fin 10) (s t : K) : η s t (edgeV k) = η 0 t (edgeV k) := by
      have hne : edgeV k ≠ u₀ := by rcases hv₀ with rfl | rfl <;> (fin_cases k <;> decide)
      simp [η, hne]
    have hdiff_t (t : K) :
        (if isP1 then g1 ^ 2 * (t + (y (lagW3 1) + ε * y (lagW3 2) + y (lagW3 3))) * t else t) *
        (eval (update y v₀ 0) Dr - eval y Dr) = 0 := by
      have h0 := hDr_id 2 3 (Or.inl ⟨rfl, rfl⟩) (η 0 t)
      have h1 := hDr_id 2 3 (Or.inl ⟨rfl, rfl⟩) (η (y v₀) t)
      simp only [pderiv_w3_E2PolyN0_n0c, pderiv_w3_P1Poly_n0c, hP1_A, hE2_A] at h0 h1
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at h0 h1
      simp only [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
        show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        hD1_y, hD1_0, hD_same 2 (Or.inl rfl), hD_same 3 (Or.inr (Or.inl rfl)),
        hD_same 4 (Or.inr (Or.inr rfl)), hedge_same] at h0 h1
      have he4 : η 0 t (edgeV 4) = y (lagW3 1) := by
        rcases hv₀ with rfl | rfl <;> simp [η, u₀, edgeV, singV, w2V, lagW3,
          bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v4_eq_iff, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          rem5_0, rem5_1, rem5_2, rem5_3, vec4_0, vec4_1, vec4_2, vec4_3,
          vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
        all_goals (congr 1; clear * -; decide)
      have he5 : η 0 t (edgeV 5) = y (lagW3 2) := by
        rcases hv₀ with rfl | rfl <;> simp [η, u₀, edgeV, singV, w2V, lagW3,
          bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v4_eq_iff, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          rem5_0, rem5_1, rem5_2, rem5_3, vec4_0, vec4_1, vec4_2, vec4_3,
          vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
        all_goals (congr 1; clear * -; decide)
      have he6 : η 0 t (edgeV 6) = y (lagW3 3) := by
        rcases hv₀ with rfl | rfl <;> simp [η, u₀, edgeV, singV, w2V, lagW3,
          bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v4_eq_iff, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          rem5_0, rem5_1, rem5_2, rem5_3, vec4_0, vec4_1, vec4_2, vec4_3,
          vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
        all_goals (congr 1; clear * -; decide)
      have he7 : η 0 t (edgeV 7) = 0 := by
        rcases hv₀ with rfl | rfl <;> simp [η, u₀, edgeV, singV, w2V,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      have he8 : η 0 t (edgeV 8) = 0 := by
        rcases hv₀ with rfl | rfl <;> simp [η, u₀, edgeV, singV, w2V,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      have he9 : η 0 t (edgeV 9) = t := by
        rcases hv₀ with rfl | rfl <;> simp [η, u₀, edgeV, singV, w2V,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      cases isP1 <;> rcases hε with rfl | rfl <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢;
         simp [A10Mat, hg0, hg1, hg2, hg3, he4, he5, he6, he7, he8, he9] at h0 h1;
         linear_combination h0 - h1)
    have hdiff0 : eval (update y v₀ 0) Dr - eval y Dr = 0 := by
      cases isP1
      · have h1 := hdiff_t 1; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h1; exact h1
      · have h0' := hdiff_t 0; have h1' := hdiff_t 1; have h2' := hdiff_t 2
        simp only [↓reduceIte] at h0' h1' h2'
        have hc : (2 * g1 ^ 2) * (eval (update y v₀ 0) Dr - eval y Dr) = 0 := by linear_combination h2' - 2 * h1' + h0'
        exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hg1_ne))
    exact sub_eq_zero.mp hdiff0
  have hsupp4 : ∀ v : Vertex 4, v ≠ singV 0 → v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 → Dr.degreeOf v = 0 := by
    intro v hs0 hl1 hl2 hl3
    by_cases hs1 : v = singV 1; · subst hs1; exact hkill_s1w5 _ (Or.inl rfl)
    by_cases hw5 : v = w2V 5; · subst hw5; exact hkill_s1w5 _ (Or.inr rfl)
    exact hsupp6 v hs0 hs1 hw5 hl1 hl2 hl3
  let pt4 (y0 y1 y2 y3 : K) : Vertex 4 → K := fun v ↦
    if v = singV 0 then y0 else if v = lagW3 1 then y1 else if v = lagW3 2 then y2 else if v = lagW3 3 then y3 else 0
  have heval_agree {w₁ w₂ : Vertex 4 → K}
      (h : w₁ (singV 0) = w₂ (singV 0) ∧ w₁ (lagW3 1) = w₂ (lagW3 1) ∧
           w₁ (lagW3 2) = w₂ (lagW3 2) ∧ w₁ (lagW3 3) = w₂ (lagW3 3)) :
      eval w₁ Dr = eval w₂ Dr := by
    rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases h0 : v = singV 0; · subst h0; rw [h.1]
    by_cases h1 : v = lagW3 1; · subst h1; rw [h.2.1]
    by_cases h2 : v = lagW3 2; · subst h2; rw [h.2.2.1]
    by_cases h3 : v = lagW3 3; · subst h3; rw [h.2.2.2]
    have hle := monomial_le_degreeOf v hs; rw [hsupp4 v h0 h1 h2 h3] at hle
    have : s v = 0 := by omega
    rw [this, pow_zero, pow_zero]
  have hdiag4 (t₁ t₃ : K) : eval (pt4 t₁ t₃ t₃ t₃) Dr = 0 := by
    rw [← hdiag t₁ t₃]; refine heval_agree ?_
    simp [pt4, show Cube.weight (singV 0) = 1 by decide, show Cube.weight (lagW3 1) = 3 by decide,
      show Cube.weight (lagW3 2) = 3 by decide, show Cube.weight (lagW3 3) = 3 by decide,
      show lagW3 1 ≠ singV 0 by decide, show lagW3 2 ≠ singV 0 by decide, show lagW3 3 ≠ singV 0 by decide,
      show lagW3 2 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide]
  let mkEta (y0 x4 x5 x6 x7 x8 x9 : K) : Vertex 5 → K := fun u ↦
    if u = ![true, false, false, false, false] then y0
    else if u = edgeV 4 then x4 else if u = edgeV 5 then x5 else if u = edgeV 6 then x6
    else if u = edgeV 7 then x7 else if u = edgeV 8 then x8 else if u = edgeV 9 then x9 else 0
  have hmk_D1 (y0 x4 x5 x6 x7 x8 x9 : K) : eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 1) Dr = eval (pt4 y0 x4 x5 x6) Dr := by
    refine heval_agree ⟨?_, ?_, ?_, ?_⟩
    · simp only [lowEta, pt4, show singV 0 ≠ top4V by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 1 false (singV 0) = ![true, false, false, false, false] by decide, mkEta]
    · simp only [lowEta, pt4, show lagW3 1 ≠ top4V by decide, show lagW3 1 ≠ singV 0 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 1) = edgeV 4 by decide, mkEta,
        show edgeV 4 ≠ ![true, false, false, false, false] by decide]
    · simp only [lowEta, pt4, show lagW3 2 ≠ top4V by decide, show lagW3 2 ≠ singV 0 by decide,
        show lagW3 2 ≠ lagW3 1 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 2) = edgeV 5 by decide, mkEta,
        show edgeV 5 ≠ ![true, false, false, false, false] by decide, show edgeV 5 ≠ edgeV 4 by decide]
    · simp only [lowEta, pt4, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ singV 0 by decide,
        show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 3) = edgeV 6 by decide, mkEta,
        show edgeV 6 ≠ ![true, false, false, false, false] by decide, show edgeV 6 ≠ edgeV 4 by decide,
        show edgeV 6 ≠ edgeV 5 by decide]
  have hmk_D2 (y0 x4 x5 x6 x7 x8 x9 : K) : eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 2) Dr = eval (pt4 y0 x4 x7 x8) Dr := by
    refine heval_agree ⟨?_, ?_, ?_, ?_⟩
    · simp only [lowEta, pt4, show singV 0 ≠ top4V by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 2 false (singV 0) = ![true, false, false, false, false] by decide, mkEta]
    · simp only [lowEta, pt4, show lagW3 1 ≠ top4V by decide, show lagW3 1 ≠ singV 0 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 2 false (lagW3 1) = edgeV 4 by decide, mkEta,
        show edgeV 4 ≠ ![true, false, false, false, false] by decide]
    · simp only [lowEta, pt4, show lagW3 2 ≠ top4V by decide, show lagW3 2 ≠ singV 0 by decide,
        show lagW3 2 ≠ lagW3 1 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 2 false (lagW3 2) = edgeV 7 by decide, mkEta,
        show edgeV 7 ≠ ![true, false, false, false, false] by decide, show edgeV 7 ≠ edgeV 4 by decide,
        show edgeV 7 ≠ edgeV 5 by decide, show edgeV 7 ≠ edgeV 6 by decide]
    · simp only [lowEta, pt4, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ singV 0 by decide,
        show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 2 false (lagW3 3) = edgeV 8 by decide, mkEta,
        show edgeV 8 ≠ ![true, false, false, false, false] by decide, show edgeV 8 ≠ edgeV 4 by decide,
        show edgeV 8 ≠ edgeV 5 by decide, show edgeV 8 ≠ edgeV 6 by decide, show edgeV 8 ≠ edgeV 7 by decide]
  have hmk_D3 (y0 x4 x5 x6 x7 x8 x9 : K) : eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 3) Dr = eval (pt4 y0 x5 x7 x9) Dr := by
    refine heval_agree ⟨?_, ?_, ?_, ?_⟩
    · simp only [lowEta, pt4, show singV 0 ≠ top4V by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 3 false (singV 0) = ![true, false, false, false, false] by decide, mkEta]
    · simp only [lowEta, pt4, show lagW3 1 ≠ top4V by decide, show lagW3 1 ≠ singV 0 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 3 false (lagW3 1) = edgeV 5 by decide, mkEta,
        show edgeV 5 ≠ ![true, false, false, false, false] by decide, show edgeV 5 ≠ edgeV 4 by decide]
    · simp only [lowEta, pt4, show lagW3 2 ≠ top4V by decide, show lagW3 2 ≠ singV 0 by decide,
        show lagW3 2 ≠ lagW3 1 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 3 false (lagW3 2) = edgeV 7 by decide, mkEta,
        show edgeV 7 ≠ ![true, false, false, false, false] by decide, show edgeV 7 ≠ edgeV 4 by decide,
        show edgeV 7 ≠ edgeV 5 by decide, show edgeV 7 ≠ edgeV 6 by decide]
    · simp only [lowEta, pt4, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ singV 0 by decide,
        show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 3 false (lagW3 3) = edgeV 9 by decide, mkEta,
        show edgeV 9 ≠ ![true, false, false, false, false] by decide, show edgeV 9 ≠ edgeV 4 by decide,
        show edgeV 9 ≠ edgeV 5 by decide, show edgeV 9 ≠ edgeV 6 by decide, show edgeV 9 ≠ edgeV 7 by decide,
        show edgeV 9 ≠ edgeV 8 by decide]
  have hmk_D4 (y0 x4 x5 x6 x7 x8 x9 : K) : eval (lowEta (mkEta y0 x4 x5 x6 x7 x8 x9) 4) Dr = eval (pt4 y0 x6 x8 x9) Dr := by
    refine heval_agree ⟨?_, ?_, ?_, ?_⟩
    · simp only [lowEta, pt4, show singV 0 ≠ top4V by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 4 false (singV 0) = ![true, false, false, false, false] by decide, mkEta]
    · simp only [lowEta, pt4, show lagW3 1 ≠ top4V by decide, show lagW3 1 ≠ singV 0 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 4 false (lagW3 1) = edgeV 6 by decide, mkEta,
        show edgeV 6 ≠ ![true, false, false, false, false] by decide, show edgeV 6 ≠ edgeV 4 by decide,
        show edgeV 6 ≠ edgeV 5 by decide]
    · simp only [lowEta, pt4, show lagW3 2 ≠ top4V by decide, show lagW3 2 ≠ singV 0 by decide,
        show lagW3 2 ≠ lagW3 1 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 4 false (lagW3 2) = edgeV 8 by decide, mkEta,
        show edgeV 8 ≠ ![true, false, false, false, false] by decide, show edgeV 8 ≠ edgeV 4 by decide,
        show edgeV 8 ≠ edgeV 5 by decide, show edgeV 8 ≠ edgeV 6 by decide, show edgeV 8 ≠ edgeV 7 by decide]
    · simp only [lowEta, pt4, show lagW3 3 ≠ top4V by decide, show lagW3 3 ≠ singV 0 by decide,
        show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide, ↓reduceIte,
        show Fin.insertNth (α := fun _ ↦ Bool) 4 false (lagW3 3) = edgeV 9 by decide, mkEta,
        show edgeV 9 ≠ ![true, false, false, false, false] by decide, show edgeV 9 ≠ edgeV 4 by decide,
        show edgeV 9 ≠ edgeV 5 by decide, show edgeV 9 ≠ edgeV 6 by decide, show edgeV 9 ≠ edgeV 7 by decide,
        show edgeV 9 ≠ edgeV 8 by decide]
  cases isP1
  · have h23 (y0 y1 y2 y3 t : K) :
        ε * (eval (pt4 y0 y1 y2 y3) Dr - eval (pt4 y0 0 y2 0) Dr) * t +
          y3 * eval (pt4 y0 0 y1 t) Dr + y1 * eval (pt4 y0 t 0 y3) Dr = 0 := by
      have hid := hDr_id 2 3 (Or.inl ⟨rfl, rfl⟩) (mkEta y0 0 y1 t y2 0 y3)
      simp only [Bool.false_eq_true, ↓reduceIte, pderiv_w3_E2PolyN0_n0c] at hid
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      simp only [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
        show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
      simp [A10Mat, mkEta, edgeV, v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hid
      rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
    have h34 (y0 y1 y2 y3 t : K) :
        (eval (pt4 y0 y1 y2 y3) Dr - eval (pt4 y0 0 0 y3) Dr) * t +
          y2 * eval (pt4 y0 t 0 y1) Dr + ε * y1 * eval (pt4 y0 t 0 y2) Dr = 0 := by
      have hid := hDr_id 3 4 (Or.inr ⟨rfl, rfl⟩) (mkEta y0 t 0 y1 0 y2 y3)
      simp only [Bool.false_eq_true, ↓reduceIte, pderiv_w3_E2PolyN0_n0c] at hid
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      simp only [show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
        show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
        hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
      simp [A10Mat, mkEta, edgeV, v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hid
      rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
    have hf_zero (y0 y1 y2 y3 : K) : eval (pt4 y0 y1 y2 y3) Dr = 0 := by
      have h00 := hdiag4 y0 0
      have hsep (a b c : K) : eval (pt4 y0 a b c) Dr = eval (pt4 y0 0 b 0) Dr + eval (pt4 y0 a 0 c) Dr := by
        have a1 := h23 y0 a b c 1; have a0 := h23 y0 a 0 c 1
        rcases hε with rfl | rfl
        · linear_combination a1 - a0 - h00
        · linear_combination -(a1 - a0) - h00
      have h0b0 (b : K) : eval (pt4 y0 0 b 0) Dr = -(b * eval (pt4 y0 1 0 0) Dr) := by
        have h := h34 y0 0 b 0 1; linear_combination h + h00
      have ha0c (a c : K) : eval (pt4 y0 a 0 c) Dr = eval (pt4 y0 0 0 c) Dr - ε * a * eval (pt4 y0 1 0 0) Dr := by
        have h := h34 y0 a 0 c 1; linear_combination h
      have hform (a b c : K) : eval (pt4 y0 a b c) Dr = eval (pt4 y0 0 0 c) Dr - (ε * a + b) * eval (pt4 y0 1 0 0) Dr := by
        rw [hsep a b c, h0b0 b, ha0c a c]; ring
      have h00c (c : K) : eval (pt4 y0 0 0 c) Dr = (ε + 1) * c * eval (pt4 y0 1 0 0) Dr := by
        have hd := hdiag4 y0 c; rw [hform c c c] at hd; linear_combination hd
      have hf100 : eval (pt4 y0 1 0 0) Dr = 0 := by
        rcases hε with rfl | rfl
        · have h := ha0c 1 0; rw [h00] at h; linear_combination (1 / 2 : K) * h
        · have h := h23 y0 1 0 1 1; rw [hform 1 0 1, hform 0 1 1, h00c 1, h00] at h; linear_combination -h
      rw [hform y1 y2 y3, h00c y3, hf100]; ring
    apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
    rw [heval_agree (w₂ := pt4 (w (singV 0)) (w (lagW3 1)) (w (lagW3 2)) (w (lagW3 3)))
      (by simp [pt4, singV, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3])]
    exact hf_zero _ _ _ _
  · have hkill_12 (y0 y1 y2 y3 : K) : eval (pt4 y0 y1 y2 y3) Dr = eval (pt4 y0 0 0 y3) Dr := by
      have hopen (z : K) (hz1 : z ≠ 0) (hz2 : z + y1 + ε * y2 ≠ 0) :
          eval (pt4 y0 y1 y2 z) Dr = eval (pt4 y0 0 0 z) Dr := by
        let t : K := -(z + y1 + ε * y2)
        have hid := hDr_id 3 4 (Or.inr ⟨rfl, rfl⟩) (mkEta y0 t 0 y1 0 y2 z)
        simp only [↓reduceIte, pderiv_w3_E2PolyN0_n0c, pderiv_w3_P1Poly_n0c, hP1_A, hE2_A] at hid
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
        simp only [show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
          show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
          hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
        simp [A10Mat, hg0, hg1, hg2, hg3, mkEta, edgeV, v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hid
        have hfac : g1 ^ 2 * t * z * (eval (pt4 y0 y1 y2 z) Dr - eval (pt4 y0 0 0 z) Dr) = 0 := by
          dsimp only [t] at hid ⊢; rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg1_ne) (neg_ne_zero.mpr hz2)) hz1))
      let q : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 y1 y2 0 v)) Dr -
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 0 0 0 v)) Dr
      have hq_eval (z : K) : q.eval z = eval (pt4 y0 y1 y2 z) Dr - eval (pt4 y0 0 0 z) Dr := by
        have hgen (a b : K) :
            (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 a b 0 v)) Dr).eval z =
              eval (pt4 y0 a b z) Dr := by
          have h1 (F : MvPolynomial (Vertex 4) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 3 then Polynomial.X else Polynomial.C (pt4 y0 a b 0 v)) F).eval z =
                eval (fun v ↦ if v = lagW3 3 then z else pt4 y0 a b 0 v) F := by
            induction F using MvPolynomial.induction_on with
            | C r => simp
            | add p1 p2 hp1 hp2 => simp only [eval₂_add, Polynomial.eval_add, map_add, hp1, hp2]
            | mul_X p1 v ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]; split_ifs <;> simp
          rw [h1]; refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ ?_)
          by_cases hv : v = lagW3 3
          · subst hv; simp [pt4, singV, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
              v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
          · simp [hv, pt4]
        dsimp only [q]; rw [Polynomial.eval_sub, hgen y1 y2, hgen 0 0]
      have hq0 : q = 0 := by
        by_contra hne
        have hinf : Set.Infinite {z : K | q.eval z = 0} :=
          (Set.infinite_univ.sdiff (Set.toFinite ({0, -(y1 + ε * y2)} : Set K))).mono fun z hz ↦ by
            simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
            change q.eval z = 0; rw [hq_eval, hopen z hz.1 (fun h ↦ hz.2 (by linear_combination h)), sub_self]
        exact hinf ((Polynomial.roots q).toFinset.finite_toSet.subset fun z hz ↦ by
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]; exact hz)
      have := congrArg (Polynomial.eval y3) hq0
      rw [hq_eval, Polynomial.eval_zero] at this; exact sub_eq_zero.mp this
    have hkill_13 (y0 y1 y2 y3 : K) : eval (pt4 y0 y1 y2 y3) Dr = eval (pt4 y0 0 y2 0) Dr := by
      have hopen (z : K) (hz1 : z ≠ 0) (hz2 : z + ε * y1 + y3 ≠ 0) :
          eval (pt4 y0 y1 z y3) Dr = eval (pt4 y0 0 z 0) Dr := by
        let t : K := -(z + ε * y1 + y3)
        have hid := hDr_id 2 3 (Or.inl ⟨rfl, rfl⟩) (mkEta y0 0 y1 t z 0 y3)
        simp only [↓reduceIte, pderiv_w3_E2PolyN0_n0c, pderiv_w3_P1Poly_n0c, hP1_A, hE2_A] at hid
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
        simp only [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
          show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
          show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          hmk_D1, hmk_D2, hmk_D3, hmk_D4] at hid
        simp [A10Mat, hg0, hg1, hg2, hg3, mkEta, edgeV, v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hid
        have hfac : g1 ^ 2 * t * z * (eval (pt4 y0 y1 z y3) Dr - eval (pt4 y0 0 z 0) Dr) = 0 := by
          dsimp only [t] at hid ⊢; rcases hε with rfl | rfl <;> first | linear_combination hid | linear_combination -hid
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg1_ne) (neg_ne_zero.mpr hz2)) hz1))
      let q : Polynomial K :=
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 2 then Polynomial.X else Polynomial.C (pt4 y0 y1 0 y3 v)) Dr -
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 2 then Polynomial.X else Polynomial.C (pt4 y0 0 0 0 v)) Dr
      have hq_eval (z : K) : q.eval z = eval (pt4 y0 y1 z y3) Dr - eval (pt4 y0 0 z 0) Dr := by
        have hgen (a b : K) :
            (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 2 then Polynomial.X else Polynomial.C (pt4 y0 a 0 b v)) Dr).eval z =
              eval (pt4 y0 a z b) Dr := by
          have h1 (F : MvPolynomial (Vertex 4) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun v ↦ if v = lagW3 2 then Polynomial.X else Polynomial.C (pt4 y0 a 0 b v)) F).eval z =
                eval (fun v ↦ if v = lagW3 2 then z else pt4 y0 a 0 b v) F := by
            induction F using MvPolynomial.induction_on with
            | C r => simp
            | add p1 p2 hp1 hp2 => simp only [eval₂_add, Polynomial.eval_add, map_add, hp1, hp2]
            | mul_X p1 v ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]; split_ifs <;> simp
          rw [h1]; refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ ?_)
          by_cases hv : v = lagW3 2
          · subst hv; simp [pt4, singV, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
              v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
          · simp [hv, pt4]
        dsimp only [q]; rw [Polynomial.eval_sub, hgen y1 y3, hgen 0 0]
      have hq0 : q = 0 := by
        by_contra hne
        have hinf : Set.Infinite {z : K | q.eval z = 0} :=
          (Set.infinite_univ.sdiff (Set.toFinite ({0, -(ε * y1 + y3)} : Set K))).mono fun z hz ↦ by
            simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
            change q.eval z = 0; rw [hq_eval, hopen z hz.1 (fun h ↦ hz.2 (by linear_combination h)), sub_self]
        exact hinf ((Polynomial.roots q).toFinset.finite_toSet.subset fun z hz ↦ by
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]; exact hz)
      have := congrArg (Polynomial.eval y2) hq0
      rw [hq_eval, Polynomial.eval_zero] at this; exact sub_eq_zero.mp this
    apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
    calc eval w Dr = eval (pt4 (w (singV 0)) (w (lagW3 1)) (w (lagW3 2)) (w (lagW3 3))) Dr :=
          heval_agree (by simp [pt4, singV, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
            v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3])
      _ = eval (pt4 (w (singV 0)) 0 0 (w (lagW3 3))) Dr := hkill_12 _ _ _ _
      _ = eval (pt4 (w (singV 0)) 0 0 0) Dr := hkill_13 _ _ _ _
      _ = 0 := hdiag4 _ 0

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- **Generalized `{2, 3, 4}` `E2 + U`-Combo Kill (`false_of_dr_E2_U_combo_234_n0c`):**
Given `l ∈ K`, `a = ![l * g 1, l * g 2, l * g 3, 0, 0, 0]`, `g 2 = ε * g 1`, `g 3 = g 1` (`ε = ±1`),
and ANY `(c_P1, c_E2, c_PE)` with `c_E2 ≠ 0 ∨ c_PE ≠ 0` satisfying the `(2, 3)` and `(3, 4)` `Dr`-identities
(with `U η := tauUp Q b η 2 (lagW3 0)`):
1. Shears `Dr' := shear (-l) Dr` and unshifts `η' ↦ unShift η'` (preserving `U`),
2. Kills `Dr'.degreeOf (lagW3 0) = 0` via `t ↦ η t` on `(2, 3)` (`edgeV 6` has `bit 0 = true`, so `U` is constant in `t`!),
3. Adjusts `v5Init 24` to set `U = 0` without changing `Dr'(lowEta η' 1..4)` or `A10Mat g m (edgeV) 3..9`,
4. Feeds directly into `false_of_dr_E2PolyN0_234_n0c`! -/
private theorem false_of_dr_E2_U_combo_234_n0c [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K} {l ε : K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) (hg2 : g 2 = ε * g 1) (hg3 : g 3 = g 1)
    (ha0 : a 0 = l * g 1) (ha1 : a 1 = l * g 2) (ha2 : a 2 = l * g 3)
    (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {Dr : MvPolynomial (Vertex 4) K}
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_diag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (c_P1 c_E2 c_PE : K) (h_nz : c_E2 ≠ 0 ∨ c_PE ≠ 0)
    (hDr_id : ∀ (i j : Fin 5), (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) → ∀ (η : Vertex 5 → K),
      let z : Fin 10 → K := ![
        η (edgeV 0), η (edgeV 1), η (edgeV 2), η (edgeV 3),
        η (edgeV 4) + l * η (v5Init 15), η (edgeV 5) + l * η (v5Init 14), η (edgeV 6) + l * η (v5Init 13),
        η (edgeV 7) + l * η (v5Init 12), η (edgeV 8) + l * η (v5Init 11), η (edgeV 9) + l * η (v5Init 10)]
      let Uv : K := tauUp Q b η 2 (lagW3 0)
      ∑ q : Fin 4,
        (if c_PE ≠ 0 then
          c_P1 * Uv ^ 2 * g q +
          c_E2 * Uv * eval (A10Mat g i z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) +
          c_PE * (eval (A10Mat g j z) (P1Poly g) * eval (A10Mat g i z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g j z) (E2PolyN0 (g 1) ε) * g q)
         else
          c_P1 * Uv * g q +
          c_E2 * eval (A10Mat g i z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (if c_PE ≠ 0 then
          c_P1 * Uv ^ 2 * g q +
          c_E2 * Uv * eval (A10Mat g j z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) +
          c_PE * (eval (A10Mat g i z) (P1Poly g) * eval (A10Mat g j z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g i z) (E2PolyN0 (g 1) ε) * g q)
         else
          c_P1 * Uv * g q +
          c_E2 * eval (A10Mat g j z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) *
        eval (lowEta η (j.succAbove q)) Dr) :
    False := by
  classical
  -- Step 0: Shear `Dr' := shear (-l) Dr` and `unShift η'` (eliminates `l` while preserving `U`!)
  let shear (s : K) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval fun v : Vertex 4 ↦
      if v = lagW3 1 then X (lagW3 1) + C s * X (w2V 0)
      else if v = lagW3 2 then X (lagW3 2) + C s * X (w2V 1)
      else if v = lagW3 3 then X (lagW3 3) + C s * X (w2V 2)
      else X v
  set Dr' := shear (-l) Dr
  have hsh_inv (F : MvPolynomial (Vertex 4) K) : shear l (shear (-l) F) = F := by
    refine MvPolynomial.funext fun w ↦ ?_; rw [eval_aeval_n0c, eval_aeval_n0c]
    refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
    by_cases h1' : v = lagW3 1; · subst h1'; simp [shear, w2V, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply, v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
    by_cases h2' : v = lagW3 2; · subst h2'; simp [shear, w2V, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply, v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
    by_cases h3' : v = lagW3 3; · subst h3'; simp [shear, w2V, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply, v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
    simp [shear, h1', h2', h3']
  have hDr'_ne : Dr' ≠ 0 := fun h0 ↦ hDr_ne (by
    have hinv := hsh_inv Dr; change shear l Dr' = Dr at hinv; rw [← hinv, h0, map_zero])
  have hDr'_bot : Dr'.degreeOf bot4V = 0 := by
    have hk : killVarBT bot4V Dr' = Dr' := MvPolynomial.funext fun w ↦ by
      rw [eval_killVarBT, eval_aeval_n0c, eval_aeval_n0c]
      have hkb : killVarBT bot4V Dr = Dr := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
        by_contra hne; have := (monomial_le_degreeOf bot4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hDr_bot; omega
      rw [← hkb, eval_killVarBT, eval_killVarBT]
      refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
      by_cases hvb : v = bot4V
      · subst hvb; simp [update_self]
      · simp only [update_of_ne hvb]
        split_ifs <;> simp [update_of_ne, show lagW3 1 ≠ bot4V by decide, show lagW3 2 ≠ bot4V by decide,
          show lagW3 3 ≠ bot4V by decide, show w2V 0 ≠ bot4V by decide, show w2V 1 ≠ bot4V by decide,
          show w2V 2 ≠ bot4V by decide, hvb]
    rw [← hk]; exact degreeOf_killVarBT_self bot4V Dr'
  have hDr'_top : Dr'.degreeOf top4V = 0 := by
    have hk : killVarBT top4V Dr' = Dr' := MvPolynomial.funext fun w ↦ by
      rw [eval_killVarBT, eval_aeval_n0c, eval_aeval_n0c]
      have hkt : killVarBT top4V Dr = Dr := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
        by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hDr_top; omega
      rw [← hkt, eval_killVarBT, eval_killVarBT]
      refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
      by_cases hvt : v = top4V
      · subst hvt; simp [update_self]
      · simp only [update_of_ne hvt]
        split_ifs <;> simp [update_of_ne, show lagW3 1 ≠ top4V by decide, show lagW3 2 ≠ top4V by decide,
          show lagW3 3 ≠ top4V by decide, show w2V 0 ≠ top4V by decide, show w2V 1 ≠ top4V by decide,
          show w2V 2 ≠ top4V by decide, hvt]
    rw [← hk]; exact degreeOf_killVarBT_self top4V Dr'
  have hDr'_diag (t₁ t₃ : K) :
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr' = 0 := by
    rw [eval_aeval_n0c]
    conv_rhs => rw [← hDr_diag t₁ t₃]
    refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    have hw0 : Cube.weight (w2V 0) = 2 := by clear * -; decide
    have hw1 : Cube.weight (w2V 1) = 2 := by clear * -; decide
    have hw2 : Cube.weight (w2V 2) = 2 := by clear * -; decide
    by_cases h1' : v = lagW3 1; · subst h1'; simp [shear, hw0]
    by_cases h2' : v = lagW3 2; · subst h2'; simp [shear, hw1, show lagW3 2 ≠ lagW3 1 by clear * -; decide]
    by_cases h3' : v = lagW3 3
    · subst h3'; simp [shear, hw2, show lagW3 3 ≠ lagW3 1 by clear * -; decide, show lagW3 3 ≠ lagW3 2 by clear * -; decide]
    simp [shear, h1', h2', h3']
  let unShift (η' : Vertex 5 → K) : Vertex 5 → K := fun u ↦
    if u = edgeV 4 then η' (edgeV 4) - l * η' (v5Init 15)
    else if u = edgeV 5 then η' (edgeV 5) - l * η' (v5Init 14)
    else if u = edgeV 6 then η' (edgeV 6) - l * η' (v5Init 13)
    else if u = edgeV 7 then η' (edgeV 7) - l * η' (v5Init 12)
    else if u = edgeV 8 then η' (edgeV 8) - l * η' (v5Init 11)
    else if u = edgeV 9 then η' (edgeV 9) - l * η' (v5Init 10)
    else η' u
  have hU_un (η' : Vertex 5 → K) : tauUp Q b (unShift η') 2 (lagW3 0) = tauUp Q b η' 2 (lagW3 0) := by
    rw [hW23 _ 2 0, hW23 _ 2 0, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_four]
    simp [unShift, w2V, lagW3, edgeV, Fin.succAbove,
      bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
      v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
      vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
  have hlow_un (η' : Vertex 5 → K) (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) :
      eval (lowEta (unShift η') m) Dr = eval (lowEta η' m) Dr' := by
    rw [eval_aeval_n0c]; refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    have hne_ge4 (h1' : v ≠ lagW3 1) (h2' : v ≠ lagW3 2) (h3' : v ≠ lagW3 3) (ht : v ≠ top4V)
        (k : Fin 10) (hk : 4 ≤ k.1) : Fin.insertNth (α := fun _ ↦ Bool) m false v ≠ edgeV k := by
      revert m hm v h1' h2' h3' ht k hk; clear * -; decide
    by_cases h1' : v = lagW3 1
    · subst h1'
      rcases hm with rfl | rfl | rfl | rfl <;>
        (simp only [↓reduceIte, map_add, map_mul, eval_C, eval_X, lowEta,
           show lagW3 1 ≠ top4V by clear * -; decide, show w2V 0 ≠ top4V by clear * -; decide,
           ins_false_lagW3_eq_n0c, ins_false_w2V_eq_n0c, insFalseW3Idx_n0c, insFalseW2Idx_n0c];
         simp [unShift, edgeV, v5Init, v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; ring)
    by_cases h2' : v = lagW3 2
    · subst h2'
      rcases hm with rfl | rfl | rfl | rfl <;>
        (simp only [h1', ↓reduceIte, map_add, map_mul, eval_C, eval_X, lowEta,
           show lagW3 2 ≠ top4V by clear * -; decide, show w2V 1 ≠ top4V by clear * -; decide,
           ins_false_lagW3_eq_n0c, ins_false_w2V_eq_n0c, insFalseW3Idx_n0c, insFalseW2Idx_n0c];
         simp [unShift, edgeV, v5Init, v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; ring)
    by_cases h3' : v = lagW3 3
    · subst h3'
      rcases hm with rfl | rfl | rfl | rfl <;>
        (simp only [h1', h2', ↓reduceIte, map_add, map_mul, eval_C, eval_X, lowEta,
           show lagW3 3 ≠ top4V by clear * -; decide, show w2V 2 ≠ top4V by clear * -; decide,
           ins_false_lagW3_eq_n0c, ins_false_w2V_eq_n0c, insFalseW3Idx_n0c, insFalseW2Idx_n0c];
         simp [unShift, edgeV, v5Init, v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; ring)
    simp only [h1', h2', h3', ↓reduceIte, eval_X, lowEta]
    split_ifs with ht; · rfl
    simp [unShift, hne_ge4 h1' h2' h3' ht 4 (by omega), hne_ge4 h1' h2' h3' ht 5 (by omega),
      hne_ge4 h1' h2' h3' ht 6 (by omega), hne_ge4 h1' h2' h3' ht 7 (by omega),
      hne_ge4 h1' h2' h3' ht 8 (by omega), hne_ge4 h1' h2' h3' ht 9 (by omega)]
  -- Sheared identity on `Dr'` (pure `edgeV`, ZERO `l`!):
  have hDr'_id (i j : Fin 5) (hij : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4)) (η' : Vertex 5 → K) :
      let z : Fin 10 → K := fun k ↦ η' (edgeV k)
      let Uv : K := tauUp Q b η' 2 (lagW3 0)
      ∑ q : Fin 4,
        (if c_PE ≠ 0 then
          c_P1 * Uv ^ 2 * g q +
          c_E2 * Uv * eval (A10Mat g i z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) +
          c_PE * (eval (A10Mat g j z) (P1Poly g) * eval (A10Mat g i z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g j z) (E2PolyN0 (g 1) ε) * g q)
         else
          c_P1 * Uv * g q +
          c_E2 * eval (A10Mat g i z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) *
        eval (lowEta η' (i.succAbove q)) Dr' =
      ∑ q : Fin 4,
        (if c_PE ≠ 0 then
          c_P1 * Uv ^ 2 * g q +
          c_E2 * Uv * eval (A10Mat g j z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) +
          c_PE * (eval (A10Mat g i z) (P1Poly g) * eval (A10Mat g j z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g i z) (E2PolyN0 (g 1) ε) * g q)
         else
          c_P1 * Uv * g q +
          c_E2 * eval (A10Mat g j z) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) *
        eval (lowEta η' (j.succAbove q)) Dr' := by
    intro z Uv
    have hid := hDr_id i j hij (unShift η')
    have hz_eq : (![
        unShift η' (edgeV 0), unShift η' (edgeV 1), unShift η' (edgeV 2), unShift η' (edgeV 3),
        unShift η' (edgeV 4) + l * unShift η' (v5Init 15), unShift η' (edgeV 5) + l * unShift η' (v5Init 14),
        unShift η' (edgeV 6) + l * unShift η' (v5Init 13), unShift η' (edgeV 7) + l * unShift η' (v5Init 12),
        unShift η' (edgeV 8) + l * unShift η' (v5Init 11), unShift η' (edgeV 9) + l * unShift η' (v5Init 10)] : Fin 10 → K) = z := by
      funext k; fin_cases k <;> simp [z, unShift, edgeV, v5Init,
        v5_eq_iff, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    rw [hz_eq, hU_un] at hid
    dsimp only at hid
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid ⊢
      simp only [pderiv_w3_E2PolyN0_n0c, hg0, mul_zero, zero_mul, sub_self, add_zero, zero_add, ite_self,
        show (2 : Fin 5).succAbove 1 = 1 by decide, show (2 : Fin 5).succAbove 2 = 3 by decide,
        show (2 : Fin 5).succAbove 3 = 4 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        hlow_un η' 1 (Or.inl rfl), hlow_un η' 2 (Or.inr (Or.inl rfl)),
        hlow_un η' 3 (Or.inr (Or.inr (Or.inl rfl))), hlow_un η' 4 (Or.inr (Or.inr (Or.inr rfl)))] at hid ⊢
      exact hid
    · rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid ⊢
      simp only [pderiv_w3_E2PolyN0_n0c, hg0, mul_zero, zero_mul, sub_self, add_zero, zero_add, ite_self,
        show (3 : Fin 5).succAbove 1 = 1 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
        show (3 : Fin 5).succAbove 3 = 4 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
        show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
        hlow_un η' 1 (Or.inl rfl), hlow_un η' 2 (Or.inr (Or.inl rfl)),
        hlow_un η' 3 (Or.inr (Or.inr (Or.inl rfl))), hlow_un η' 4 (Or.inr (Or.inr (Or.inr rfl)))] at hid ⊢
      exact hid
  have hP1_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (P1Poly g) =
      g 1 ^ 2 * (x 4 + ε * x 5 + x 6 + x 7 + ε * x 8 + x 9) := by
    rw [eval_P1Poly_eq]
    rcases hε with rfl | rfl <;> fin_cases i <;> simp [A10Mat, hg0, hg2, hg3] <;> ring
  have hE2_A (i : Fin 5) (x : Fin 10 → K) : eval (A10Mat g i x) (E2PolyN0 (g 1) ε) =
      g 1 * (x 4 * x 9 + ε * x 5 * x 8 + x 6 * x 7) :=
    eval_E2PolyN0_A10Mat hg0 rfl hg2 hg3 hε i x
  -- Step 1: Kill `Dr'.degreeOf (lagW3 0) = 0` via `t ↦ η t` on `(2, 3)` (`edgeV 6` has `bit 0 = true` so `U` is constant in `t`!)
  have hDr'_l0 : Dr'.degreeOf (lagW3 0) = 0 := by
    have heval_top (w : Vertex 4 → K) : eval (update w top4V 0) Dr' = eval w Dr' := by
      have hk : killVarBT top4V Dr' = Dr' := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
        by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hDr'_top; omega
      rw [← eval_killVarBT, hk]
    have hk : killVarBT (lagW3 0) Dr' = Dr' := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [eval_killVarBT]
      let η (t : K) : Vertex 5 → K := fun u ↦
        if u = edgeV 6 then t
        else if u 3 = false then y (Fin.removeNth 3 u)
        else if u 2 = false then
          if Fin.removeNth 2 u = lagW3 0 then 0 else y (Fin.removeNth 2 u)
        else 0
      have hU_const (t : K) : tauUp Q b (η t) 2 (lagW3 0) = tauUp Q b (η 0) 2 (lagW3 0) := by
        rw [hW23 _ 2 0, hW23 _ 2 0, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_four]
        simp [η, w2V, lagW3, edgeV, Fin.succAbove,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      have hlow3 (t : K) : lowEta (η t) 3 = update y top4V 0 := by
        funext v; unfold lowEta; by_cases hvt : v = top4V; · simp [hvt]
        rw [ite_eq_right hvt, update_of_ne hvt]
        have hne : Fin.insertNth (3 : Fin 5) false v ≠ edgeV 6 := fun h ↦ by
          have := congrFun h 3; rw [Fin.insertNth_apply_same] at this; exact Bool.noConfusion this
        simp [η, hne]
      have hlow2 (t : K) : lowEta (η t) 2 = update (update y (lagW3 0) 0) top4V 0 := by
        funext v; unfold lowEta; by_cases hvt : v = top4V; · simp [hvt]
        rw [ite_eq_right hvt, update_of_ne hvt]
        have hne : Fin.insertNth (2 : Fin 5) false v ≠ edgeV 6 := fun h ↦ by
          have := congrFun h 2; rw [Fin.insertNth_apply_same] at this; exact Bool.noConfusion this
        by_cases hvv : v = lagW3 0
        · subst hvv
          have h3t : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false (lagW3 0)) 3 = true := by clear * -; decide
          simp [η, hne, h3t]
        · rw [update_of_ne hvv]
          by_cases hvs : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v) 3 = false
          · have hrem : Fin.removeNth 3 (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v) = v := by
              revert v hvs; clear * -; decide
            simp [η, hne, hvs, hrem]
          · simp [η, hne, hvs, hvv]
      have he4 (t : K) : η t (edgeV 4) = y (lagW3 1) := by
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          show Fin.removeNth 2 (edgeV 4) = lagW3 1 by decide, ite_eq_right (by decide)]
      have he5 (t : K) : η t (edgeV 5) = y (lagW3 1) := by
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left (by decide), show Fin.removeNth 3 (edgeV 5) = lagW3 1 by decide]
      have he6 (t : K) : η t (edgeV 6) = t := by simp [η]
      have he7 (t : K) : η t (edgeV 7) = y (lagW3 2) := by
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left (by decide), show Fin.removeNth 3 (edgeV 7) = lagW3 2 by decide]
      have he8 (t : K) : η t (edgeV 8) = y (lagW3 3) := by
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          show Fin.removeNth 2 (edgeV 8) = lagW3 3 by decide, ite_eq_right (by decide)]
      have he9 (t : K) : η t (edgeV 9) = y (lagW3 3) := by
        dsimp only [η]
        rw [ite_eq_right (by decide), ite_eq_left (by decide), show Fin.removeNth 3 (edgeV 9) = lagW3 3 by decide]
      have hD2 (t : K) : eval (lowEta (η t) 2) Dr' = eval (update y (lagW3 0) 0) Dr' := by
        rw [hlow2, heval_top]
      have hD3 (t : K) : eval (lowEta (η t) 3) Dr' = eval y Dr' := by
        rw [hlow3, heval_top]
      set U0 := tauUp Q b (η 0) 2 (lagW3 0)
      set ΔD := eval (update y (lagW3 0) 0) Dr' - eval y Dr'
      by_cases hcPE : c_PE ≠ 0
      · have hquad (t : K) :
            (c_P1 * U0 ^ 2 * (ε * g 1) + c_E2 * U0 * (ε * t) +
              c_PE * (g 1 ^ 2 * (ε * t ^ 2 + (1 + ε) * t * (y (lagW3 1) + y (lagW3 3)) -
                (1 + ε) * (y (lagW3 1) * y (lagW3 3))))) * ΔD = 0 := by
          have hid := hDr'_id 2 3 (Or.inl ⟨rfl, rfl⟩) (η t)
          simp only [ite_eq_left hcPE, hU_const t, pderiv_w3_E2PolyN0_n0c, hP1_A, hE2_A] at hid
          rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
          rcases hε with rfl | rfl <;>
            (simp only [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
               show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
               show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
               show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
               A10Mat, hg0, hg2, hg3, he4, he5, he6, he7, he8, he9, hD2, hD3] at hid;
             simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
               Matrix.cons_val, Matrix.head_cons] at hid;
             dsimp only [U0, ΔD]; linear_combination -hid)
        have h0' := hquad 0; have h1' := hquad 1; have h2' := hquad 2
        have hcomb : (2 * c_PE * ε * g 1 ^ 2) * ΔD = 0 := by linear_combination h2' - 2 * h1' + h0'
        have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        have hΔ0 : ΔD = 0 := (mul_eq_zero.mp hcomb).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcPE) hε_ne) (pow_ne_zero 2 hg1))
        exact sub_eq_zero.mp hΔ0
      · push Not at hcPE
        have hcE2 : c_E2 ≠ 0 := h_nz.resolve_right (not_not.mpr hcPE)
        have hlin (t : K) : (c_P1 * U0 * (ε * g 1) + c_E2 * (ε * t)) * ΔD = 0 := by
          have hid := hDr'_id 2 3 (Or.inl ⟨rfl, rfl⟩) (η t)
          simp only [hcPE, ne_eq, not_true_eq_false, ↓reduceIte, hU_const t, pderiv_w3_E2PolyN0_n0c] at hid
          rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
          rcases hε with rfl | rfl <;>
            (simp only [show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
               show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
               show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
               show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
               A10Mat, hg0, hg2, hg3, he4, he5, he6, he7, he8, he9, hD2, hD3] at hid;
             simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
               Matrix.cons_val, Matrix.head_cons] at hid;
             dsimp only [U0, ΔD]; linear_combination -hid)
        have h0' := hlin 0; have h1' := hlin 1
        have hcomb : (c_E2 * ε) * ΔD = 0 := by linear_combination h1' - h0'
        have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero hcE2 hε_ne))
    rw [← hk]; exact degreeOf_killVarBT_self (lagW3 0) Dr'
  -- Step 2: Set `U = 0` via `v5Init 24` and feed directly into committed `false_of_dr_E2PolyN0_234`!
  have hkill_U (η' : Vertex 5 → K) :
      let η'' := update η' (v5Init 24) (η' (v5Init 24) - tauUp Q b η' 2 (lagW3 0) / g 1)
      tauUp Q b η'' 2 (lagW3 0) = 0 ∧
      (∀ k : Fin 10, k.1 ≥ 4 → η'' (edgeV k) = η' (edgeV k)) ∧
      (∀ m : Fin 5, m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 → eval (lowEta η'' m) Dr' = eval (lowEta η' m) Dr') := by
    intro η''
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hW23 η'' 2 0
      have h2 := hW23 η' 2 0
      rw [h1, Fin.sum_univ_six, Fin.sum_univ_four]
      dsimp only [η'']
      rw [h2, Fin.sum_univ_six, Fin.sum_univ_four]
      simp only [show (2 : Fin 5).succAbove 0 = 0 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (w2V 0) = v5Init 15 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (w2V 1) = v5Init 14 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (w2V 2) = v5Init 13 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (w2V 3) = v5Init 12 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (w2V 4) = v5Init 11 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (w2V 5) = v5Init 10 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (lagW3 0) = edgeV 0 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (lagW3 1) = v5Init 24 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (lagW3 2) = edgeV 2 by decide,
        show Fin.insertNth (α := fun _ ↦ Bool) 0 false (lagW3 3) = edgeV 3 by decide,
        update_self,
        update_of_ne (show v5Init 15 ≠ v5Init 24 by decide),
        update_of_ne (show v5Init 14 ≠ v5Init 24 by decide),
        update_of_ne (show v5Init 13 ≠ v5Init 24 by decide),
        update_of_ne (show v5Init 12 ≠ v5Init 24 by decide),
        update_of_ne (show v5Init 11 ≠ v5Init 24 by decide),
        update_of_ne (show v5Init 10 ≠ v5Init 24 by decide),
        update_of_ne (show edgeV 0 ≠ v5Init 24 by decide),
        update_of_ne (show edgeV 2 ≠ v5Init 24 by decide),
        update_of_ne (show edgeV 3 ≠ v5Init 24 by decide),
        ha3, ha4, ha5, hg0, zero_mul, add_zero, zero_add]
      field_simp [hg1]; ring
    · intro k hk
      have hne : edgeV k ≠ v5Init 24 := by revert k hk; clear * -; decide
      exact update_of_ne hne _ _
    · intro m hm
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvl0 : v = lagW3 0
      · subst hvl0
        have hs0 : s (lagW3 0) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (lagW3 0) hs).trans_eq hDr'_l0)
        rw [hs0, pow_zero, pow_zero]
      · congr 1; unfold lowEta; by_cases hvt : v = top4V; · simp [hvt]
        rw [ite_eq_right hvt, ite_eq_right hvt]
        have hne : Fin.insertNth m false v ≠ v5Init 24 := by
          rcases hm with rfl | rfl | rfl | rfl
          · intro h; have := congrFun h 1; rw [Fin.insertNth_apply_same] at this; exact Bool.noConfusion this
          · intro h; apply hvl0; have := congrArg (Fin.removeNth 2) h; rw [Fin.removeNth_insertNth] at this
            exact this.trans (by decide)
          · intro h; have := congrFun h 3; rw [Fin.insertNth_apply_same] at this; exact Bool.noConfusion this
          · intro h; have := congrFun h 4; rw [Fin.insertNth_apply_same] at this; exact Bool.noConfusion this
        exact update_of_ne hne _ _
  have hA10_49 (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (x₁ x₂ : Fin 10 → K)
      (hag : ∀ k : Fin 10, k.1 ≥ 4 → x₁ k = x₂ k) :
      eval (A10Mat g i x₁) (P1Poly g) = eval (A10Mat g i x₂) (P1Poly g) ∧
      eval (A10Mat g i x₁) (E2PolyN0 (g 1) ε) = eval (A10Mat g i x₂) (E2PolyN0 (g 1) ε) ∧
      ∀ q : Fin 4, eval (A10Mat g i x₁) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) =
        eval (A10Mat g i x₂) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) := by
    refine ⟨?_, ?_, fun q ↦ ?_⟩
    · rw [hP1_A, hP1_A, hag 4 (by omega), hag 5 (by omega), hag 6 (by omega), hag 7 (by omega),
        hag 8 (by omega), hag 9 (by omega)]
    · rw [hE2_A, hE2_A, hag 4 (by omega), hag 5 (by omega), hag 6 (by omega), hag 7 (by omega),
        hag 8 (by omega), hag 9 (by omega)]
    · rw [pderiv_w3_E2PolyN0_n0c, pderiv_w3_E2PolyN0_n0c]
      rcases hi with rfl | rfl | rfl <;> fin_cases q <;>
        simp [A10Mat, hag 4 (by omega), hag 5 (by omega), hag 6 (by omega), hag 7 (by omega),
          hag 8 (by omega), hag 9 (by omega)]
  by_cases hcPE : c_PE ≠ 0
  · refine false_of_dr_E2PolyN0_234_n0c hg0 rfl hg2 hg3 hg1 hε hDr'_ne hDr'_bot hDr'_top hDr'_diag true
      fun i j hij η' ↦ ?_
    obtain ⟨hU0, h49, hlow_eq⟩ := hkill_U η'
    set η'' := update η' (v5Init 24) (η' (v5Init 24) - tauUp Q b η' 2 (lagW3 0) / g 1)
    have hid := hDr'_id i j hij η''
    simp only [ite_eq_left hcPE, hU0, zero_pow two_ne_zero, mul_zero, zero_mul, zero_add] at hid
    have hhi : i = 2 ∨ i = 3 ∨ i = 4 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hhj : j = 2 ∨ j = 3 ∨ j = 4 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨hP1i, hE2i, hpdEi⟩ := hA10_49 i hhi (fun k ↦ η'' (edgeV k)) (fun k ↦ η' (edgeV k)) h49
    obtain ⟨hP1j, hE2j, hpdEj⟩ := hA10_49 j hhj (fun k ↦ η'' (edgeV k)) (fun k ↦ η' (edgeV k)) h49
    have hlow_q (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (q : Fin 4) (hq : q ≠ 0) :
        eval (lowEta η'' (m.succAbove q)) Dr' = eval (lowEta η' (m.succAbove q)) Dr' := by
      refine hlow_eq (m.succAbove q) ?_
      rcases hm with rfl | rfl | rfl <;> fin_cases q <;> first | exact absurd rfl hq | simp [Fin.succAbove]
    have hmul : c_PE * (∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η' (edgeV k))) (P1Poly g) *
            eval (A10Mat g i (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
          eval (A10Mat g j (fun k ↦ η' (edgeV k))) (E2PolyN0 (g 1) ε) *
            eval (A10Mat g i (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η' (i.succAbove q)) Dr') =
      c_PE * (∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η' (edgeV k))) (P1Poly g) *
            eval (A10Mat g j (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
          eval (A10Mat g i (fun k ↦ η' (edgeV k))) (E2PolyN0 (g 1) ε) *
            eval (A10Mat g j (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
        eval (lowEta η' (j.succAbove q)) Dr') := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hterm_i (q : Fin 4) :
          c_PE * ((eval (A10Mat g j (fun k ↦ η' (edgeV k))) (P1Poly g) *
              eval (A10Mat g i (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g j (fun k ↦ η' (edgeV k))) (E2PolyN0 (g 1) ε) *
              eval (A10Mat g i (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
          eval (lowEta η' (i.succAbove q)) Dr') =
          c_PE * (eval (A10Mat g j (fun k ↦ η'' (edgeV k))) (P1Poly g) *
              eval (A10Mat g i (fun k ↦ η'' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g j (fun k ↦ η'' (edgeV k))) (E2PolyN0 (g 1) ε) * g q) *
          eval (lowEta η'' (i.succAbove q)) Dr' := by
        rw [pderiv_w3_P1Poly_n0c, hP1j, hE2j, hpdEi q]
        by_cases hq : q = 0
        · subst hq; rw [pderiv_w3_E2PolyN0_n0c]; simp [hg0]
        · rw [hlow_q i hhi q hq]; ring
      have hterm_j (q : Fin 4) :
          c_PE * ((eval (A10Mat g i (fun k ↦ η' (edgeV k))) (P1Poly g) *
              eval (A10Mat g j (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g i (fun k ↦ η' (edgeV k))) (E2PolyN0 (g 1) ε) *
              eval (A10Mat g j (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
          eval (lowEta η' (j.succAbove q)) Dr') =
          c_PE * (eval (A10Mat g i (fun k ↦ η'' (edgeV k))) (P1Poly g) *
              eval (A10Mat g j (fun k ↦ η'' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g i (fun k ↦ η'' (edgeV k))) (E2PolyN0 (g 1) ε) * g q) *
          eval (lowEta η'' (j.succAbove q)) Dr' := by
        rw [pderiv_w3_P1Poly_n0c, hP1i, hE2i, hpdEj q]
        by_cases hq : q = 0
        · subst hq; rw [pderiv_w3_E2PolyN0_n0c]; simp [hg0]
        · rw [hlow_q j hhj q hq]; ring
      simp_rw [hterm_i, hterm_j]; exact hid
    simpa only [↓reduceIte] using mul_left_cancel₀ hcPE hmul
  · push Not at hcPE
    have hcE2 : c_E2 ≠ 0 := h_nz.resolve_right (not_not.mpr hcPE)
    refine false_of_dr_E2PolyN0_234_n0c hg0 rfl hg2 hg3 hg1 hε hDr'_ne hDr'_bot hDr'_top hDr'_diag false
      fun i j hij η' ↦ ?_
    obtain ⟨hU0, h49, hlow_eq⟩ := hkill_U η'
    set η'' := update η' (v5Init 24) (η' (v5Init 24) - tauUp Q b η' 2 (lagW3 0) / g 1)
    have hid := hDr'_id i j hij η''
    simp only [hcPE, ne_eq, not_true_eq_false, ↓reduceIte, hU0, mul_zero, zero_mul, zero_add] at hid
    have hhi : i = 2 ∨ i = 3 ∨ i = 4 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hhj : j = 2 ∨ j = 3 ∨ j = 4 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨_, _, hpdEi⟩ := hA10_49 i hhi (fun k ↦ η'' (edgeV k)) (fun k ↦ η' (edgeV k)) h49
    obtain ⟨_, _, hpdEj⟩ := hA10_49 j hhj (fun k ↦ η'' (edgeV k)) (fun k ↦ η' (edgeV k)) h49
    have hlow_q (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (q : Fin 4) (hq : q ≠ 0) :
        eval (lowEta η'' (m.succAbove q)) Dr' = eval (lowEta η' (m.succAbove q)) Dr' := by
      refine hlow_eq (m.succAbove q) ?_
      rcases hm with rfl | rfl | rfl <;> fin_cases q <;> first | exact absurd rfl hq | simp [Fin.succAbove]
    have hmul : c_E2 * (∑ q : Fin 4,
        eval (A10Mat g i (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
          eval (lowEta η' (i.succAbove q)) Dr') =
      c_E2 * (∑ q : Fin 4,
        eval (A10Mat g j (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
          eval (lowEta η' (j.succAbove q)) Dr') := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hterm_i (q : Fin 4) :
          c_E2 * (eval (A10Mat g i (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
            eval (lowEta η' (i.succAbove q)) Dr') =
          c_E2 * eval (A10Mat g i (fun k ↦ η'' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
            eval (lowEta η'' (i.succAbove q)) Dr' := by
        rw [hpdEi q]; by_cases hq : q = 0
        · subst hq; rw [pderiv_w3_E2PolyN0_n0c]; simp
        · rw [hlow_q i hhi q hq]; ring
      have hterm_j (q : Fin 4) :
          c_E2 * (eval (A10Mat g j (fun k ↦ η' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
            eval (lowEta η' (j.succAbove q)) Dr') =
          c_E2 * eval (A10Mat g j (fun k ↦ η'' (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) *
            eval (lowEta η'' (j.succAbove q)) Dr' := by
        rw [hpdEj q]; by_cases hq : q = 0
        · subst hq; rw [pderiv_w3_E2PolyN0_n0c]; simp
        · rw [hlow_q j hhj q hq]; ring
      simp_rw [hterm_i, hterm_j]; exact hid
    simpa only [Bool.false_eq_true, ↓reduceIte] using mul_left_cancel₀ hcE2 hmul


/-! ### Section 4: Unified Excess-Order Closure & Master Theorem 2 (`{1, 2, 3}` & `{0, 1, 2}`) -/

private theorem kerImgClosure_le_coupled_n0c {S S_surj S_all : Finset (Fin 5)}
    (h1 : S ⊆ S_surj) (h2 : S ⊆ S_all)
    (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) :
    kerImgClosure S Q b ≤ coupledKerImgClosure S_surj S_all Q b := by
  intro e he
  rw [mem_kerImgClosure_iff] at he
  rw [mem_coupledKerImgClosure_iff]
  obtain ⟨n, hn⟩ := he
  refine ⟨n, ?_⟩
  induction n generalizing e with
  | zero => exact hn
  | succ n ih =>
    rw [kerImgStep, Submodule.mem_sup] at hn
    obtain ⟨u, hu, v, hv, rfl⟩ := hn
    rw [coupledKerImgStep]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (ih hu)) (Submodule.mem_sup_right ?_)
    have hle : (⨆ i ∈ S, ⨆ j ∈ S, Submodule.map (tauUpLin Q b i)
          (Submodule.comap (tauUpLin Q b j) (kerImgStep S Q b n))) ≤
        (⨆ i ∈ S_surj, ⨆ j ∈ S_all, Submodule.map (tauUpLin Q b i)
          (Submodule.comap (tauUpLin Q b j) (coupledKerImgStep S_surj S_all Q b n))) := by
      refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ ?_
      refine le_iSup₂_of_le i (h1 hi) (le_iSup₂_of_le j (h2 hj) ?_)
      exact Submodule.map_mono (Submodule.comap_mono fun x hx ↦ ih hx)
    exact hle hv

private theorem coupledKerImgClosure_base_n0c {S_surj S_all : Finset (Fin 5)}
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {i j : Fin 5} (hi : i ∈ S_surj) (hj : j ∈ S_all) {η : Vertex 5 → K}
    (hker : tauUp Q b η j = 0) :
    tauUp Q b η i ∈ coupledKerImgClosure S_surj S_all Q b := by
  rw [mem_coupledKerImgClosure_iff]
  refine ⟨1, ?_⟩
  rw [coupledKerImgStep, Submodule.mem_sup]
  refine ⟨0, Submodule.zero_mem _, tauUp Q b η i, ?_, zero_add _⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  exact ⟨η, hker, rfl⟩

/-- Universal Face-1 kernel lift: `Pi.single (w2V 0) 1 ∈ coupledKerImgClosure S1N0 S1N0_1 Q b`
whenever `g 0 = 0` (for ALL `a : Fin 6 → K`!). -/
private theorem w2V0_mem_coupled_n0c (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K} (hg0 : g 0 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S1N0 S1N0_1 Q b := by
  have hker : tauUp Q b (embedEdge (Pi.single 0 (1 : K))) 1 = 0 := by
    rw [tauUp_embedEdge_eq Q b a g hW23 (Pi.single 0 1) 1]
    have h0 : A10Mat g 1 (Pi.single 0 (1 : K)) = 0 := by
      funext k; fin_cases k <;> simp [A10Mat, hg0]
    rw [h0, embed10_zero]
  have hm := coupledKerImgClosure_base_n0c (S_surj := S1N0) (S_all := S1N0_1)
    (by decide : (2 : Fin 5) ∈ S1N0) (by decide : (1 : Fin 5) ∈ S1N0_1) hker
  rw [tauUp_embedEdge_eq Q b a g hW23 (Pi.single 0 1) 2] at hm
  have h2' : embed10 (A10Mat g 2 (Pi.single 0 (1 : K))) = (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) := by
    have hA : A10Mat g 2 (Pi.single 0 (1 : K)) = Pi.single 0 (1 : K) := by
      funext k; fin_cases k <;> simp [A10Mat, hg0]
    rw [hA]; funext v
    cases hidx : w23VIdx v with
    | none =>
      have hne : v ≠ w2V 0 := fun h ↦ by
        subst h
        have := w23VIdx_w23V 0
        rw [show w23V 0 = w2V 0 by rfl, hidx] at this
        cases this
      have hnw : Cube.weight v ≠ 2 ∧ Cube.weight v ≠ 3 := by
        revert v hidx; clear * -; decide
      rw [embed10_apply_of_not_w23 _ hnw, Pi.single_eq_of_ne hne]
    | some k =>
      have hv : v = w23V k := (w23V_of_w23VIdx hidx).symm
      rw [hv, embed10_apply_w23V]
      fin_cases k <;> simp [w23V, w2V, lagW3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
  rwa [h2'] at hm

set_option maxHeartbeats 800000 in
/-- **Case B Outcome 3 Coupled Face-1 Lift (`ker_f1_3B_lifts_n0c`):**
When `a 0 = a 1 = a 2 = a 5 = 0`, `a 3 * g 3 = a 4 * g 2`, `a 4 ≠ 0`, three explicit
`ker(τ_1)` vectors `η_A, η_B, η_C` (pushed to faces `2` and `3`) together with
`Pi.single (w2V 0) 1` and Outcome 3 of `kerImgClosure_n0_a012_zero_dichotomy` fill the
ENTIRE 14D hyperplane `{w : w top4V = 0 ∧ w (lagW3 0) = 0}` inside
`coupledKerImgClosure S1N0 S1N0_1 Q b`! -/
private theorem ker_f1_3B_lifts_n0c (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha5 : a 5 = 0)
    (ha34 : a 3 * g 3 = a 4 * g 2) (ha4 : a 4 ≠ 0)
    (hOut3 : ∀ w : Vertex 4 → K, w top4V = 0 → w (w2V 0) = 0 → w (lagW3 0) = 0 → w (lagW3 1) = 0 →
      (a 4 / g 3) * w (singV 0) + w (w2V 5) = 0 →
      w (lagW3 2) - g 1 * w (w2V 3) = 0 →
      w (lagW3 3) - g 1 * w (w2V 4) = 0 →
      w ∈ kerImgClosure S1N0 Q b) :
    ∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 0) = 0 →
      w ∈ coupledKerImgClosure S1N0 S1N0_1 Q b := by
  have ha3_ne : a 3 ≠ 0 := fun h0 ↦
    mul_ne_zero ha4 hg2 (by rw [← ha34, h0, zero_mul])
  set E := coupledKerImgClosure S1N0 S1N0_1 Q b
  have hle : kerImgClosure S1N0 Q b ≤ E :=
    kerImgClosure_le_coupled_n0c (Finset.Subset.refl _) (by decide) Q b
  have hw20 : (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) ∈ E :=
    w2V0_mem_coupled_n0c Q b hg0 hW23
  -- Six `u₅ 1 = false`, `u₅ 0 = true` vertices in `Vertex 5`:
  let u02 : Vertex 5 := ![true, false, true, false, false]
  let u03 : Vertex 5 := ![true, false, false, true, false]
  let u04 : Vertex 5 := ![true, false, false, false, true]
  let e34 : Vertex 5 := ![true, false, false, true, true]
  let e24 : Vertex 5 := ![true, false, true, false, true]
  let e23 : Vertex 5 := ![true, false, true, true, false]
  let mkEta (x2 x3 x4 y34 y24 y23 : K) : Vertex 5 → K := fun u ↦
    if u = u02 then x2 else if u = u03 then x3 else if u = u04 then x4
    else if u = e34 then y34 else if u = e24 then y24 else if u = e23 then y23 else 0
  have hker1 (x2 x3 x4 y34 y24 y23 : K)
      (h1 : a 3 * x4 + a 4 * x3 + g 1 * y34 = 0)
      (h2 : a 3 * x4 + a 4 * x2 + g 1 * y24 = 0)
      (h3 : a 3 * x3 + a 4 * x2 + g 1 * y23 = 0) :
      tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 1 = 0 := by
    funext v
    have hv16 : v = top4V ∨ v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 ∨
        Cube.weight (Fin.insertNth (1 : Fin 5) true v : Vertex 5) < 4 :=
      v_cases_tauUp_n0c 1 v
    rcases hv16 with rfl | rfl | rfl | rfl | rfl | hlt
    · unfold tauUp
      rw [ite_eq_right (not_wt_lt4_ins_true_top_n0c 1), ite_eq_right (not_wt_eq4_ins_true_top_n0c 1)]; rfl
    · rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    · rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h1
    · rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h2
    · rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h3
    · unfold tauUp; rw [ite_eq_left hlt]
      have hne : ∀ u : Vertex 5, u 1 = false → Fin.insertNth (1 : Fin 5) true v ≠ u := fun u hu heq ↦ by
        have := congrFun heq 1; simp [hu] at this
      simp [mkEta, hne u02 rfl, hne u03 rfl, hne u04 rfl, hne e34 rfl, hne e24 rfl, hne e23 rfl]
  let ηA := mkEta (g 1) 0 0 0 (-a 4) (-a 4)
  let ηB := mkEta 0 (g 1) 0 (-a 4) 0 (-a 3)
  let ηC := mkEta 0 0 (g 1) (-a 3) (-a 3) 0
  have hkerA : tauUp Q b ηA 1 = 0 := hker1 _ _ _ _ _ _ (by ring) (by ring) (by ring)
  have hkerB : tauUp Q b ηB 1 = 0 := hker1 _ _ _ _ _ _ (by ring) (by ring) (by ring)
  have hkerC : tauUp Q b ηC 1 = 0 := hker1 _ _ _ _ _ _ (by ring) (by ring) (by ring)
  let vA2 := tauUp Q b ηA 2
  let vB2 := tauUp Q b ηB 2
  let vC2 := tauUp Q b ηC 2
  let vB3 := tauUp Q b ηB 3
  have hvA2_E : vA2 ∈ E := coupledKerImgClosure_base_n0c (by decide) (by decide) hkerA
  have hvB2_E : vB2 ∈ E := coupledKerImgClosure_base_n0c (by decide) (by decide) hkerB
  have hvC2_E : vC2 ∈ E := coupledKerImgClosure_base_n0c (by decide) (by decide) hkerC
  have hvB3_E : vB3 ∈ E := coupledKerImgClosure_base_n0c (by decide) (by decide) hkerB
  -- Evaluate the 7 functionals (`top4V`, `lagW3 0`, and `L1..L4`) on `tauUp Q b (mkEta ...) i` for `i = 2, 3`:
  have htop_i (η : Vertex 5 → K) (i : Fin 5) : tauUp Q b η i top4V = 0 := by
    unfold tauUp
    rw [ite_eq_right (not_wt_lt4_ins_true_top_n0c i), ite_eq_right (not_wt_eq4_ins_true_top_n0c i)]
  have hL0_i (x2 x3 x4 y34 y24 y23 : K) (i : Fin 5) (hi : i = 2 ∨ i = 3) :
      tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) i (lagW3 0) = 0 := by
    rcases hi with rfl | rfl <;>
      (rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four];
       simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
         v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
         vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4])
  have hvals2 (x2 x3 x4 y34 y24 y23 : K)
      (h1 : a 3 * x4 + a 4 * x3 + g 1 * y34 = 0)
      (h2 : a 3 * x4 + a 4 * x2 + g 1 * y24 = 0)
      (h3 : a 3 * x3 + a 4 * x2 + g 1 * y23 = 0) :
      let w := tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 2
      w (lagW3 1) = g 2 * y24 + g 3 * y23 ∧
      (a 4 / g 3) * w (singV 0) + w (w2V 5) = (a 4 / g 3) * x2 ∧
      w (lagW3 2) - g 1 * w (w2V 3) = -g 1 * y24 ∧
      w (lagW3 3) - g 1 * w (w2V 4) = -g 1 * y23 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h1
    · have hs0 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 2 (singV 0) = x2 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, singV, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      have hw5 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 2 (w2V 5) = 0 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      rw [hs0, hw5, add_zero]
    · have hw3 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 2 (w2V 3) = y24 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four, hw3]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h2
    · have hw4 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 2 (w2V 4) = y23 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four, hw4]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h3
  have hvals3 (x2 x3 x4 y34 y24 y23 : K)
      (h1 : a 3 * x4 + a 4 * x3 + g 1 * y34 = 0)
      (h3 : a 3 * x3 + a 4 * x2 + g 1 * y23 = 0) :
      let w := tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 3
      w (lagW3 1) = g 2 * y24 + g 3 * y23 ∧
      (a 4 / g 3) * w (singV 0) + w (w2V 5) = (a 4 / g 3) * x3 ∧
      w (lagW3 2) - g 1 * w (w2V 3) = -g 1 * y34 ∧
      w (lagW3 3) - g 1 * w (w2V 4) = -g 1 * y23 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h1
    · have hs0 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 3 (singV 0) = x3 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, u03, singV, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      have hw5 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 3 (w2V 5) = 0 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      rw [hs0, hw5, add_zero]
    · have hw3 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 3 (w2V 3) = y34 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four, hw3]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h1
    · have hw4 : tauUp Q b (mkEta x2 x3 x4 y34 y24 y23) 3 (w2V 4) = y23 := by
        unfold tauUp; rw [ite_eq_left (by decide)]
        simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      rw [hW23, Fin.sum_univ_six, Fin.sum_univ_four, hw4]
      simp [mkEta, u02, u03, u04, e34, e24, e23, w2V, lagW3, Fin.succAbove, ha0, ha1, ha2, ha5, hg0,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
        vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      linear_combination h3
  have hvA := hvals2 (g 1) 0 0 0 (-a 4) (-a 4) (by ring) (by ring) (by ring)
  have hvB := hvals2 0 (g 1) 0 (-a 4) 0 (-a 3) (by ring) (by ring) (by ring)
  have hvC := hvals2 0 0 (g 1) (-a 3) (-a 3) 0 (by ring) (by ring) (by ring)
  have hvB3' := hvals3 0 (g 1) 0 (-a 4) 0 (-a 3) (by ring) (by ring)
  -- Construct `e1 := vB3 - vA2 - ((a 3 - a 4) / a 3) • vB2 ∈ E` with `(L1, L2, L3, L4) = (g 2 * a 4, 0, 0, 0)`!
  let e1 : Vertex 4 → K := vB3 - vA2 - ((a 3 - a 4) / a 3) • vB2
  have he1_E : e1 ∈ E := E.sub_mem (E.sub_mem hvB3_E hvA2_E) (E.smul_mem _ hvB2_E)
  have he1_top : e1 top4V = 0 := by simp [e1, vB3, vA2, vB2, htop_i]
  have he1_l0 : e1 (lagW3 0) = 0 := by
    simp [e1, vB3, vA2, vB2, ηA, ηB, hL0_i _ _ _ _ _ _ 2 (Or.inl rfl), hL0_i _ _ _ _ _ _ 3 (Or.inr rfl)]
  have he1_L1 : e1 (lagW3 1) = g 2 * a 4 := by
    simp only [e1, vB3, vA2, vB2, ηA, ηB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvB3'.1, hvA.1, hvB.1]
    field_simp [ha3_ne]; ring
  have he1_L2 : (a 4 / g 3) * e1 (singV 0) + e1 (w2V 5) = 0 := by
    simp only [e1, vB3, vA2, vB2, ηA, ηB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hvB3'.2.1 - hvA.2.1 - ((a 3 - a 4) / a 3) * hvB.2.1
  have he1_L3 : e1 (lagW3 2) - g 1 * e1 (w2V 3) = 0 := by
    simp only [e1, vB3, vA2, vB2, ηA, ηB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hvB3'.2.2.1 - hvA.2.2.1 - ((a 3 - a 4) / a 3) * hvB.2.2.1
  have he1_L4 : e1 (lagW3 3) - g 1 * e1 (w2V 4) = 0 := by
    have h4 : e1 (lagW3 3) - g 1 * e1 (w2V 4) =
        (-g 1 * -a 3) - (-g 1 * -a 4) - ((a 3 - a 4) / a 3) * (-g 1 * -a 3) := by
      simp only [e1, vB3, vA2, vB2, ηA, ηB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hvB3'.2.2.2 - hvA.2.2.2 - ((a 3 - a 4) / a 3) * hvB.2.2.2
    rw [h4]; field_simp [ha3_ne]; ring
  -- Eliminate `L2`, then `(L3, L4)`, then `L1`, then `w2V 0` on any `w` with `w top4V = 0 ∧ w (lagW3 0) = 0`!
  intro w hw_top hw_l0
  let cA : K := ((a 4 / g 3) * w (singV 0) + w (w2V 5)) / ((a 4 / g 3) * g 1)
  let w1 : Vertex 4 → K := w - cA • vA2
  let cC : K := (w1 (lagW3 2) - g 1 * w1 (w2V 3)) / (g 1 * a 3)
  let cB : K := (w1 (lagW3 3) - g 1 * w1 (w2V 4)) / (g 1 * a 3)
  let w2 : Vertex 4 → K := w1 - cC • vC2 - cB • vB2
  let c1 : K := w2 (lagW3 1) / (g 2 * a 4)
  let w3 : Vertex 4 → K := w2 - c1 • e1
  let w4 : Vertex 4 → K := w3 - w3 (w2V 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K)
  have hw4_E : w4 ∈ E := by
    refine hle (hOut3 w4 ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp [w4, w3, w2, w1, vA2, vB2, vC2, hw_top, htop_i, he1_top, show top4V ≠ w2V 0 by decide]
    · simp [w4]
    · simp [w4, w3, w2, w1, vA2, vB2, vC2, ηA, ηB, ηC, hw_l0, hL0_i _ _ _ _ _ _ 2 (Or.inl rfl),
        he1_l0, show lagW3 0 ≠ w2V 0 by decide]
    · simp only [w4, w3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : lagW3 1 ≠ w2V 0), mul_zero, sub_zero, he1_L1]
      dsimp only [c1]; field_simp [hg2, ha4]; ring
    · have hL2_w1 : (a 4 / g 3) * w1 (singV 0) + w1 (w2V 5) = 0 := by
        have h1' : (a 4 / g 3) * w1 (singV 0) + w1 (w2V 5) =
            ((a 4 / g 3) * w (singV 0) + w (w2V 5)) - cA * ((a 4 / g 3) * g 1) := by
          simp only [w1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -cA * hvA.2.1
        rw [h1']; dsimp only [cA]
        have hd : (a 4 / g 3) * g 1 ≠ 0 := mul_ne_zero (div_ne_zero ha4 hg3) hg1
        field_simp [hd]; ring
      have hL2_w2 : (a 4 / g 3) * w2 (singV 0) + w2 (w2V 5) = 0 := by
        simp only [w2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination hL2_w1 - cC * hvC.2.1 - cB * hvB.2.1
      simp only [w4, w3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : singV 0 ≠ w2V 0),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : w2V 5 ≠ w2V 0), mul_zero, sub_zero]
      linear_combination hL2_w2 - c1 * he1_L2
    · have hL3_w2 : w2 (lagW3 2) - g 1 * w2 (w2V 3) = 0 := by
        have h3' : w2 (lagW3 2) - g 1 * w2 (w2V 3) =
            (w1 (lagW3 2) - g 1 * w1 (w2V 3)) - cC * (g 1 * a 3) := by
          simp only [w2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -cC * hvC.2.2.1 - cB * hvB.2.2.1
        rw [h3']; dsimp only [cC]; field_simp [hg1, ha3_ne]; ring
      simp only [w4, w3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : lagW3 2 ≠ w2V 0),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : w2V 3 ≠ w2V 0), mul_zero, sub_zero]
      linear_combination hL3_w2 - c1 * he1_L3
    · have hL4_w2 : w2 (lagW3 3) - g 1 * w2 (w2V 4) = 0 := by
        have h4' : w2 (lagW3 3) - g 1 * w2 (w2V 4) =
            (w1 (lagW3 3) - g 1 * w1 (w2V 4)) - cB * (g 1 * a 3) := by
          simp only [w2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -cC * hvC.2.2.2 - cB * hvB.2.2.2
        rw [h4']; dsimp only [cB]; field_simp [hg1, ha3_ne]; ring
      simp only [w4, w3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : lagW3 3 ≠ w2V 0),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (by decide : w2V 4 ≠ w2V 0), mul_zero, sub_zero]
      linear_combination hL4_w2 - c1 * he1_L4
  have hw_eq : w = w4 + w3 (w2V 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) +
      c1 • e1 + cB • vB2 + cC • vC2 + cA • vA2 := by
    dsimp only [w4, w3, w2, w1]; abel
  rw [hw_eq]
  exact E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem hw4_E (E.smul_mem _ hw20))
    (E.smul_mem _ he1_E)) (E.smul_mem _ hvB2_E)) (E.smul_mem _ hvC2_E)) (E.smul_mem _ hvA2_E)

/-- Reusable `{2, 3, 4}` two-coordinate `Dr` kill: `Dr(3) = Dr(2) ∧ Dr(4) = Dr(3) → False`. -/
private theorem false_of_dr_23_34_eq_n0c [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hc0 : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (h23 : ∀ η : Vertex 5 → K,
      eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))))
    (h34 : ∀ η : Vertex 5 → K,
      eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)))) :
    False := by
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ top4V).trans_eq (botTopDisc_deg_bot_top hMA).2))
  have htop_ev (w : Vertex 4 → K) : eval (update w top4V 0) Dr = eval w Dr := by
    have hkt : killVarBT top4V Dr = Dr := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
      by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hDr_top; omega
    rw [← eval_killVarBT, hkt]
  have hv2 : ∀ v : Vertex 4, v 2 = true → Dr.degreeOf v = 0 := fun v hv ↦ by
    by_cases htop : v = top4V; · exact htop ▸ hDr_top
    have hk : killVarBT v Dr = Dr := MvPolynomial.funext fun y ↦ by
      rw [eval_killVarBT]
      let η : Vertex 5 → K := fun u ↦
        if u 3 = false then y (Fin.removeNth 3 u)
        else if u 2 = false then if Fin.removeNth 2 u = v then 0 else y (Fin.removeNth 2 u) else 0
      have h3 : lowEta η 3 = update y top4V 0 := by
        funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
        rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
        rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) 3 false u), Fin.removeNth_insertNth]
      have h2 : lowEta η 2 = update (update y v 0) top4V 0 := by
        funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
        rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
        by_cases huv : u = v
        · subst huv
          have hb3 : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u) 3 = true :=
            (by decide : ∀ u' : Vertex 4, u' 2 = true → (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u') 3 = true) u hv
          simp [hb3]
        · rw [update_of_ne huv]
          by_cases hb3 : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u) 3 = false
          · have hrem := (by decide : ∀ u' : Vertex 4, (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u') 3 = false →
              Fin.removeNth 3 (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u') = u') u hb3
            simp [hb3, hrem]
          · simp [hb3, huv]
      have := h23 η; rw [h3, h2, htop_ev, htop_ev] at this; exact this.symm
    rw [← hk]; exact degreeOf_killVarBT_self v Dr
  have hv3 : ∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0 := fun v hv ↦ by
    by_cases htop : v = top4V; · exact htop ▸ hDr_top
    have hk : killVarBT v Dr = Dr := MvPolynomial.funext fun y ↦ by
      rw [eval_killVarBT]
      let η : Vertex 5 → K := fun u ↦
        if u 4 = false then y (Fin.removeNth 4 u)
        else if u 3 = false then if Fin.removeNth 3 u = v then 0 else y (Fin.removeNth 3 u) else 0
      have h4 : lowEta η 4 = update y top4V 0 := by
        funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
        rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
        rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) 4 false u), Fin.removeNth_insertNth]
      have h3 : lowEta η 3 = update (update y v 0) top4V 0 := by
        funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
        rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
        by_cases huv : u = v
        · subst huv
          have hb4 : (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u) 4 = true :=
            (by decide : ∀ u' : Vertex 4, u' 3 = true → (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u') 4 = true) u hv
          simp [hb4]
        · rw [update_of_ne huv]
          by_cases hb4 : (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u) 4 = false
          · have hrem := (by decide : ∀ u' : Vertex 4, (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u') 4 = false →
              Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u') = u') u hb4
            simp [hb4, hrem]
          · simp [hb4, huv]
      have := h34 η; rw [h4, h3, htop_ev, htop_ev] at this; exact this.symm
    rw [← hk]; exact degreeOf_killVarBT_self v Dr
  exact false_of_dr_two_coords_vanish_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx hc0 hDr_ne
    (q₁ := 2) (q₂ := 3) (by decide) hv2 hv3

/-- Explicit `W₂ ∪ W₃` formula for `tauUp Q (layB ...) η i (lagW3 q)` whenever `SingData Q`
and `c = 0` at `x`. Derived directly from committed `tauUp_layB_lagW3_eq_sum_splitProfX`
and `eval_poleW0_pderiv_eq_zero_of_sing`. -/
private theorem tauUp_layB_lagW3_eq_w23_of_c_zero_n0c [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hc0 : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0)
    (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
    tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
      ∑ r : Fin 6, (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r)) +
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  have hbot0 : eval (splitProfX Q x) (pderiv bot4V Q) = 0 := by
    have hxs : x = xShift0 Q x (x 0 + eval (midTriple x) (allDegGamma Q) / eval (midTriple x) (allDegAlpha Q)) := by
      funext k; fin_cases k <;> simp [xShift0, midTriple]
    have hsp : splitProfX Q x = update (poleW0 Q x) bot4V
        (poleW0 Q x bot4V + (x 0 + eval (midTriple x) (allDegGamma Q) / eval (midTriple x) (allDegAlpha Q))) := by
      conv_lhs => rw [hxs]; exact splitProfX_xShift0 Q x _
    have hdeg0 : (pderiv bot4V Q).degreeOf bot4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA bot4V)
    rw [hsp, MvPolynomial.eval_eq, ← eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx bot4V, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v = bot4V
    · subst hv; have hs0 : s bot4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hdeg0)
      dsimp only; rw [hs0, pow_zero, pow_zero]
    · rw [update_of_ne hv]
  rw [tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hαx hAx η i q]
  let f : Vertex 4 → K := fun v ↦
    if v = top4V then 0 else (-eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) *
      η (Fin.insertNth (i.succAbove q) false v)
  have hS16 : (Finset.univ : Finset (Vertex 4)) =
      {top4V, bot4V, singV 0, singV 1, singV 2, singV 3,
       w2V 0, w2V 1, w2V 2, w2V 3, w2V 4, w2V 5,
       lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by decide
  change ∑ v : Vertex 4, f v = _
  rw [hS16]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [f, ↓reduceIte, show bot4V ≠ top4V by decide,
    show singV 0 ≠ top4V by decide, show singV 1 ≠ top4V by decide,
    show singV 2 ≠ top4V by decide, show singV 3 ≠ top4V by decide,
    show w2V 0 ≠ top4V by decide, show w2V 1 ≠ top4V by decide,
    show w2V 2 ≠ top4V by decide, show w2V 3 ≠ top4V by decide,
    show w2V 4 ≠ top4V by decide, show w2V 5 ≠ top4V by decide,
    show lagW3 0 ≠ top4V by decide, show lagW3 1 ≠ top4V by decide,
    show lagW3 2 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
    hbot0, hc0 0, hc0 1, hc0 2, hc0 3, neg_zero, zero_div, zero_mul, zero_add]
  ring

private theorem eval_eq_zero_of_poly_pow_mul_zero_n0c {σ : Type*} [DecidableEq σ]
    [Infinite K] (U D : MvPolynomial σ K) (e : ℕ) (hU : U ≠ 0)
    (hev : ∀ η : σ → K, eval η U ^ e * eval η D = 0) (η : σ → K) :
    eval η D = 0 := by
  have hmul : U ^ e * D = 0 := MvPolynomial.funext fun η' ↦ by
    rw [map_zero, map_mul, map_pow]; exact hev η'
  have hD0 : D = 0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero e hU)
  rw [hD0, map_zero]

set_option maxHeartbeats 3200000 in

noncomputable def embLN0 (l : K) : MvPolynomial (Fin 10) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  aeval fun k' : Fin 10 ↦
    if k' = 3 then X (w2V 3) + C l * X (singV 3)
    else if k' = 4 then X (w2V 4) + C l * X (singV 2)
    else if k' = 5 then X (w2V 5) + C l * X (singV 1)
    else X (w23V k')

private theorem embLN0_eq (l : K) : embLN0 l = aeval fun k' : Fin 10 ↦
    if k' = 3 then X (w2V 3) + C l * X (singV 3)
    else if k' = 4 then X (w2V 4) + C l * X (singV 2)
    else if k' = 5 then X (w2V 5) + C l * X (singV 1)
    else (X (w23V k') : MvPolynomial (Vertex 4) K) := rfl

def zShiftLN0 (l : K) (η : Vertex 5 → K) : Fin 10 → K := ![
  η (edgeV 0),
  η (edgeV 1) + l * η (v5Init 15), η (edgeV 2) + l * η (v5Init 14), η (edgeV 3) + l * η (v5Init 13),
  η (edgeV 4) + l * η (v5Init 15), η (edgeV 5) + l * η (v5Init 14), η (edgeV 6) + l * η (v5Init 13),
  η (edgeV 7) + l * η (v5Init 12), η (edgeV 8) + l * η (v5Init 11), η (edgeV 9) + l * η (v5Init 10)]

set_option maxHeartbeats 800000 in
/-- Opaque Step A of `false_of_sing_n0_case4`: `W_{i, j}(H', L') = 0` on `{1, 2, 3, 4}`. -/
private theorem n0_case4_stepA_w1234 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K}
    {H L G H' L' Dr : MvPolynomial (Vertex 4) K}
    (hg0 : g 0 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hDr_ne : Dr ≠ 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hH_eq : H = G * H') (hL_eq : L = G * L')
    (hG_ne : G ≠ 0) (hL'_ne : L' ≠ 0)
    (hG_MA : ∀ v : Vertex 4, G.degreeOf v ≤ 1)
    (hG_top : G.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hsurj234 : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hsurj1_of_a012 : (a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v)
    (hsurj1_14 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → v ≠ lagW3 0 → tauUp Q b η 1 v = w v)
    (hpoly_ne_of_surj : ∀ (i : Fin 5),
      (∀ w : Vertex 4 → K, ∃ η, ∀ v ≠ top4V, tauUp Q b η i v = w v) →
      ∀ {P : MvPolynomial (Vertex 4) K}, P ≠ 0 → P.degreeOf top4V = 0 → aeval (tauUpPoly Q b i) P ≠ 0)
    (hG_poly_ne : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → aeval (tauUpPoly Q b i) G ≠ 0)
    (hpd_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      ∀ η : Vertex 5 → K,
        (eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) L) ∧
        (∑ q : Fin 4,
          (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr =
        ∑ q : Fin 4,
          (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr))
    (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) :
    aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
    aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L' := by
  have hW_2j (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) :
      aeval (tauUpPoly Q b m) H' * aeval (tauUpPoly Q b 2) L' =
      aeval (tauUpPoly Q b 2) H' * aeval (tauUpPoly Q b m) L' := by
    have hcr_full : (aeval (tauUpPoly Q b m) G * aeval (tauUpPoly Q b 2) G) *
        (aeval (tauUpPoly Q b m) H' * aeval (tauUpPoly Q b 2) L' -
         aeval (tauUpPoly Q b 2) H' * aeval (tauUpPoly Q b m) L') = 0 := by
      refine MvPolynomial.funext fun η ↦ ?_
      simp only [map_mul, map_sub, map_zero, eval_aeval_n0c]
      have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
        funext fun v ↦ eval_tauUpPoly Q b η m' v
      simp only [hτ]
      have h1 : eval (tauUp Q b η m) H * eval (tauUp Q b η 2) L =
          eval (tauUp Q b η 2) H * eval (tauUp Q b η m) L :=
        (hpd_1234 m 2 hm (Or.inr (Or.inl rfl)) η).1
      rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
    by_cases hGm : aeval (tauUpPoly Q b m) G ≠ 0
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hcr_full).resolve_left (mul_ne_zero hGm (hG_poly_ne 2 (Or.inl rfl))))
    · push Not at hGm
      have hm1 : m = 1 := by
        rcases hm with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hGm (hG_poly_ne 2 (Or.inl rfl))
        · exact absurd hGm (hG_poly_ne 3 (Or.inr (Or.inl rfl)))
        · exact absurd hGm (hG_poly_ne 4 (Or.inr (Or.inr rfl)))
      subst hm1
      have ha012_0 : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
        by_contra hnot
        have ha012 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
          by_cases h0 : a 0 = 0
          · by_cases h1 : a 1 = 0
            · exact Or.inr (Or.inr fun h2 ↦ hnot ⟨h0, h1, h2⟩)
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0
        exact hpoly_ne_of_surj 1 (hsurj1_of_a012 ha012) hG_ne hG_top hGm
      set ℓ₁ : MvPolynomial (Vertex 4) K :=
        X (lagW3 0) - C (a 5) * X (singV 1) - C (a 4) * X (singV 2) - C (a 3) * X (singV 3) -
          C (g 1) * X (w2V 0) - C (g 2) * X (w2V 1) - C (g 3) * X (w2V 2)
      have hℓ₁_van : aeval (tauUpPoly Q b 1) ℓ₁ = 0 := by
        refine MvPolynomial.funext fun η ↦ ?_
        rw [map_zero, eval_aeval_n0c]
        have hτ : (fun v ↦ eval η (tauUpPoly Q b 1 v)) = tauUp Q b η 1 := funext fun v ↦ eval_tauUpPoly Q b η 1 v
        rw [hτ]; simp only [ℓ₁, map_sub, map_mul, eval_X, eval_C]
        have h11 := hW23 η 1 0; rw [Fin.sum_univ_six, Fin.sum_univ_four] at h11
        rw [h11, ha012_0.1, ha012_0.2.1, ha012_0.2.2, hg0]
        simp only [zero_mul, zero_add, add_zero, tauUp,
          show (1 : Fin 5).succAbove 0 = 0 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (singV 1) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (singV 2) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (singV 3) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 0) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 1) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 2) : Vertex 5) < 4 by decide,
          ↓reduceIte,
          show (Fin.insertNth (0 : Fin 5) false (w2V 3) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (singV 3) by decide,
          show (Fin.insertNth (0 : Fin 5) false (w2V 4) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (singV 2) by decide,
          show (Fin.insertNth (0 : Fin 5) false (w2V 5) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (singV 1) by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 1) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (w2V 0) by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 2) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (w2V 1) by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 3) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (w2V 2) by decide]
        ring
      set G₁ := pderiv (lagW3 0) G
      set G_rem := G - ℓ₁ * G₁
      have hG_rem_l0 : G_rem.degreeOf (lagW3 0) = 0 := by
        refine degreeOf_eq_zero_of_pderiv_eq_zero_n0c ?_
        have hℓ_pd : pderiv (lagW3 0) ℓ₁ = 1 := by
          unfold ℓ₁; simp [pderiv_X_self, pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 1),
            pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 2), pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 3),
            pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 0), pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 1),
            pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 2)]
        have hG1_pd : pderiv (lagW3 0) G₁ = 0 :=
          pderiv_eq_zero_of_degreeOf_eq_zero_n0c (degreeOf_pderiv_self_eq_zero_bt (hG_MA (lagW3 0)))
        dsimp only [G_rem]; rw [map_sub, pderiv_mul, hℓ_pd, hG1_pd]; ring
      have hG_rem_top : G_rem.degreeOf top4V = 0 := by
        have hℓ_top : ℓ₁.degreeOf top4V = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by
          unfold ℓ₁; simp [pderiv_X_of_ne (by decide : top4V ≠ lagW3 0),
            pderiv_X_of_ne (by decide : top4V ≠ singV 1), pderiv_X_of_ne (by decide : top4V ≠ singV 2),
            pderiv_X_of_ne (by decide : top4V ≠ singV 3), pderiv_X_of_ne (by decide : top4V ≠ w2V 0),
            pderiv_X_of_ne (by decide : top4V ≠ w2V 1), pderiv_X_of_ne (by decide : top4V ≠ w2V 2)])
        dsimp only [G_rem]
        exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le (by rw [hG_top])
          ((degreeOf_mul_le top4V _ _).trans (by rw [hℓ_top, zero_add]; exact (pderiv_degreeOf_le_bt _ top4V G).trans_eq hG_top))))
      have hG_rem_0 : G_rem = 0 := by
        have h0 : aeval (tauUpPoly Q b 1) G_rem = 0 := by
          dsimp only [G_rem]; rw [map_sub, map_mul, hGm, hℓ₁_van, zero_mul, sub_self]
        refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
        obtain ⟨η, hη⟩ := hsurj1_14 w
        have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_n0c] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly Q b 1 v)) = tauUp Q b η 1 := funext fun v ↦ eval_tauUpPoly Q b η 1 v
        rw [hτ] at hev; rw [← hev, eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
        congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hvt : v = top4V
        · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hG_rem_top)
          rw [hs0, pow_zero, pow_zero]
        · by_cases hvl : v = lagW3 0
          · subst hvl; have hs0 : s (lagW3 0) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (lagW3 0) hs).trans_eq hG_rem_l0)
            rw [hs0, pow_zero, pow_zero]
          · rw [hη v hvt hvl]
      have hG_fac : G = ℓ₁ * G₁ := sub_eq_zero.mp hG_rem_0
      have hG1_ne : G₁ ≠ 0 := fun h0 ↦ hG_ne (by rw [hG_fac, h0, mul_zero])
      have hG1_l0 : G₁.degreeOf (lagW3 0) = 0 := degreeOf_pderiv_self_eq_zero_bt (hG_MA (lagW3 0))
      have hG1_top : G₁.degreeOf top4V = 0 := Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V G).trans_eq hG_top)
      have hG1_poly_ne : aeval (tauUpPoly Q b 1) G₁ ≠ 0 := by
        intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG1_ne
        obtain ⟨η, hη⟩ := hsurj1_14 w
        have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_n0c] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly Q b 1 v)) = tauUp Q b η 1 := funext fun v ↦ eval_tauUpPoly Q b η 1 v
        rw [hτ] at hev
        have hag : eval (tauUp Q b η 1) G₁ = eval w G₁ := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hvt : v = top4V
          · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hG1_top)
            rw [hs0, pow_zero, pow_zero]
          · by_cases hvl : v = lagW3 0
            · subst hvl; have hs0 : s (lagW3 0) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (lagW3 0) hs).trans_eq hG1_l0)
              rw [hs0, pow_zero, pow_zero]
            · rw [hη v hvt hvl]
        rw [hag] at hev; exact hw hev
      have hDr_fac : (aeval (tauUpPoly Q b 2) G * aeval (tauUpPoly Q b 1) G₁ *
          aeval (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth (0 : Fin 5) false v)) Dr) *
          (aeval (tauUpPoly Q b 1) H' * aeval (tauUpPoly Q b 2) L' -
           aeval (tauUpPoly Q b 2) H' * aeval (tauUpPoly Q b 1) L') = 0 := by
        refine MvPolynomial.funext fun η ↦ ?_
        simp only [map_mul, map_sub, map_zero, eval_aeval_n0c]
        have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
          funext fun v ↦ eval_tauUpPoly Q b η m' v
        have hDr0 : eval (fun v : Vertex 4 ↦ eval η (if v = top4V then 0 else X (Fin.insertNth (0 : Fin 5) false v))) Dr =
            eval (lowEta η 0) Dr := by
          refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
        simp only [hτ, hDr0]
        have hid := (hpd_1234 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) η).2
        have hG1_0 : eval (tauUp Q b η 1) G = 0 := by
          have := congrArg (MvPolynomial.eval η) hGm; rw [map_zero, eval_aeval_n0c, hτ] at this; exact this
        have hℓ_0 : eval (tauUp Q b η 1) ℓ₁ = 0 := by
          have := congrArg (MvPolynomial.eval η) hℓ₁_van; rw [map_zero, eval_aeval_n0c, hτ] at this; exact this
        have hH1_0 : eval (tauUp Q b η 1) H = 0 := by rw [hH_eq, map_mul, hG1_0, zero_mul]
        have hL1_0 : eval (tauUp Q b η 1) L = 0 := by rw [hL_eq, map_mul, hG1_0, zero_mul]
        have hℓ_pd (q : Fin 4) : eval (tauUp Q b η 1) (pderiv (lagW3 q) ℓ₁) = if q = 0 then 1 else 0 := by
          fin_cases q <;>
            simp [ℓ₁, pderiv_X_self,
              pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 1), pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 2),
              pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 3), pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 0),
              pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 1), pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 2),
              pderiv_X_of_ne (by decide : lagW3 1 ≠ lagW3 0), pderiv_X_of_ne (by decide : lagW3 1 ≠ singV 1),
              pderiv_X_of_ne (by decide : lagW3 1 ≠ singV 2), pderiv_X_of_ne (by decide : lagW3 1 ≠ singV 3),
              pderiv_X_of_ne (by decide : lagW3 1 ≠ w2V 0), pderiv_X_of_ne (by decide : lagW3 1 ≠ w2V 1),
              pderiv_X_of_ne (by decide : lagW3 1 ≠ w2V 2),
              pderiv_X_of_ne (by decide : lagW3 2 ≠ lagW3 0), pderiv_X_of_ne (by decide : lagW3 2 ≠ singV 1),
              pderiv_X_of_ne (by decide : lagW3 2 ≠ singV 2), pderiv_X_of_ne (by decide : lagW3 2 ≠ singV 3),
              pderiv_X_of_ne (by decide : lagW3 2 ≠ w2V 0), pderiv_X_of_ne (by decide : lagW3 2 ≠ w2V 1),
              pderiv_X_of_ne (by decide : lagW3 2 ≠ w2V 2),
              pderiv_X_of_ne (by decide : lagW3 3 ≠ lagW3 0), pderiv_X_of_ne (by decide : lagW3 3 ≠ singV 1),
              pderiv_X_of_ne (by decide : lagW3 3 ≠ singV 2), pderiv_X_of_ne (by decide : lagW3 3 ≠ singV 3),
              pderiv_X_of_ne (by decide : lagW3 3 ≠ w2V 0), pderiv_X_of_ne (by decide : lagW3 3 ≠ w2V 1),
              pderiv_X_of_ne (by decide : lagW3 3 ≠ w2V 2)]
        have hpd_H (q : Fin 4) : eval (tauUp Q b η 1) (pderiv (lagW3 q) H) =
            (if q = 0 then 1 else 0) * eval (tauUp Q b η 1) G₁ * eval (tauUp Q b η 1) H' := by
          rw [hH_eq, hG_fac, mul_assoc, pderiv_mul]
          simp only [map_add, map_mul, hℓ_0, hℓ_pd q]; ring
        have hpd_L (q : Fin 4) : eval (tauUp Q b η 1) (pderiv (lagW3 q) L) =
            (if q = 0 then 1 else 0) * eval (tauUp Q b η 1) G₁ * eval (tauUp Q b η 1) L' := by
          rw [hL_eq, hG_fac, mul_assoc, pderiv_mul]
          simp only [map_add, map_mul, hℓ_0, hℓ_pd q]; ring
        change (∑ q : Fin 4,
            (eval (tauUp Q b η 2) L * eval (tauUp Q b η 1) (pderiv (lagW3 q) H) -
              eval (tauUp Q b η 2) H * eval (tauUp Q b η 1) (pderiv (lagW3 q) L)) *
            eval (lowEta η ((1 : Fin 5).succAbove q)) Dr) =
          (∑ q : Fin 4,
            (eval (tauUp Q b η 1) L * eval (tauUp Q b η 2) (pderiv (lagW3 q) H) -
              eval (tauUp Q b η 1) H * eval (tauUp Q b η 2) (pderiv (lagW3 q) L)) *
            eval (lowEta η ((2 : Fin 5).succAbove q)) Dr) at hid
        simp only [hH1_0, hL1_0, zero_mul, mul_zero, sub_self, Finset.sum_const_zero, hpd_H, hpd_L] at hid
        rw [Fin.sum_univ_four] at hid
        simp only [show (1 : Fin 5).succAbove 0 = 0 by decide, ↓reduceIte, Fin.reduceEq,
          one_mul, zero_mul, sub_self, add_zero] at hid
        rw [hH_eq, hL_eq, map_mul, map_mul] at hid; linear_combination hid
      have hDr0_ne : aeval (fun v : Vertex 4 ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (0 : Fin 5) false v : Vertex 5)) Dr ≠ 0 := by
        intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hDr_ne
        let η : Vertex 5 → K := fun u ↦ if u 0 = false then w (Fin.removeNth 0 u) else 0
        have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_n0c] at hev
        have hag : eval (fun v : Vertex 4 ↦ eval η (if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (0 : Fin 5) false v : Vertex 5))) Dr = eval w Dr := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hvt : v = top4V
          · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hDr_top)
            rw [hs0, pow_zero, pow_zero]
          · rw [ite_eq_right hvt, eval_X]; dsimp only [η]
            rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) 0 false v), Fin.removeNth_insertNth]
        rw [hag] at hev; exact hw hev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hDr_fac).resolve_left
        (mul_ne_zero (mul_ne_zero (hG_poly_ne 2 (Or.inl rfl)) hG1_poly_ne) hDr0_ne))
  have hL2_ne : aeval (tauUpPoly Q b 2) L' ≠ 0 := hpoly_ne_of_surj 2 (hsurj234 2 (Or.inl rfl)) hL'_ne hL'_top
  have hi2 := hW_2j i hi; have hj2 := hW_2j j hj
  exact mul_right_cancel₀ hL2_ne (by linear_combination aeval (tauUpPoly Q b j) L' * hi2 - aeval (tauUpPoly Q b i) L' * hj2)

set_option maxHeartbeats 800000 in
/-- Opaque Step B of `false_of_sing_n0_case4`: `aeval (tauUpPoly Q b j) L' ≠ 0` on `S1N0_1`. -/
private theorem n0_case4_stepB_L'_in [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K}
    {H' L' : MvPolynomial (Vertex 4) K}
    (hg0 : g 0 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hL'_ne : L' ≠ 0) (hH'_top : H'.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hrel : IsRelPrime H' L')
    (hsurj234 : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hsurj1_of_a012 : (a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v)
    (hsurj1_14 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → v ≠ lagW3 0 → tauUp Q b η 1 v = w v)
    (hpoly_ne_of_surj : ∀ (i : Fin 5),
      (∀ w : Vertex 4 → K, ∃ η, ∀ v ≠ top4V, tauUp Q b η i v = w v) →
      ∀ {P : MvPolynomial (Vertex 4) K}, P ≠ 0 → P.degreeOf top4V = 0 → aeval (tauUpPoly Q b i) P ≠ 0)
    (hW_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
      aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L')
    (j : Fin 5) (hj : j ∈ S1N0_1) : aeval (tauUpPoly Q b j) L' ≠ 0 := by
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := mem_S1N0_1_cases_n0c j hj
  rcases hj' with rfl | rfl | rfl | rfl
  · by_cases ha012 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0
    · exact hpoly_ne_of_surj 1 (hsurj1_of_a012 ha012) hL'_ne hL'_top
    · push Not at ha012
      intro hL1_0
      have hH1_0 : aeval (tauUpPoly Q b 1) H' = 0 := by
        have hw := hW_1234 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl))
        rw [hL1_0, mul_zero] at hw
        exact (mul_eq_zero.mp hw).resolve_right (hpoly_ne_of_surj 2 (hsurj234 2 (Or.inl rfl)) hL'_ne hL'_top)
      set ℓ₁ : MvPolynomial (Vertex 4) K :=
        X (lagW3 0) - C (a 5) * X (singV 1) - C (a 4) * X (singV 2) - C (a 3) * X (singV 3) -
          C (g 1) * X (w2V 0) - C (g 2) * X (w2V 1) - C (g 3) * X (w2V 2)
      have hℓ₁_van : aeval (tauUpPoly Q b 1) ℓ₁ = 0 := by
        refine MvPolynomial.funext fun η ↦ ?_; rw [map_zero, eval_aeval_n0c]
        have hτ : (fun v ↦ eval η (tauUpPoly Q b 1 v)) = tauUp Q b η 1 := funext fun v ↦ eval_tauUpPoly Q b η 1 v
        rw [hτ]; simp only [ℓ₁, map_sub, map_mul, eval_X, eval_C]
        have h11 := hW23 η 1 0; rw [Fin.sum_univ_six, Fin.sum_univ_four] at h11
        rw [h11, ha012.1, ha012.2.1, ha012.2.2, hg0]
        simp only [zero_mul, zero_add, add_zero, tauUp,
          show (1 : Fin 5).succAbove 0 = 0 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (singV 1) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (singV 2) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (singV 3) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 0) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 1) : Vertex 5) < 4 by decide,
          show Cube.weight (Fin.insertNth (1 : Fin 5) true (w2V 2) : Vertex 5) < 4 by decide,
          ↓reduceIte,
          show (Fin.insertNth (0 : Fin 5) false (w2V 3) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (singV 3) by decide,
          show (Fin.insertNth (0 : Fin 5) false (w2V 4) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (singV 2) by decide,
          show (Fin.insertNth (0 : Fin 5) false (w2V 5) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (singV 1) by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 1) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (w2V 0) by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 2) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (w2V 1) by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 3) : Vertex 5) = Fin.insertNth (1 : Fin 5) true (w2V 2) by decide]
        ring
      -- Show `ℓ₁ ∣ F` for ANY `F` with `F.degreeOf top4V = 0` and `aeval (tauUpPoly Q b 1) F = 0`!
      have hℓ₁_dvd (F : MvPolynomial (Vertex 4) K) (hFt : F.degreeOf top4V = 0)
          (hF0 : aeval (tauUpPoly Q b 1) F = 0) : ℓ₁ ∣ F := by
        set ℓ_rest : MvPolynomial (Vertex 4) K := X (lagW3 0) - ℓ₁
        let subF : MvPolynomial (Vertex 4) K :=
          aeval (fun v : Vertex 4 ↦ if v = lagW3 0 then ℓ_rest else X v) F
        have hsubF_dvd : ℓ₁ ∣ (F - subF) := by
          have hlin : ∀ u : Vertex 4, ℓ₁ ∣ (X u - (if u = lagW3 0 then ℓ_rest else X u)) := fun u ↦ by
            by_cases hu : u = lagW3 0
            · subst hu; rw [ite_eq_left rfl]; exact ⟨1, by dsimp only [ℓ_rest]; ring⟩
            · rw [ite_eq_right hu, sub_self]; exact dvd_zero _
          have hgen (G : MvPolynomial (Vertex 4) K) :
              ℓ₁ ∣ (G - aeval (fun v : Vertex 4 ↦ if v = lagW3 0 then ℓ_rest else X v) G) := by
            induction G using MvPolynomial.induction_on with
            | C c' => simp
            | add p q hp hq =>
              rw [map_add, show p + q - (aeval _ p + aeval _ q) = (p - aeval _ p) + (q - aeval _ q) by ring]
              exact dvd_add hp hq
            | mul_X p u ih =>
              rw [map_mul, aeval_X,
                show p * X u - aeval _ p * (if u = lagW3 0 then ℓ_rest else X u) =
                  (p - aeval _ p) * X u + aeval _ p * (X u - if u = lagW3 0 then ℓ_rest else X u) by ring]
              exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right (hlin u) _)
          exact hgen F
        have hsubF_0 : subF = 0 := by
          have hsub_van : aeval (tauUpPoly Q b 1) subF = 0 := by
            obtain ⟨M, hM⟩ := hsubF_dvd
            have h1 := congrArg (aeval (tauUpPoly Q b 1)) hM
            rw [map_sub, map_mul, hF0, hℓ₁_van, zero_mul, zero_sub, neg_eq_zero] at h1; exact h1
          have hsub_l0 : subF.degreeOf (lagW3 0) = 0 := by
            have hrest_l0 : ℓ_rest.degreeOf (lagW3 0) = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by
              unfold ℓ_rest ℓ₁; simp [pderiv_X_self, pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 1),
                pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 2), pderiv_X_of_ne (by decide : lagW3 0 ≠ singV 3),
                pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 0), pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 1),
                pderiv_X_of_ne (by decide : lagW3 0 ≠ w2V 2)])
            have hgen (G : MvPolynomial (Vertex 4) K) :
                (aeval (fun v : Vertex 4 ↦ if v = lagW3 0 then ℓ_rest else X v) G).degreeOf (lagW3 0) = 0 := by
              induction G using MvPolynomial.induction_on with
              | C _ => simp
              | add p q hp hq => rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (le_of_eq hp) (le_of_eq hq)))
              | mul_X p u ih =>
                rw [map_mul, aeval_X]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
                rw [ih, zero_add]; by_cases hu : u = lagW3 0
                · subst hu; rw [ite_eq_left rfl, hrest_l0]
                · rw [ite_eq_right hu, degreeOf_X, ite_eq_right (Ne.symm hu)]
            exact hgen F
          have hsub_top : subF.degreeOf top4V = 0 := by
            have hrest_top : ℓ_rest.degreeOf top4V = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by
              unfold ℓ_rest ℓ₁; simp [pderiv_X_of_ne (by decide : top4V ≠ lagW3 0),
                pderiv_X_of_ne (by decide : top4V ≠ singV 1), pderiv_X_of_ne (by decide : top4V ≠ singV 2),
                pderiv_X_of_ne (by decide : top4V ≠ singV 3), pderiv_X_of_ne (by decide : top4V ≠ w2V 0),
                pderiv_X_of_ne (by decide : top4V ≠ w2V 1), pderiv_X_of_ne (by decide : top4V ≠ w2V 2)])
            dsimp only [subF]; rw [F.as_sum, map_sum]
            refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun s hs ↦ ?_))
            rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
            refine (degreeOf_mul_le top4V _ _).trans ?_; rw [degreeOf_C, zero_add]
            refine (degreeOf_prod_le top4V _ _).trans (le_of_eq (Finset.sum_eq_zero fun v hv ↦ ?_))
            have hvt : v ≠ top4V := fun h ↦ by
              subst h; exact Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hFt))
            refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le top4V _ _).trans ?_)
            by_cases hvl : v = lagW3 0
            · subst hvl; rw [ite_eq_left rfl, hrest_top, mul_zero]
            · rw [ite_eq_right hvl, degreeOf_X, ite_eq_right hvt.symm, mul_zero]
          refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
          obtain ⟨η, hη⟩ := hsurj1_14 w
          have hev := congrArg (MvPolynomial.eval η) hsub_van; rw [map_zero, eval_aeval_n0c] at hev
          have hτ : (fun v ↦ eval η (tauUpPoly Q b 1 v)) = tauUp Q b η 1 := funext fun v ↦ eval_tauUpPoly Q b η 1 v
          rw [hτ] at hev; rw [← hev, eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hvt : v = top4V
          · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hsub_top)
            rw [hs0, pow_zero, pow_zero]
          · by_cases hvl : v = lagW3 0
            · subst hvl; have hs0 : s (lagW3 0) = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (lagW3 0) hs).trans_eq hsub_l0)
              rw [hs0, pow_zero, pow_zero]
            · rw [hη v hvt hvl]
        rwa [hsubF_0, sub_zero] at hsubF_dvd
      have hu : IsUnit ℓ₁ := hrel (hℓ₁_dvd H' hH'_top hH1_0) (hℓ₁_dvd L' hL'_top hL1_0)
      obtain ⟨W, hW⟩ := hu.exists_right_inv
      have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
      simp [ℓ₁] at hev
  · exact hpoly_ne_of_surj 2 (hsurj234 2 (Or.inl rfl)) hL'_ne hL'_top
  · exact hpoly_ne_of_surj 3 (hsurj234 3 (Or.inr (Or.inl rfl))) hL'_ne hL'_top
  · exact hpoly_ne_of_surj 4 (hsurj234 4 (Or.inr (Or.inr rfl))) hL'_ne hL'_top

set_option maxHeartbeats 800000 in
/-- Opaque Step D of `false_of_sing_n0_case4`: common semi-invariance ratios `c1, c3, c4` on `{1, 2, 3, 4}`. -/
private theorem n0_case4_stepD_fac_i [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {H' L' : MvPolynomial (Vertex 4) K} {dH' dL' : ℕ}
    (hH'_ne : H' ≠ 0) (hH'_top : H'.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hH'_hom : H'.IsHomogeneous dH') (hL'_hom : L'.IsHomogeneous dL')
    (hrel : IsRelPrime H' L')
    (hsurj234 : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hW_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
      aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L')
    (hL'_in : ∀ (j : Fin 5), j ∈ S1N0_1 → aeval (tauUpPoly Q b j) L' ≠ 0)
    (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
    ∃ ci : K, aeval (tauUpPoly Q b i) H' = C ci * aeval (tauUpPoly Q b 2) H' ∧
              aeval (tauUpPoly Q b i) L' = C ci * aeval (tauUpPoly Q b 2) L' := by
  choose η_r hη_r using fun r' : Fin 15 ↦ hsurj234 2 (Or.inl rfl) (Pi.single (v4Low r') 1)
  let ψ2 : MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval fun u : Vertex 5 ↦ ∑ r' : Fin 15, C (η_r r' u) * X (v4Low r')
  have hψ2 (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0) :
      ψ2 (aeval (tauUpPoly Q b 2) F) = F := by
    refine MvPolynomial.funext fun w ↦ ?_
    have hev_lin (v : Vertex 4) (hvt : v ≠ top4V) : eval w (ψ2 (tauUpPoly Q b 2 v)) = w v := by
      obtain ⟨r₀, rfl⟩ := v4Low_of_ne_top v hvt
      rw [eval_aeval_n0c, show (fun u ↦ eval w (∑ r' : Fin 15, C (η_r r' u) * X (v4Low r'))) =
          (fun u ↦ ∑ r' : Fin 15, w (v4Low r') * η_r r' u) by
        funext u; simp only [map_sum, map_mul, eval_C, eval_X]; refine Finset.sum_congr rfl fun r' _ ↦ mul_comm _ _]
      rw [eval_tauUpPoly, tauUp_sum_smul_n0c Q b 2, Finset.sum_eq_single r₀]
      · rw [hη_r r₀ (v4Low r₀) (v4Low_ne_top r₀), Pi.single_eq_same, mul_one]
      · intro r' _ hne; rw [hη_r r' (v4Low r₀) (v4Low_ne_top r₀),
          Pi.single_eq_of_ne (fun h ↦ hne (v4Low_injective h).symm), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ r₀) h'
    rw [eval_aeval_n0c, eval_aeval_n0c]; conv_lhs => rw [eval_eq']
    conv_rhs => rw [eval_eq']
    refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvt : v = top4V
    · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hFtop)
      rw [hs0, pow_zero, pow_zero]
    · have hv_eq : eval (fun u ↦ eval w (∑ r' : Fin 15, C (η_r r' u) * X (v4Low r'))) (tauUpPoly Q b 2 v) = w v := by
        rw [← eval_aeval_n0c]; exact hev_lin v hvt
      rw [hv_eq]
  have hrel2 : IsRelPrime (aeval (tauUpPoly Q b 2) H') (aeval (tauUpPoly Q b 2) L') := by
    intro D hDH hDL
    have h1 : ψ2 D ∣ H' := by obtain ⟨M, hM⟩ := hDH; exact ⟨ψ2 M, by rw [← map_mul, ← hM, hψ2 H' hH'_top]⟩
    have h2 : ψ2 D ∣ L' := by obtain ⟨M, hM⟩ := hDL; exact ⟨ψ2 M, by rw [← map_mul, ← hM, hψ2 L' hL'_top]⟩
    obtain ⟨W, hW⟩ := (hrel h1 h2).exists_right_inv
    have hD_hom : ∃ dD, D.IsHomogeneous dD := by
      obtain ⟨M, hM⟩ := hDH
      by_cases hD0 : D = 0; · exact ⟨0, hD0 ▸ MvPolynomial.isHomogeneous_zero _ _ 0⟩
      by_cases hM0 : M = 0
      · exfalso; rw [hM0, mul_zero] at hM; exact hH'_ne (by rw [← hψ2 H' hH'_top, hM, map_zero])
      · obtain ⟨d1, _, _, h1', _⟩ := isHomogeneous_of_mul_isHomogeneous hD0 hM0
          (hM ▸ isHomogeneous_aeval_tauUpPoly_n0c 2 hH'_hom)
        exact ⟨d1, h1'⟩
    obtain ⟨dD, hDd⟩ := hD_hom
    have hdD0 : dD = 0 := by
      by_contra hpos
      have h0 : (ψ2 D).coeff 0 = 0 := by
        have hψ_hom : (ψ2 D).IsHomogeneous dD := by
          dsimp only [ψ2]
          have hf_hom : ∀ u : Vertex 5,
              (∑ r' : Fin 15, C (η_r r' u) * X (v4Low r') : MvPolynomial (Vertex 4) K).IsHomogeneous 1 := fun u ↦ by
            refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r' _ ↦ ?_
            simpa using (MvPolynomial.isHomogeneous_C (Vertex 4) (η_r r' u)).mul
              (MvPolynomial.isHomogeneous_X K (v4Low r'))
          have h1 := MvPolynomial.IsHomogeneous.aeval hDd
            (fun u : Vertex 5 ↦ ∑ r' : Fin 15, C (η_r r' u) * X (v4Low r')) hf_hom
          simpa only [one_mul] using h1
        by_contra hne; have := isHomog_sum_eq_n0c hψ_hom hne; simp at this; omega
      have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
      rw [map_mul, map_one, eval_zero_eq_coeff_zero_n0c (ψ2 D), h0, zero_mul] at hev
      exact zero_ne_one hev
    have hD_C : D = C (D.coeff 0) := by
      ext s; rw [coeff_C]; by_cases hs : s = 0; · subst hs; simp
      rw [ite_eq_right (Ne.symm hs)]; by_contra hne
      have hsd := isHomog_sum_eq_n0c (hdD0 ▸ hDd) hne
      obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
      have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
      have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
    have hc0_ne : D.coeff 0 ≠ 0 := fun h0 ↦ by
      rw [hD_C, h0, map_zero, map_zero, zero_mul] at hW; exact zero_ne_one hW
    exact isUnit_iff_exists_inv.mpr ⟨C (D.coeff 0)⁻¹, by
      conv_lhs => arg 1; rw [hD_C]
      rw [← map_mul, mul_inv_cancel₀ hc0_ne, map_one]⟩
  have hL2_ne : aeval (tauUpPoly Q b 2) L' ≠ 0 := hL'_in 2 (by decide)
  have hdvd : aeval (tauUpPoly Q b 2) L' ∣ aeval (tauUpPoly Q b i) L' :=
    hrel2.symm.dvd_of_dvd_mul_left ⟨aeval (tauUpPoly Q b i) H', by rw [← hW_1234 i 2 hi (Or.inr (Or.inl rfl)), mul_comm]⟩
  obtain ⟨M, hM⟩ := hdvd
  have hM_hom : M.IsHomogeneous 0 := by
    by_cases hM0 : M = 0
    · rw [hM0]; exact MvPolynomial.isHomogeneous_zero _ _ 0
    · obtain ⟨d1, d2, hsum, h1', h2'⟩ := isHomogeneous_of_mul_isHomogeneous hL2_ne hM0
        (hM ▸ isHomogeneous_aeval_tauUpPoly_n0c i hL'_hom)
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hL2_ne
      have := isHomog_sum_eq_n0c h1' (mem_support_iff.mp hs)
      have := isHomog_sum_eq_n0c (isHomogeneous_aeval_tauUpPoly_n0c 2 hL'_hom) (mem_support_iff.mp hs)
      have hd2 : d2 = 0 := by omega
      rwa [hd2] at h2'
  set ci : K := M.coeff 0
  have hM_C : M = C ci := by
    ext s; rw [coeff_C]; by_cases hs : s = 0; · subst hs; simp [ci]
    rw [ite_eq_right (Ne.symm hs)]; by_contra hne
    have hsd := isHomog_sum_eq_n0c hM_hom hne
    obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
    have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
    have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
  refine ⟨ci, ?_, by rw [hM, hM_C, mul_comm]⟩
  have hcr := hW_1234 i 2 hi (Or.inr (Or.inl rfl))
  rw [hM, hM_C] at hcr; exact mul_right_cancel₀ hL2_ne (by linear_combination hcr)

set_option maxHeartbeats 1200000 in
/-- Opaque Mode 3 Branch (ii) of `false_of_sing_n0_case4`: `γH' = γL' = 0`, `βH' ≠ 0 ∨ βL' ≠ 0` → `False`. -/
private theorem n0_case4_mode3_branch_ii [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {g : Fin 4 → K} {l ε : K}
    {H' L' Dr : MvPolynomial (Vertex 4) K} {P_H P_L : MvPolynomial (Fin 10) K}
    {dH' dL' : ℕ} {αH βH' γH' αL βL' γL' : K}
    (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hclose_P1_234 :
      (∀ η : Vertex 5 → K, eval (lowEta η 3) Dr = eval (lowEta η 2) Dr) →
      (∀ η : Vertex 5 → K, eval (lowEta η 4) Dr = eval (lowEta η 3) Dr) → False)
    (hH'_emb : embLN0 l P_H = H') (hL'_emb : embLN0 l P_L = L')
    (hPH_ne : P_H ≠ 0) (hPL_ne : P_L ≠ 0)
    (hPH_012 : P_H.degreeOf 0 = 0 ∧ P_H.degreeOf 1 = 0 ∧ P_H.degreeOf 2 = 0)
    (hPL_012 : P_L.degreeOf 0 = 0 ∧ P_L.degreeOf 1 = 0 ∧ P_L.degreeOf 2 = 0)
    (hpd_012 : ∀ {F : MvPolynomial (Fin 10) K},
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) →
      ∀ k' : Fin 10, (pderiv k' F).degreeOf 0 = 0 ∧ (pderiv k' F).degreeOf 1 = 0 ∧ (pderiv k' F).degreeOf 2 = 0)
    (hemb_tau : ∀ (i : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → ∀ (F : MvPolynomial (Fin 10) K),
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) → ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) (embLN0 l F) = eval (A10Mat g i (zShiftLN0 l η)) F)
    (hPH_eq' : P_H = C αH * X 6 ^ dH' + C βH' * X 6 ^ (dH' - 1) * P1Poly g + C γH' * X 6 ^ (dH' - 2) * E2PolyN0 (g 1) ε)
    (hPL_eq' : P_L = C αL * X 6 ^ dL' + C βL' * X 6 ^ (dL' - 1) * P1Poly g + C γL' * X 6 ^ (dL' - 2) * E2PolyN0 (g 1) ε)
    (hRP_P : IsRelPrime P_H P_L)
    (hβH_zero : ¬(1 ≤ dH') → βH' = 0) (hβL_zero : ¬(1 ≤ dL') → βL' = 0)
    (hγH0 : γH' = 0) (hγL0 : γL' = 0) (hβ_nz : βH' ≠ 0 ∨ βL' ≠ 0)
    (hDr_234 : ∀ (i j : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → (j = 2 ∨ j = 3 ∨ j = 4) → ∀ η : Vertex 5 → K,
      ∑ q : Fin 4,
        (eval (tauUp Q b η j) L' * eval (tauUp Q b η i) (pderiv (lagW3 q) H') -
         eval (tauUp Q b η j) H' * eval (tauUp Q b η i) (pderiv (lagW3 q) L')) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (tauUp Q b η i) L' * eval (tauUp Q b η j) (pderiv (lagW3 q) H') -
         eval (tauUp Q b η i) H' * eval (tauUp Q b η j) (pderiv (lagW3 q) L')) *
        eval (lowEta η (j.succAbove q)) Dr)
    (hpderiv_embL : ∀ (q : Fin 4) (F : MvPolynomial (Fin 10) K),
      pderiv (lagW3 q) (embLN0 l F) = embLN0 l (pderiv ⟨q.1 + 6, by omega⟩ F))
    (hU_inv : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → ∀ η : Vertex 5 → K,
      A10Mat g i (zShiftLN0 l η) 6 = tauUp Q b η 2 (lagW3 0))
    (hP1_inv : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → ∀ η : Vertex 5 → K,
      eval (A10Mat g i (zShiftLN0 l η)) (P1Poly g) = eval (A10Mat g 2 (zShiftLN0 l η)) (P1Poly g))
    (hτ2_w6_ne : aeval (tauUpPoly Q b 2) (X (lagW3 0) : MvPolynomial (Vertex 4) K) ≠ 0)
    (hpderiv_q_form : ∀ (P : MvPolynomial (Fin 10) K) (dP : ℕ) (αP βP' γP' : K),
      P = C αP * X 6 ^ dP + C βP' * X 6 ^ (dP - 1) * P1Poly g + C γP' * X 6 ^ (dP - 2) * E2PolyN0 (g 1) ε →
      ∀ (q : Fin 4), q ≠ 0 →
        pderiv ⟨q.1 + 6, by omega⟩ P =
          C βP' * X 6 ^ (dP - 1) * C (g q) + C γP' * X 6 ^ (dP - 2) * pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))
    (hq0_cancel : ∀ (i j : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → (j = 2 ∨ j = 3 ∨ j = 4) → ∀ η : Vertex 5 → K,
      ((γH' = 0 ∧ γL' = 0) ∨ ∀ m : Fin 5, (m = 2 ∨ m = 3 ∨ m = 4) →
        eval (A10Mat g m (zShiftLN0 l η)) (E2PolyN0 (g 1) ε) = eval (A10Mat g 2 (zShiftLN0 l η)) (E2PolyN0 (g 1) ε)) →
      (eval (tauUp Q b η j) L' * eval (tauUp Q b η i) (pderiv (lagW3 0) H') -
       eval (tauUp Q b η j) H' * eval (tauUp Q b η i) (pderiv (lagW3 0) L')) *
      eval (lowEta η (i.succAbove 0)) Dr =
      (eval (tauUp Q b η i) L' * eval (tauUp Q b η j) (pderiv (lagW3 0) H') -
       eval (tauUp Q b η i) H' * eval (tauUp Q b η j) (pderiv (lagW3 0) L')) *
      eval (lowEta η (j.succAbove 0)) Dr) :
    False := by
  have hd_ge1 : 1 ≤ dH' + dL' := by
    rcases hβ_nz with h' | h'
    · have : 1 ≤ dH' := by by_contra hlt; exact h' (hβH_zero hlt)
      omega
    · have : 1 ≤ dL' := by by_contra hlt; exact h' (hβL_zero hlt)
      omega
  set c_P1 : K := αL * βH' - αH * βL'
  have hcP1_ne : c_P1 ≠ 0 := by
    intro h0
    rcases hβ_nz with hβH | hβL
    · have hdH1 : 1 ≤ dH' := by by_contra hlt; exact hβH (hβH_zero hlt)
      by_cases hβL0 : βL' = 0
      · have hαL0 : αL = 0 := (mul_eq_zero.mp (by dsimp only [c_P1] at h0; rw [hβL0, mul_zero, sub_zero] at h0; exact h0)).resolve_right hβH
        exact hPL_ne (by rw [hPL_eq', hαL0, hβL0, hγL0]; simp)
      · have hdL1 : 1 ≤ dL' := by by_contra hlt; exact hβL0 (hβL_zero hlt)
        set linP : MvPolynomial (Fin 10) K := C αH * X 6 + C βH' * P1Poly g
        have hlin_H : linP ∣ P_H := ⟨X 6 ^ (dH' - 1), by
          rw [hPH_eq', hγH0]; dsimp only [linP]
          have hp : X 6 * X 6 ^ (dH' - 1) = (X 6 : MvPolynomial (Fin 10) K) ^ dH' := by
            rw [← pow_succ', show dH' - 1 + 1 = dH' by omega]
          simp only [map_zero, zero_mul, add_zero]; linear_combination -C αH * hp⟩
        have hlin_L : linP ∣ P_L := ⟨C (βL' / βH') * X 6 ^ (dL' - 1), by
          rw [hPL_eq', hγL0]; dsimp only [linP]
          have hp : X 6 * X 6 ^ (dL' - 1) = (X 6 : MvPolynomial (Fin 10) K) ^ dL' := by
            rw [← pow_succ', show dL' - 1 + 1 = dL' by omega]
          have hαL_eq : C αL = (C (βL' / βH') : MvPolynomial (Fin 10) K) * C αH := by
            rw [← map_mul]; congr 1; dsimp only [c_P1] at h0; field_simp [hβH]; linear_combination h0
          have hβL_eq : C βL' = (C (βL' / βH') : MvPolynomial (Fin 10) K) * C βH' := by
            rw [← map_mul, div_mul_cancel₀ _ hβH]
          simp only [map_zero, zero_mul, add_zero]
          rw [hαL_eq, hβL_eq]
          linear_combination -(C (βL' / βH') * C αH) * hp⟩
        obtain ⟨W, hW⟩ := (hRP_P hlin_H hlin_L).exists_right_inv
        have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hW
        simp [linP, P1Poly] at hev
    · have hdL1 : 1 ≤ dL' := by by_contra hlt; exact hβL (hβL_zero hlt)
      by_cases hβH0 : βH' = 0
      · have hαH0 : αH = 0 := (mul_eq_zero.mp (by dsimp only [c_P1] at h0; rw [hβH0, mul_zero, zero_sub, neg_eq_zero] at h0; exact h0)).resolve_right hβL
        exact hPH_ne (by rw [hPH_eq', hαH0, hβH0, hγH0]; simp)
      · have hdH1 : 1 ≤ dH' := by by_contra hlt; exact hβH0 (hβH_zero hlt)
        set linP : MvPolynomial (Fin 10) K := C αL * X 6 + C βL' * P1Poly g
        have hlin_L : linP ∣ P_L := ⟨X 6 ^ (dL' - 1), by
          rw [hPL_eq', hγL0]; dsimp only [linP]
          have hp : X 6 * X 6 ^ (dL' - 1) = (X 6 : MvPolynomial (Fin 10) K) ^ dL' := by
            rw [← pow_succ', show dL' - 1 + 1 = dL' by omega]
          simp only [map_zero, zero_mul, add_zero]; linear_combination -C αL * hp⟩
        have hlin_H : linP ∣ P_H := ⟨C (βH' / βL') * X 6 ^ (dH' - 1), by
          rw [hPH_eq', hγH0]; dsimp only [linP]
          have hp : X 6 * X 6 ^ (dH' - 1) = (X 6 : MvPolynomial (Fin 10) K) ^ dH' := by
            rw [← pow_succ', show dH' - 1 + 1 = dH' by omega]
          have hαH_eq : C αH = (C (βH' / βL') : MvPolynomial (Fin 10) K) * C αL := by
            rw [← map_mul]; congr 1; dsimp only [c_P1] at h0; field_simp [hβL]; linear_combination -h0
          have hβH_eq : C βH' = (C (βH' / βL') : MvPolynomial (Fin 10) K) * C βL' := by
            rw [← map_mul, div_mul_cancel₀ _ hβL]
          simp only [map_zero, zero_mul, add_zero]
          rw [hαH_eq, hβH_eq]
          linear_combination -(C (βH' / βL') * C αL) * hp⟩
        obtain ⟨W, hW⟩ := (hRP_P hlin_H hlin_L).exists_right_inv
        have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hW
        simp [linP, P1Poly] at hev
  have hW_P1 (i j : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) (η : Vertex 5 → K)
      (q : Fin 4) (hq : q ≠ 0) :
      eval (tauUp Q b η j) L' * eval (tauUp Q b η i) (pderiv (lagW3 q) H') -
      eval (tauUp Q b η j) H' * eval (tauUp Q b η i) (pderiv (lagW3 q) L') =
      c_P1 * tauUp Q b η 2 (lagW3 0) ^ (dH' + dL' - 1) * g q := by
    rw [← hH'_emb, ← hL'_emb, hpderiv_embL q P_H, hpderiv_embL q P_L,
      hemb_tau j (Or.inr hj) P_L hPL_012, hemb_tau j (Or.inr hj) P_H hPH_012,
      hemb_tau i (Or.inr hi) _ (hpd_012 hPH_012 _),
      hemb_tau i (Or.inr hi) _ (hpd_012 hPL_012 _),
      hpderiv_q_form P_H dH' αH βH' γH' hPH_eq' q hq,
      hpderiv_q_form P_L dL' αL βL' γL' hPL_eq' q hq, hPH_eq', hPL_eq', hγH0, hγL0]
    simp only [map_add, map_mul, map_pow, map_zero, eval_C, eval_X, zero_mul, add_zero,
      hU_inv i hi, hU_inv j hj, hP1_inv i hi, hP1_inv j hj]
    set Uv := tauUp Q b η 2 (lagW3 0)
    have hpow1 : βH' * (Uv ^ dL' * Uv ^ (dH' - 1)) = βH' * Uv ^ (dH' + dL' - 1) := by
      by_cases h1 : 1 ≤ dH'
      · rw [← pow_add, show dL' + (dH' - 1) = dH' + dL' - 1 by omega]
      · rw [hβH_zero h1, zero_mul, zero_mul]
    have hpow2 : βL' * (Uv ^ dH' * Uv ^ (dL' - 1)) = βL' * Uv ^ (dH' + dL' - 1) := by
      by_cases h1 : 1 ≤ dL'
      · rw [← pow_add, show dH' + (dL' - 1) = dH' + dL' - 1 by omega]
      · rw [hβL_zero h1, zero_mul, zero_mul]
    have hpow3 : βH' * βL' * (Uv ^ (dL' - 1) * Uv ^ (dH' - 1)) - βL' * βH' * (Uv ^ (dH' - 1) * Uv ^ (dL' - 1)) = 0 := by ring
    dsimp only [c_P1]; linear_combination αL * g q * hpow1 - αH * g q * hpow2
  have hF_nz : C c_P1 * aeval (tauUpPoly Q b 2) (X (lagW3 0)) ^ (dH' + dL' - 1) ≠ 0 :=
    mul_ne_zero (mt C_eq_zero.mp hcP1_ne) (pow_ne_zero _ hτ2_w6_ne)
  refine hclose_P1_234 (fun η ↦ ?_) (fun η ↦ ?_)
  · have hpoly : (C c_P1 * aeval (tauUpPoly Q b 2) (X (lagW3 0) : MvPolynomial (Vertex 4) K) ^ (dH' + dL' - 1) : MvPolynomial (Vertex 5) K) *
        (aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (3 : Fin 5) false v)) Dr -
         aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (2 : Fin 5) false v)) Dr) = 0 := by
      refine MvPolynomial.funext fun η' ↦ ?_
      simp only [map_mul, map_sub, map_pow, map_zero, eval_C, eval_aeval_n0c]
      have hτ : (fun v ↦ eval η' (tauUpPoly Q b 2 v)) = tauUp Q b η' 2 := funext fun v ↦ eval_tauUpPoly Q b η' 2 v
      have hD (m' : Fin 5) : eval (fun v ↦ eval η' (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
          eval (lowEta η' m') Dr := by refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
      rw [hτ, eval_X, hD 3, hD 2]
      have hid := hDr_234 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) η'
      have hq0 := hq0_cancel 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) η' (Or.inl ⟨hγH0, hγL0⟩)
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      simp only [hW_P1 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) η' 1 (by decide),
        hW_P1 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) η' 2 (by decide),
        hW_P1 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) η' 3 (by decide),
        hW_P1 3 2 (Or.inr (Or.inl rfl)) (Or.inl rfl) η' 1 (by decide),
        hW_P1 3 2 (Or.inr (Or.inl rfl)) (Or.inl rfl) η' 2 (by decide),
        hW_P1 3 2 (Or.inr (Or.inl rfl)) (Or.inl rfl) η' 3 (by decide),
        show (2 : Fin 5).succAbove 1 = 1 by decide, show (2 : Fin 5).succAbove 2 = 3 by decide,
        show (2 : Fin 5).succAbove 3 = 4 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide] at hid
      exact (mul_eq_zero.mp (by linear_combination hid - hq0 : g 2 * _ = 0)).resolve_left hg2
    have hd0 := (mul_eq_zero.mp hpoly).resolve_left hF_nz
    have hev := congrArg (MvPolynomial.eval η) hd0; simp only [map_sub, map_zero, eval_aeval_n0c] at hev
    have hD (m' : Fin 5) : eval (fun v ↦ eval η (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
        eval (lowEta η m') Dr := by refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
    rw [hD 3, hD 2] at hev; exact sub_eq_zero.mp hev
  · have hpoly : (C c_P1 * aeval (tauUpPoly Q b 2) (X (lagW3 0) : MvPolynomial (Vertex 4) K) ^ (dH' + dL' - 1) : MvPolynomial (Vertex 5) K) *
        (aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (4 : Fin 5) false v)) Dr -
         aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (3 : Fin 5) false v)) Dr) = 0 := by
      refine MvPolynomial.funext fun η' ↦ ?_
      simp only [map_mul, map_sub, map_pow, map_zero, eval_C, eval_aeval_n0c]
      have hτ : (fun v ↦ eval η' (tauUpPoly Q b 2 v)) = tauUp Q b η' 2 := funext fun v ↦ eval_tauUpPoly Q b η' 2 v
      have hD (m' : Fin 5) : eval (fun v ↦ eval η' (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
          eval (lowEta η' m') Dr := by refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
      rw [hτ, eval_X, hD 4, hD 3]
      have hid := hDr_234 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) η'
      have hq0 := hq0_cancel 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) η' (Or.inl ⟨hγH0, hγL0⟩)
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid
      simp only [hW_P1 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) η' 1 (by decide),
        hW_P1 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) η' 2 (by decide),
        hW_P1 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) η' 3 (by decide),
        hW_P1 4 3 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) η' 1 (by decide),
        hW_P1 4 3 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) η' 2 (by decide),
        hW_P1 4 3 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) η' 3 (by decide),
        show (3 : Fin 5).succAbove 1 = 1 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
        show (3 : Fin 5).succAbove 3 = 4 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
        show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide] at hid
      exact (mul_eq_zero.mp (by linear_combination hid - hq0 : g 3 * _ = 0)).resolve_left hg3
    have hd0 := (mul_eq_zero.mp hpoly).resolve_left hF_nz
    have hev := congrArg (MvPolynomial.eval η) hd0; simp only [map_sub, map_zero, eval_aeval_n0c] at hev
    have hD (m' : Fin 5) : eval (fun v ↦ eval η (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
        eval (lowEta η m') Dr := by refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
    rw [hD 4, hD 3] at hev; exact sub_eq_zero.mp hev

/-- On faces `2, 3, 4`, `P1Poly g` (with `g 0 = 0`) does not see coordinates `1, 2, 3` of the
`A10Mat` argument, so the unshifted vector of `false_of_dr_E2_U_combo_234_n0c` and `zShiftLN0` agree. -/
private theorem eval_A10_P1_zShift_n0c {g : Fin 4 → K} (hg0 : g 0 = 0) (l : K) (η : Vertex 5 → K)
    (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
    eval (A10Mat g i ![η (edgeV 0), η (edgeV 1), η (edgeV 2), η (edgeV 3),
        η (edgeV 4) + l * η (v5Init 15), η (edgeV 5) + l * η (v5Init 14), η (edgeV 6) + l * η (v5Init 13),
        η (edgeV 7) + l * η (v5Init 12), η (edgeV 8) + l * η (v5Init 11), η (edgeV 9) + l * η (v5Init 10)]) (P1Poly g) =
      eval (A10Mat g i (zShiftLN0 l η)) (P1Poly g) := by
  rw [eval_P1Poly_eq, eval_P1Poly_eq]
  rcases hi with rfl | rfl | rfl <;> simp [A10Mat, zShiftLN0, hg0]

private theorem eval_A10_E2_zShift_n0c {g : Fin 4 → K} (hg0 : g 0 = 0) (g1 ε l : K) (η : Vertex 5 → K)
    (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
    eval (A10Mat g i ![η (edgeV 0), η (edgeV 1), η (edgeV 2), η (edgeV 3),
        η (edgeV 4) + l * η (v5Init 15), η (edgeV 5) + l * η (v5Init 14), η (edgeV 6) + l * η (v5Init 13),
        η (edgeV 7) + l * η (v5Init 12), η (edgeV 8) + l * η (v5Init 11), η (edgeV 9) + l * η (v5Init 10)]) (E2PolyN0 g1 ε) =
      eval (A10Mat g i (zShiftLN0 l η)) (E2PolyN0 g1 ε) := by
  rcases hi with rfl | rfl | rfl <;> simp [E2PolyN0, A10Mat, zShiftLN0, hg0]

private theorem eval_A10_dE2_zShift_n0c (g : Fin 4 → K) (g1 ε l : K) (η : Vertex 5 → K)
    (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (q : Fin 4) :
    eval (A10Mat g i ![η (edgeV 0), η (edgeV 1), η (edgeV 2), η (edgeV 3),
        η (edgeV 4) + l * η (v5Init 15), η (edgeV 5) + l * η (v5Init 14), η (edgeV 6) + l * η (v5Init 13),
        η (edgeV 7) + l * η (v5Init 12), η (edgeV 8) + l * η (v5Init 11), η (edgeV 9) + l * η (v5Init 10)]) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) =
      eval (A10Mat g i (zShiftLN0 l η)) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 g1 ε)) := by
  rw [pderiv_w3_E2PolyN0_n0c, pderiv_w3_E2PolyN0_n0c]
  rcases hi with rfl | rfl | rfl <;> fin_cases q <;> simp [A10Mat, zShiftLN0]

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- Opaque Mode 3 Branch (iii) of `false_of_sing_n0_case4`: `γH' ≠ 0 ∨ γL' ≠ 0` → `False`. -/
private theorem n0_case4_mode3_branch_iii [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K} {l ε : K}
    {H' L' Dr : MvPolynomial (Vertex 4) K} {P_H P_L : MvPolynomial (Fin 10) K}
    {dH' dL' : ℕ} {αH βH' γH' αL βL' γL' : K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0)
    (ha0 : a 0 = l * g 1) (ha1 : a 1 = l * g 2) (ha2 : a 2 = l * g 3)
    (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_diag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (hH'_emb : embLN0 l P_H = H') (hL'_emb : embLN0 l P_L = L')
    (hPH_ne : P_H ≠ 0) (hPL_ne : P_L ≠ 0)
    (hPH_012 : P_H.degreeOf 0 = 0 ∧ P_H.degreeOf 1 = 0 ∧ P_H.degreeOf 2 = 0)
    (hPL_012 : P_L.degreeOf 0 = 0 ∧ P_L.degreeOf 1 = 0 ∧ P_L.degreeOf 2 = 0)
    (hpd_012 : ∀ {F : MvPolynomial (Fin 10) K},
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) →
      ∀ k' : Fin 10, (pderiv k' F).degreeOf 0 = 0 ∧ (pderiv k' F).degreeOf 1 = 0 ∧ (pderiv k' F).degreeOf 2 = 0)
    (hemb_tau : ∀ (i : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → ∀ (F : MvPolynomial (Fin 10) K),
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) → ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) (embLN0 l F) = eval (A10Mat g i (zShiftLN0 l η)) F)
    (hPH_eq' : P_H = C αH * X 6 ^ dH' + C βH' * X 6 ^ (dH' - 1) * P1Poly g + C γH' * X 6 ^ (dH' - 2) * E2PolyN0 (g 1) ε)
    (hPL_eq' : P_L = C αL * X 6 ^ dL' + C βL' * X 6 ^ (dL' - 1) * P1Poly g + C γL' * X 6 ^ (dL' - 2) * E2PolyN0 (g 1) ε)
    (hRP_P : IsRelPrime P_H P_L)
    (hβH_zero : ¬(1 ≤ dH') → βH' = 0) (hγH_zero : ¬(2 ≤ dH') → γH' = 0)
    (hβL_zero : ¬(1 ≤ dL') → βL' = 0) (hγL_zero : ¬(2 ≤ dL') → γL' = 0)
    (hγH_cond : γH' ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1)
    (hγL_cond : γL' ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1)
    (hγ_nz : γH' ≠ 0 ∨ γL' ≠ 0)
    (hDr_234 : ∀ (i j : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → (j = 2 ∨ j = 3 ∨ j = 4) → ∀ η : Vertex 5 → K,
      ∑ q : Fin 4,
        (eval (tauUp Q b η j) L' * eval (tauUp Q b η i) (pderiv (lagW3 q) H') -
         eval (tauUp Q b η j) H' * eval (tauUp Q b η i) (pderiv (lagW3 q) L')) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (tauUp Q b η i) L' * eval (tauUp Q b η j) (pderiv (lagW3 q) H') -
         eval (tauUp Q b η i) H' * eval (tauUp Q b η j) (pderiv (lagW3 q) L')) *
        eval (lowEta η (j.succAbove q)) Dr)
    (hpderiv_embL : ∀ (q : Fin 4) (F : MvPolynomial (Fin 10) K),
      pderiv (lagW3 q) (embLN0 l F) = embLN0 l (pderiv ⟨q.1 + 6, by omega⟩ F))
    (hU_inv : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → ∀ η : Vertex 5 → K,
      A10Mat g i (zShiftLN0 l η) 6 = tauUp Q b η 2 (lagW3 0))
    (hτ2_w6_ne : aeval (tauUpPoly Q b 2) (X (lagW3 0) : MvPolynomial (Vertex 4) K) ≠ 0)
    (hpderiv_q_form : ∀ (P : MvPolynomial (Fin 10) K) (dP : ℕ) (αP βP' γP' : K),
      P = C αP * X 6 ^ dP + C βP' * X 6 ^ (dP - 1) * P1Poly g + C γP' * X 6 ^ (dP - 2) * E2PolyN0 (g 1) ε →
      ∀ (q : Fin 4), q ≠ 0 →
        pderiv ⟨q.1 + 6, by omega⟩ P =
          C βP' * X 6 ^ (dP - 1) * C (g q) + C γP' * X 6 ^ (dP - 2) * pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))
    (hq0_cancel : ∀ (i j : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → (j = 2 ∨ j = 3 ∨ j = 4) → ∀ η : Vertex 5 → K,
      ((γH' = 0 ∧ γL' = 0) ∨ ∀ m : Fin 5, (m = 2 ∨ m = 3 ∨ m = 4) →
        eval (A10Mat g m (zShiftLN0 l η)) (E2PolyN0 (g 1) ε) = eval (A10Mat g 2 (zShiftLN0 l η)) (E2PolyN0 (g 1) ε)) →
      (eval (tauUp Q b η j) L' * eval (tauUp Q b η i) (pderiv (lagW3 0) H') -
       eval (tauUp Q b η j) H' * eval (tauUp Q b η i) (pderiv (lagW3 0) L')) *
      eval (lowEta η (i.succAbove 0)) Dr =
      (eval (tauUp Q b η i) L' * eval (tauUp Q b η j) (pderiv (lagW3 0) H') -
       eval (tauUp Q b η i) H' * eval (tauUp Q b η j) (pderiv (lagW3 0) L')) *
      eval (lowEta η (j.succAbove 0)) Dr)
    (hP1_012 : (P1Poly g).degreeOf 0 = 0 ∧ (P1Poly g).degreeOf 1 = 0 ∧ (P1Poly g).degreeOf 2 = 0)
    (hE2_012 : (E2PolyN0 (g 1) ε).degreeOf 0 = 0 ∧ (E2PolyN0 (g 1) ε).degreeOf 1 = 0 ∧
      (E2PolyN0 (g 1) ε).degreeOf 2 = 0) :
    False := by
  obtain ⟨hε_pm, hg2_eq, hg3_eq⟩ : (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1 := by
    rcases hγ_nz with h' | h'
    · exact hγH_cond h'
    · exact hγL_cond h'
  have hE2_inv (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (η : Vertex 5 → K) :
      eval (A10Mat g m ((zShiftLN0 l) η)) (E2PolyN0 (g 1) ε) = eval (A10Mat g 2 ((zShiftLN0 l) η)) (E2PolyN0 (g 1) ε) := by
    rw [eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε_pm,
      eval_E2PolyN0_A10Mat hg0 rfl hg2_eq hg3_eq hε_pm]
  set c_P1 : K := αL * βH' - αH * βL'
  set c_E2 : K := αL * γH' - αH * γL'
  set c_PE : K := βL' * γH' - βH' * γL'
  have hc_nz : c_E2 ≠ 0 ∨ c_PE ≠ 0 := by
    by_contra hnot; push Not at hnot; obtain ⟨hE0, hPE0⟩ := hnot
    rcases hγ_nz with hγH | hγL
    · have hdH2 : 2 ≤ dH' := by by_contra hlt; exact hγH (hγH_zero hlt)
      by_cases hγL0 : γL' = 0
      · have hαL0 : αL = 0 := (mul_eq_zero.mp (by dsimp only [c_E2] at hE0; rw [hγL0, mul_zero, sub_zero] at hE0; exact hE0)).resolve_right hγH
        have hβL0 : βL' = 0 := (mul_eq_zero.mp (by dsimp only [c_PE] at hPE0; rw [hγL0, mul_zero, sub_zero] at hPE0; exact hPE0)).resolve_right hγH
        exact hPL_ne (by rw [hPL_eq', hαL0, hβL0, hγL0]; simp)
      · have hdL2 : 2 ≤ dL' := by by_contra hlt; exact hγL0 (hγL_zero hlt)
        set quadP : MvPolynomial (Fin 10) K := C αH * X 6 ^ 2 + C βH' * X 6 * P1Poly g + C γH' * E2PolyN0 (g 1) ε
        have hqH : quadP ∣ P_H := ⟨X 6 ^ (dH' - 2), by
          rw [hPH_eq']; dsimp only [quadP]
          have hp2 : X 6 ^ 2 * X 6 ^ (dH' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ dH' := by
            rw [← pow_add, show 2 + (dH' - 2) = dH' by omega]
          have hp1 : X 6 * X 6 ^ (dH' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ (dH' - 1) := by
            rw [← pow_succ', show dH' - 2 + 1 = dH' - 1 by omega]
          linear_combination -C αH * hp2 - C βH' * P1Poly g * hp1⟩
        have hqL : quadP ∣ P_L := ⟨C (γL' / γH') * X 6 ^ (dL' - 2), by
          rw [hPL_eq']; dsimp only [quadP]
          have hp2 : X 6 ^ 2 * X 6 ^ (dL' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ dL' := by
            rw [← pow_add, show 2 + (dL' - 2) = dL' by omega]
          have hp1 : X 6 * X 6 ^ (dL' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ (dL' - 1) := by
            rw [← pow_succ', show dL' - 2 + 1 = dL' - 1 by omega]
          have hαL_eq : C αL = (C (γL' / γH') : MvPolynomial (Fin 10) K) * C αH := by
            rw [← map_mul]; congr 1; dsimp only [c_E2] at hE0; field_simp [hγH]; linear_combination hE0
          have hβL_eq : C βL' = (C (γL' / γH') : MvPolynomial (Fin 10) K) * C βH' := by
            rw [← map_mul]; congr 1; dsimp only [c_PE] at hPE0; field_simp [hγH]; linear_combination hPE0
          have hγL_eq : C γL' = (C (γL' / γH') : MvPolynomial (Fin 10) K) * C γH' := by
            rw [← map_mul, div_mul_cancel₀ _ hγH]
          rw [hαL_eq, hβL_eq, hγL_eq]
          linear_combination -(C (γL' / γH') * C αH) * hp2 - (C (γL' / γH') * C βH' * P1Poly g) * hp1⟩
        obtain ⟨W, hW⟩ := (hRP_P hqH hqL).exists_right_inv
        have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hW
        simp [quadP, P1Poly, E2PolyN0] at hev
    · have hdL2 : 2 ≤ dL' := by by_contra hlt; exact hγL (hγL_zero hlt)
      by_cases hγH0 : γH' = 0
      · have hαH0 : αH = 0 := (mul_eq_zero.mp (by dsimp only [c_E2] at hE0; rw [hγH0, mul_zero, zero_sub, neg_eq_zero] at hE0; exact hE0)).resolve_right hγL
        have hβH0 : βH' = 0 := (mul_eq_zero.mp (by dsimp only [c_PE] at hPE0; rw [hγH0, mul_zero, zero_sub, neg_eq_zero] at hPE0; exact hPE0)).resolve_right hγL
        exact hPH_ne (by rw [hPH_eq', hαH0, hβH0, hγH0]; simp)
      · have hdH2 : 2 ≤ dH' := by by_contra hlt; exact hγH0 (hγH_zero hlt)
        set quadP : MvPolynomial (Fin 10) K := C αL * X 6 ^ 2 + C βL' * X 6 * P1Poly g + C γL' * E2PolyN0 (g 1) ε
        have hqL : quadP ∣ P_L := ⟨X 6 ^ (dL' - 2), by
          rw [hPL_eq']; dsimp only [quadP]
          have hp2 : X 6 ^ 2 * X 6 ^ (dL' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ dL' := by
            rw [← pow_add, show 2 + (dL' - 2) = dL' by omega]
          have hp1 : X 6 * X 6 ^ (dL' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ (dL' - 1) := by
            rw [← pow_succ', show dL' - 2 + 1 = dL' - 1 by omega]
          linear_combination -C αL * hp2 - C βL' * P1Poly g * hp1⟩
        have hqH : quadP ∣ P_H := ⟨C (γH' / γL') * X 6 ^ (dH' - 2), by
          rw [hPH_eq']; dsimp only [quadP]
          have hp2 : X 6 ^ 2 * X 6 ^ (dH' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ dH' := by
            rw [← pow_add, show 2 + (dH' - 2) = dH' by omega]
          have hp1 : X 6 * X 6 ^ (dH' - 2) = (X 6 : MvPolynomial (Fin 10) K) ^ (dH' - 1) := by
            rw [← pow_succ', show dH' - 2 + 1 = dH' - 1 by omega]
          have hαH_eq : C αH = (C (γH' / γL') : MvPolynomial (Fin 10) K) * C αL := by
            rw [← map_mul]; congr 1; dsimp only [c_E2] at hE0; field_simp [hγL]; linear_combination -hE0
          have hβH_eq : C βH' = (C (γH' / γL') : MvPolynomial (Fin 10) K) * C βL' := by
            rw [← map_mul]; congr 1; dsimp only [c_PE] at hPE0; field_simp [hγL]; linear_combination -hPE0
          have hγH_eq : C γH' = (C (γH' / γL') : MvPolynomial (Fin 10) K) * C γL' := by
            rw [← map_mul, div_mul_cancel₀ _ hγL]
          rw [hαH_eq, hβH_eq, hγH_eq]
          linear_combination -(C (γH' / γL') * C αL) * hp2 - (C (γH' / γL') * C βL' * P1Poly g) * hp1⟩
        obtain ⟨W, hW⟩ := (hRP_P hqH hqL).exists_right_inv
        have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hW
        simp [quadP, P1Poly, E2PolyN0] at hev
  -- Feed into `false_of_dr_E2_U_combo_234_n0c` after canceling `U^(dH' + dL' - 3)` (or `dH' + dL' - 2`)!
  refine false_of_dr_E2_U_combo_234_n0c hg0 hg1 hε_pm hg2_eq hg3_eq ha0 ha1 ha2 ha3 ha4 ha5 hW23
    hDr_ne hDr_bot hDr_top hDr_diag c_P1 c_E2 c_PE hc_nz fun i j hij η ↦ ?_
  have hhi : i = 2 ∨ i = 3 ∨ i = 4 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hhj : j = 2 ∨ j = 3 ∨ j = 4 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  -- Express the target difference as a polynomial `Dpoly : MvPolynomial (Vertex 5) K` and cancel `U^exp`!
  let Upoly : MvPolynomial (Vertex 5) K := aeval (tauUpPoly Q b 2) (X (lagW3 0) : MvPolynomial (Vertex 4) K)
  let Dpoly : MvPolynomial (Vertex 5) K :=
    (∑ q : Fin 4,
      (if c_PE ≠ 0 then
        C c_P1 * Upoly ^ 2 * C (g q) +
        C c_E2 * Upoly * aeval (tauUpPoly Q b i) ((embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) +
        C c_PE * (aeval (tauUpPoly Q b j) ((embLN0 l) (P1Poly g)) *
            aeval (tauUpPoly Q b i) ((embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) -
          aeval (tauUpPoly Q b j) ((embLN0 l) (E2PolyN0 (g 1) ε)) * C (g q))
       else
        C c_P1 * Upoly * C (g q) +
        C c_E2 * aeval (tauUpPoly Q b i) ((embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)))) *
      aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (i.succAbove q) false v)) Dr) -
    (∑ q : Fin 4,
      (if c_PE ≠ 0 then
        C c_P1 * Upoly ^ 2 * C (g q) +
        C c_E2 * Upoly * aeval (tauUpPoly Q b j) ((embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) +
        C c_PE * (aeval (tauUpPoly Q b i) ((embLN0 l) (P1Poly g)) *
            aeval (tauUpPoly Q b j) ((embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) -
          aeval (tauUpPoly Q b i) ((embLN0 l) (E2PolyN0 (g 1) ε)) * C (g q))
       else
        C c_P1 * Upoly * C (g q) +
        C c_E2 * aeval (tauUpPoly Q b j) ((embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)))) *
      aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (j.succAbove q) false v)) Dr)
  have hev_D (η' : Vertex 5 → K) : eval η' Dpoly =
      (∑ q : Fin 4,
        (if c_PE ≠ 0 then
          c_P1 * tauUp Q b η' 2 (lagW3 0) ^ 2 * g q +
          c_E2 * tauUp Q b η' 2 (lagW3 0) * eval (A10Mat g i ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) +
          c_PE * (eval (A10Mat g j ((zShiftLN0 l) η')) (P1Poly g) * eval (A10Mat g i ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g j ((zShiftLN0 l) η')) (E2PolyN0 (g 1) ε) * g q)
         else
          c_P1 * tauUp Q b η' 2 (lagW3 0) * g q +
          c_E2 * eval (A10Mat g i ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) *
        eval (lowEta η' (i.succAbove q)) Dr) -
      (∑ q : Fin 4,
        (if c_PE ≠ 0 then
          c_P1 * tauUp Q b η' 2 (lagW3 0) ^ 2 * g q +
          c_E2 * tauUp Q b η' 2 (lagW3 0) * eval (A10Mat g j ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) +
          c_PE * (eval (A10Mat g i ((zShiftLN0 l) η')) (P1Poly g) * eval (A10Mat g j ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
            eval (A10Mat g i ((zShiftLN0 l) η')) (E2PolyN0 (g 1) ε) * g q)
         else
          c_P1 * tauUp Q b η' 2 (lagW3 0) * g q +
          c_E2 * eval (A10Mat g j ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) *
        eval (lowEta η' (j.succAbove q)) Dr) := by
    dsimp only [Dpoly, Upoly]; simp only [map_sub, map_sum, map_mul, eval_aeval_n0c]
    have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
      funext fun v ↦ eval_tauUpPoly Q b η' m' v
    have hDr_m (m' : Fin 5) :
        eval (fun v : Vertex 4 ↦ eval η' (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
          eval (lowEta η' m') Dr := by
      refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
    have hpd0 (q : Fin 4) := hpd_012 hE2_012 ⟨q.1 + 6, by omega⟩
    congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ ?_ <;>
      (rw [hDr_m]; congr 1; split_ifs <;>
        simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_aeval_n0c, hτ, eval_X,
          hemb_tau i (Or.inr hhi) _ (hpd0 q), hemb_tau j (Or.inr hhj) _ (hpd0 q),
          hemb_tau i (Or.inr hhi) _ hP1_012, hemb_tau j (Or.inr hhj) _ hP1_012,
          hemb_tau i (Or.inr hhi) _ hE2_012, hemb_tau j (Or.inr hhj) _ hE2_012])
  let expU : ℕ := if c_PE ≠ 0 then dH' + dL' - 3 else dH' + dL' - 2
  have hev : eval η Dpoly = 0 :=
    eval_eq_zero_of_poly_pow_mul_zero_n0c Upoly Dpoly expU hτ2_w6_ne (fun η' ↦ by
      rw [hev_D η']
      have hU_ev : eval η' Upoly = tauUp Q b η' 2 (lagW3 0) := by
        dsimp only [Upoly]; rw [eval_aeval_n0c]
        have hτ : (fun v ↦ eval η' (tauUpPoly Q b 2 v)) = tauUp Q b η' 2 := funext fun v ↦ eval_tauUpPoly Q b η' 2 v
        rw [hτ, eval_X]
      rw [hU_ev]
      have hid := hDr_234 i j hhi hhj η'
      have hq0 := hq0_cancel i j hhi hhj η' (Or.inr fun m hm ↦ hE2_inv m hm η')
      set Uv := tauUp Q b η' 2 (lagW3 0)
      have hW_E2 (i₁ i₂ : Fin 5) (hi₁ : i₁ = 2 ∨ i₁ = 3 ∨ i₁ = 4) (hi₂ : i₂ = 2 ∨ i₂ = 3 ∨ i₂ = 4)
          (q : Fin 4) (hq : q ≠ 0) :
          eval (tauUp Q b η' i₂) L' * eval (tauUp Q b η' i₁) (pderiv (lagW3 q) H') -
          eval (tauUp Q b η' i₂) H' * eval (tauUp Q b η' i₁) (pderiv (lagW3 q) L') =
          Uv ^ expU * (if c_PE ≠ 0 then
            c_P1 * Uv ^ 2 * g q +
            c_E2 * Uv * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) +
            c_PE * (eval (A10Mat g i₂ ((zShiftLN0 l) η')) (P1Poly g) * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
              eval (A10Mat g i₂ ((zShiftLN0 l) η')) (E2PolyN0 (g 1) ε) * g q)
           else
            c_P1 * Uv * g q +
            c_E2 * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε))) := by
        rw [← hH'_emb, ← hL'_emb, hpderiv_embL q P_H, hpderiv_embL q P_L,
          hemb_tau i₂ (Or.inr hi₂) P_L hPL_012, hemb_tau i₂ (Or.inr hi₂) P_H hPH_012,
          hemb_tau i₁ (Or.inr hi₁) _ (hpd_012 hPH_012 _),
          hemb_tau i₁ (Or.inr hi₁) _ (hpd_012 hPL_012 _),
          hpderiv_q_form P_H dH' αH βH' γH' hPH_eq' q hq,
          hpderiv_q_form P_L dL' αL βL' γL' hPL_eq' q hq, hPH_eq', hPL_eq']
        simp only [map_add, map_mul, map_pow, eval_C, eval_X, hU_inv i₁ hi₁, hU_inv i₂ hi₂]
        by_cases hcPE : c_PE ≠ 0
        · have hd3 : 3 ≤ dH' + dL' := by
            have h1 : (βL' ≠ 0 ∧ γH' ≠ 0) ∨ (βH' ≠ 0 ∧ γL' ≠ 0) := by
              by_contra hnot; push Not at hnot
              apply hcPE; dsimp only [c_PE]
              by_cases hβL : βL' = 0
              · rw [hβL, zero_mul, zero_sub, neg_eq_zero]
                by_cases hβH : βH' = 0; · rw [hβH, zero_mul]
                · rw [hnot.2 hβH, mul_zero]
              · rw [hnot.1 hβL, mul_zero, zero_sub, neg_eq_zero]
                by_cases hβH : βH' = 0; · rw [hβH, zero_mul]
                · rw [hnot.2 hβH, mul_zero]
            rcases h1 with ⟨hβL, hγH⟩ | ⟨hβH, hγL⟩
            · have : 1 ≤ dL' := by by_contra h; exact hβL (hβL_zero h)
              have : 2 ≤ dH' := by by_contra h; exact hγH (hγH_zero h)
              omega
            · have : 1 ≤ dH' := by by_contra h; exact hβH (hβH_zero h)
              have : 2 ≤ dL' := by by_contra h; exact hγL (hγL_zero h)
              omega
          have hexp : expU = dH' + dL' - 3 := by simp only [expU, if_pos hcPE]
          rw [ite_eq_left hcPE, hexp]
          have hp_bH : βH' * (Uv ^ dL' * Uv ^ (dH' - 1)) = βH' * (Uv ^ (dH' + dL' - 3) * Uv ^ 2) := by
            by_cases h1 : 1 ≤ dH'
            · rw [← pow_add, ← pow_add, show dL' + (dH' - 1) = dH' + dL' - 3 + 2 by omega]
            · have : βH' = 0 := hβH_zero h1
              rw [this, zero_mul, zero_mul]
          have hp_bL : βL' * (Uv ^ dH' * Uv ^ (dL' - 1)) = βL' * (Uv ^ (dH' + dL' - 3) * Uv ^ 2) := by
            by_cases h1 : 1 ≤ dL'
            · rw [← pow_add, ← pow_add, show dH' + (dL' - 1) = dH' + dL' - 3 + 2 by omega]
            · have : βL' = 0 := hβL_zero h1
              rw [this, zero_mul, zero_mul]
          have hp_gH : γH' * (Uv ^ dL' * Uv ^ (dH' - 2)) = γH' * (Uv ^ (dH' + dL' - 3) * Uv) := by
            by_cases h2 : 2 ≤ dH'
            · rw [← pow_add, ← pow_succ, show dL' + (dH' - 2) = dH' + dL' - 3 + 1 by omega]
            · have : γH' = 0 := hγH_zero h2
              rw [this, zero_mul, zero_mul]
          have hp_gL : γL' * (Uv ^ dH' * Uv ^ (dL' - 2)) = γL' * (Uv ^ (dH' + dL' - 3) * Uv) := by
            by_cases h2 : 2 ≤ dL'
            · rw [← pow_add, ← pow_succ, show dH' + (dL' - 2) = dH' + dL' - 3 + 1 by omega]
            · have : γL' = 0 := hγL_zero h2
              rw [this, zero_mul, zero_mul]
          have hp_bg1 : βL' * γH' * (Uv ^ (dL' - 1) * Uv ^ (dH' - 2)) = βL' * γH' * Uv ^ (dH' + dL' - 3) := by
            by_cases h1 : 1 ≤ dL'
            · by_cases h2 : 2 ≤ dH'
              · rw [← pow_add, show (dL' - 1) + (dH' - 2) = dH' + dL' - 3 by omega]
              · have : γH' = 0 := hγH_zero h2
                rw [this, mul_zero, zero_mul, zero_mul]
            · have : βL' = 0 := hβL_zero h1
              rw [this, zero_mul, zero_mul, zero_mul]
          have hp_bg2 : βH' * γL' * (Uv ^ (dH' - 1) * Uv ^ (dL' - 2)) = βH' * γL' * Uv ^ (dH' + dL' - 3) := by
            by_cases h1 : 1 ≤ dH'
            · by_cases h2 : 2 ≤ dL'
              · rw [← pow_add, show (dH' - 1) + (dL' - 2) = dH' + dL' - 3 by omega]
              · have : γL' = 0 := hγL_zero h2
                rw [this, mul_zero, zero_mul, zero_mul]
            · have : βH' = 0 := hβH_zero h1
              rw [this, zero_mul, zero_mul, zero_mul]
          dsimp only [c_P1, c_E2, c_PE]
          linear_combination αL * g q * hp_bH - αH * g q * hp_bL +
            αL * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) * hp_gH -
            αH * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) * hp_gL +
            (eval (A10Mat g i₂ ((zShiftLN0 l) η')) (P1Poly g) * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
              eval (A10Mat g i₂ ((zShiftLN0 l) η')) (E2PolyN0 (g 1) ε) * g q) * hp_bg1 -
            (eval (A10Mat g i₂ ((zShiftLN0 l) η')) (P1Poly g) * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
              eval (A10Mat g i₂ ((zShiftLN0 l) η')) (E2PolyN0 (g 1) ε) * g q) * hp_bg2
        · push Not at hcPE
          have hd2 : 2 ≤ dH' + dL' := by
            rcases hγ_nz with h' | h'
            · have : 2 ≤ dH' := by by_contra h; exact h' (hγH_zero h)
              omega
            · have : 2 ≤ dL' := by by_contra h; exact h' (hγL_zero h)
              omega
          have hexp : expU = dH' + dL' - 2 := by dsimp only [expU]; simp [hcPE]
          rw [ite_eq_right (not_not.mpr hcPE), hexp]
          have hp_bH : βH' * (Uv ^ dL' * Uv ^ (dH' - 1)) = βH' * (Uv ^ (dH' + dL' - 2) * Uv) := by
            by_cases h1 : 1 ≤ dH'
            · rw [← pow_add, ← pow_succ, show dL' + (dH' - 1) = dH' + dL' - 2 + 1 by omega]
            · have : βH' = 0 := hβH_zero h1
              rw [this, zero_mul, zero_mul]
          have hp_bL : βL' * (Uv ^ dH' * Uv ^ (dL' - 1)) = βL' * (Uv ^ (dH' + dL' - 2) * Uv) := by
            by_cases h1 : 1 ≤ dL'
            · rw [← pow_add, ← pow_succ, show dH' + (dL' - 1) = dH' + dL' - 2 + 1 by omega]
            · have : βL' = 0 := hβL_zero h1
              rw [this, zero_mul, zero_mul]
          have hp_gH : γH' * (Uv ^ dL' * Uv ^ (dH' - 2)) = γH' * Uv ^ (dH' + dL' - 2) := by
            by_cases h2 : 2 ≤ dH'
            · rw [← pow_add, show dL' + (dH' - 2) = dH' + dL' - 2 by omega]
            · have : γH' = 0 := hγH_zero h2
              rw [this, zero_mul, zero_mul]
          have hp_gL : γL' * (Uv ^ dH' * Uv ^ (dL' - 2)) = γL' * Uv ^ (dH' + dL' - 2) := by
            by_cases h2 : 2 ≤ dL'
            · rw [← pow_add, show dH' + (dL' - 2) = dH' + dL' - 2 by omega]
            · have : γL' = 0 := hγL_zero h2
              rw [this, zero_mul, zero_mul]
          have hbg_cancel : βL' * γH' * (Uv ^ (dL' - 1) * Uv ^ (dH' - 2)) -
              βH' * γL' * (Uv ^ (dH' - 1) * Uv ^ (dL' - 2)) = 0 := by
            by_cases h1 : βL' * γH' = 0
            · have h2 : βH' * γL' = 0 := by dsimp only [c_PE] at hcPE; linear_combination h1 - hcPE
              rw [h1, h2, zero_mul, zero_mul, sub_self]
            · have hβL : βL' ≠ 0 := left_ne_zero_of_mul h1
              have hγH : γH' ≠ 0 := right_ne_zero_of_mul h1
              have h2 : βH' * γL' ≠ 0 := fun h0 ↦ h1 (by dsimp only [c_PE] at hcPE; linear_combination hcPE + h0)
              have hβH : βH' ≠ 0 := left_ne_zero_of_mul h2
              have hγL : γL' ≠ 0 := right_ne_zero_of_mul h2
              have hdL1 : 1 ≤ dL' := by by_contra h; exact hβL (hβL_zero h)
              have hdH2 : 2 ≤ dH' := by by_contra h; exact hγH (hγH_zero h)
              have hdH1 : 1 ≤ dH' := by by_contra h; exact hβH (hβH_zero h)
              have hdL2 : 2 ≤ dL' := by by_contra h; exact hγL (hγL_zero h)
              rw [← pow_add, ← pow_add, show (dL' - 1) + (dH' - 2) = (dH' - 1) + (dL' - 2) by omega]
              dsimp only [c_PE] at hcPE; linear_combination Uv ^ ((dH' - 1) + (dL' - 2)) * hcPE
          dsimp only [c_P1, c_E2]
          linear_combination αL * g q * hp_bH - αH * g q * hp_bL +
            αL * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) * hp_gH -
            αH * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) * hp_gL +
            (eval (A10Mat g i₂ ((zShiftLN0 l) η')) (P1Poly g) * eval (A10Mat g i₁ ((zShiftLN0 l) η')) (pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε)) -
              eval (A10Mat g i₂ ((zShiftLN0 l) η')) (E2PolyN0 (g 1) ε) * g q) * hbg_cancel
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hid ⊢
      simp only [pderiv_w3_E2PolyN0_n0c, hg0, mul_zero, zero_mul, sub_self, add_zero, zero_add, ite_self]
      rw [hW_E2 i j hhi hhj 1 (by decide), hW_E2 i j hhi hhj 2 (by decide), hW_E2 i j hhi hhj 3 (by decide),
        hW_E2 j i hhj hhi 1 (by decide), hW_E2 j i hhj hhi 2 (by decide), hW_E2 j i hhj hhi 3 (by decide)] at hid
      simp only [pderiv_w3_E2PolyN0_n0c, hg0, mul_zero, zero_mul, sub_self, add_zero, zero_add, ite_self] at hid
      linear_combination hid - hq0) η
  rw [hev_D η] at hev
  dsimp only
  simp only [eval_A10_P1_zShift_n0c hg0 l η i hhi, eval_A10_P1_zShift_n0c hg0 l η j hhj,
    eval_A10_E2_zShift_n0c hg0 (g 1) ε l η i hhi, eval_A10_E2_zShift_n0c hg0 (g 1) ε l η j hhj,
    eval_A10_dE2_zShift_n0c g (g 1) ε l η i hhi, eval_A10_dE2_zShift_n0c g (g 1) ε l η j hhj]
  exact sub_eq_zero.mp hev

private theorem pderiv_embLN0_X_n0c (l : K) (q : Fin 4) (k' : Fin 10) :
    pderiv (lagW3 q) ((embLN0 l) (X k')) = (embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ (X k')) := by
  have hw : ∀ q : Fin 4, w23V ⟨q.1 + 6, by omega⟩ = lagW3 q := by decide
  have hs : ∀ q p : Fin 4, singV p ≠ lagW3 q := by decide
  have h2 : ∀ (q : Fin 4) (r : Fin 6), w2V r ≠ lagW3 q := by decide
  have h3 : ∀ q : Fin 4, (⟨q.1 + 6, by omega⟩ : Fin 10) ≠ 3 := by decide
  have h4 : ∀ q : Fin 4, (⟨q.1 + 6, by omega⟩ : Fin 10) ≠ 4 := by decide
  have h5 : ∀ q : Fin 4, (⟨q.1 + 6, by omega⟩ : Fin 10) ≠ 5 := by decide
  by_cases hk : k' = ⟨q.1 + 6, by omega⟩
  · subst hk
    rw [pderiv_X_self, map_one, embLN0_eq, aeval_X, if_neg (h3 q), if_neg (h4 q), if_neg (h5 q), hw q,
      pderiv_X_self]
  · rw [pderiv_X_of_ne (Ne.symm hk), map_zero, embLN0_eq, aeval_X]
    split_ifs
    · rw [map_add, pderiv_C_mul, pderiv_X_of_ne (h2 q 3).symm, pderiv_X_of_ne (hs q 3).symm, mul_zero,
        add_zero]
    · rw [map_add, pderiv_C_mul, pderiv_X_of_ne (h2 q 4).symm, pderiv_X_of_ne (hs q 2).symm, mul_zero,
        add_zero]
    · rw [map_add, pderiv_C_mul, pderiv_X_of_ne (h2 q 5).symm, pderiv_X_of_ne (hs q 1).symm, mul_zero,
        add_zero]
    · exact pderiv_X_of_ne fun h ↦ hk (w23V_injective (h.symm.trans (hw q).symm))

private theorem pderiv_embLN0_n0c (l : K) (q : Fin 4) (F : MvPolynomial (Fin 10) K) :
    pderiv (lagW3 q) ((embLN0 l) F) = (embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ F) := by
  induction F using MvPolynomial.induction_on with
  | C _ => simp [embLN0]
  | add p1 p2 hp1 hp2 => simp only [map_add, hp1, hp2]
  | mul_X p1 k' ih =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, ih]
    rw [pderiv_embLN0_X_n0c, map_add, map_mul, map_mul]

private theorem P1Poly_degreeOf_012_n0c [CharZero K] {g : Fin 4 → K} (hg0 : g 0 = 0) :
    (P1Poly g).degreeOf 0 = 0 ∧ (P1Poly g).degreeOf 1 = 0 ∧ (P1Poly g).degreeOf 2 = 0 := by
  have hpk (j : Fin 10) (hj : j = 0 ∨ j = 1 ∨ j = 2) : (P1Poly g).degreeOf j = 0 :=
    degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by
      unfold P1Poly; rw [map_sum]; refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rcases hj with rfl | rfl | rfl <;> fin_cases k' <;>
        simp [uCov10, hg0, pderiv_C_mul, pderiv_X])
  exact ⟨hpk 0 (Or.inl rfl), hpk 1 (Or.inr (Or.inl rfl)), hpk 2 (Or.inr (Or.inr rfl))⟩

private theorem E2PolyN0_degreeOf_012_n0c [CharZero K] (g1 ε : K) :
    (E2PolyN0 g1 ε).degreeOf 0 = 0 ∧ (E2PolyN0 g1 ε).degreeOf 1 = 0 ∧ (E2PolyN0 g1 ε).degreeOf 2 = 0 := by
  have hek (j : Fin 10) (hj : j = 0 ∨ j = 1 ∨ j = 2) : (E2PolyN0 g1 ε).degreeOf j = 0 :=
    degreeOf_eq_zero_of_pderiv_eq_zero_n0c (by
      unfold E2PolyN0; rcases hj with rfl | rfl | rfl <;> simp [pderiv_mul, pderiv_C_mul, pderiv_X])
  exact ⟨hek 0 (Or.inl rfl), hek 1 (Or.inr (Or.inl rfl)), hek 2 (Or.inr (Or.inr rfl))⟩


set_option maxHeartbeats 1200000 in
/-- `hDr_234` of `n0_case4_mode3_kill_nonconst`: the `Dr`-difference identity for `H', L'` on `i, j ∈ {2,3,4}`,
obtained from the one for `H = G H'`, `L = G L'` by cancelling the nonzero factor `G(τ_i) G(τ_j)`. -/
private theorem n0c_kill_hDr_234 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {H L G H' L' Dr : MvPolynomial (Vertex 4) K}
    (hH_eq : H = G * H') (hL_eq : L = G * L')
    (hG_poly_ne : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → aeval (tauUpPoly Q b i) G ≠ 0)
    (hpd_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      ∀ η : Vertex 5 → K,
        (eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) L) ∧
        (∑ q : Fin 4,
          (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr =
        ∑ q : Fin 4,
          (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr))
    (hW_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
      aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L')
    (i j : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) (η : Vertex 5 → K) :
    ∑ q : Fin 4,
      (eval (tauUp Q b η j) L' * eval (tauUp Q b η i) (pderiv (lagW3 q) H') -
       eval (tauUp Q b η j) H' * eval (tauUp Q b η i) (pderiv (lagW3 q) L')) *
      eval (lowEta η (i.succAbove q)) Dr =
    ∑ q : Fin 4,
      (eval (tauUp Q b η i) L' * eval (tauUp Q b η j) (pderiv (lagW3 q) H') -
       eval (tauUp Q b η i) H' * eval (tauUp Q b η j) (pderiv (lagW3 q) L')) *
      eval (lowEta η (j.succAbove q)) Dr := by
  have hpoly0 : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
      (∑ q : Fin 4,
        (aeval (tauUpPoly Q b j) L' * aeval (tauUpPoly Q b i) (pderiv (lagW3 q) H') -
         aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) (pderiv (lagW3 q) L')) *
        aeval (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth (i.succAbove q) false v)) Dr -
      ∑ q : Fin 4,
        (aeval (tauUpPoly Q b i) L' * aeval (tauUpPoly Q b j) (pderiv (lagW3 q) H') -
         aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) (pderiv (lagW3 q) L')) *
        aeval (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth (j.succAbove q) false v)) Dr) = 0 := by
    refine MvPolynomial.funext fun η' ↦ ?_
    simp only [map_mul, map_sub, map_sum, map_zero, eval_aeval_n0c]
    have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
      funext fun v ↦ eval_tauUpPoly Q b η' m' v
    have hDr_m (m' : Fin 5) :
        eval (fun v : Vertex 4 ↦ eval η' (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
          eval (lowEta η' m') Dr := by
      refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
    simp only [hτ, hDr_m]
    have hW := congrArg (MvPolynomial.eval η') (hW_1234 i j (Or.inr hi) (Or.inr hj))
    simp only [map_mul, eval_aeval_n0c, hτ] at hW
    have hid := (hpd_1234 i j (Or.inr hi) (Or.inr hj) η').2
    have hterm (m1 m2 : Fin 5) (q : Fin 4) :
        eval (tauUp Q b η' m2) L * eval (tauUp Q b η' m1) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η' m2) H * eval (tauUp Q b η' m1) (pderiv (lagW3 q) L) =
        eval (tauUp Q b η' m1) G * eval (tauUp Q b η' m2) G *
          (eval (tauUp Q b η' m2) L' * eval (tauUp Q b η' m1) (pderiv (lagW3 q) H') -
           eval (tauUp Q b η' m2) H' * eval (tauUp Q b η' m1) (pderiv (lagW3 q) L')) +
        eval (tauUp Q b η' m2) G * eval (tauUp Q b η' m1) (pderiv (lagW3 q) G) *
          (eval (tauUp Q b η' m2) L' * eval (tauUp Q b η' m1) H' -
           eval (tauUp Q b η' m2) H' * eval (tauUp Q b η' m1) L') := by
      rw [hH_eq, hL_eq, pderiv_mul, pderiv_mul]; simp only [map_add, map_mul]; ring
    have hterm_ij (q : Fin 4) :
        eval (tauUp Q b η' j) L * eval (tauUp Q b η' i) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) (pderiv (lagW3 q) L) =
        eval (tauUp Q b η' i) G * eval (tauUp Q b η' j) G *
          (eval (tauUp Q b η' j) L' * eval (tauUp Q b η' i) (pderiv (lagW3 q) H') -
           eval (tauUp Q b η' j) H' * eval (tauUp Q b η' i) (pderiv (lagW3 q) L')) := by
      rw [hterm i j q]; linear_combination eval (tauUp Q b η' j) G * eval (tauUp Q b η' i) (pderiv (lagW3 q) G) * hW
    have hterm_ji (q : Fin 4) :
        eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) (pderiv (lagW3 q) H) -
        eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) (pderiv (lagW3 q) L) =
        eval (tauUp Q b η' i) G * eval (tauUp Q b η' j) G *
          (eval (tauUp Q b η' i) L' * eval (tauUp Q b η' j) (pderiv (lagW3 q) H') -
           eval (tauUp Q b η' i) H' * eval (tauUp Q b η' j) (pderiv (lagW3 q) L')) := by
      rw [hterm j i q]; linear_combination -eval (tauUp Q b η' i) G * eval (tauUp Q b η' j) (pderiv (lagW3 q) G) * hW
    change (∑ q : Fin 4,
        (eval (tauUp Q b η' j) L * eval (tauUp Q b η' i) (pderiv (lagW3 q) H) -
          eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) (pderiv (lagW3 q) L)) *
        eval (lowEta η' (i.succAbove q)) Dr) =
      (∑ q : Fin 4,
        (eval (tauUp Q b η' i) L * eval (tauUp Q b η' j) (pderiv (lagW3 q) H) -
          eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) (pderiv (lagW3 q) L)) *
        eval (lowEta η' (j.succAbove q)) Dr) at hid
    simp_rw [hterm_ij, hterm_ji] at hid
    simp_rw [mul_assoc, ← Finset.mul_sum] at hid; linear_combination hid
  have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left (mul_ne_zero (hG_poly_ne i hi) (hG_poly_ne j hj))
  have hev := congrArg (MvPolynomial.eval η) hdiff0
  simp only [map_sub, map_sum, map_mul, map_zero, eval_aeval_n0c] at hev
  have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
    funext fun v ↦ eval_tauUpPoly Q b η m' v
  have hDr_m (m' : Fin 5) :
      eval (fun v : Vertex 4 ↦ eval η (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
        eval (lowEta η m') Dr := by
    refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
  simp only [hτ, hDr_m] at hev; exact sub_eq_zero.mp hev

/-- Shape `C α X₆^d + C β X₆^(d-1) P1 + C γ X₆^(d-2) E2` has degree `0` in the variables `0, 1, 2`. -/
private theorem n0c_kill_hdeg012_form [CharZero K] {g : Fin 4 → K} {ε : K} (hg0 : g 0 = 0)
    {P : MvPolynomial (Fin 10) K} {dP : ℕ} {αP βP' γP' : K}
    (hP_eq : P = C αP * X 6 ^ dP + C βP' * X 6 ^ (dP - 1) * P1Poly g + C γP' * X 6 ^ (dP - 2) * E2PolyN0 (g 1) ε) :
    P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧ P.degreeOf 2 = 0 := by
  have hP1_012 := P1Poly_degreeOf_012_n0c hg0
  have hE2_012 := E2PolyN0_degreeOf_012_n0c (g 1) ε
  have hk (j : Fin 10) (hj : j ≠ 6) (hP1j : (P1Poly g).degreeOf j = 0) (hE2j : (E2PolyN0 (g 1) ε).degreeOf j = 0) :
      P.degreeOf j = 0 := by
    rw [hP_eq]
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le j _ _).trans (max_le
      ((degreeOf_add_le j _ _).trans (max_le
        ((degreeOf_mul_le j _ _).trans (by rw [degreeOf_C, zero_add]; exact (degreeOf_pow_le j _ _).trans (by simp [degreeOf_X, hj])))
        ((degreeOf_mul_le j _ _).trans (by rw [hP1j, add_zero]; exact (degreeOf_mul_le j _ _).trans (by rw [degreeOf_C, zero_add]; exact (degreeOf_pow_le j _ _).trans (by simp [degreeOf_X, hj]))))))
      ((degreeOf_mul_le j _ _).trans (by rw [hE2j, add_zero]; exact (degreeOf_mul_le j _ _).trans (by rw [degreeOf_C, zero_add]; exact (degreeOf_pow_le j _ _).trans (by simp [degreeOf_X, hj]))))))
  exact ⟨hk 0 (by decide) hP1_012.1 hE2_012.1, hk 1 (by decide) hP1_012.2.1 hE2_012.2.1,
    hk 2 (by decide) hP1_012.2.2 hE2_012.2.2⟩

private theorem n0c_kill_hpd_012 {F : MvPolynomial (Fin 10) K}
    (hF : F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) (k' : Fin 10) :
    (pderiv k' F).degreeOf 0 = 0 ∧ (pderiv k' F).degreeOf 1 = 0 ∧ (pderiv k' F).degreeOf 2 = 0 :=
  ⟨Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt k' 0 F).trans_eq hF.1),
   Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt k' 1 F).trans_eq hF.2.1),
   Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt k' 2 F).trans_eq hF.2.2)⟩

private theorem n0c_kill_hU_inv {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K} {l : K}
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hemb_tau : ∀ (i : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → ∀ (F : MvPolynomial (Fin 10) K),
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) → ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) (embLN0 l F) = eval (A10Mat g i (zShiftLN0 l η)) F)
    (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (η : Vertex 5 → K) :
    A10Mat g i ((zShiftLN0 l) η) 6 = tauUp Q b η 2 (lagW3 0) := by
  have h1 := hemb_tau i (Or.inr hi) (X 6)
    ⟨degreeOf_X_of_ne_n0c (by decide), degreeOf_X_of_ne_n0c (by decide), degreeOf_X_of_ne_n0c (by decide)⟩ η
  simp only [embLN0, aeval_X, Fin.reduceEq, ↓reduceIte, eval_X, show w23V 6 = lagW3 0 by decide] at h1
  have hs : i.succAbove 0 = (2 : Fin 5).succAbove 0 := by rcases hi with rfl | rfl | rfl <;> decide
  rw [← h1, hW23 η i 0, hW23 η 2 0, hs]

/-- On faces `2, 3, 4` (with `g 0 = 0`), `P1Poly g ∘ A10Mat g i` does not depend on `i`. -/
private theorem eval_A10_P1_inv_n0c {g : Fin 4 → K} (hg0 : g 0 = 0) (x : Fin 10 → K)
    (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
    eval (A10Mat g i x) (P1Poly g) = eval (A10Mat g 2 x) (P1Poly g) := by
  rw [eval_P1Poly_eq, eval_P1Poly_eq]; rcases hi with rfl | rfl | rfl <;> simp [A10Mat, hg0] <;> ring

/- Stated over a general `x` and instantiated in term mode: proving it directly at
`x = zShiftLN0 l η` (with or without `generalize`) gave a kernel deterministic timeout (~200 s). -/
private theorem n0c_kill_hP1_inv {g : Fin 4 → K} {l : K} (hg0 : g 0 = 0)
    (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (η : Vertex 5 → K) :
    eval (A10Mat g i ((zShiftLN0 l) η)) (P1Poly g) = eval (A10Mat g 2 ((zShiftLN0 l) η)) (P1Poly g) :=
  eval_A10_P1_inv_n0c hg0 _ i hi

private theorem n0c_kill_hτ2_w6_ne {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K} (hg1 : g 1 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    aeval (tauUpPoly Q b 2) (X (lagW3 0) : MvPolynomial (Vertex 4) K) ≠ 0 := by
  intro h0; have := congrArg (MvPolynomial.eval (Pi.single (v5Init 24) 1)) h0
  rw [map_zero, eval_aeval_n0c] at this
  have hτ : (fun v ↦ eval (Pi.single (v5Init 24) 1) (tauUpPoly Q b 2 v)) = tauUp Q b (Pi.single (v5Init 24) 1) 2 :=
    funext fun v ↦ eval_tauUpPoly Q b _ 2 v
  rw [hτ, eval_X, hW23 _ 2 0, Fin.sum_univ_six, Fin.sum_univ_four] at this
  simp [w2V, lagW3, v5Init, Fin.succAbove, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
    v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
    vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at this
  exact hg1 (this.resolve_right (by decide))

private theorem n0c_kill_hpderiv_q_form {g : Fin 4 → K} {ε : K}
    (P : MvPolynomial (Fin 10) K) (dP : ℕ) (αP βP' γP' : K)
    (hP_eq : P = C αP * X 6 ^ dP + C βP' * X 6 ^ (dP - 1) * P1Poly g + C γP' * X 6 ^ (dP - 2) * E2PolyN0 (g 1) ε)
    (q : Fin 4) (hq : q ≠ 0) :
    pderiv ⟨q.1 + 6, by omega⟩ P =
      C βP' * X 6 ^ (dP - 1) * C (g q) + C γP' * X 6 ^ (dP - 2) * pderiv ⟨q.1 + 6, by omega⟩ (E2PolyN0 (g 1) ε) := by
  have hq6 : (⟨q.1 + 6, by omega⟩ : Fin 10) ≠ 6 := fun h ↦ hq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
  have hpdX6 (m : ℕ) : pderiv ⟨q.1 + 6, by omega⟩ ((X 6 : MvPolynomial (Fin 10) K) ^ m) = 0 := by
    simp [Derivation.leibniz_pow, pderiv_X_of_ne hq6]
  have hpdP1 : pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g) = C (g q) := by
    unfold P1Poly; rw [map_sum, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
    · simp [pderiv_X_self]; fin_cases q <;> rfl
    · intro k' _ hk'; simp [pderiv_X_of_ne hk'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hP_eq]; simp only [map_add, pderiv_mul, pderiv_C, hpdX6, hpdP1, zero_mul, mul_zero, zero_add, add_zero]

/-- Invariance of `embLN0 l P` and of its `lagW3 0`-derivative along `i ∈ {2,3,4}`, for `P` of the
`X₆, P1, E2` shape (used by `hq0_cancel`). -/
private theorem n0c_kill_hev_inv [CharZero K] {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {g : Fin 4 → K} {l ε : K} (hg0 : g 0 = 0)
    (hemb_tau : ∀ (i : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → ∀ (F : MvPolynomial (Fin 10) K),
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) → ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) (embLN0 l F) = eval (A10Mat g i (zShiftLN0 l η)) F)
    (hU_inv : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → ∀ η : Vertex 5 → K,
      A10Mat g i (zShiftLN0 l η) 6 = tauUp Q b η 2 (lagW3 0))
    (i j : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) (η : Vertex 5 → K)
    (P : MvPolynomial (Fin 10) K) (dP : ℕ) (αP βP' γP' : K)
    (hP_eq : P = C αP * X 6 ^ dP + C βP' * X 6 ^ (dP - 1) * P1Poly g + C γP' * X 6 ^ (dP - 2) * E2PolyN0 (g 1) ε)
    (hγP : γP' = 0 ∨ ∀ m : Fin 5, m = 2 ∨ m = 3 ∨ m = 4 →
      eval (A10Mat g m ((zShiftLN0 l) η)) (E2PolyN0 (g 1) ε) = eval (A10Mat g 2 ((zShiftLN0 l) η)) (E2PolyN0 (g 1) ε)) :
    eval (tauUp Q b η i) ((embLN0 l) P) = eval (tauUp Q b η j) ((embLN0 l) P) ∧
    eval (tauUp Q b η i) (pderiv (lagW3 0) ((embLN0 l) P)) = eval (tauUp Q b η j) (pderiv (lagW3 0) ((embLN0 l) P)) := by
  have hP012' := n0c_kill_hdeg012_form hg0 hP_eq
  have hP1_inv := n0c_kill_hP1_inv (l := l) hg0
  have hpd0_eq : pderiv (6 : Fin 10) P =
      C αP * (dP • X 6 ^ (dP - 1)) + C βP' * ((dP - 1) • X 6 ^ (dP - 1 - 1)) * P1Poly g +
      C γP' * ((dP - 2) • X 6 ^ (dP - 2 - 1)) * E2PolyN0 (g 1) ε := by
    have hP1_6 : pderiv (6 : Fin 10) (P1Poly g) = 0 := by
      have h := pderiv_w3_P1Poly_n0c g 0
      refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]; exact (h w).trans hg0
    have hE2_6 : pderiv (6 : Fin 10) (E2PolyN0 (g 1) ε) = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]; exact pderiv_w3_E2PolyN0_n0c (g 1) ε 0 w
    rw [hP_eq]; simp only [map_add, pderiv_mul, pderiv_C, Derivation.leibniz_pow, pderiv_X_self,
      smul_eq_mul, hP1_6, hE2_6, zero_mul, mul_zero, zero_add, add_zero, mul_one]
  constructor
  · rw [hemb_tau i (Or.inr hi) P hP012', hemb_tau j (Or.inr hj) P hP012', hP_eq]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, hU_inv i hi, hU_inv j hj, hP1_inv i hi, hP1_inv j hj]
    rcases hγP with rfl | hE; · simp
    · rw [hE i hi, hE j hj]
  · rw [pderiv_embLN0_n0c l 0 P, hemb_tau i (Or.inr hi) _ (n0c_kill_hpd_012 hP012' _),
      hemb_tau j (Or.inr hj) _ (n0c_kill_hpd_012 hP012' _),
      show (⟨(0 : Fin 4).1 + 6, by omega⟩ : Fin 10) = 6 from Fin.ext rfl, hpd0_eq]
    simp only [map_add, map_mul, map_pow, map_nsmul, eval_C, eval_X, hU_inv i hi, hU_inv j hj, hP1_inv i hi, hP1_inv j hj]
    rcases hγP with rfl | hE; · simp
    · rw [hE i hi, hE j hj]

private theorem n0c_kill_hq0_cancel [CharZero K] {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {g : Fin 4 → K} {l ε : K} {H' L' Dr : MvPolynomial (Vertex 4) K} {P_H P_L : MvPolynomial (Fin 10) K}
    {dH' dL' : ℕ} {αH βH' γH' αL βL' γL' : K} (hg0 : g 0 = 0)
    (hH'_emb : embLN0 l P_H = H') (hL'_emb : embLN0 l P_L = L')
    (hemb_tau : ∀ (i : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → ∀ (F : MvPolynomial (Fin 10) K),
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) → ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) (embLN0 l F) = eval (A10Mat g i (zShiftLN0 l η)) F)
    (hU_inv : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → ∀ η : Vertex 5 → K,
      A10Mat g i (zShiftLN0 l η) 6 = tauUp Q b η 2 (lagW3 0))
    (hPH_eq' : P_H = C αH * X 6 ^ dH' + C βH' * X 6 ^ (dH' - 1) * P1Poly g + C γH' * X 6 ^ (dH' - 2) * E2PolyN0 (g 1) ε)
    (hPL_eq' : P_L = C αL * X 6 ^ dL' + C βL' * X 6 ^ (dL' - 1) * P1Poly g + C γL' * X 6 ^ (dL' - 2) * E2PolyN0 (g 1) ε)
    (i j : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) (η : Vertex 5 → K)
    (hE2_inv : γH' = 0 ∧ γL' = 0 ∨ ∀ m : Fin 5, m = 2 ∨ m = 3 ∨ m = 4 →
      eval (A10Mat g m ((zShiftLN0 l) η)) (E2PolyN0 (g 1) ε) = eval (A10Mat g 2 ((zShiftLN0 l) η)) (E2PolyN0 (g 1) ε)) :
    (eval (tauUp Q b η j) L' * eval (tauUp Q b η i) (pderiv (lagW3 0) H') -
     eval (tauUp Q b η j) H' * eval (tauUp Q b η i) (pderiv (lagW3 0) L')) *
    eval (lowEta η (i.succAbove 0)) Dr =
    (eval (tauUp Q b η i) L' * eval (tauUp Q b η j) (pderiv (lagW3 0) H') -
     eval (tauUp Q b η i) H' * eval (tauUp Q b η j) (pderiv (lagW3 0) L')) *
    eval (lowEta η (j.succAbove 0)) Dr := by
  have hs0 : i.succAbove 0 = j.succAbove 0 := by
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
  rw [hs0]; congr 1
  have hHinv := n0c_kill_hev_inv hg0 hemb_tau hU_inv i j hi hj η P_H dH' αH βH' γH' hPH_eq'
    (by rcases hE2_inv with ⟨h1, _⟩ | hE; exacts [Or.inl h1, Or.inr hE])
  have hLinv := n0c_kill_hev_inv hg0 hemb_tau hU_inv i j hi hj η P_L dL' αL βL' γL' hPL_eq'
    (by rcases hE2_inv with ⟨_, h2⟩ | hE; exacts [Or.inl h2, Or.inr hE])
  rw [← hH'_emb, ← hL'_emb, hHinv.1, hHinv.2, hLinv.1, hLinv.2]

set_option maxHeartbeats 1200000 in
/-- Opaque Mode 3 non-constant killer: assembles `hDr_234`, `hpderiv_embL`, `hq0_cancel` (each a separate
lemma above) and dispatches Branch (ii)/(iii). -/
theorem n0_case4_mode3_kill_nonconst [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K} {l ε : K}
    {H L G H' L' Dr : MvPolynomial (Vertex 4) K} {P_H P_L : MvPolynomial (Fin 10) K}
    {dH' dL' : ℕ} {αH βH' γH' αL βL' γL' : K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (ha0 : a 0 = l * g 1) (ha1 : a 1 = l * g 2) (ha2 : a 2 = l * g 3)
    (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_diag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (hclose_P1_234 :
      (∀ η : Vertex 5 → K, eval (lowEta η 3) Dr = eval (lowEta η 2) Dr) →
      (∀ η : Vertex 5 → K, eval (lowEta η 4) Dr = eval (lowEta η 3) Dr) → False)
    (hH_eq : H = G * H') (hL_eq : L = G * L')
    (hG_poly_ne : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → aeval (tauUpPoly Q b i) G ≠ 0)
    (hpd_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      ∀ η : Vertex 5 → K,
        (eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) L) ∧
        (∑ q : Fin 4,
          (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr =
        ∑ q : Fin 4,
          (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr))
    (hW_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
      aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L')
    (hH'_emb : embLN0 l P_H = H') (hL'_emb : embLN0 l P_L = L')
    (hPH_ne : P_H ≠ 0) (hPL_ne : P_L ≠ 0)
    (hemb_tau : ∀ (i : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → ∀ (F : MvPolynomial (Fin 10) K),
      (F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) → ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) (embLN0 l F) = eval (A10Mat g i (zShiftLN0 l η)) F)
    (hPH_eq' : P_H = C αH * X 6 ^ dH' + C βH' * X 6 ^ (dH' - 1) * P1Poly g + C γH' * X 6 ^ (dH' - 2) * E2PolyN0 (g 1) ε)
    (hPL_eq' : P_L = C αL * X 6 ^ dL' + C βL' * X 6 ^ (dL' - 1) * P1Poly g + C γL' * X 6 ^ (dL' - 2) * E2PolyN0 (g 1) ε)
    (hRP_P : IsRelPrime P_H P_L)
    (hβH_zero : ¬(1 ≤ dH') → βH' = 0) (hγH_zero : ¬(2 ≤ dH') → γH' = 0)
    (hβL_zero : ¬(1 ≤ dL') → βL' = 0) (hγL_zero : ¬(2 ≤ dL') → γL' = 0)
    (hγH_cond : γH' ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1)
    (hγL_cond : γL' ≠ 0 → (ε = 1 ∨ ε = -1) ∧ g 2 = ε * g 1 ∧ g 3 = g 1)
    (hall0 : ¬(βH' = 0 ∧ γH' = 0 ∧ βL' = 0 ∧ γL' = 0)) :
    False := by
  have hDr_234 := n0c_kill_hDr_234 hH_eq hL_eq hG_poly_ne hpd_1234 hW_1234
  have hpderiv_embL : ∀ (q : Fin 4) (F : MvPolynomial (Fin 10) K),
      pderiv (lagW3 q) ((embLN0 l) F) = (embLN0 l) (pderiv ⟨q.1 + 6, by omega⟩ F) :=
    pderiv_embLN0_n0c l
  have hP1_012 := P1Poly_degreeOf_012_n0c hg0
  have hE2_012 := E2PolyN0_degreeOf_012_n0c (g 1) ε
  have hPH_012 := n0c_kill_hdeg012_form hg0 hPH_eq'
  have hPL_012 := n0c_kill_hdeg012_form hg0 hPL_eq'
  have hU_inv := n0c_kill_hU_inv hW23 hemb_tau
  have hP1_inv := n0c_kill_hP1_inv (l := l) hg0
  have hτ2_w6_ne := n0c_kill_hτ2_w6_ne (Q := Q) (b := b) hg1 hW23
  have hq0_cancel := n0c_kill_hq0_cancel (Dr := Dr) hg0 hH'_emb hL'_emb hemb_tau hU_inv hPH_eq' hPL_eq'
  -- **Branch (ii): `γH' = 0 ∧ γL' = 0`** (so `βH' ≠ 0 ∨ βL' ≠ 0`) → `P1` kill via `hclose_P1_234`.
  by_cases hγ0 : γH' = 0 ∧ γL' = 0
  · obtain ⟨hγH0, hγL0⟩ := hγ0
    have hβ_nz : βH' ≠ 0 ∨ βL' ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hall0 ⟨hnot.1, hγH0, hnot.2, hγL0⟩
    exact n0_case4_mode3_branch_ii hg2 hg3 hclose_P1_234 hH'_emb hL'_emb hPH_ne hPL_ne
      hPH_012 hPL_012 n0c_kill_hpd_012 hemb_tau hPH_eq' hPL_eq' hRP_P hβH_zero hβL_zero hγH0 hγL0 hβ_nz
      hDr_234 hpderiv_embL hU_inv hP1_inv hτ2_w6_ne n0c_kill_hpderiv_q_form hq0_cancel
  · have hγ_nz : γH' ≠ 0 ∨ γL' ≠ 0 := by
      by_cases hH0' : γH' = 0
      · exact Or.inr fun hL0' ↦ hγ0 ⟨hH0', hL0'⟩
      · exact Or.inl hH0'
    exact n0_case4_mode3_branch_iii hg0 hg1 ha0 ha1 ha2 ha3 ha4 ha5 hW23
      hDr_ne hDr_bot hDr_top hDr_diag hH'_emb hL'_emb hPH_ne hPL_ne hPH_012 hPL_012 n0c_kill_hpd_012
      hemb_tau hPH_eq' hPL_eq' hRP_P hβH_zero hγH_zero hβL_zero hγL_zero hγH_cond hγL_cond hγ_nz
      hDr_234 hpderiv_embL hU_inv hτ2_w6_ne n0c_kill_hpderiv_q_form hq0_cancel hP1_012 hE2_012

set_option maxHeartbeats 1200000 in
/-- Opaque Mode 3 driver of `false_of_sing_n0_case4`: either derives `False` via `n0_case4_mode3_kill_nonconst`
or returns `∀ v ≠ lagW3 0, H'.degreeOf v = 0 ∧ L'.degreeOf v = 0`! -/
private theorem n0_case4_mode3_to_l0 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S_out : Finset (Fin 5)} {a : Fin 6 → K} {g : Fin 4 → K} {l : K}
    {H L G H' L' Dr : MvPolynomial (Vertex 4) K} {dH' dL' : ℕ} {c1 c3 c4 : K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (ha0 : a 0 = l * g 1) (ha1 : a 1 = l * g 2) (ha2 : a 2 = l * g 3)
    (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hDr_ne : Dr ≠ 0) (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_diag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0)
    (hclose_P1_234 :
      (∀ η : Vertex 5 → K, eval (lowEta η 3) Dr = eval (lowEta η 2) Dr) →
      (∀ η : Vertex 5 → K, eval (lowEta η 4) Dr = eval (lowEta η 3) Dr) → False)
    (hH_eq : H = G * H') (hL_eq : L = G * L')
    (hH'_ne : H' ≠ 0) (hL'_ne : L' ≠ 0)
    (hH'_hom : H'.IsHomogeneous dH') (hL'_hom : L'.IsHomogeneous dL')
    (hH'_top : H'.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hH'_MA_ne : ∀ v : Vertex 4, v ≠ lagW3 0 → H'.degreeOf v ≤ 1)
    (hL'_MA : ∀ v : Vertex 4, L'.degreeOf v ≤ 1)
    (hrel : IsRelPrime H' L')
    (hG_poly_ne : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) → aeval (tauUpPoly Q b i) G ≠ 0)
    (hpd_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      ∀ η : Vertex 5 → K,
        (eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) L) ∧
        (∑ q : Fin 4,
          (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η j) H * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr =
        ∑ q : Fin 4,
          (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) H) -
           eval (tauUp Q b η i) H * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr))
    (hW_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
      aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L')
    (htrans : ∀ {d : Vertex 4 → K}, d ∈ coupledKerImgClosure S_out S1N0_1 Q b → ∀ w : Vertex 4 → K,
      eval (w + d) H' = eval w H' ∧ eval (w + d) L' = eval w L')
    (hdeg0_of_mem : ∀ v : Vertex 4,
      (Pi.single v (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q b →
      H'.degreeOf v = 0 ∧ L'.degreeOf v = 0)
    (hc1_ne : c1 ≠ 0) (hc3_ne : c3 ≠ 0) (hc4_ne : c4 ≠ 0)
    (hc1H : aeval (tauUpPoly Q b 1) H' = C c1 * aeval (tauUpPoly Q b 2) H')
    (hc1L : aeval (tauUpPoly Q b 1) L' = C c1 * aeval (tauUpPoly Q b 2) L')
    (hc3H : aeval (tauUpPoly Q b 3) H' = C c3 * aeval (tauUpPoly Q b 2) H')
    (hc3L : aeval (tauUpPoly Q b 3) L' = C c3 * aeval (tauUpPoly Q b 2) L')
    (hc4H : aeval (tauUpPoly Q b 4) H' = C c4 * aeval (tauUpPoly Q b 2) H')
    (hc4L : aeval (tauUpPoly Q b 4) L' = C c4 * aeval (tauUpPoly Q b 2) L')
    (hbot_E : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q b)
    (hs0_E : (Pi.single (singV 0) (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q b)
    (hw20_E : (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q b)
    (hs3_E : ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 3) 1) ∈
      coupledKerImgClosure S_out S1N0_1 Q b)
    (hs2_E : ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 4) 1) ∈
      coupledKerImgClosure S_out S1N0_1 Q b)
    (hs1_E : ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 5) 1) ∈
      coupledKerImgClosure S_out S1N0_1 Q b) :
    ∀ v : Vertex 4, v ≠ lagW3 0 → H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
  let P_H : MvPolynomial (Fin 10) K := restrictW23 H'
  let P_L : MvPolynomial (Fin 10) K := restrictW23 L'
  have hsum_eq_match (v : Vertex 4) :
      (∑ k : Fin 10, if v = w23V k then (X k : MvPolynomial (Fin 10) K) else 0) =
        match w23VIdx v with | some r' => X r' | none => 0 := by
    cases hidx : w23VIdx v with
    | none =>
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hv ↦ ?_
      rw [hv, w23VIdx_w23V] at hidx; cases hidx
    | some r' =>
      rw [Finset.sum_eq_single r']
      · rw [if_pos (w23V_of_w23VIdx hidx).symm]
      · intro k _ hkr
        exact if_neg fun hv ↦ hkr (w23V_injective (hv.symm.trans (w23V_of_w23VIdx hidx).symm))
      · intro h; exact absurd (Finset.mem_univ r') h
  have hemb_eq (P : MvPolynomial (Vertex 4) K) (hPtop : P.degreeOf top4V = 0)
      (hPtr : ∀ {d}, d ∈ coupledKerImgClosure S_out S1N0_1 Q b → ∀ w, eval (w + d) P = eval w P) :
      (embLN0 l) (restrictW23 P) = P := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [embLN0_eq, eval_aeval_n0c]; unfold restrictW23; simp_rw [hsum_eq_match]; rw [eval_aeval_n0c]
    let w' : Vertex 4 → K := fun v ↦
      if v = w2V 3 then w (w2V 3) + l * w (singV 3)
      else if v = w2V 4 then w (w2V 4) + l * w (singV 2)
      else if v = w2V 5 then w (w2V 5) + l * w (singV 1)
      else if v = w2V 1 ∨ v = w2V 2 ∨ v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 then w v
      else 0
    have heq_arg : (fun v : Vertex 4 ↦ eval (fun k' : Fin 10 ↦ eval w ((embLN0 l) (X k')))
        (match w23VIdx v with | some k' => X k' | none => 0)) =
        update w' (w2V 0) (w (w2V 0)) := by
      funext v
      have hv16 := v16_cases_n0c v
      rcases hv16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [w', embLN0, w23VIdx, w23V, singV, w2V, lagW3, bot4V, top4V,
          bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
    have heq_arg' : (fun v : Vertex 4 ↦ eval (fun k' : Fin 10 ↦ eval w
        (if k' = 3 then X (w2V 3) + C l * X (singV 3)
         else if k' = 4 then X (w2V 4) + C l * X (singV 2)
         else if k' = 5 then X (w2V 5) + C l * X (singV 1)
         else X (w23V k')))
        (match w23VIdx v with | some k' => X k' | none => 0)) =
        update w' (w2V 0) (w (w2V 0)) := by
      simpa only [embLN0, aeval_X] using heq_arg
    rw [heq_arg']
    have hdiff : update w top4V 0 - update w' (w2V 0) (w (w2V 0)) ∈ coupledKerImgClosure S_out S1N0_1 Q b := by
      have hlin : update w top4V 0 - update w' (w2V 0) (w (w2V 0)) =
          w bot4V • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
          w (singV 0) • (Pi.single (singV 0) (1 : K) : Vertex 4 → K) +
          w (singV 3) • ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 3) 1) +
          w (singV 2) • ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 4) 1) +
          w (singV 1) • ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 5) 1) := by
        funext v
        have hv16 := v16_cases_n0c v
        rcases hv16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp [w', singV, w2V, lagW3, bot4V, top4V, update_apply,
            bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
            v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]; try ring)
      rw [hlin]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hbot_E) (Submodule.smul_mem _ _ hs0_E))
        (Submodule.smul_mem _ _ hs3_E)) (Submodule.smul_mem _ _ hs2_E))
        (Submodule.smul_mem _ _ hs1_E)
    have htop_ev : eval (update w top4V 0) P = eval w P := by
      have hkt : killVarBT top4V P = P := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
        by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hPtop; omega
      rw [← eval_killVarBT, hkt]
    rw [← htop_ev, show update w top4V 0 = update w' (w2V 0) (w (w2V 0)) + (update w top4V 0 - update w' (w2V 0) (w (w2V 0))) by abel]
    exact (hPtr hdiff _).symm
  have hH'_emb : (embLN0 l) P_H = H' := hemb_eq H' hH'_top fun hd w ↦ (htrans hd w).1
  have hL'_emb : (embLN0 l) P_L = L' := hemb_eq L' hL'_top fun hd w ↦ (htrans hd w).2
  have hPH_ne : P_H ≠ 0 := fun h0 ↦ hH'_ne (by rw [← hH'_emb, h0, map_zero])
  have hPL_ne : P_L ≠ 0 := fun h0 ↦ hL'_ne (by rw [← hL'_emb, h0, map_zero])
  have hdeg_rw23 (P : MvPolynomial (Vertex 4) K) (k' : Fin 10) :
      (restrictW23 P).degreeOf k' ≤ P.degreeOf (w23V k') := by
    unfold restrictW23; simp_rw [hsum_eq_match]; conv_lhs => rw [P.as_sum, map_sum]
    refine (degreeOf_sum_le k' _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    rw [aeval_monomial, Finsupp.prod]
    refine (degreeOf_mul_le k' _ _).trans ?_; rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
    refine (degreeOf_prod_le k' _ _).trans ?_
    have hterm (v : Vertex 4) :
        ((match w23VIdx v with | some r' => (X r' : MvPolynomial (Fin 10) K) | none => 0) ^ s v).degreeOf k' ≤
          if v = w23V k' then s v else 0 := by
      by_cases hv : v = w23V k'
      · subst hv; rw [ite_eq_left rfl, w23VIdx_w23V]; exact (degreeOf_pow_le k' _ _).trans (by simp [degreeOf_X])
      · rw [ite_eq_right hv]; cases hidx : w23VIdx v with
        | none =>
          by_cases hs0 : s v = 0
          · rw [hs0, pow_zero]; simp
          · rw [zero_pow hs0]; simp
        | some r' =>
          have hrk : k' ≠ r' := fun h ↦ hv (by rw [h]; exact (w23V_of_w23VIdx hidx).symm)
          exact (degreeOf_pow_le k' _ _).trans (by rw [degreeOf_X, ite_eq_right hrk, mul_zero])
    refine (Finset.sum_le_sum fun v _ ↦ hterm v).trans ?_
    by_cases hm : w23V k' ∈ s.support
    · rw [Finset.sum_ite_eq' s.support (w23V k'), ite_eq_left hm]; exact monomial_le_degreeOf (w23V k') hs
    · rw [Finset.sum_ite_eq' s.support (w23V k'), ite_eq_right hm]; exact Nat.zero_le _
  have hhom_rw23 {P : MvPolynomial (Vertex 4) K} {dP : ℕ} (hP : P.IsHomogeneous dP) :
      (restrictW23 P).IsHomogeneous dP := by
    unfold restrictW23; simp_rw [hsum_eq_match]; rw [P.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    by_cases hall : ∀ v ∈ s.support, (w23VIdx v).isSome
    · have hprod_hom : (∏ v ∈ s.support,
          (match w23VIdx v with | some r' => (X r' : MvPolynomial (Fin 10) K) | none => 0) ^ s v).IsHomogeneous
          (∑ v ∈ s.support, s v) := by
        have hgen (S : Finset (Vertex 4)) (hS : ∀ v ∈ S, (w23VIdx v).isSome) :
            (∏ v ∈ S, (match w23VIdx v with | some r' => (X r' : MvPolynomial (Fin 10) K) | none => 0) ^ s v).IsHomogeneous
            (∑ v ∈ S, s v) := by
          induction S using Finset.induction_on with
          | empty => simp [MvPolynomial.isHomogeneous_one]
          | @insert v S hv ih =>
            rw [Finset.prod_insert hv, Finset.sum_insert hv]
            obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (hS v (Finset.mem_insert_self v S))
            rw [hr']
            simpa only [one_mul] using
              ((MvPolynomial.isHomogeneous_X K r').pow (s v)).mul (ih fun u hu ↦ hS u (Finset.mem_insert_of_mem hu))
        exact hgen s.support hall
      have hsd : ∑ v ∈ s.support, s v = dP := isHomog_sum_eq_n0c hP (mem_support_iff.mp hs)
      rw [hsd] at hprod_hom
      simpa using (MvPolynomial.isHomogeneous_C (Fin 10) (P.coeff s)).mul hprod_hom
    · push Not at hall; obtain ⟨v, hv, hnone⟩ := hall
      have hnv : w23VIdx v = none := Option.not_isSome_iff_eq_none.mp hnone
      have hpos : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hp0 : (∏ u ∈ s.support, (match w23VIdx u with | some r' => (X r' : MvPolynomial (Fin 10) K) | none => 0) ^ s u) = 0 :=
        Finset.prod_eq_zero hv (by rw [hnv, zero_pow hpos])
      rw [hp0, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ dP
  have hPH_hom : P_H.IsHomogeneous dH' := hhom_rw23 hH'_hom
  have hPL_hom : P_L.IsHomogeneous dL' := hhom_rw23 hL'_hom
  have hPH_MA_ne6 (k' : Fin 10) (hk' : k' ≠ 6) : P_H.degreeOf k' ≤ 1 :=
    (hdeg_rw23 H' k').trans (hH'_MA_ne (w23V k') (by intro h; apply hk'; exact w23V_injective h))
  have hPL_MA (k' : Fin 10) : P_L.degreeOf k' ≤ 1 := (hdeg_rw23 L' k').trans (hL'_MA (w23V k'))
  have hPH_0 : P_H.degreeOf 0 = 0 :=
    Nat.eq_zero_of_le_zero ((hdeg_rw23 H' 0).trans_eq (hdeg0_of_mem (w2V 0) hw20_E).1)
  have hPL_0 : P_L.degreeOf 0 = 0 :=
    Nat.eq_zero_of_le_zero ((hdeg_rw23 L' 0).trans_eq (hdeg0_of_mem (w2V 0) hw20_E).2)
  have hemb_tau (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (F : MvPolynomial (Fin 10) K)
      (hF012 : F.degreeOf 0 = 0 ∧ F.degreeOf 1 = 0 ∧ F.degreeOf 2 = 0) (η : Vertex 5 → K) :
      eval (tauUp Q b η i) ((embLN0 l) F) = eval (A10Mat g i ((zShiftLN0 l) η)) F := by
    rw [embLN0_eq, eval_aeval_n0c, eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun k' _ ↦ ?_
    by_cases hk0 : k' = 0
    · subst hk0; have hs0 : s 0 = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 0 hs).trans_eq hF012.1)
      rw [hs0, pow_zero, pow_zero]
    by_cases hk1 : k' = 1
    · subst hk1; have hs1 : s 1 = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 1 hs).trans_eq hF012.2.1)
      rw [hs1, pow_zero, pow_zero]
    by_cases hk2 : k' = 2
    · subst hk2; have hs2 : s 2 = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hs).trans_eq hF012.2.2)
      rw [hs2, pow_zero, pow_zero]
    · congr 1
      have htau_w2 (m' : Fin 5) (r : Fin 6) : tauUp Q b η m' (w2V r) = η (edgeV (insTrueW2Idx_n0c m' r)) := by
        unfold tauUp; rw [ite_eq_left (wt_ins_true_w2V_lt4_n0c m' r), ins_true_w2V_eq_n0c]
      have htau_s (m' : Fin 5) (q : Fin 4) : tauUp Q b η m' (singV q) = η (v5Init (insTrueW1Idx_n0c m' q)) := by
        unfold tauUp; rw [ite_eq_left (wt_ins_true_singV_lt4_n0c m' q), ins_true_singV_eq_n0c]
      rcases hi with rfl | rfl | rfl | rfl <;> fin_cases k' <;>
        first | exact absurd rfl hk0 | exact absurd rfl hk1 | exact absurd rfl hk2
              | (simp only [embLN0, aeval_X, Fin.reduceEq, ↓reduceIte, eval_add, eval_mul, eval_C, eval_X, w23V, A10Mat, zShiftLN0];
                 simp [hW23, htau_w2, htau_s, ins_false_w2V_eq_n0c, ins_false_lagW3_eq_n0c,
                   Fin.sum_univ_six, Fin.sum_univ_four, ha0, ha1, ha2, ha3, ha4, ha5, hg0,
                   insTrueW2Idx_n0c, insTrueW1Idx_n0c, insFalseW2Idx_n0c, insFalseW3Idx_n0c, Fin.succAbove] <;> ring)
  have hzShift_embedEdge (z : Fin 10 → K) : (zShiftLN0 l) (embedEdge z) = z := by
    have hv10 : embedEdge z (v5Init 10) = 0 := embedEdge_apply_of_wt_ne3 z (by decide)
    have hv11 : embedEdge z (v5Init 11) = 0 := embedEdge_apply_of_wt_ne3 z (by decide)
    have hv12 : embedEdge z (v5Init 12) = 0 := embedEdge_apply_of_wt_ne3 z (by decide)
    have hv13 : embedEdge z (v5Init 13) = 0 := embedEdge_apply_of_wt_ne3 z (by decide)
    have hv14 : embedEdge z (v5Init 14) = 0 := embedEdge_apply_of_wt_ne3 z (by decide)
    have hv15 : embedEdge z (v5Init 15) = 0 := embedEdge_apply_of_wt_ne3 z (by decide)
    funext j; fin_cases j <;> simp [zShiftLN0, embedEdge_apply_edgeV, hv10, hv11, hv12, hv13, hv14, hv15]
  have hemb_tau_embedEdge (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (F : MvPolynomial (Fin 10) K)
      (hF0 : F.degreeOf 0 = 0) (z : Fin 10 → K) :
      eval (tauUp Q b (embedEdge z) i) ((embLN0 l) F) = eval (A10Mat g i z) F := by
    rw [embLN0_eq, eval_aeval_n0c, eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun k' _ ↦ ?_
    by_cases hk0 : k' = 0
    · subst hk0; have hs0 : s 0 = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 0 hs).trans_eq hF0)
      rw [hs0, pow_zero, pow_zero]
    · congr 1
      by_cases hk12 : k' = 1 ∨ k' = 2
      · have htau_w2 (m' : Fin 5) (r : Fin 6) : tauUp Q b (embedEdge z) m' (w2V r) = z (insTrueW2Idx_n0c m' r) := by
          unfold tauUp; rw [ite_eq_left (wt_ins_true_w2V_lt4_n0c m' r), ins_true_w2V_eq_n0c, embedEdge_apply_edgeV]
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hk12 with rfl | rfl <;>
          simp [embLN0, aeval_X, w23V, A10Mat, htau_w2, insTrueW2Idx_n0c]
      · have hk1 : k' ≠ 1 := fun h ↦ hk12 (Or.inl h)
        have hk2 : k' ≠ 2 := fun h ↦ hk12 (Or.inr h)
        have hX012 : (X k' : MvPolynomial (Fin 10) K).degreeOf 0 = 0 ∧
            (X k' : MvPolynomial (Fin 10) K).degreeOf 1 = 0 ∧
            (X k' : MvPolynomial (Fin 10) K).degreeOf 2 = 0 := by
          simp [degreeOf_X, Ne.symm hk0, Ne.symm hk1, Ne.symm hk2]
        have h1 := hemb_tau i hi (X k') hX012 (embedEdge z)
        rw [hzShift_embedEdge, eval_X] at h1
        simpa only [embLN0, aeval_X] using h1
  have hA_semi (P : MvPolynomial (Fin 10) K) (hP0 : P.degreeOf 0 = 0) (i : Fin 5)
      (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (ci : K)
      (hτ_eq : aeval (tauUpPoly Q b i) ((embLN0 l) P) = C ci * aeval (tauUpPoly Q b 2) ((embLN0 l) P)) :
      aeval (A10Poly g i) P = C ci * aeval (A10Poly g 2) P := by
    refine MvPolynomial.funext fun z ↦ ?_
    have h1 := congrArg (MvPolynomial.eval (embedEdge z)) hτ_eq
    simp only [map_mul, eval_C, eval_aeval_n0c] at h1
    have hτ (m' : Fin 5) : (fun v ↦ eval (embedEdge z) (tauUpPoly Q b m' v)) = tauUp Q b (embedEdge z) m' :=
      funext fun v ↦ eval_tauUpPoly Q b (embedEdge z) m' v
    simp only [hτ, hemb_tau_embedEdge i hi P hP0, hemb_tau_embedEdge 2 (Or.inr (Or.inl rfl)) P hP0] at h1
    simp only [map_mul, eval_C, eval_aeval_A10Poly]; exact h1
  have h1H := hA_semi P_H hPH_0 1 (Or.inl rfl) c1 (by rw [hH'_emb]; exact hc1H)
  have h3H := hA_semi P_H hPH_0 3 (Or.inr (Or.inr (Or.inl rfl))) c3 (by rw [hH'_emb]; exact hc3H)
  have h4H := hA_semi P_H hPH_0 4 (Or.inr (Or.inr (Or.inr rfl))) c4 (by rw [hH'_emb]; exact hc4H)
  have h1L := hA_semi P_L hPL_0 1 (Or.inl rfl) c1 (by rw [hL'_emb]; exact hc1L)
  have h3L := hA_semi P_L hPL_0 3 (Or.inr (Or.inr (Or.inl rfl))) c3 (by rw [hL'_emb]; exact hc3L)
  have h4L := hA_semi P_L hPL_0 4 (Or.inr (Or.inr (Or.inr rfl))) c4 (by rw [hL'_emb]; exact hc4L)
  -- Apply `semiInv_123_a0_classify_n0c` to `P_L` (multiaffine in ALL 10 vars!) to get `c1 = c3 = c4 = 1`!
  obtain ⟨hc1_1, hc3_1, hc4_1, _, _, _, _⟩ :=
    semiInv_123_a0_classify_n0c hg0 hg1 hg2 hg3 hc1_ne hc3_ne hc4_ne hPL_ne hPL_hom hPL_MA h1L h3L h4L
  rw [hc1_1, map_one, one_mul] at h1H h1L
  rw [hc3_1, map_one, one_mul] at h3H h3L
  rw [hc4_1, map_one, one_mul] at h4H h4L
  -- Now apply `semiInv_123_a0_classify_any_deg6` uniformly to BOTH `P_H` AND `P_L`!
  set ε := g 2 / g 1
  obtain ⟨αH, βH, γH, hγH_cond, hPH_form⟩ :=
    semiInv_123_a0_classify_any_deg6 hg0 hg1 hg2 hg3 hPH_hom hPH_0 hPH_MA_ne6 h1H h3H h4H
  obtain ⟨αL, βL, γL, hγL_cond, hPL_form⟩ :=
    semiInv_123_a0_classify_any_deg6 hg0 hg1 hg2 hg3 hPL_hom hPL_0 (fun k' _ ↦ hPL_MA k') h1L h3L h4L
  set βH' : K := if 1 ≤ dH' then βH else 0
  set γH' : K := if 2 ≤ dH' then γH else 0
  set βL' : K := if 1 ≤ dL' then βL else 0
  set γL' : K := if 2 ≤ dL' then γL else 0
  have hPH_eq' : P_H = C αH * X 6 ^ dH' + C βH' * X 6 ^ (dH' - 1) * P1Poly g + C γH' * X 6 ^ (dH' - 2) * E2PolyN0 (g 1) ε := by
    rw [hPH_form]; dsimp only [βH', γH', ε]; by_cases h1 : 1 ≤ dH' <;> by_cases h2 : 2 ≤ dH' <;> simp [h1, h2]
  have hPL_eq' : P_L = C αL * X 6 ^ dL' + C βL' * X 6 ^ (dL' - 1) * P1Poly g + C γL' * X 6 ^ (dL' - 2) * E2PolyN0 (g 1) ε := by
    rw [hPL_form]; dsimp only [βL', γL', ε]; by_cases h1 : 1 ≤ dL' <;> by_cases h2 : 2 ≤ dL' <;> simp [h1, h2]
  have hRP_P : IsRelPrime P_H P_L := by
    intro D hDH hDL
    have h1 : (embLN0 l) D ∣ H' := by obtain ⟨M, hM⟩ := hDH; exact ⟨(embLN0 l) M, by rw [← map_mul, ← hM, hH'_emb]⟩
    have h2 : (embLN0 l) D ∣ L' := by obtain ⟨M, hM⟩ := hDL; exact ⟨(embLN0 l) M, by rw [← map_mul, ← hM, hL'_emb]⟩
    obtain ⟨W, hW⟩ := (hrel h1 h2).exists_right_inv
    -- Restrict `(embLN0 l) D * W = 1` via `restrictW23` (notice `restrictW23 ((embLN0 l) F) = F`!)
    have hrw_emb (F : MvPolynomial (Fin 10) K) : restrictW23 ((embLN0 l) F) = F := by
      refine MvPolynomial.funext fun z ↦ ?_
      unfold restrictW23; simp_rw [hsum_eq_match]; rw [embLN0_eq, eval_aeval_n0c, eval_aeval_n0c]
      refine congrArg (fun f ↦ eval f F) (funext fun k' ↦ ?_)
      fin_cases k' <;> simp [embLN0, w23VIdx, w23V, w2V, singV, lagW3,
        bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
        v4_eq_iff, vec4_0, vec4_1, vec4_2, vec4_3]
    exact isUnit_iff_exists_inv.mpr ⟨restrictW23 W, by
      have h := congrArg restrictW23 hW
      have hmul_rw : restrictW23 ((embLN0 l) D * W) = restrictW23 ((embLN0 l) D) * restrictW23 W := by
        unfold restrictW23; rw [map_mul]
      have hone_rw : restrictW23 (1 : MvPolynomial (Vertex 4) K) = 1 := by
        unfold restrictW23; rw [map_one]
      rw [hmul_rw, hone_rw, hrw_emb] at h
      exact h⟩
  -- Case (i): `βH' = 0 ∧ γH' = 0 ∧ βL' = 0 ∧ γL' = 0` → `H', L' ∈ K[X (lagW3 0)]` → increment excess order!
  by_cases hall0 : βH' = 0 ∧ γH' = 0 ∧ βL' = 0 ∧ γL' = 0
  · obtain ⟨hβH0, hγH0, hβL0, hγL0⟩ := hall0
    have hH'_l0 : H' = C αH * X (lagW3 0) ^ dH' := by
      rw [← hH'_emb, hPH_eq', hβH0, hγH0]; simp [embLN0, w23V, lagW3]
    have hL'_l0 : L' = C αL * X (lagW3 0) ^ dL' := by
      rw [← hL'_emb, hPL_eq', hβL0, hγL0]; simp [embLN0, w23V, lagW3]
    intro v hv; refine ⟨?_, ?_⟩
    · rw [hH'_l0]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by
        rw [degreeOf_C, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [degreeOf_X, ite_eq_right hv, mul_zero])))
    · rw [hL'_l0]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by
        rw [degreeOf_C, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [degreeOf_X, ite_eq_right hv, mul_zero])))
  exfalso
  exact n0_case4_mode3_kill_nonconst hg0 hg1 hg2 hg3 ha0 ha1 ha2 ha3 ha4 ha5 hW23
    hDr_ne hDr_bot hDr_top hDr_diag hclose_P1_234 hH_eq hL_eq hG_poly_ne hpd_1234 hW_1234
    hH'_emb hL'_emb hPH_ne hPL_ne hemb_tau hPH_eq' hPL_eq' hRP_P
    (fun h ↦ by dsimp only [βH']; rw [ite_eq_right h])
    (fun h ↦ by dsimp only [γH']; rw [ite_eq_right h])
    (fun h ↦ by dsimp only [βL']; rw [ite_eq_right h])
    (fun h ↦ by dsimp only [γL']; rw [ite_eq_right h])
    (fun h' ↦ hγH_cond (fun h0 ↦ h' (by dsimp only [γH']; rw [h0]; simp)))
    (fun h' ↦ hγL_cond (fun h0 ↦ h' (by dsimp only [γL']; rw [h0]; simp)))
    hall0

/-- **Unified Excess-Order Closure for Case 4 (ALL of Mode 1 `14D`, Mode 2 `W₃`-only, AND Mode 3 `a 3 = a 4 = a 5 = 0`!):**
Given `c = 0`, `g 0 = 0`, `g 1, g 2, g 3 ≠ 0`, `S_out ∈ {S1N0, S1N0_1}` surjective on `S_out`,
and ONE of the three subspace modes inside `coupledKerImgClosure S_out S1N0_1 Q b`,
every step `(S_j, P_j) ∈ K[X (lagW3 0)]` either yields `False` immediately or strictly increases
excess order in `K[X (lagW3 0)]`, yielding `False` via `false_of_unbounded_excess_n0c`! -/
private theorem false_of_sing_n0_case4 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hc0 : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {S_out : Finset (Fin 5)}
    (hS_out : S_out = S1N0 ∨ (S_out = S1N0_1 ∧ (a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0)))
    (hmode :
      (∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 0) = 0 →
        w ∈ coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3))) ∨
      (∀ w : Vertex 4 → K, w top4V = 0 → (∀ q : Fin 4, w (lagW3 q) = 0) →
        w ∈ coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3))) ∨
      (∃ l : K, a 0 = l * g 1 ∧ a 1 = l * g 2 ∧ a 2 = l * g 3 ∧
        a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧
        (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3)) ∧
        (Pi.single (singV 0) (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3)) ∧
        (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3)) ∧
        ((Pi.single (singV 3) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 3) 1) ∈
          coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3)) ∧
        ((Pi.single (singV 2) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 4) 1) ∈
          coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3)) ∧
        ((Pi.single (singV 1) (1 : K) : Vertex 4 → K) - l • Pi.single (w2V 5) 1) ∈
          coupledKerImgClosure S_out S1N0_1 Q (layB (x 0) (x 1) (x 2) (x 3)))) :
    False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  obtain ⟨_, _, hAU, hBU⟩ := s2_layered_setup_n0c hCQ hΔ hA1 hB1 hαx hAx
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ bot4V).trans_eq (botTopDisc_deg_bot_top hMA).1))
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ top4V).trans_eq (botTopDisc_deg_bot_top hMA).2))
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hDr_diag (t₁ t₃ : K) :
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0 := by
    have h0 := eval_homogPartBT_trans_of_globalMinOrder_n0c hCQ (midTriple x) (fun _ ↦ 0) ![t₁, 0, t₃]
    have h00 : eval (fun _ : Vertex 4 ↦ (0 : K)) Dr = 0 := by
      have : Dr.coeff 0 = 0 := by
        by_contra hne; have := isHomog_sum_eq_n0c hDr_hom hne; simp at this; omega
      exact (eval_zero_eq_coeff_zero_n0c Dr).trans this
    rw [h00] at h0
    conv_rhs => rw [← h0]
    refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    have hle := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with hw | hw | hw | hw | hw <;>
      simp [midProf, show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext (weightFin5_val_n0c v), hw]
  -- Surjectivity on `{2, 3, 4}` (always) and on `1` (whenever `a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0`):
  have hsurj234 (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v :=
    surj_S1N0_of_n0 Q b hg0 hg1 hg2 hg3 hW23 i (by rcases hi with rfl | rfl | rfl <;> decide)
  have hsurj1_of_a012 (ha012 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) :
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v :=
    surj_S1N0_1_of_n0_a012 Q b hg0 hg1 hg2 hg3 hW23 ha012 1 (by decide)
  have hsurj_out : ∀ i ∈ S_out, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
    rcases hS_out with rfl | ⟨rfl, ha012⟩
    · exact surj_S1N0_of_n0 Q b hg0 hg1 hg2 hg3 hW23
    · exact surj_S1N0_1_of_n0_a012 Q b hg0 hg1 hg2 hg3 hW23 ha012
  have hS_out_sub : ∀ i ∈ S_out, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    rcases hS_out with rfl | ⟨rfl, _⟩
    · exact mem_S1N0_cases_n0c
    · exact mem_S1N0_1_cases_n0c
  -- Helper: Face 1 surjectivity onto all 14 coordinates `v ≠ top4V, lagW3 0` (holds for ALL `a` with `g 1 ≠ 0`!):
  have hsurj1_14 (w : Vertex 4 → K) : ∃ η : Vertex 5 → K,
      ∀ v : Vertex 4, v ≠ top4V → v ≠ lagW3 0 → tauUp Q b η 1 v = w v := by
    let η0 : Vertex 5 → K := fun u ↦
      if u 1 = true ∧ Cube.weight u < 4 then w (Fin.removeNth 1 u) else 0
    have hlow_eq (r' : Fin 11) : tauUp Q b η0 1 (v4Low ⟨r'.1, by omega⟩) = w (v4Low ⟨r'.1, by omega⟩) := by
      have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true (v4Low ⟨r'.1, by omega⟩) : Vertex 5) < 4 :=
        wt_ins1_v4Low_lt4_n0c r'
      unfold tauUp; rw [ite_eq_left hlt]
      dsimp only [η0]; rw [ite_eq_left ⟨Fin.insertNth_apply_same (α := fun _ ↦ Bool) 1 true _, hlt⟩,
        Fin.removeNth_insertNth]
    let s1 : K := (w (lagW3 1) - tauUp Q b η0 1 (lagW3 1)) / g 1
    let s2 : K := (w (lagW3 2) - tauUp Q b η0 1 (lagW3 2)) / g 1
    let s3 : K := (w (lagW3 3) - tauUp Q b η0 1 (lagW3 3)) / g 1
    let η : Vertex 5 → K := fun u ↦
      if u = v5Init 21 then s1 else if u = v5Init 20 then s2 else if u = v5Init 19 then s3 else η0 u
    refine ⟨η, fun v hvt hvl0 ↦ ?_⟩
    obtain ⟨r', rfl⟩ := v4Low_of_ne_top v hvt
    by_cases hr11 : r'.1 < 11
    · have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true (v4Low r') : Vertex 5) < 4 := by
        revert r' hr11; clear * -; decide
      have hne21 : Fin.insertNth (1 : Fin 5) true (v4Low r') ≠ v5Init 21 := by revert r' hr11; clear * -; decide
      have hne20 : Fin.insertNth (1 : Fin 5) true (v4Low r') ≠ v5Init 20 := by revert r' hr11; clear * -; decide
      have hne19 : Fin.insertNth (1 : Fin 5) true (v4Low r') ≠ v5Init 19 := by revert r' hr11; clear * -; decide
      unfold tauUp; rw [ite_eq_left hlt]; dsimp only [η]
      rw [ite_eq_right hne21, ite_eq_right hne20, ite_eq_right hne19]
      have := hlow_eq ⟨r'.1, hr11⟩; unfold tauUp at this; rw [ite_eq_left hlt] at this; exact this
    · have hr_cases : r' = 12 ∨ r' = 13 ∨ r' = 14 := by
        revert r' hr11 hvl0; clear * -; decide
      have hη_add (u : Vertex 5) : η u = η0 u +
          (if u = v5Init 21 then s1 else if u = v5Init 20 then s2 else if u = v5Init 19 then s3 else 0) := by
        dsimp only [η]
        have hη0_zero (h : u = v5Init 21 ∨ u = v5Init 20 ∨ u = v5Init 19) : η0 u = 0 := by
          rcases h with rfl | rfl | rfl <;> simp [η0, v5Init]
        split_ifs with h1' h2' h3'
        · rw [hη0_zero (Or.inl h1'), zero_add]
        · rw [hη0_zero (Or.inr (Or.inl h2')), zero_add]
        · rw [hη0_zero (Or.inr (Or.inr h3')), zero_add]
        · rw [add_zero]
      rcases hr_cases with rfl | rfl | rfl
      · have h1 := hW23 η 1 1; have h0 := hW23 η0 1 1
        rw [show v4Low 12 = lagW3 1 by decide, h1]; simp_rw [hη_add, mul_add, Finset.sum_add_distrib]
        have hrew : (∑ k : Fin 6, a k * η0 (Fin.insertNth ((1 : Fin 5).succAbove 1) false (w2V k)) +
            ∑ k : Fin 6, a k * (if Fin.insertNth ((1 : Fin 5).succAbove 1) false (w2V k) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (w2V k) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (w2V k) = v5Init 19 then s3 else 0)) +
            (∑ p : Fin 4, g p * η0 (Fin.insertNth ((1 : Fin 5).succAbove 1) false (lagW3 p)) +
            ∑ p : Fin 4, g p * (if Fin.insertNth ((1 : Fin 5).succAbove 1) false (lagW3 p) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (lagW3 p) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (lagW3 p) = v5Init 19 then s3 else 0)) =
            tauUp Q b η0 1 (lagW3 1) +
            ∑ k : Fin 6, a k * (if Fin.insertNth ((1 : Fin 5).succAbove 1) false (w2V k) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (w2V k) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (w2V k) = v5Init 19 then s3 else 0) +
            ∑ p : Fin 4, g p * (if Fin.insertNth ((1 : Fin 5).succAbove 1) false (lagW3 p) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (lagW3 p) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 1) false (lagW3 p) = v5Init 19 then s3 else 0) := by
          rw [h0]; ring
        rw [hrew, Fin.sum_univ_six, Fin.sum_univ_four]
        simp [w2V, lagW3, v5Init, Fin.succAbove, s1, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; field_simp [hg1]; ring
      · have h1 := hW23 η 1 2; have h0 := hW23 η0 1 2
        rw [show v4Low 13 = lagW3 2 by decide, h1]; simp_rw [hη_add, mul_add, Finset.sum_add_distrib]
        have hrew : (∑ k : Fin 6, a k * η0 (Fin.insertNth ((1 : Fin 5).succAbove 2) false (w2V k)) +
            ∑ k : Fin 6, a k * (if Fin.insertNth ((1 : Fin 5).succAbove 2) false (w2V k) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (w2V k) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (w2V k) = v5Init 19 then s3 else 0)) +
            (∑ p : Fin 4, g p * η0 (Fin.insertNth ((1 : Fin 5).succAbove 2) false (lagW3 p)) +
            ∑ p : Fin 4, g p * (if Fin.insertNth ((1 : Fin 5).succAbove 2) false (lagW3 p) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (lagW3 p) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (lagW3 p) = v5Init 19 then s3 else 0)) =
            tauUp Q b η0 1 (lagW3 2) +
            ∑ k : Fin 6, a k * (if Fin.insertNth ((1 : Fin 5).succAbove 2) false (w2V k) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (w2V k) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (w2V k) = v5Init 19 then s3 else 0) +
            ∑ p : Fin 4, g p * (if Fin.insertNth ((1 : Fin 5).succAbove 2) false (lagW3 p) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (lagW3 p) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 2) false (lagW3 p) = v5Init 19 then s3 else 0) := by
          rw [h0]; ring
        rw [hrew, Fin.sum_univ_six, Fin.sum_univ_four]
        simp [w2V, lagW3, v5Init, Fin.succAbove, s2, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; field_simp [hg1]; ring
      · have h1 := hW23 η 1 3; have h0 := hW23 η0 1 3
        rw [show v4Low 14 = lagW3 3 by decide, h1]; simp_rw [hη_add, mul_add, Finset.sum_add_distrib]
        have hrew : (∑ k : Fin 6, a k * η0 (Fin.insertNth ((1 : Fin 5).succAbove 3) false (w2V k)) +
            ∑ k : Fin 6, a k * (if Fin.insertNth ((1 : Fin 5).succAbove 3) false (w2V k) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (w2V k) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (w2V k) = v5Init 19 then s3 else 0)) +
            (∑ p : Fin 4, g p * η0 (Fin.insertNth ((1 : Fin 5).succAbove 3) false (lagW3 p)) +
            ∑ p : Fin 4, g p * (if Fin.insertNth ((1 : Fin 5).succAbove 3) false (lagW3 p) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (lagW3 p) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (lagW3 p) = v5Init 19 then s3 else 0)) =
            tauUp Q b η0 1 (lagW3 3) +
            ∑ k : Fin 6, a k * (if Fin.insertNth ((1 : Fin 5).succAbove 3) false (w2V k) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (w2V k) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (w2V k) = v5Init 19 then s3 else 0) +
            ∑ p : Fin 4, g p * (if Fin.insertNth ((1 : Fin 5).succAbove 3) false (lagW3 p) = v5Init 21 then s1
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (lagW3 p) = v5Init 20 then s2
              else if Fin.insertNth ((1 : Fin 5).succAbove 3) false (lagW3 p) = v5Init 19 then s3 else 0) := by
          rw [h0]; ring
        rw [hrew, Fin.sum_univ_six, Fin.sum_univ_four]
        simp [w2V, lagW3, v5Init, Fin.succAbove, s3, bot4V_apply_n0c, top4V_apply_n0c, Function.update_apply,
          v5_eq_iff, ins5_0, ins5_1, ins5_2, ins5_3, ins5_4,
          vec4_0, vec4_1, vec4_2, vec4_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; field_simp [hg1]; ring
  -- Helper: `Dr(3) = Dr(2) ∧ Dr(4) = Dr(3) → False` via `false_of_dr_two_coords_vanish_n0c`!
  have hclose_P1_234
      (h23 : ∀ η : Vertex 5 → K, eval (lowEta η 3) Dr = eval (lowEta η 2) Dr)
      (h34 : ∀ η : Vertex 5 → K, eval (lowEta η 4) Dr = eval (lowEta η 3) Dr) : False := by
    have htop_ev (w : Vertex 4 → K) : eval (update w top4V 0) Dr = eval w Dr := by
      have hkt : killVarBT top4V Dr = Dr := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
        by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hDr_top; omega
      rw [← eval_killVarBT, hkt]
    have hv2 : ∀ v : Vertex 4, v 2 = true → Dr.degreeOf v = 0 := fun v hv ↦ by
      by_cases htop : v = top4V; · exact htop ▸ hDr_top
      have hk : killVarBT v Dr = Dr := MvPolynomial.funext fun y ↦ by
        rw [eval_killVarBT]
        let η : Vertex 5 → K := fun u ↦
          if u 3 = false then y (Fin.removeNth 3 u)
          else if u 2 = false then if Fin.removeNth 2 u = v then 0 else y (Fin.removeNth 2 u) else 0
        have h3 : lowEta η 3 = update y top4V 0 := by
          funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
          rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
          rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) 3 false u), Fin.removeNth_insertNth]
        have h2 : lowEta η 2 = update (update y v 0) top4V 0 := by
          funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
          rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
          by_cases huv : u = v
          · subst huv
            have hb3 := ins2_false_bit3_of_bit2_n0c u hv
            simp [hb3]
          · rw [update_of_ne huv]
            by_cases hb3 : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false u) 3 = false
            · have hrem := rem3_ins2_false_of_bit3_false_n0c u hb3
              simp [hb3, hrem]
            · simp [hb3, huv]
        have := h23 η; rw [h3, h2, htop_ev, htop_ev] at this; exact this.symm
      rw [← hk]; exact degreeOf_killVarBT_self v Dr
    have hv3 : ∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0 := fun v hv ↦ by
      by_cases htop : v = top4V; · exact htop ▸ hDr_top
      have hk : killVarBT v Dr = Dr := MvPolynomial.funext fun y ↦ by
        rw [eval_killVarBT]
        let η : Vertex 5 → K := fun u ↦
          if u 4 = false then y (Fin.removeNth 4 u)
          else if u 3 = false then if Fin.removeNth 3 u = v then 0 else y (Fin.removeNth 3 u) else 0
        have h4 : lowEta η 4 = update y top4V 0 := by
          funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
          rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
          rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) 4 false u), Fin.removeNth_insertNth]
        have h3 : lowEta η 3 = update (update y v 0) top4V 0 := by
          funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
          rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
          by_cases huv : u = v
          · subst huv
            have hb4 := ins3_false_bit4_of_bit3_n0c u hv
            simp [hb4]
          · rw [update_of_ne huv]
            by_cases hb4 : (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false u) 4 = false
            · have hrem := rem4_ins3_false_of_bit4_false_n0c u hb4
              simp [hb4, hrem]
            · simp [hb4, huv]
        have := h34 η; rw [h4, h3, htop_ev, htop_ev] at this; exact this.symm
      rw [← hk]; exact degreeOf_killVarBT_self v Dr
    exact false_of_dr_two_coords_vanish_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx hc0 hDr_ne
      (q₁ := 2) (q₂ := 3) (by decide) hv2 hv3
  -- Minimal order `a_ord ≥ 1` of `A := shiftPolyBT U (pderiv top4V Q)`:
  set A := shiftPolyBT U (pderiv top4V Q)
  set B := shiftPolyBT U (killVarBT top4V Q)
  have hA_ne : A ≠ 0 := by
    refine shiftPolyBT_ne_zero U ?_
    intro h0; have hmem : top4V ∈ Q.vars := hCQ.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem; obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hMA top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V; · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0' : (m - Finsupp.single top4V (1 : ℕ)) top4V = 0 := by simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0', Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hex_a : ∃ k : ℕ, homogPartBT k A ≠ 0 := exists_homogPartBT_ne_zero hA_ne
  set a_ord : ℕ := Nat.find hex_a
  have ha_ne : homogPartBT a_ord A ≠ 0 := Nat.find_spec hex_a
  have ha_lt : ∀ m < a_ord, homogPartBT m A = 0 := fun m hm ↦ by by_contra h0; exact Nat.find_min hex_a hm h0
  have ha1 : 1 ≤ a_ord := by
    by_contra hlt; have ha0' : a_ord = 0 := by omega
    apply ha_ne; rw [ha0', homogPartBT_zero_eq_C_n0c, shiftPolyBT_coeff_zero_n0c, hAU, map_zero]
  set L := homogPartBT a_ord A
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v _).trans ((degreeOf_shiftPolyBT_le U _ v).trans ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans
      ((degreeOf_shiftPolyBT_le U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  -- Feed unbounded excess induction into `false_of_unbounded_excess_n0c`!
  refine false_of_unbounded_excess_n0c hCQ U fun n ↦ ?_
  induction n with
  | zero =>
    refine ⟨1, 0, 0, one_ne_zero, ?_, fun m hm ↦ by omega,
      fun v _ ↦ ⟨by simp, by simp⟩, fun m hm ↦ by omega⟩
    rw [homogPartBT_zero_eq_C_n0c, coeff_zero_one, map_one]; exact one_ne_zero
  | succ n ih =>
    obtain ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, hRem_lt⟩ := ih
    set Rem := S_p * B - P_p * A
    by_cases hRem0 : Rem = 0
    · refine ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, fun m _ ↦ ?_⟩
      change homogPartBT m Rem = 0; rw [hRem0, homogPartBT_zero_n0c]
    · by_cases hskip : homogPartBT (dS + n) Rem = 0
      · refine ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, fun m hm ↦ ?_⟩
        by_cases hlt : m < dS + n
        · exact hRem_lt m hlt
        · have heq : m = dS + n := by omega
          subst heq; exact hskip
      · -- Active step: `k := dS + n ≥ 1` (if `dS + n = 0`, `Rem(0) = S_p(0)*B(0) - P_p(0)*A(0) = 0` contradicts `hskip`!)
        set k := dS + n
        have hk1 : 1 ≤ k := by
          by_contra hlt; have hk0 : k = 0 := by omega
          apply hskip; rw [hk0, homogPartBT_zero_eq_C_n0c]
          have hR0 : Rem.coeff 0 = 0 := by
            have hA0' : eval (0 : Vertex 4 → K) A = 0 := by
              rw [eval_shiftPolyBT_n0c]; simpa using hAU
            have hB0' : eval (0 : Vertex 4 → K) B = 0 := by
              rw [eval_shiftPolyBT_n0c]; simpa using hBU
            have hev : eval (0 : Vertex 4 → K) (S_p * B - P_p * A) = 0 := by
              rw [map_sub, map_mul, map_mul, hA0', hB0', mul_zero, mul_zero, sub_self]
            rw [← eval_zero_eq_coeff_zero_n0c Rem]; exact hev
          rw [hR0, map_zero]
        set H := homogPartBT k Rem
        have hH_ne : H ≠ 0 := hskip
        have hH_hom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
        have hH_top : H.degreeOf top4V = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans ?_)
          refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
          · refine (degreeOf_mul_le top4V _ _).trans ?_
            rw [(hSP_F top4V (by decide)).1, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ top4V).trans_eq (degreeOf_killVarBT_self top4V Q)
          · refine (degreeOf_mul_le top4V _ _).trans ?_
            rw [(hSP_F top4V (by decide)).2, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
        have hH_MA_ne (v : Vertex 4) (hv : v ≠ lagW3 0) : H.degreeOf v ≤ 1 := by
          refine (degreeOf_homogPartBT_le k v _).trans ?_
          refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
          · refine (degreeOf_mul_le v _ _).trans ?_
            rw [(hSP_F v hv).1, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ v).trans ((degreeOf_killVarBT_le top4V v Q).trans (hMA v))
          · refine (degreeOf_mul_le v _ _).trans ?_
            rw [(hSP_F v hv).2, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ v).trans ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
        -- Pairwise cross & `Dr`-identity on `{1, 2, 3, 4}`!
        have hpd_1234 (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4)
            (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) (η : Vertex 5 → K) :=
          pair_and_dr_of_sing_polyCombo_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx hi hj hSP_F ha1 hk1 ha_lt hRem_lt η
        -- Factor `H = G * H'`, `L = G * L'`, `IsRelPrime H' L'`!
        obtain ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hrel, dG, dH', dL',
            hG_hom, hH'_hom, hL'_hom, hsumH, hsumL⟩ :=
          exists_coprime_homog_factorization_n0c hH_hom hL_hom hH_ne ha_ne
        have hG_MA (v : Vertex 4) : G.degreeOf v ≤ 1 := by
          have := hL_MA v; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
          have := hL_MA v; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hH'_MA_ne (v : Vertex 4) (hv : v ≠ lagW3 0) : H'.degreeOf v ≤ 1 := by
          have := hH_MA_ne v hv; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
        have hG_top : G.degreeOf top4V = 0 := by
          have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hH'_top : H'.degreeOf top4V = 0 := by
          have := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
        have hL'_top : L'.degreeOf top4V = 0 := by
          have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hpoly_ne_of_surj (i : Fin 5) (hsurj_i : ∀ w : Vertex 4 → K, ∃ η, ∀ v ≠ top4V, tauUp Q b η i v = w v)
            {P : MvPolynomial (Vertex 4) K} (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0) :
            aeval (tauUpPoly Q b i) P ≠ 0 := by
          intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
          obtain ⟨η, hη⟩ := hsurj_i w
          have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_n0c] at hev
          have hτ : (fun v ↦ eval η (tauUpPoly Q b i v)) = tauUp Q b η i := funext fun v ↦ eval_tauUpPoly Q b η i v
          rw [hτ] at hev
          have hag : eval (tauUp Q b η i) P = eval w P := by
            rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
            congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hvt : v = top4V
            · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hP_top)
              rw [hs0, pow_zero, pow_zero]
            · rw [hη v hvt]
          rw [hag] at hev; exact hw hev
        have hG_poly_ne (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) : aeval (tauUpPoly Q b i) G ≠ 0 :=
          hpoly_ne_of_surj i (hsurj234 i hi) hG_ne hG_top
        -- Step A: `W_{i, j}(H', L') = 0` for ALL `i, j ∈ {1, 2, 3, 4}` (via Theorem 3a on Face 1 when `l = 0`!)
        have hW_1234 (i j : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) :
            aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
            aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L' :=
          n0_case4_stepA_w1234 hg0 hW23 hDr_ne hDr_top hH_eq hL_eq hG_ne hL'_ne hG_MA hG_top hL'_top
            hsurj234 hsurj1_of_a012 hsurj1_14 hpoly_ne_of_surj hG_poly_ne hpd_1234 i j hi hj
        -- Step B: Prove `aeval (tauUpPoly Q b j) L' ≠ 0` for ALL `j ∈ S1N0_1 = {1, 2, 3, 4}`!
        have hL'_in (j : Fin 5) (hj : j ∈ S1N0_1) : aeval (tauUpPoly Q b j) L' ≠ 0 :=
          n0_case4_stepB_L'_in hg0 hW23 hL'_ne hH'_top hL'_top hrel hsurj234 hsurj1_of_a012 hsurj1_14
            hpoly_ne_of_surj hW_1234 j hj
        -- Step C: Translation invariance under `coupledKerImgClosure S_out S1N0_1 Q b`!
        have htrans : ∀ {d : Vertex 4 → K}, d ∈ coupledKerImgClosure S_out S1N0_1 Q b → ∀ w : Vertex 4 → K,
            eval (w + d) H' = eval w H' ∧ eval (w + d) L' = eval w L' :=
          transInv_of_coupledKerImgClosure_n0c hsurj_out hH'_top hL'_top hH'_ne hL'_ne hH'_hom hrel hL'_in
            fun i hi j hj η ↦ by
              have h1 := congrArg (MvPolynomial.eval η)
                (hW_1234 i j (hS_out_sub i hi) (mem_S1N0_1_cases_n0c j hj))
              simp only [map_mul, eval_aeval_n0c] at h1
              have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
                funext fun v ↦ eval_tauUpPoly Q b η m' v
              simpa only [hτ] using h1
        -- Step D: Common semi-invariance ratios `c1, c3, c4` on `{1, 2, 3, 4}`!
        have hfac_i (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
            ∃ ci : K, aeval (tauUpPoly Q b i) H' = C ci * aeval (tauUpPoly Q b 2) H' ∧
                      aeval (tauUpPoly Q b i) L' = C ci * aeval (tauUpPoly Q b 2) L' :=
          n0_case4_stepD_fac_i hH'_ne hH'_top hL'_top hH'_hom hL'_hom hrel hsurj234 hW_1234 hL'_in i hi
        choose c1 hc1H hc1L using hfac_i 1 (Or.inl rfl)
        choose c3 hc3H hc3L using hfac_i 3 (Or.inr (Or.inr (Or.inl rfl)))
        choose c4 hc4H hc4L using hfac_i 4 (Or.inr (Or.inr (Or.inr rfl)))
        have hc1_ne : c1 ≠ 0 := fun h0 ↦ hL'_in 1 (by decide) (by rw [hc1L, h0, map_zero, zero_mul])
        have hc3_ne : c3 ≠ 0 := fun h0 ↦ hL'_in 3 (by decide) (by rw [hc3L, h0, map_zero, zero_mul])
        have hc4_ne : c4 ≠ 0 := fun h0 ↦ hL'_in 4 (by decide) (by rw [hc4L, h0, map_zero, zero_mul])
        -- Step E: Helper to increment excess order whenever `H', L' ∈ K[X (lagW3 0)]`!
        have hstep_excess
            (hHL_l0 : ∀ v : Vertex 4, v ≠ lagW3 0 → H'.degreeOf v = 0 ∧ L'.degreeOf v = 0) :
            ∃ S P : MvPolynomial (Vertex 4) K, ∃ dS' : ℕ,
              S ≠ 0 ∧ homogPartBT dS' S ≠ 0 ∧ (∀ m < dS', homogPartBT m S = 0) ∧
              (∀ v : Vertex 4, v ≠ lagW3 0 → S.degreeOf v = 0 ∧ P.degreeOf v = 0) ∧
              ∀ m < dS' + (n + 1), homogPartBT m (S * B - P * A) = 0 := by
          let S_new := L' * S_p
          let P_new := L' * P_p + H'
          have hL'_part := homogPartBT_eq_self_of_isHomogeneous_n0c hL'_hom
          have hH'_part := homogPartBT_eq_self_of_isHomogeneous_n0c hH'_hom
          have hS_new_lt : ∀ m < dL' + dS, homogPartBT m S_new = 0 := fun m hm ↦
            homogPartBT_mul_lt_zero_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt hm
          have hS_new_d : homogPartBT (dL' + dS) S_new = L' * homogPartBT dS S_p := by
            rw [homogPartBT_mul_min_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt, hL'_part.1]
          have hS_new_d_ne : homogPartBT (dL' + dS) S_new ≠ 0 := by
            rw [hS_new_d]; exact mul_ne_zero hL'_ne hSd_ne
          have hS_new_ne : S_new ≠ 0 := mul_ne_zero hL'_ne hS_ne
          have hSP_new_F (v : Vertex 4) (hv : v ≠ lagW3 0) : S_new.degreeOf v = 0 ∧ P_new.degreeOf v = 0 := by
            constructor
            · exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [(hHL_l0 v hv).2, (hSP_F v hv).1]))
            · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le ?_ (le_of_eq (hHL_l0 v hv).1)))
              exact (degreeOf_mul_le v _ _).trans (by rw [(hHL_l0 v hv).2, (hSP_F v hv).2])
          refine ⟨S_new, P_new, dL' + dS, hS_new_ne, hS_new_d_ne, hS_new_lt, hSP_new_F, fun m hm ↦ ?_⟩
          have hRem_new : S_new * B - P_new * A = L' * Rem - H' * A := by dsimp only [S_new, P_new, Rem]; ring
          rw [hRem_new, homogPartBT_sub_n0c]
          have hdeg_eq : dL' + k = dH' + a_ord := by omega
          by_cases hlt : m < dL' + k
          · rw [homogPartBT_mul_lt_zero_n0c (k₁ := dL') (k₂ := k) (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt hlt,
              homogPartBT_mul_lt_zero_n0c (k₁ := dH') (k₂ := a_ord) (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt (by omega), sub_self]
          · have heq : m = dL' + k := by omega
            subst heq
            rw [homogPartBT_mul_min_n0c (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt,
              hdeg_eq, homogPartBT_mul_min_n0c (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt,
              hL'_part.1, hH'_part.1]
            change L' * H - H' * L = 0
            rw [hH_eq, hL_eq]
            ring
        -- Helper: `Pi.single v 1 ∈ coupledKerImgClosure S_out S1N0_1 Q b` kills `v` in BOTH `H'` and `L'`!
        have hdeg0_of_mem (v : Vertex 4)
            (hmem : (Pi.single v (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S_out S1N0_1 Q b) :
            H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
          have hkill (P : MvPolynomial (Vertex 4) K) (hPtr : ∀ w, eval (w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K)) P = eval w P) :
              P.degreeOf v = 0 := by
            have hk : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
              rw [eval_killVarBT]
              have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
                funext u; by_cases hu : u = v
                · subst hu; simp [update_self]
                · simp [hu, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hu]
              rw [← hupd]; exact hPtr w
            rw [← hk]; exact degreeOf_killVarBT_self v P
          exact ⟨hkill H' fun w ↦ (htrans (Submodule.smul_mem _ (-w v) hmem) w).1,
                 hkill L' fun w ↦ (htrans (Submodule.smul_mem _ (-w v) hmem) w).2⟩
        -- Dispatch the three subspace modes!
        rcases hmode with h14 | hW3 | ⟨l, ha0, ha1, ha2, ha3, ha4, ha5, hbot_E, hs0_E, hw20_E, hs3_E, hs2_E, hs1_E⟩
        · -- **Mode 1 (`14D` — Case B Outcome 3):** every `v ≠ lagW3 0` is killed immediately!
          refine hstep_excess fun v hv ↦ ?_
          by_cases hvt : v = top4V
          · exact ⟨hvt ▸ hH'_top, hvt ▸ hL'_top⟩
          · exact hdeg0_of_mem v (h14 (Pi.single v (1 : K))
              (by simp [Pi.single_eq_of_ne (Ne.symm hvt)]) (by simp [Pi.single_eq_of_ne (Ne.symm hv)]))
        · -- **Mode 2 (`W₃`-only — Case A Outcome 4 & Case B Outcome 4):**
          have hsupp_w3 : ∀ v : Vertex 4, v ≠ lagW3 0 → v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 →
              H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
            intro v h0 h1 h2 h3
            by_cases hvt : v = top4V
            · exact ⟨hvt ▸ hH'_top, hvt ▸ hL'_top⟩
            · refine hdeg0_of_mem v (hW3 (Pi.single v (1 : K)) (by simp [Pi.single_eq_of_ne (Ne.symm hvt)]) fun q ↦ ?_)
              fin_cases q
              · simp [Pi.single_eq_of_ne (Ne.symm h0)]
              · simp [Pi.single_eq_of_ne (Ne.symm h1)]
              · simp [Pi.single_eq_of_ne (Ne.symm h2)]
              · simp [Pi.single_eq_of_ne (Ne.symm h3)]
          have hH'_l0 := semiInv_w3_only_1234_n0c (Q := Q) (b := b) (c := 0) hg0 hg1 hg2 hg3
            (fun η i q ↦ by simpa using hW23 η i q)
            (fun v h0 h1 h2 h3 ↦ (hsupp_w3 v h0 h1 h2 h3).1)
            (hH'_MA_ne _ (by decide)) (hH'_MA_ne _ (by decide)) (hH'_MA_ne _ (by decide))
            hc1_ne hc3_ne hc4_ne hc1H hc3H hc4H
          have hL'_l0 := semiInv_w3_only_1234_n0c (Q := Q) (b := b) (c := 0) hg0 hg1 hg2 hg3
            (fun η i q ↦ by simpa using hW23 η i q)
            (fun v h0 h1 h2 h3 ↦ (hsupp_w3 v h0 h1 h2 h3).2)
            (hL'_MA _) (hL'_MA _) (hL'_MA _)
            hc1_ne hc3_ne hc4_ne hc1L hc3L hc4L
          exact hstep_excess fun v hv ↦ ⟨hH'_l0 v hv, hL'_l0 v hv⟩
        · -- **Mode 3 (`a 3 = a 4 = a 5 = 0` — BOTH Locus 3A (`l ≠ 0`) AND `a = 0` (`l = 0`)!):**
          exact hstep_excess (n0_case4_mode3_to_l0 hg0 hg1 hg2 hg3 ha0 ha1 ha2 ha3 ha4 ha5 hW23
            hDr_ne hDr_bot hDr_top hDr_diag hclose_P1_234 hH_eq hL_eq hH'_ne hL'_ne hH'_hom hL'_hom
            hH'_top hL'_top hH'_MA_ne hL'_MA hrel hG_poly_ne hpd_1234 hW_1234 htrans hdeg0_of_mem
            hc1_ne hc3_ne hc4_ne hc1H hc1L hc3H hc3L hc4H hc4L hbot_E hs0_E hw20_E hs3_E hs2_E hs1_E)

set_option maxHeartbeats 1200000 in
/-- **Pointwise `{1, 2, 3}` Closure on `SingData Q` for ALL `a : Fin 6 → K` once `c = 0` at `x`:**
Given a generic `x : Fin 4 → K` with `hαx`, `hAx`, `hDr_ne`, `g 0 = 0`, `g 1, g 2, g 3 ≠ 0`, and
`hc0 : ∀ p, eval (splitProfX Q x) (pderiv (singV p) Q) = 0`, `False` holds unconditionally
for EVERY `a : Fin 6 → K` (completely self-contained, independent of `polePath` and Lane `J_c`)! -/
theorem false_of_sing_w3SuppEq_123_of_c_zero_pointwise [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (hc0 : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0)
    (hg0 : eval (splitProfX Q x) (pderiv (lagW3 0) Q) = 0)
    (hg1 : eval (splitProfX Q x) (pderiv (lagW3 1) Q) ≠ 0)
    (hg2 : eval (splitProfX Q x) (pderiv (lagW3 2) Q) ≠ 0)
    (hg3 : eval (splitProfX Q x) (pderiv (lagW3 3) Q) ≠ 0) :
    False := by
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set a_vec : Fin 6 → K := fun r ↦ -eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)
  set g_vec : Fin 4 → K := fun q ↦ -eval (splitProfX Q x) (pderiv (lagW3 q) Q) / eval x (allDegA Q)
  have hg_0 : g_vec 0 = 0 := by dsimp only [g_vec]; rw [hg0, neg_zero, zero_div]
  have hg_1 : g_vec 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg1) hAx
  have hg_2 : g_vec 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg2) hAx
  have hg_3 : g_vec 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg3) hAx
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a_vec r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g_vec p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w23_of_c_zero_n0c hQ hΔ hW0 hW0R hSing hαx hAx hc0
  by_cases ha012 : a_vec 0 ≠ 0 ∨ a_vec 1 ≠ 0 ∨ a_vec 2 ≠ 0
  · -- **Case A (`a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0`):** committed `kerImgClosure_n0_a012_ne_zero_dichotomy`!
    have hsurj1 := surj_S1N0_1_of_n0_a012 Q b hg_0 hg_1 hg_2 hg_3 hW23 ha012
    have hle1 : kerImgClosure S1N0_1 Q b ≤ coupledKerImgClosure S1N0_1 S1N0_1 Q b :=
      kerImgClosure_le_coupled_n0c (Finset.Subset.refl _) (Finset.Subset.refl _) Q b
    rcases kerImgClosure_n0_a012_ne_zero_dichotomy Q b hg_0 hg_1 hg_2 hg_3 hW23 ha012 with
      hOut1 | ⟨lam, mu, hlam, hmu, ha_eq, hOut2⟩ | ⟨lam, hlam, ha_eq, hOut3⟩ | ⟨_, _, _, _, _, hOut4⟩
    · -- Outcome 1: `perp = {lagW3 0}` on `S1N0_1`!
      exact false_of_perp_fixed_F_n0c hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx
        (S := S1N0_1) (F := {lagW3 0}) (by decide) (lagW3 1) (by decide) (by decide)
        (by decide) hsurj1 (fun w ht hF ↦ hOut1 w ht (hF (lagW3 0) (by decide)))
    · -- Outcome 2: `perp = {lagW3 0, uCov15N0_2param}` on `S1N0_1` → `Dr(3) = Dr(2) ∧ Dr(4) = Dr(3)`!
      have hu_top : uCov15N0_2param g_vec lam mu top4V = 0 := by
        simp [uCov15N0_2param, show top4V ≠ singV 0 by decide, show top4V ≠ singV 1 by decide,
          show top4V ≠ singV 2 by decide, show top4V ≠ singV 3 by decide,
          show top4V ≠ w2V 3 by decide, show top4V ≠ w2V 4 by decide, show top4V ≠ w2V 5 by decide,
          show top4V ≠ lagW3 1 by decide, show top4V ≠ lagW3 2 by decide, show top4V ≠ lagW3 3 by decide]
      have hu_F : ∀ v ∈ ({lagW3 0} : Finset (Vertex 4)), uCov15N0_2param g_vec lam mu v = 0 := by
        intro v hv; rw [Finset.mem_singleton] at hv; subst hv
        simp [uCov15N0_2param, show lagW3 0 ≠ singV 0 by decide, show lagW3 0 ≠ singV 1 by decide,
          show lagW3 0 ≠ singV 2 by decide, show lagW3 0 ≠ singV 3 by decide,
          show lagW3 0 ≠ w2V 3 by decide, show lagW3 0 ≠ w2V 4 by decide, show lagW3 0 ≠ w2V 5 by decide,
          show lagW3 0 ≠ lagW3 1 by decide, show lagW3 0 ≠ lagW3 2 by decide, show lagW3 0 ≠ lagW3 3 by decide]
      have hu_l1 : uCov15N0_2param g_vec lam mu (lagW3 1) = g_vec 1 := by
        simp [uCov15N0_2param, show lagW3 1 ≠ singV 0 by decide, show lagW3 1 ≠ singV 1 by decide,
          show lagW3 1 ≠ singV 2 by decide, show lagW3 1 ≠ singV 3 by decide,
          show lagW3 1 ≠ w2V 3 by decide, show lagW3 1 ≠ w2V 4 by decide, show lagW3 1 ≠ w2V 5 by decide]
      have hu_l2 : uCov15N0_2param g_vec lam mu (lagW3 2) = g_vec 2 := by
        simp [uCov15N0_2param, show lagW3 2 ≠ singV 0 by decide, show lagW3 2 ≠ singV 1 by decide,
          show lagW3 2 ≠ singV 2 by decide, show lagW3 2 ≠ singV 3 by decide,
          show lagW3 2 ≠ w2V 3 by decide, show lagW3 2 ≠ w2V 4 by decide, show lagW3 2 ≠ w2V 5 by decide,
          show lagW3 2 ≠ lagW3 1 by decide]
      have hu_l3 : uCov15N0_2param g_vec lam mu (lagW3 3) = g_vec 3 := by
        simp [uCov15N0_2param, show lagW3 3 ≠ singV 0 by decide, show lagW3 3 ≠ singV 1 by decide,
          show lagW3 3 ≠ singV 2 by decide, show lagW3 3 ≠ singV 3 by decide,
          show lagW3 3 ≠ w2V 3 by decide, show lagW3 3 ≠ w2V 4 by decide, show lagW3 3 ≠ w2V 5 by decide,
          show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide]
      have hDr_sum := dr_sum_of_perp_fixed_F_and_uCov_n0c hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx
        (S := S1N0_1) (F := {lagW3 0}) (by decide) (lagW3 1) (by decide) (by decide)
        (by decide) (by decide) hsurj1 (uCov15N0_2param g_vec lam mu) hu_top hu_F
        (by rw [hu_l1]; exact hg_1)
        (fun i hi j hj η ↦ (uCov15N0_2param_dot_tauUp_eq Q b hg_0 lam mu ha_eq hW23 η hi).trans
          (uCov15N0_2param_dot_tauUp_eq Q b hg_0 lam mu ha_eq hW23 η hj).symm)
        (fun w ht hF horth ↦ hOut2 w ht (hF (lagW3 0) (by decide)) horth)
      have h23 (η : Vertex 5 → K) :
          eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
            (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
          eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
            (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
        have h := hDr_sum 2 (by decide) 3 (by decide) η
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
        rw [hu_F (lagW3 0) (by decide), hu_l1, hu_l2, hu_l3] at h
        simp only [zero_mul, zero_add, show (2 : Fin 5).succAbove 1 = 1 by decide,
          show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
          show (3 : Fin 5).succAbove 1 = 1 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
          show (3 : Fin 5).succAbove 3 = 4 by decide] at h
        exact mul_left_cancel₀ hg_2 (by linear_combination h)
      have h34 (η : Vertex 5 → K) :
          eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
            (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
          eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
            (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
        have h := hDr_sum 3 (by decide) 4 (by decide) η
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
        rw [hu_F (lagW3 0) (by decide), hu_l1, hu_l2, hu_l3] at h
        simp only [zero_mul, zero_add, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          show (4 : Fin 5).succAbove 1 = 1 by decide, show (4 : Fin 5).succAbove 2 = 2 by decide,
          show (4 : Fin 5).succAbove 3 = 3 by decide] at h
        exact mul_left_cancel₀ hg_3 (by linear_combination h)
      exact false_of_dr_23_34_eq_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx hc0 hDr_ne h23 h34
    · -- Outcome 3: proportional `a = ![lam*g 1, lam*g 2, lam*g 3, 0, 0, 0]` → Mode 3!
      refine false_of_sing_n0_case4 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hc0 hDr_ne
        hg_0 hg_1 hg_2 hg_3 hW23 (S_out := S1N0_1) (Or.inr ⟨rfl, ha012⟩)
        (Or.inr (Or.inr ⟨lam, by rw [ha_eq]; rfl, by rw [ha_eq]; rfl, by rw [ha_eq]; rfl,
          by rw [ha_eq]; rfl, by rw [ha_eq]; rfl, by rw [ha_eq]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩))
      · exact hle1 (hOut3 _ (by simp [show top4V ≠ bot4V by decide])
          (fun q ↦ by simp [lagW3_ne_bot4V_n0c q])
          (by simp [show singV 3 ≠ bot4V by decide, show w2V 3 ≠ bot4V by decide])
          (by simp [show singV 2 ≠ bot4V by decide, show w2V 4 ≠ bot4V by decide])
          (by simp [show singV 1 ≠ bot4V by decide, show w2V 5 ≠ bot4V by decide]))
      · exact hle1 (hOut3 _ (by simp [show top4V ≠ singV 0 by decide])
          (fun q ↦ by simp [lagW3_ne_singV_n0c q 0])
          (by simp [show singV 3 ≠ singV 0 by decide, show w2V 3 ≠ singV 0 by decide])
          (by simp [show singV 2 ≠ singV 0 by decide, show w2V 4 ≠ singV 0 by decide])
          (by simp [show singV 1 ≠ singV 0 by decide, show w2V 5 ≠ singV 0 by decide]))
      · exact hle1 (hOut3 _ (by simp [show top4V ≠ w2V 0 by decide])
          (fun q ↦ by simp [lagW3_ne_w2V_n0c q 0])
          (by simp [show singV 3 ≠ w2V 0 by decide, show w2V 3 ≠ w2V 0 by decide])
          (by simp [show singV 2 ≠ w2V 0 by decide, show w2V 4 ≠ w2V 0 by decide])
          (by simp [show singV 1 ≠ w2V 0 by decide, show w2V 5 ≠ w2V 0 by decide]))
      · exact hle1 (hOut3 _ (by simp [show top4V ≠ singV 3 by decide, show top4V ≠ w2V 3 by decide])
          (fun q ↦ by simp [lagW3_ne_singV_n0c q 3, lagW3_ne_w2V_n0c q 3])
          (by simp [show singV 3 ≠ w2V 3 by decide, show w2V 3 ≠ singV 3 by decide])
          (by simp [show singV 2 ≠ singV 3 by decide, show singV 2 ≠ w2V 3 by decide,
            show w2V 4 ≠ singV 3 by decide, show w2V 4 ≠ w2V 3 by decide])
          (by simp [show singV 1 ≠ singV 3 by decide, show singV 1 ≠ w2V 3 by decide,
            show w2V 5 ≠ singV 3 by decide, show w2V 5 ≠ w2V 3 by decide]))
      · exact hle1 (hOut3 _ (by simp [show top4V ≠ singV 2 by decide, show top4V ≠ w2V 4 by decide])
          (fun q ↦ by simp [lagW3_ne_singV_n0c q 2, lagW3_ne_w2V_n0c q 4])
          (by simp [show singV 3 ≠ singV 2 by decide, show singV 3 ≠ w2V 4 by decide,
            show w2V 3 ≠ singV 2 by decide, show w2V 3 ≠ w2V 4 by decide])
          (by simp [show singV 2 ≠ w2V 4 by decide, show w2V 4 ≠ singV 2 by decide])
          (by simp [show singV 1 ≠ singV 2 by decide, show singV 1 ≠ w2V 4 by decide,
            show w2V 5 ≠ singV 2 by decide, show w2V 5 ≠ w2V 4 by decide]))
      · exact hle1 (hOut3 _ (by simp [show top4V ≠ singV 1 by decide, show top4V ≠ w2V 5 by decide])
          (fun q ↦ by simp [lagW3_ne_singV_n0c q 1, lagW3_ne_w2V_n0c q 5])
          (by simp [show singV 3 ≠ singV 1 by decide, show singV 3 ≠ w2V 5 by decide,
            show w2V 3 ≠ singV 1 by decide, show w2V 3 ≠ w2V 5 by decide])
          (by simp [show singV 2 ≠ singV 1 by decide, show singV 2 ≠ w2V 5 by decide,
            show w2V 4 ≠ singV 1 by decide, show w2V 4 ≠ w2V 5 by decide])
          (by simp [show singV 1 ≠ w2V 5 by decide, show w2V 5 ≠ singV 1 by decide]))
    · -- Outcome 4: `W₃`-only on `S1N0_1` → Mode 2!
      exact false_of_sing_n0_case4 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hc0 hDr_ne
        hg_0 hg_1 hg_2 hg_3 hW23 (S_out := S1N0_1) (Or.inr ⟨rfl, ha012⟩)
        (Or.inr (Or.inl fun w ht hw3 ↦ hle1 (hOut4 w ht hw3)))
  · -- `a 0 = a 1 = a 2 = 0`!
    push Not at ha012
    obtain ⟨ha0, ha1, ha2⟩ := ha012
    have hsurj0 := surj_S1N0_of_n0 Q b hg_0 hg_1 hg_2 hg_3 hW23
    have hle0 : kerImgClosure S1N0 Q b ≤ coupledKerImgClosure S1N0 S1N0_1 Q b :=
      kerImgClosure_le_coupled_n0c (Finset.Subset.refl _) (by decide) Q b
    have hw20_E : (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S1N0 S1N0_1 Q b :=
      w2V0_mem_coupled_n0c Q b hg_0 hW23
    by_cases ha_ne : ∃ r : Fin 6, a_vec r ≠ 0
    · -- **Case B (`a 0 = a 1 = a 2 = 0` and `∃ r, a r ≠ 0`):** committed `kerImgClosure_n0_a012_zero_dichotomy`!
      rcases kerImgClosure_n0_a012_zero_dichotomy Q b hg_0 hg_1 hg_2 hg_3 hW23 ha0 ha1 ha2 ha_ne with
        hOut1 | ⟨ha34, ha5_ne, hOut2⟩ | ⟨ha34, ha5_0, ha4_ne, hOut3⟩ | ⟨_, _, _, _, _, hOut4⟩
      · -- Outcome 1: `perp = {w2V 0, lagW3 0, lagW3 1}` on `S1N0`!
        exact false_of_perp_fixed_F_n0c hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx
          (S := S1N0) (F := {w2V 0, lagW3 0, lagW3 1}) (by decide) (lagW3 2) (by decide) (by decide)
          (by decide) hsurj0 (fun w ht hF ↦ hOut1 w ht (hF (w2V 0) (by decide))
            (hF (lagW3 0) (by decide)) (hF (lagW3 1) (by decide)))
      · -- Outcome 2: `perp = {w2V 0, lagW3 0, lagW3 1, uCov15N0}` on `S1N0` → `Dr(3) = Dr(2) ∧ Dr(4) = Dr(3)`!
        have hu_top : uCov15N0 g_vec (a_vec 4) top4V = 0 := by
          simp [uCov15N0, show top4V ≠ singV 0 by decide, show top4V ≠ w2V 3 by decide,
            show top4V ≠ w2V 4 by decide, show top4V ≠ w2V 5 by decide,
            show top4V ≠ lagW3 2 by decide, show top4V ≠ lagW3 3 by decide]
        have hu_F : ∀ v ∈ ({w2V 0, lagW3 0, lagW3 1} : Finset (Vertex 4)), uCov15N0 g_vec (a_vec 4) v = 0 := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;>
            simp [uCov15N0, show w2V 0 ≠ singV 0 by decide, show w2V 0 ≠ w2V 3 by decide,
              show w2V 0 ≠ w2V 4 by decide, show w2V 0 ≠ w2V 5 by decide,
              show w2V 0 ≠ lagW3 2 by decide, show w2V 0 ≠ lagW3 3 by decide,
              show lagW3 0 ≠ singV 0 by decide, show lagW3 0 ≠ w2V 3 by decide,
              show lagW3 0 ≠ w2V 4 by decide, show lagW3 0 ≠ w2V 5 by decide,
              show lagW3 0 ≠ lagW3 2 by decide, show lagW3 0 ≠ lagW3 3 by decide,
              show lagW3 1 ≠ singV 0 by decide, show lagW3 1 ≠ w2V 3 by decide,
              show lagW3 1 ≠ w2V 4 by decide, show lagW3 1 ≠ w2V 5 by decide,
              show lagW3 1 ≠ lagW3 2 by decide, show lagW3 1 ≠ lagW3 3 by decide]
        have hu_l2 : uCov15N0 g_vec (a_vec 4) (lagW3 2) = g_vec 2 := by
          simp [uCov15N0, show lagW3 2 ≠ singV 0 by decide, show lagW3 2 ≠ w2V 3 by decide,
            show lagW3 2 ≠ w2V 4 by decide, show lagW3 2 ≠ w2V 5 by decide]
        have hu_l3 : uCov15N0 g_vec (a_vec 4) (lagW3 3) = g_vec 3 := by
          simp [uCov15N0, show lagW3 3 ≠ singV 0 by decide, show lagW3 3 ≠ w2V 3 by decide,
            show lagW3 3 ≠ w2V 4 by decide, show lagW3 3 ≠ w2V 5 by decide,
            show lagW3 3 ≠ lagW3 2 by decide]
        have hDr_sum := dr_sum_of_perp_fixed_F_and_uCov_n0c hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx
          (S := S1N0) (F := {w2V 0, lagW3 0, lagW3 1}) (by decide) (lagW3 2) (by decide) (by decide)
          (by decide) (by decide) hsurj0 (uCov15N0 g_vec (a_vec 4)) hu_top hu_F
          (by rw [hu_l2]; exact hg_2)
          (fun i hi j hj η ↦ (uCov15N0_dot_tauUp_eq Q b hg_0 hW23 ha0 ha1 ha2 ha34 η hi).trans
            (uCov15N0_dot_tauUp_eq Q b hg_0 hW23 ha0 ha1 ha2 ha34 η hj).symm)
          (fun w ht hF horth ↦ hOut2 w ht (hF (w2V 0) (by decide))
            (hF (lagW3 0) (by decide)) (hF (lagW3 1) (by decide)) horth)
        have h23 (η : Vertex 5 → K) :
            eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
              (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
            eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
              (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
          have h := hDr_sum 2 (by decide) 3 (by decide) η
          rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
          rw [hu_F (lagW3 0) (by decide), hu_F (lagW3 1) (by decide), hu_l2, hu_l3] at h
          simp only [zero_mul, zero_add, show (2 : Fin 5).succAbove 2 = 3 by decide,
            show (2 : Fin 5).succAbove 3 = 4 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
            show (3 : Fin 5).succAbove 3 = 4 by decide] at h
          exact mul_left_cancel₀ hg_2 (by linear_combination h)
        have h34 (η : Vertex 5 → K) :
            eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
              (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
            eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
              (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
          have h := hDr_sum 3 (by decide) 4 (by decide) η
          rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
          rw [hu_F (lagW3 0) (by decide), hu_F (lagW3 1) (by decide), hu_l2, hu_l3] at h
          simp only [zero_mul, zero_add, show (3 : Fin 5).succAbove 2 = 2 by decide,
            show (3 : Fin 5).succAbove 3 = 4 by decide, show (4 : Fin 5).succAbove 2 = 2 by decide,
            show (4 : Fin 5).succAbove 3 = 3 by decide] at h
          exact mul_left_cancel₀ hg_3 (by linear_combination h)
        exact false_of_dr_23_34_eq_n0c hQ hα hΔ hW0 hW0R hSing hαx hAx hc0 hDr_ne h23 h34
      · -- Outcome 3: coupled Face-1 lifts fill ALL 14D `{w top4V = 0 ∧ w (lagW3 0) = 0}` → Mode 1!
        exact false_of_sing_n0_case4 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hc0 hDr_ne
          hg_0 hg_1 hg_2 hg_3 hW23 (S_out := S1N0) (Or.inl rfl)
          (Or.inl (ker_f1_3B_lifts_n0c Q b hg_0 hg_1 hg_2 hg_3 hW23 ha0 ha1 ha2 ha5_0 ha34 ha4_ne hOut3))
      · -- Outcome 4: `W₃`-only + `w2V0_mem_coupled_n0c` → Mode 2!
        refine false_of_sing_n0_case4 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hc0 hDr_ne
          hg_0 hg_1 hg_2 hg_3 hW23 (S_out := S1N0) (Or.inl rfl) (Or.inr (Or.inl fun w ht hw3 ↦ ?_))
        have hw' : w - w (w2V 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S1N0 S1N0_1 Q b :=
          hle0 (hOut4 _ (by simp [ht, show top4V ≠ w2V 0 by decide]) (by simp)
            (fun q ↦ by simp [hw3 q, lagW3_ne_w2V_n0c q 0]))
        have heq : w = (w - w (w2V 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K)) +
            w (w2V 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) := by abel
        rw [heq]; exact Submodule.add_mem _ hw' (Submodule.smul_mem _ _ hw20_E)
    · -- **Case C (`∀ r : Fin 6, a r = 0`):** direct weight-`≤ 2` kernel lifts + `w2V0_mem_coupled_n0c` → Mode 3 (`l = 0`)!
      push Not at ha_ne
      have hlift_low (v : Vertex 4) (i j : Fin 5) (hi : i ∈ S1N0) (hj : j ∈ S1N0_1)
          (hwt : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) i true v : Vertex 5) ≤ 2)
          (hj0 : (Fin.insertNth (α := fun _ ↦ Bool) i true v : Vertex 5) j = false) :
          (Pi.single v (1 : K) : Vertex 4 → K) ∈ coupledKerImgClosure S1N0 S1N0_1 Q b := by
        let u₅ : Vertex 5 := Fin.insertNth (α := fun _ ↦ Bool) i true v
        let η : Vertex 5 → K := Pi.single u₅ (1 : K)
        have hker : tauUp Q b η j = 0 := by
          funext v'
          rcases v_cases_tauUp_n0c j v' with rfl | rfl | rfl | rfl | rfl | hlt
          · exact tauUp_top Q b η j
          · rw [hW23]; refine add_eq_zero_iff_eq_neg.mpr ?_; simp only [ha_ne, zero_mul, Finset.sum_const_zero]
            symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun p _ ↦ ?_)
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (j.succAbove 0) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c j 0 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · rw [hW23]; refine add_eq_zero_iff_eq_neg.mpr ?_; simp only [ha_ne, zero_mul, Finset.sum_const_zero]
            symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun p _ ↦ ?_)
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (j.succAbove 1) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c j 1 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · rw [hW23]; refine add_eq_zero_iff_eq_neg.mpr ?_; simp only [ha_ne, zero_mul, Finset.sum_const_zero]
            symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun p _ ↦ ?_)
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (j.succAbove 2) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c j 2 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · rw [hW23]; refine add_eq_zero_iff_eq_neg.mpr ?_; simp only [ha_ne, zero_mul, Finset.sum_const_zero]
            symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun p _ ↦ ?_)
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (j.succAbove 3) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c j 3 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · unfold tauUp; rw [ite_eq_left hlt]
            have hne : Fin.insertNth (α := fun _ ↦ Bool) j true v' ≠ u₅ := fun h ↦ by
              dsimp only [u₅] at h; have := congrFun h j; rw [Fin.insertNth_apply_same, hj0] at this; exact Bool.noConfusion this
            simp [η, Pi.single_eq_of_ne hne]
        have hm := coupledKerImgClosure_base_n0c hi hj hker
        have himg : tauUp Q b η i = Pi.single v (1 : K) := by
          funext v'
          rcases v_cases_tauUp_n0c i v' with rfl | rfl | rfl | rfl | rfl | hlt
          · have hvt : top4V ≠ v := fun h ↦ by
              subst h; have h5 := wt_ins_true_top_n0c i; omega
            rw [Pi.single_eq_of_ne hvt]; exact tauUp_top Q b η i
          · have hne_v : lagW3 0 ≠ v := fun h ↦ by
              subst h; have h4 := wt_ins_true_lagW3_n0c i 0; omega
            rw [Pi.single_eq_of_ne hne_v, hW23]; simp only [ha_ne, zero_mul, Finset.sum_const_zero, zero_add]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (i.succAbove 0) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c i 0 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · have hne_v : lagW3 1 ≠ v := fun h ↦ by
              subst h; have h4 := wt_ins_true_lagW3_n0c i 1; omega
            rw [Pi.single_eq_of_ne hne_v, hW23]; simp only [ha_ne, zero_mul, Finset.sum_const_zero, zero_add]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (i.succAbove 1) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c i 1 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · have hne_v : lagW3 2 ≠ v := fun h ↦ by
              subst h; have h4 := wt_ins_true_lagW3_n0c i 2; omega
            rw [Pi.single_eq_of_ne hne_v, hW23]; simp only [ha_ne, zero_mul, Finset.sum_const_zero, zero_add]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (i.succAbove 2) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c i 2 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · have hne_v : lagW3 3 ≠ v := fun h ↦ by
              subst h; have h4 := wt_ins_true_lagW3_n0c i 3; omega
            rw [Pi.single_eq_of_ne hne_v, hW23]; simp only [ha_ne, zero_mul, Finset.sum_const_zero, zero_add]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hne : Fin.insertNth (α := fun _ ↦ Bool) (i.succAbove 3) false (lagW3 p) ≠ u₅ := fun h ↦ by
              have h3 := wt_ins_false_lagW3_n0c i 3 p; rw [h] at h3; dsimp only [u₅] at h3; omega
            simp [η, Pi.single_eq_of_ne hne]
          · unfold tauUp; rw [ite_eq_left hlt]
            by_cases hvv : v' = v
            · subst hvv; simp [η, u₅]
            · have hne : Fin.insertNth (α := fun _ ↦ Bool) i true v' ≠ u₅ := fun h ↦
                hvv (by have := congrArg (Fin.removeNth i) h; simpa [u₅, Fin.removeNth_insertNth] using this)
              simp [η, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hvv]
        rwa [himg] at hm
      exact false_of_sing_n0_case4 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hc0 hDr_ne
        hg_0 hg_1 hg_2 hg_3 hW23 (S_out := S1N0) (Or.inl rfl)
        (Or.inr (Or.inr ⟨0, by rw [ha_ne 0, zero_mul], by rw [ha_ne 1, zero_mul], by rw [ha_ne 2, zero_mul],
          ha_ne 3, ha_ne 4, ha_ne 5,
          hlift_low bot4V 2 3 (by decide) (by decide) (by decide) (by decide),
          hlift_low (singV 0) 4 3 (by decide) (by decide) (by decide) (by decide),
          hw20_E,
          by simpa using hlift_low (singV 3) 2 3 (by decide) (by decide) (by decide) (by decide),
          by simpa using hlift_low (singV 2) 4 3 (by decide) (by decide) (by decide) (by decide),
          by simpa using hlift_low (singV 1) 2 3 (by decide) (by decide) (by decide) (by decide)⟩))

set_option maxHeartbeats 800000 in
/-- **Master Theorem 2 (`{1, 2, 3}` Closure on `SingData Q` with `c = 0` — 100% Unconditional & Self-Contained!):**
For EVERY `SingData Q` with `clearedGradX Q (lagW3 0) = 0`, `clearedGradX Q (lagW3 q) ≠ 0`
for `q ∈ {1, 2, 3}`, and `∀ p, clearedGradX Q (singV p) = 0`, `False` holds unconditionally
(requires NEITHER `polePath` NOR Lane `J_c`, and imports ONLY committed modules)! -/
theorem false_of_sing_w3SuppEq_123_of_c_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hc : ∀ p : Fin 4, clearedGradX Q (singV p) = 0)
    (hg0 : clearedGradX Q (lagW3 0) = 0)
    (hg1 : clearedGradX Q (lagW3 1) ≠ 0)
    (hg2 : clearedGradX Q (lagW3 2) ≠ 0)
    (hg3 : clearedGradX Q (lagW3 3) ≠ 0) :
    False := by
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCQ
  have hren_ne {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0) : rename Fin.succ F ≠ 0 := fun h0 ↦
    hF (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := by
    intro h0
    have hev (x' : Fin 4 → K) : eval (midTriple x') (allDegAlpha Q) * x' 0 +
        eval (midTriple x') (allDegGamma Q) = 0 := by
      have hx' := congrArg (MvPolynomial.eval x') h0; unfold allDegA at hx'
      have hmx : x' ∘ Fin.succ = midTriple x' := by funext i; fin_cases i <;> rfl
      simpa [eval_rename, hmx] using hx'
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
    have h1 := hev ![1, m 0, m 1, m 2]; have h2 := hev ![0, m 0, m 1, m 2]
    have hm1 : midTriple ![1, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    have hm2 : midTriple ![0, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    rw [hm1] at h1; rw [hm2] at h2
    simp only [Matrix.cons_val_zero] at h1 h2
    exact hm (by linear_combination h1 - h2)
  let P_big : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha Q) * allDegA Q * rename Fin.succ Dp *
    clearedGradX Q (lagW3 1) * clearedGradX Q (lagW3 2) * clearedGradX Q (lagW3 3)
  have hP_big_ne : P_big ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hren_ne hα) hA_ne) (hren_ne hDp_ne)) hg1) hg2) hg3
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_big_ne
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [P_big, map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨hαx, hAx⟩, hDp_m⟩, hgx1⟩, hgx2⟩, hgx3⟩ := hx
  have hDr_ne := hDp_spec (midTriple x) hDp_m
  have hc0 (p : Fin 4) : eval (splitProfX Q x) (pderiv (singV p) Q) = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) (hc p)
    rw [map_zero, eval_clearedGradX Q (singV p) x hαx] at hcg
    exact (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
  have hg_0 : eval (splitProfX Q x) (pderiv (lagW3 0) Q) = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) hg0
    rw [map_zero, eval_clearedGradX Q (lagW3 0) x hαx] at hcg
    exact (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
  have hg_1 : eval (splitProfX Q x) (pderiv (lagW3 1) Q) ≠ 0 := by
    rw [eval_clearedGradX Q (lagW3 1) x hαx] at hgx1; exact right_ne_zero_of_mul hgx1
  have hg_2 : eval (splitProfX Q x) (pderiv (lagW3 2) Q) ≠ 0 := by
    rw [eval_clearedGradX Q (lagW3 2) x hαx] at hgx2; exact right_ne_zero_of_mul hgx2
  have hg_3 : eval (splitProfX Q x) (pderiv (lagW3 3) Q) ≠ 0 := by
    rw [eval_clearedGradX Q (lagW3 3) x hαx] at hgx3; exact right_ne_zero_of_mul hgx3
  exact false_of_sing_w3SuppEq_123_of_c_zero_pointwise hQ hα hΔ hW0 hW0R hA1 hB1 hSing
    hαx hAx hDr_ne hc0 hg_0 hg_1 hg_2 hg_3

/-- **Mirror Theorem 2 (`{0, 1, 2}` Closure on `SingData Q` with `c = 0` via `revDirPoly`):**
For EVERY `SingData Q` with `clearedGradX Q (lagW3 3) = 0`, `clearedGradX Q (lagW3 q) ≠ 0`
for `q ∈ {0, 1, 2}`, and `∀ p, clearedGradX Q (singV p) = 0`, `False` holds unconditionally! -/
theorem false_of_sing_w3SuppEq_012_of_c_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hc : ∀ p : Fin 4, clearedGradX Q (singV p) = 0)
    (hg3 : clearedGradX Q (lagW3 3) = 0)
    (hg0 : clearedGradX Q (lagW3 0) ≠ 0)
    (hg1 : clearedGradX Q (lagW3 1) ≠ 0)
    (hg2 : clearedGradX Q (lagW3 2) ≠ 0) :
    False :=
  false_of_sing_w3SuppEq_123_of_c_zero
    (isBHCCPoly_revDirPoly hQ)
    (by rw [allDegAlpha_revDirPoly]; exact hα)
    (by rw [allDegDisc_revDirPoly, hΔ])
    (by rw [wronskian0_revDirPoly, hW0])
    (by rw [wronskian0_complementPoly_revDirPoly, hW0R])
    (by rw [clearedA1_revDirPoly, hA1])
    (by rw [clearedB1_revDirPoly, hB1])
    (fun x₀ x₁ x₂ x₃ hgen v₂ hv₂ ↦ by
      rw [genericPoleTriple_revDirPoly_iff] at hgen
      rw [layeredGradA_revDirPoly, layeredGradB_revDirPoly,
        layeredGradA_revDirPoly, layeredGradB_revDirPoly,
        show revVertex bot4V = bot4V by decide]
      exact hSing x₀ x₁ x₂ x₃ hgen (revVertex v₂)
        (((by decide : ∀ v : Vertex 4, Cube.weight (revVertex v) = Cube.weight v) v₂).trans hv₂))
    (fun p ↦ by
      rw [clearedGradX_revDirPoly,
        (by decide : ∀ q : Fin 4, revVertex (singV q) = singV q.rev) p]
      exact hc p.rev)
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg3)
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg2)
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg1)
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg0)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
