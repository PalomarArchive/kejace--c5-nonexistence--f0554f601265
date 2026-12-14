module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingPolePath
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertHole1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3N1Alg

/-!
# World II, Subcase S2, `Sing`: Complete Unconditional Closure of `{0, 2, 3}` & `{0, 1, 3}` (`World2S2ZSparsePartialW3N1Close`)

Implements **Theorem 3** of `docs/conjectures/o1-s2z-pilot-g3-uncond.md` in 100% pure-kernel Lean 4
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`),
unconditionally closing **all 2,048 supports** of `{0, 2, 3}` and `{0, 1, 3}` (`n₀ ∈ {1, 2}`)
on Open Input #2 (`SingData Q`) — with ZERO genericity, ZERO `layBPerturb`, and ZERO `FlatBot`!

## Structure
1. **Section 1 — Universal Two-Coordinate `Dr` Kill on `SingData Q` (`false_of_dr_two_coords_vanish_of_sing`):**
   - For ANY `SingData Q` (which has `2 ≤ r := globalMinOrderBT hCQ` by `two_le_globalMinOrderBT_of_sing`)
     at a point `x : Fin 4 → K` with `hαx`, `hAx`, `hDr_ne`, and `c = 0` (`∀ p, eval (splitProfX Q x) (pderiv (singV p) Q) = 0`),
     if `Dr` is independent of `{v : v q₁ = true}` AND `{v : v q₂ = true}` for any `q₁ ≠ q₂`, then `False`.
2. **Section 2 — Exact `poleC` Residue Elimination on `{0, 2, 3}` (`false_of_poleC_023_residue_of_sing`):**
   - Combines `polePath_p1_sum_eq_of_sing` on pairs `(3, 4)` and `(0, 3)` with `partial_frac_sum_eq_zero_of_pole`,
     `hTR3 : ∀ v, v 3 = true → Dr.degreeOf v = 0`, and `∃ v₀ ≠ bot4V, v₀ ≠ top4V, θ_{v₀} ≠ 0`:
     kills all singleton poles, rules out the `poleC ≡ 0` partitions `cPoly 0 = cPoly 3` and
     `cPoly 0 = cPoly 2 ∧ cPoly 1 = cPoly 3`, and on the sole surviving partition `{{0, 1}, {2, 3}}`
     extracts `∀ v, v 0 = true → Dr.degreeOf v = 0`, contradicting `false_of_dr_two_coords_vanish_of_sing`!
3. **Section 3 — Special-Locus `P₁` Witness & Master Theorem 3 (`exists_s2GZeroNorm_of_sing_w3SuppEq_023`):**
   - Case 1 (`∀ v ≠ bot4V, v ≠ top4V → poleThetaPoly Q v = 0`): Lemma 1.1
     (`exists_s2GZeroNorm_complementPoly_of_poleThetaPoly_zero`) immediately places
     `R := complementPoly Q` in Lane `J_c` (`∃ c, S2GZeroNorm (commonTranslatePoly c R)`).
   - Case 2 (`∃ v₀ ≠ bot4V, v₀ ≠ top4V, poleThetaPoly Q v₀ ≠ 0`): picks ONE generic `x`, reduces
     via `World2S2ZCertHole1.n1_on_special_locus_of_s2ZClosureBlockedPerturbed` to `c = 0` and
     the 1-parameter special locus, extracts the `P₁ = linFormV (uCov15N1 g a)` factorization
     witness for BOTH `a ≠ 0` and `a = 0`, feeds into `polePath_p1_sum_eq_of_sing` on `(3, 4)` and
     `(0, 3)` (deriving `hTR3` directly from `(3, 4)`), and closes via `false_of_poleC_023_residue_of_sing`!
   - Also exports `false_of_sing_w3SuppEq_023`, `exists_s2GZeroNorm_of_sing_w3SuppEq_013`, and
     `false_of_sing_w3SuppEq_013` (via `revDirPoly`).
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
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

variable {K : Type*} [Field K]

/-! ### Section 1: Universal Two-Coordinate `Dr` Kill on `SingData Q` -/

private theorem isHomog_sum_eq_n1c {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

private theorem eval_aeval_n1c {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (y : τ → K) :
    MvPolynomial.eval y (aeval f P) = MvPolynomial.eval (fun a ↦ MvPolynomial.eval y (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval_smul_of_isHomog_n1c {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d) (t : K) (w : σ → K) :
    eval (t • w) P = t ^ d * eval w P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : ∑ v ∈ s.support, s v = d := isHomog_sum_eq_n1c hP (MvPolynomial.mem_support_iff.mp hs)
  have hpr : (∏ v : σ, (t * w v) ^ s v) = t ^ d * ∏ v : σ, w v ^ s v := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ v : σ, s v = d := by
      rw [← hdeg]
      exact (Finset.sum_subset (Finset.subset_univ s.support) fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv).symm
    rw [hsum]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hpr]; ring

private theorem eval_shiftPolyBT_n1c {σ : Type*} [DecidableEq σ] (base w : σ → K) (F : MvPolynomial σ K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem eval₂_poly_ray_coeff_n1c {σ : Type*} [Fintype σ] [DecidableEq σ]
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
      isHomog_sum_eq_n1c (homogPartBT_isHomogeneous d F) (MvPolynomial.mem_support_iff.mp hs)
    rw [coeff_homogPartBT, ite_eq_left hsd]; congr 1
    exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero]

private theorem eval₂_poly_ray_eval_n1c {σ : Type*} (F : MvPolynomial σ K) (w : σ → K) (t : K) :
    (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X) F).eval t =
      eval (fun v ↦ t * w v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a v ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, eval_X, ih]; ring

private theorem midProf_add_n1c (m₁ m₂ : Fin 3 → K) (v : Vertex 4) :
    midProf (fun i ↦ m₁ i + m₂ i) v = midProf m₁ v + midProf m₂ v := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hw : weightFin5 v = 0 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 4 := Fin.ext h; simp [midProf, hw]

private theorem midProf_smul_n1c (t : K) (Δ : Fin 3 → K) (v : Vertex 4) :
    midProf (fun i ↦ t * Δ i) v = t * midProf Δ v := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hw : weightFin5 v = 0 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 4 := Fin.ext h; simp [midProf, hw]

private theorem eval_homogPartBT_trans_of_globalMinOrder_n1c [Infinite K]
    {F : MvPolynomial (Vertex 4) K} {r : ℕ}
    (hvan : ∀ (m' : Fin 3 → K) (k : ℕ), k < r → homogPartBT k (shiftPolyBT (midProf m') F) = 0)
    (m Δm : Fin 3 → K) (w : Vertex 4 → K) :
    eval (fun v ↦ w v + midProf Δm v) (homogPartBT r (shiftPolyBT (midProf m) F)) =
      eval w (homogPartBT r (shiftPolyBT (midProf m) F)) := by
  let P2 : MvPolynomial (Fin 2) K :=
    MvPolynomial.eval₂ MvPolynomial.C
      (fun v ↦ MvPolynomial.C (midProf m v) + MvPolynomial.C (midProf Δm v) * X 0 +
        MvPolynomial.C (w v) * X 1) F
  have hP2_eval_gen (G : MvPolynomial (Vertex 4) K) (u t : K) :
      eval ![u, t] (MvPolynomial.eval₂ MvPolynomial.C
        (fun v ↦ MvPolynomial.C (midProf m v) + MvPolynomial.C (midProf Δm v) * X 0 +
          MvPolynomial.C (w v) * X 1) G) =
      eval (fun v ↦ midProf m v + u * midProf Δm v + t * w v) G := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, ih]; ring
  have hP2_eval (u t : K) : eval ![u, t] P2 =
      eval (fun v ↦ midProf m v + u * midProf Δm v + t * w v) F := hP2_eval_gen F u t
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
          dsimp only [q1]
          induction P2 using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p i ih =>
            fin_cases i <;>
              simp [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                map_mul, eval_X, ih]
        rw [h1, hP2_eval, eval₂_poly_ray_eval_n1c, eval_shiftPolyBT_n1c]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
        rw [midProf_add_n1c, midProf_smul_n1c]; ring
      rw [hq_eq, eval₂_poly_ray_coeff_n1c, hvan _ b hb, map_zero]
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
      eval (fun v ↦ w v + midProf Δm v) (homogPartBT r (shiftPolyBT (midProf m) F)) := by
    have heq : qDiag = MvPolynomial.eval₂ Polynomial.C
        (fun v ↦ Polynomial.C (w v + midProf Δm v) * Polynomial.X) (shiftPolyBT (midProf m) F) :=
      Polynomial.funext fun t ↦ by
        have h1 : qDiag.eval t = eval ![t, t] P2 := by
          dsimp only [qDiag]
          induction P2 using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p i ih =>
            fin_cases i <;> simp [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_X, map_mul, eval_X, ih]
        rw [h1, hP2_eval, eval₂_poly_ray_eval_n1c, eval_shiftPolyBT_n1c]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ by ring)
    rw [heq, eval₂_poly_ray_coeff_n1c]
  have hAxis_eq : qAxis.coeff r = eval w (homogPartBT r (shiftPolyBT (midProf m) F)) := by
    have heq : qAxis = MvPolynomial.eval₂ Polynomial.C
        (fun v ↦ Polynomial.C (w v) * Polynomial.X) (shiftPolyBT (midProf m) F) :=
      Polynomial.funext fun t ↦ by
        have h1 : qAxis.eval t = eval ![0, t] P2 := by
          dsimp only [qAxis]
          induction P2 using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p i ih =>
            fin_cases i <;>
              simp [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_zero, Polynomial.eval_X,
                map_mul, eval_X, ih]
        rw [h1, hP2_eval, eval₂_poly_ray_eval_n1c, eval_shiftPolyBT_n1c]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ by ring)
    rw [heq, eval₂_poly_ray_coeff_n1c]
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

private theorem coeff_mul_deg_le_n1c {p q : Polynomial K} {m n : ℕ} {A B : K}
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

private theorem coeff_linear_pow_n1c (a b : K) : ∀ n : ℕ,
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
    simpa [pow_succ] using coeff_mul_deg_le_n1c ih.1 ih.2 hlin.1 hlin.2

private theorem coeff_prod_linear_pow_n1c {ι : Type*} [DecidableEq ι] (S : Finset ι)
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
    have h1 := coeff_linear_pow_n1c (a i) (b i) (e i)
    exact coeff_mul_deg_le_n1c h1.1 h1.2 ih.1 ih.2

private theorem transInv_of_kerImgClosure_n1c [Infinite K] {S : Finset (Fin 5)}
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
  classical
  have htop_ev (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (w : Vertex 4 → K) :
      eval w P = eval (update w top4V 0) P := by
    have hk : killVarBT top4V P = P := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
    rw [← eval_killVarBT, hk]
  intro e he
  have hinv := invariant_of_mem_kerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top)
    hSURJ hpair he
  set sH := shiftPolyBT e H'
  set sL := shiftPolyBT e L'
  have hsH_ev (w : Vertex 4 → K) : eval w sH = eval (w + e) H' := eval_shiftPolyBT_n1c e w H'
  have hsL_ev (w : Vertex 4 → K) : eval w sL = eval (w + e) L' := eval_shiftPolyBT_n1c e w L'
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
          have h1_gen (P : MvPolynomial (Vertex 4) K) :
              (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (e v)) P).eval t =
                eval (t • w + e) P := by
            induction P using MvPolynomial.induction_on with
            | C a => simp
            | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
            | mul_X p v ih =>
              simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
                Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, ih]; ring
          have h1 : pH.eval t = eval (t • w + e) H' := h1_gen H'
          have h2 : pD.eval t = eval (t • w) D := by
            simpa [Pi.smul_def, smul_eq_mul] using eval₂_poly_ray_eval_n1c D w t
          have h3 := congrArg (MvPolynomial.eval (t • w)) hD
          rw [hsH_ev, map_mul, eval_smul_of_isHomog_n1c hH'hom t w] at h3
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
            isHomog_sum_eq_n1c hH'hom (MvPolynomial.mem_support_iff.mp hs)
          have hpr := coeff_prod_linear_pow_n1c s.support w e (fun v ↦ s v)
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
          rw [add_zero, hpH_top.2] at h0
          have h0' : eval w H' = (pD * (Polynomial.C (eval w H') * Polynomial.X ^ dH')).coeff (dH' + 0) := by
            simpa using h0
          rw [hpD_coeff 0] at h0'
          rw [Polynomial.coeff_one_zero]
          exact mul_right_cancel₀ hw (by linear_combination -h0')
        | succ j =>
          have hj := congrArg (fun p : Polynomial K ↦ p.coeff (dH' + (j + 1))) hpH_eq
          rw [hpH_top.1 _ (by omega), hpD_coeff (j + 1)] at hj
          rw [Polynomial.coeff_one, ite_eq_right (by omega : j + 1 ≠ 0)]
          exact (mul_eq_zero.mp hj.symm).resolve_right hw
      have hev1 := congrArg (fun p : Polynomial K ↦ p.eval 1) hpD1
      rw [Polynomial.eval_one, eval₂_poly_ray_eval_n1c] at hev1
      simpa using hev1
    exact sub_eq_zero.mp hD_sub
  have hsH_eq : sH = H' := by rw [hD, hD_eq1, mul_one]
  have hsL_eq : sL = L' := mul_left_cancel₀ hH'_ne (by rw [← hprod, hsH_eq, mul_comm])
  intro w
  exact ⟨by rw [← hsH_ev, hsH_eq], by rw [← hsL_ev, hsL_eq]⟩

private theorem pderiv_comm_n1c {σ : Type*} [DecidableEq σ] (u v : σ) (F : MvPolynomial σ K) :
    pderiv u (pderiv v F) = pderiv v (pderiv u F) := by
  ext s
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, huv, Ne.symm huv, ite_false, add_zero,
      add_assoc, add_comm (Finsupp.single u 1)]
    ring

private theorem pderiv_bot4V_eq_botTop_n1c {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    pderiv bot4V Q = botTopC10 Q + X top4V * botTopC11 Q := by
  have hdeg : (pderiv bot4V Q).degreeOf top4V ≤ 1 :=
    (pderiv_degreeOf_le_bt bot4V top4V Q).trans (hMA top4V)
  have hsplit := eq_killVarBT_add_X_mul_pderiv hdeg
  have h10 : killVarBT top4V (pderiv bot4V Q) = botTopC10 Q := by
    unfold botTopC10
    ext s; rw [coeff_killVarBT, coeff_pderiv, coeff_pderiv, coeff_killVarBT]
    have hne : top4V ≠ bot4V := by decide
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
    split_ifs <;> simp
  have h11 : pderiv top4V (pderiv bot4V Q) = botTopC11 Q := by
    unfold botTopC11; exact pderiv_comm_n1c top4V bot4V Q
  rw [h10, h11] at hsplit; exact hsplit

private theorem botTop_deg_bot_top_n1c {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    ((botTopC11 Q).degreeOf bot4V = 0 ∧ (botTopC11 Q).degreeOf top4V = 0) ∧
    ((botTopC10 Q).degreeOf bot4V = 0 ∧ (botTopC10 Q).degreeOf top4V = 0) ∧
    ((botTopC01 Q).degreeOf bot4V = 0 ∧ (botTopC01 Q).degreeOf top4V = 0) ∧
    ((botTopC00 Q).degreeOf bot4V = 0 ∧ (botTopC00 Q).degreeOf top4V = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
  · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
  · exact degreeOf_pderiv_self_eq_zero_bt ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V))
  · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq
      (degreeOf_killVarBT_self top4V Q))
  · exact degreeOf_killVarBT_self bot4V _
  · exact Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
  · exact degreeOf_killVarBT_self bot4V _
  · exact Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq
      (degreeOf_killVarBT_self top4V Q))

/-- On `SingData Q`, at `r ≥ 2`, if `eval (splitProfX Q x) (pderiv (singV p) Q) = 0` (i.e. `c p = 0`),
then the pure `(singV p)^r` coefficient of `Dr` vanishes! -/
theorem coeff_single_singV_eq_zero_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (p : Fin 4) (hcp : eval (splitProfX Q x) (pderiv (singV p) Q) = 0) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
    (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).coeff
      (Finsupp.single (singV p) r) = 0 := by
  intro r
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  set m := midTriple x
  have hvan : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc Q)) = 0 :=
    fun k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCQ hk m
  set e : Vertex 4 → K := Pi.single (singV p) 1
  set f : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (e v) * Polynomial.X)
      (shiftPolyBT (midProf m) (botTopDisc Q))
  have hf_coeff (d : ℕ) : f.coeff d =
      (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc Q))).coeff (Finsupp.single (singV p) d) := by
    rw [eval₂_poly_ray_coeff_n1c, eval_eq']
    set H := homogPartBT d (shiftPolyBT (midProf m) (botTopDisc Q))
    have hH_hom : H.IsHomogeneous d := homogPartBT_isHomogeneous d _
    have hprod_e (s : Vertex 4 →₀ ℕ) (hs : s ∈ H.support) :
        H.coeff s * (∏ v : Vertex 4, e v ^ s v) =
          if s = Finsupp.single (singV p) d then H.coeff (Finsupp.single (singV p) d) else 0 := by
      by_cases hseq : s = Finsupp.single (singV p) d
      · subst hseq; rw [ite_eq_left rfl]
        have hpr : (∏ v : Vertex 4, e v ^ (Finsupp.single (singV p) d) v) = 1 := by
          rw [Finset.prod_eq_single (singV p)]
          · simp [e]
          · intro v _ hv; simp [Finsupp.single_eq_of_ne hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpr, mul_one]
      · rw [ite_eq_right hseq]
        have hex : ∃ v : Vertex 4, v ≠ singV p ∧ s v ≠ 0 := by
          by_contra hall; push Not at hall
          have hsd := isHomog_sum_eq_n1c hH_hom (MvPolynomial.mem_support_iff.mp hs)
          apply hseq; ext v
          by_cases hv : v = singV p
          · subst hv; rw [Finsupp.single_eq_same, ← hsd, Finsupp.sum]
            have hsub : s.support ⊆ {singV p} := fun u hu ↦ by
              rw [Finset.mem_singleton]; by_contra hne
              exact Finsupp.mem_support_iff.mp hu (hall u hne)
            rw [Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu),
              Finset.sum_singleton]
          · rw [Finsupp.single_eq_of_ne hv]; exact hall v hv
        obtain ⟨v, hv_ne, hsv⟩ := hex
        have hv0 : e v ^ s v = 0 := by simp [e, Pi.single_eq_of_ne hv_ne, zero_pow hsv]
        rw [Finset.prod_eq_zero (Finset.mem_univ v) hv0, mul_zero]
    rw [Finset.sum_congr rfl hprod_e]
    by_cases hmem : Finsupp.single (singV p) d ∈ H.support
    · rw [Finset.sum_eq_single (Finsupp.single (singV p) d)]
      · rw [ite_eq_left rfl]
      · intro s _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun heq ↦ by subst heq; exact hmem hs)]
      have h0' : H.coeff (Finsupp.single (singV p) d) = 0 :=
        Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hmem)
      exact h0'.symm
  rw [← hf_coeff r]
  set c11 := eval (midProf m) (botTopC11 Q)
  set c10 := eval (midProf m) (botTopC10 Q)
  set c01 := eval (midProf m) (botTopC01 Q)
  set c00 := eval (midProf m) (botTopC00 Q)
  set c11' := eval (midProf m) (pderiv (singV p) (botTopC11 Q))
  set c10' := eval (midProf m) (pderiv (singV p) (botTopC10 Q))
  set c01' := eval (midProf m) (pderiv (singV p) (botTopC01 Q))
  set c00' := eval (midProf m) (pderiv (singV p) (botTopC00 Q))
  have hlin_eval (P : MvPolynomial (Vertex 4) K) (hP : P.degreeOf (singV p) ≤ 1) (t : K) :
      eval (fun v ↦ t * e v + midProf m v) P =
        eval (midProf m) P + t * eval (midProf m) (pderiv (singV p) P) := by
    have hupd : (fun v ↦ t * e v + midProf m v) = update (midProf m) (singV p) (midProf m (singV p) + t) := by
      funext v; by_cases hv : v = singV p
      · subst hv; simp [e, update_self]; ring
      · simp [e, Pi.single_eq_of_ne hv, update_of_ne hv]
    rw [hupd]
    have h1 := eval_update_of_degreeOf_le_one hP (midProf m) (midProf m (singV p) + t)
    have h0 := eval_update_of_degreeOf_le_one hP (midProf m) (midProf m (singV p))
    rw [update_eq_self] at h0
    linear_combination h1 - h0
  have hC11_ma : (botTopC11 Q).degreeOf (singV p) ≤ 1 :=
    (pderiv_degreeOf_le_bt bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
  have hC10_ma : (botTopC10 Q).degreeOf (singV p) ≤ 1 :=
    (pderiv_degreeOf_le_bt bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
  have hC01_ma : (botTopC01 Q).degreeOf (singV p) ≤ 1 :=
    (degreeOf_killVarBT_le bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMA _))
  have hC00_ma : (botTopC00 Q).degreeOf (singV p) ≤ 1 :=
    (degreeOf_killVarBT_le bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMA _))
  have hf_eq : f =
      (Polynomial.C c11 + Polynomial.C c11' * Polynomial.X) *
        (Polynomial.C c00 + Polynomial.C c00' * Polynomial.X) -
      (Polynomial.C c10 + Polynomial.C c10' * Polynomial.X) *
        (Polynomial.C c01 + Polynomial.C c01' * Polynomial.X) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [eval₂_poly_ray_eval_n1c, eval_shiftPolyBT_n1c]
    unfold botTopDisc
    simp only [map_sub, map_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [hlin_eval _ hC11_ma t, hlin_eval _ hC00_ma t, hlin_eval _ hC10_ma t, hlin_eval _ hC01_ma t]
    ring
  have hf_poly : f =
      Polynomial.C (c11 * c00 - c10 * c01) +
      Polynomial.C (c11 * c00' + c11' * c00 - c10 * c01' - c10' * c01) * Polynomial.X +
      Polynomial.C (c11' * c00' - c10' * c01') * Polynomial.X ^ 2 := by
    rw [hf_eq]; simp only [map_sub, map_add, map_mul]; ring
  rcases eq_or_lt_of_le hr2 with hr_eq | hgt
  · rw [← hr_eq]
    have hc0 : c11 * c00 - c10 * c01 = 0 := by
      have h0 : f.coeff 0 = 0 := by
        rw [hf_coeff 0, hvan 0 (by omega), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [hf_poly] at h0
      simpa only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide,
        show (0 : ℕ) ≠ 2 by decide, add_zero] using h0
    have hc1 : c11 * c00' + c11' * c00 - c10 * c01' - c10' * c01 = 0 := by
      have h1 : f.coeff 1 = 0 := by
        rw [hf_coeff 1, hvan 1 (by omega), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [hf_poly] at h1
      simpa only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, ite_true, ite_false, show (1 : ℕ) ≠ 0 by decide,
        show (1 : ℕ) ≠ 2 by decide, zero_add, add_zero] using h1
    have h_agree (F' : MvPolynomial (Vertex 4) K) (hb0 : F'.degreeOf bot4V = 0)
        (ht0 : F'.degreeOf top4V = 0) :
        eval (poleW0 Q x) F' = eval (midProf m) F' := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvb : v = bot4V
      · subst hvb; have hle := monomial_le_degreeOf bot4V hs; rw [hb0] at hle
        have h0' : s bot4V = 0 := by omega
        rw [h0', pow_zero, pow_zero]
      · by_cases hvt : v = top4V
        · subst hvt; have hle := monomial_le_degreeOf top4V hs; rw [ht0] at hle
          have h0' : s top4V = 0 := by omega
          rw [h0', pow_zero, pow_zero]
        · have hpw : poleW0 Q x v = midProf m v := by
            have hp0_eq : poleW0 Q x = splitProfX Q (xShift0 Q x 0) := by
              rw [splitProfX_xShift0, add_zero, update_eq_self]
            rw [hp0_eq, splitProfX_eq_weightFin5]
            have hle := Cube.CountingCompletion.weight_le v
            have hne0 : Cube.weight v ≠ 0 := fun hw ↦ hvb ((by decide : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V) v hw)
            have hne4 : Cube.weight v ≠ 4 := fun hw ↦ hvt ((by decide : ∀ u : Vertex 4, Cube.weight u = 4 → u = top4V) v hw)
            rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with h | h | h
            · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, xShift0, m, midTriple, hw]
            · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, xShift0, m, midTriple, hw]
            · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, xShift0, m, midTriple, hw]
          rw [hpw]
    have hdeg := botTop_deg_bot_top_n1c hMA
    have hc11_eq : c11 = eval m (allDegAlpha Q) := by
      have hp0_eq : poleW0 Q x = splitProfX Q (xShift0 Q x 0) := by
        rw [splitProfX_xShift0, add_zero, update_eq_self]
      dsimp only [c11]
      rw [← h_agree (botTopC11 Q) hdeg.1.1 hdeg.1.2, hp0_eq, eval_botTopC11_splitProfX hMA, midTriple_xShift0]
    have hc11_ne : c11 ≠ 0 := by rw [hc11_eq]; exact hαx
    -- From `hcp : eval (splitProfX Q x) (pderiv (singV p) Q) = 0` and `eval_poleW0_pderiv_eq_zero_of_sing`:
    -- `eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p) Q)) = 0`, giving `c11 * c10' - c10 * c11' = 0`!
    have hp_sing : c11 * c10' - c10 * c11' = 0 := by
      set t₀ := x 0 + eval m (allDegGamma Q) / eval m (allDegAlpha Q)
      have hxs : x = xShift0 Q x t₀ := by
        funext i; fin_cases i <;> simp [xShift0, t₀, m, midTriple]
      have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 Q hαx t₀, h0, mul_zero])
      have hlin := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (singV p) bot4V Q).trans (hMA bot4V))
        (poleW0 Q x) (poleW0 Q x bot4V + t₀)
      have hlin0 := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (singV p) bot4V Q).trans (hMA bot4V))
        (poleW0 Q x) (poleW0 Q x bot4V)
      have hsp_eq : splitProfX Q x = update (poleW0 Q x) bot4V (poleW0 Q x bot4V + t₀) := by
        conv_lhs => rw [hxs]; exact splitProfX_xShift0 Q x t₀
      have hvan0 : eval (poleW0 Q x) (pderiv (singV p) Q) = 0 :=
        eval_poleW0_pderiv_eq_zero_of_sing hQ hΔ hW0 hW0R hSing hαx (singV p)
      rw [← hsp_eq, hcp] at hlin
      rw [update_eq_self, hvan0] at hlin0
      have hmul0 : t₀ * eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p) Q)) = 0 := by
        linear_combination hlin0 - hlin
      have hbot_p : eval (poleW0 Q x) (pderiv bot4V (pderiv (singV p) Q)) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left ht₀
      have hpb : pderiv bot4V (pderiv (singV p) Q) =
          pderiv (singV p) (botTopC10 Q) + X top4V * pderiv (singV p) (botTopC11 Q) := by
        rw [pderiv_comm_n1c bot4V (singV p) Q, pderiv_bot4V_eq_botTop_n1c hMA, map_add,
          Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne ((by decide : ∀ q : Fin 4, top4V ≠ singV q) p)]
        simp [smul_eq_mul]
      rw [hpb, map_add, map_mul, eval_X] at hbot_p
      have h10_ag : eval (poleW0 Q x) (pderiv (singV p) (botTopC10 Q)) = c10' :=
        h_agree _
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq hdeg.2.1.1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq hdeg.2.1.2))
      have h11_ag : eval (poleW0 Q x) (pderiv (singV p) (botTopC11 Q)) = c11' :=
        h_agree _
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq hdeg.1.1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq hdeg.1.2))
      have htop_val : poleW0 Q x top4V = -c10 / c11 := by
        have hp0_eq : poleW0 Q x = splitProfX Q (xShift0 Q x 0) := by
          rw [splitProfX_xShift0, add_zero, update_eq_self]
        have hc10_eq : c10 = -(x4Val Q (xShift0 Q x 0) * c11) := by
          dsimp only [c10]
          rw [← h_agree (botTopC10 Q) hdeg.2.1.1 hdeg.2.1.2, hp0_eq,
            eval_botTopC10_splitProfX hMA hΔ (by rw [midTriple_xShift0]; exact hαx),
            midTriple_xShift0, ← hc11_eq]
        have htop_x4 : poleW0 Q x top4V = x4Val Q (xShift0 Q x 0) := by
          rw [hp0_eq, splitProfX_eq_weightFin5]
          have hw : weightFin5 top4V = 4 := by decide
          simp [hw]
        rw [htop_x4, hc10_eq]; field_simp [hc11_ne]
      rw [h10_ag, h11_ag, htop_val] at hbot_p
      field_simp [hc11_ne] at hbot_p
      linear_combination hbot_p
    rw [hf_poly]
    have hc2_eq :
        (Polynomial.C (c11 * c00 - c10 * c01) +
          Polynomial.C (c11 * c00' + c11' * c00 - c10 * c01' - c10' * c01) * Polynomial.X +
          Polynomial.C (c11' * c00' - c10' * c01') * Polynomial.X ^ 2).coeff 2 =
        c11' * c00' - c10' * c01' := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, zero_add]
    rw [hc2_eq]
    have hmul : c11 * (c11' * c00' - c10' * c01') = 0 := by
      have h1 : c11 * (c11 * c00' - c10 * c01') = 0 := by
        linear_combination c11 * hc1 - c11' * hc0 + c01 * hp_sing
      have h2 : c11 * c00' - c10 * c01' = 0 := (mul_eq_zero.mp h1).resolve_left hc11_ne
      linear_combination c11' * h2 - c01' * hp_sing
    exact (mul_eq_zero.mp hmul).resolve_left hc11_ne
  · rw [hf_poly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    have h0 : r ≠ 0 := by omega
    have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    simp [h0, h1, h2]

/-- **Universal Two-Coordinate `Dr` Kill on `SingData Q` (`false_of_dr_two_coords_vanish_of_sing`):**
For ANY `SingData Q` at a point `x` with `hαx`, `hAx`, `hDr_ne`, and `c = 0`, if `Dr` is
independent of `{v : v q₁ = true}` AND `{v : v q₂ = true}` for any `q₁ ≠ q₂`, then `False`! -/
theorem false_of_dr_two_coords_vanish_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (hc0 : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0)
    {q₁ q₂ : Fin 4} (hne : q₁ ≠ q₂)
    (hq₁ : ∀ v : Vertex 4, v q₁ = true →
      (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf v = 0)
    (hq₂ : ∀ v : Vertex 4, v q₂ = true →
      (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf v = 0) :
    False := by
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set r := globalMinOrderBT hCQ
  set m := midTriple x
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))
  have hvan_all : ∀ (m' : Fin 3 → K) (k : ℕ), k < r →
      homogPartBT k (shiftPolyBT (midProf m') (botTopDisc Q)) = 0 :=
    fun m' k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCQ hk m'
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hdeg := botTop_deg_bot_top_n1c hMA
  have hDr_bot : Dr.degreeOf bot4V = 0 := by
    have hbt : (botTopDisc Q).degreeOf bot4V = 0 := by
      unfold botTopDisc
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le bot4V _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le bot4V _ _).trans (by rw [hdeg.1.1, hdeg.2.2.2.1])
      · exact (degreeOf_mul_le bot4V _ _).trans (by rw [hdeg.2.1.1, hdeg.2.2.1.1])
    have hk : killVarBT bot4V (shiftPolyBT (midProf m) (botTopDisc Q)) = shiftPolyBT (midProf m) (botTopDisc Q) :=
      MvPolynomial.funext fun w ↦ by
        rw [eval_killVarBT, eval_shiftPolyBT_n1c, eval_shiftPolyBT_n1c]
        have hk0 : killVarBT bot4V (botTopDisc Q) = botTopDisc Q := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne'; have := monomial_le_degreeOf bot4V (mem_support_iff.mpr (Ne.symm hne')); omega
        rw [← hk0, eval_killVarBT, eval_killVarBT]
        exact congrArg (fun f ↦ eval f (botTopDisc Q)) (funext fun v ↦ by by_cases hv : v = bot4V <;> simp [hv])
    exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans_eq (by rw [← hk, degreeOf_killVarBT_self]))
  have hex_p : ∃ p₁ p₂ : Fin 4, p₁ ≠ p₂ ∧ p₁ ≠ q₁ ∧ p₁ ≠ q₂ ∧ p₂ ≠ q₁ ∧ p₂ ≠ q₂ ∧
      ∀ v : Vertex 4, v q₁ = false → v q₂ = false → v ≠ bot4V →
        v = singV p₁ ∨ v = singV p₂ ∨ (Cube.weight v = 2) := by
    fin_cases q₁ <;> fin_cases q₂ <;>
      first | exact absurd rfl hne
            | exact ⟨2, 3, by decide⟩ | exact ⟨1, 3, by decide⟩ | exact ⟨1, 2, by decide⟩
            | exact ⟨0, 3, by decide⟩ | exact ⟨0, 2, by decide⟩ | exact ⟨0, 1, by decide⟩
  obtain ⟨p₁, p₂, hp12, hp1q1, hp1q2, hp2q1, hp2q2, hsurv⟩ := hex_p
  have hDr_eq_sub (w : Vertex 4 → K) :
      eval w Dr = (Dr.coeff (Finsupp.single (singV p₁) r)) * (w (singV p₁) - w (singV p₂)) ^ r := by
    let v₂ : Vertex 4 := fun i ↦ decide (i = p₁ ∨ i = p₂)
    have hv₂_wt : Cube.weight v₂ = 2 :=
      (by decide : ∀ a b : Fin 4, a ≠ b → Cube.weight (fun i : Fin 4 ↦ decide (i = a ∨ i = b)) = 2) p₁ p₂ hp12
    have hv_only (v : Vertex 4) (hv : Dr.degreeOf v ≠ 0) :
        v = singV p₁ ∨ v = singV p₂ ∨ v = v₂ := by
      have h1 : v q₁ = false := by cases h' : v q₁ with | true => exact absurd (hq₁ v h') hv | false => rfl
      have h2 : v q₂ = false := by cases h' : v q₂ with | true => exact absurd (hq₂ v h') hv | false => rfl
      have hb : v ≠ bot4V := fun h' ↦ hv (h' ▸ hDr_bot)
      rcases hsurv v h1 h2 hb with rfl | rfl | hwt2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · right; right
        have huniq : ∀ (a b c d : Fin 4) (u : Vertex 4),
            a ≠ b → c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
            u a = false → u b = false → Cube.weight u = 2 →
            ∀ i : Fin 4, u i = decide (i = c ∨ i = d) := by decide
        exact funext (huniq q₁ q₂ p₁ p₂ v hne hp12 hp1q1 hp1q2 hp2q1 hp2q2 h1 h2 hwt2)
    have htr := eval_homogPartBT_trans_of_globalMinOrder_n1c hvan_all m ![-w (singV p₂), -w v₂, 0] w
    rw [← htr]
    have h_only_p1 (v : Vertex 4) (hv : Dr.degreeOf v ≠ 0) :
        w v + midProf ![-w (singV p₂), -w v₂, 0] v =
          (Pi.single (singV p₁) (w (singV p₁) - w (singV p₂)) : Vertex 4 → K) v := by
      rcases hv_only v hv with rfl | rfl | rfl
      · have hw : weightFin5 (singV p₁) = 1 := (by decide : ∀ q : Fin 4, weightFin5 (singV q) = 1) p₁
        simp [midProf, hw, Pi.single_eq_same]; ring
      · have hw : weightFin5 (singV p₂) = 1 := (by decide : ∀ q : Fin 4, weightFin5 (singV q) = 1) p₂
        have hne' : singV p₂ ≠ singV p₁ := fun h' ↦
          hp12 ((by decide : ∀ a b : Fin 4, singV b = singV a → a = b) p₁ p₂ h')
        simp [midProf, hw, Pi.single_eq_of_ne hne']
      · have hw : weightFin5 v₂ = 2 := Fin.ext hv₂_wt
        have hne' : v₂ ≠ singV p₁ := fun h' ↦ by
          have := congrArg Cube.weight h'; rw [hv₂_wt] at this
          have h1' : Cube.weight (singV p₁) = 1 := (by decide : ∀ q : Fin 4, Cube.weight (singV q) = 1) p₁
          omega
        simp [midProf, hw, Pi.single_eq_of_ne hne']
    have hev_eq : eval (fun v ↦ w v + midProf ![-w (singV p₂), -w v₂, 0] v) Dr =
        eval (Pi.single (singV p₁) (w (singV p₁) - w (singV p₂))) Dr := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hd : Dr.degreeOf v = 0
      · have hle := monomial_le_degreeOf v hs; rw [hd] at hle
        have h0' : s v = 0 := by omega
        rw [h0', pow_zero, pow_zero]
      · rw [h_only_p1 v hd]
    rw [hev_eq, eval_eq']
    have hterm (s : Vertex 4 →₀ ℕ) (hs : s ∈ Dr.support) :
        Dr.coeff s * (∏ v : Vertex 4, (Pi.single (singV p₁) (w (singV p₁) - w (singV p₂)) v) ^ s v) =
          if s = Finsupp.single (singV p₁) r then
            Dr.coeff (Finsupp.single (singV p₁) r) * (w (singV p₁) - w (singV p₂)) ^ r
          else 0 := by
      by_cases hseq : s = Finsupp.single (singV p₁) r
      · subst hseq; rw [ite_eq_left rfl]; congr 1
        rw [Finset.prod_eq_single (singV p₁)]
        · simp
        · intro v _ hv; simp [Finsupp.single_eq_of_ne hv]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [ite_eq_right hseq]
        have hex : ∃ v : Vertex 4, v ≠ singV p₁ ∧ s v ≠ 0 := by
          by_contra hall; push Not at hall
          have hsd := isHomog_sum_eq_n1c hDr_hom (MvPolynomial.mem_support_iff.mp hs)
          apply hseq; ext v
          by_cases hv : v = singV p₁
          · subst hv; rw [Finsupp.single_eq_same, ← hsd, Finsupp.sum]
            have hsub : s.support ⊆ {singV p₁} := fun u hu ↦ by
              rw [Finset.mem_singleton]; by_contra hne'
              exact Finsupp.mem_support_iff.mp hu (hall u hne')
            rw [Finset.sum_subset hsub (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu),
              Finset.sum_singleton]
          · rw [Finsupp.single_eq_of_ne hv]; exact hall v hv
        obtain ⟨v, hv_ne, hsv⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Pi.single_eq_of_ne hv_ne, zero_pow hsv]), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.single (singV p₁) r ∈ Dr.support
    · rw [Finset.sum_eq_single (Finsupp.single (singV p₁) r)]
      · rw [ite_eq_left rfl]
      · intro s _ hne'; exact ite_eq_right hne'
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun heq ↦ by subst heq; exact hmem hs)]
      have h0' : Dr.coeff (Finsupp.single (singV p₁) r) = 0 :=
        Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hmem)
      rw [h0', zero_mul]
  have hcoeff0 : Dr.coeff (Finsupp.single (singV p₁) r) = 0 :=
    coeff_single_singV_eq_zero_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx p₁ (hc0 p₁)
  exact hDr_ne (MvPolynomial.funext fun w ↦ by rw [hDr_eq_sub w, hcoeff0, zero_mul, map_zero])

/-! ### Section 2: Exact `poleC` Residue Elimination on `{0, 2, 3}` for `SingData Q` -/

set_option maxHeartbeats 800000 in
/-- **Exact Residue Elimination on `{0, 2, 3}` for `SingData Q`:**
Combining Eq. (1.8) on `(3, 4)` and `(0, 3)` with `hTR3 : ∀ v, v 3 = true → Dr.degreeOf v = 0`,
`hc0 : ∀ p, eval (splitProfX Q x) (pderiv (singV p) Q) = 0`, and ANY single nonzero
`θ_{v₀} = eval (poleZ (xShift0 Q x 0)) (pderiv v₀ (pderiv top4V Q)) ≠ 0` (`v₀ ≠ bot4V, top4V`)
yields **`False`** unconditionally for ALL `r ≥ 2`! -/
theorem false_of_poleC_023_residue_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (hc0 : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0)
    {v₀ : Vertex 4} (hv₀_bot : v₀ ≠ bot4V) (hv₀_top : v₀ ≠ top4V)
    (hθv₀ : eval (poleZ (xShift0 Q x 0)) (pderiv v₀ (pderiv top4V Q)) ≠ 0)
    {g : Fin 4 → K} (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hpole34 : ∀ (η : Vertex 5 → K) (t : K),
      (∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x m η ≠ 0) →
      g 3 * eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x 4 η) =
      g 3 * eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x 3 η))
    (hpole03 : ∀ (η : Vertex 5 → K) (t : K),
      (∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x m η ≠ 0) →
      g 0 * eval (lowEta η 1) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x 1 η) +
      g 2 * eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x 3 η) =
      g 0 * eval (lowEta η 0) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x 0 η) +
      g 2 * eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) /
        (eval (midTriple x) (allDegAlpha Q) * t + poleCSing Q x 2 η)) :
    False := by
  classical
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set α := eval (midTriple x) (allDegAlpha Q)
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hDr_top : Dr.degreeOf top4V = 0 := by
    have hdeg := botTop_deg_bot_top_n1c hMA
    have hbt : (botTopDisc Q).degreeOf top4V = 0 := by
      unfold botTopDisc
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le top4V _ _).trans (by rw [hdeg.1.2, hdeg.2.2.2.2])
      · exact (degreeOf_mul_le top4V _ _).trans (by rw [hdeg.2.1.2, hdeg.2.2.1.2])
    have hk : killVarBT top4V (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) =
        shiftPolyBT (midProf (midTriple x)) (botTopDisc Q) := MvPolynomial.funext fun w ↦ by
      rw [eval_killVarBT, eval_shiftPolyBT_n1c, eval_shiftPolyBT_n1c]
      have hk0 : killVarBT top4V (botTopDisc Q) = botTopDisc Q := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
      rw [← hk0, eval_killVarBT, eval_killVarBT]
      exact congrArg (fun f ↦ eval f _) (funext fun v ↦ by by_cases hv : v = top4V <;> simp [hv])
    exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq (by rw [← hk, degreeOf_killVarBT_self]))
  let p_val (v : Vertex 4) : K := eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))
  let cPoly (m : Fin 5) : MvPolynomial (Vertex 5) K := poleCSingPoly Q x m
  have hcPoly_ev (m : Fin 5) (η : Vertex 5 → K) : eval η (cPoly m) = poleCSing Q x m η :=
    eval_poleCSingPoly Q x m η
  have hcoeff_cPoly (m : Fin 5) (u : Vertex 5) :
      (cPoly m).coeff (Finsupp.single u 1) =
        if u m = false ∧ Fin.removeNth m u ≠ bot4V ∧ Fin.removeNth m u ≠ top4V then
          p_val (Fin.removeNth m u)
        else 0 := by
    dsimp only [cPoly, poleCSingPoly]; rw [MvPolynomial.coeff_sum]
    by_cases hu : u m = false ∧ Fin.removeNth m u ≠ bot4V ∧ Fin.removeNth m u ≠ top4V
    · rw [ite_eq_left hu]
      rw [Finset.sum_eq_single (Fin.removeNth m u)]
      · have hins : Fin.insertNth (α := fun _ ↦ Bool) m false (Fin.removeNth m u) = u := by
          funext i
          by_cases him : i = m
          · subst him; rw [Fin.insertNth_apply_same, hu.1]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq him
            rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        rw [hins, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
      · intro v _ hv
        have hne : Fin.insertNth (α := fun _ ↦ Bool) m false v ≠ u := fun h ↦
          hv (by rw [← h, Fin.removeNth_insertNth])
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right (fun h ↦ hne (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.1, hu.2.2⟩) hnot
    · rw [ite_eq_right hu]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv' := (Finset.mem_filter.mp hv).2
      have hne : Fin.insertNth (α := fun _ ↦ Bool) m false v ≠ u := fun h ↦ hu ⟨by
        rw [← h, Fin.insertNth_apply_same], by
        rw [← h, Fin.removeNth_insertNth]; exact hv'.1, by
        rw [← h, Fin.removeNth_insertNth]; exact hv'.2⟩
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right (fun h ↦ hne (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
  have hvan_open (F Z : MvPolynomial (Vertex 5) K) (hZ : Z ≠ 0)
      (hF : ∀ η : Vertex 5 → K, eval η Z ≠ 0 → eval η F = 0) : F = 0 :=
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hZ hF
  let lowPoly (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
    if v = top4V then 0 else X (Fin.insertNth m false v)
  have hev_low (m : Fin 5) (η : Vertex 5 → K) (P : MvPolynomial (Vertex 4) K) :
      eval η (aeval (lowPoly m) P) = eval (lowEta η m) P := by
    rw [eval_aeval_n1c]; refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
    unfold lowEta; dsimp only [lowPoly]; split_ifs <;> simp
  have hDr_low_ne (m : Fin 5) : aeval (lowPoly m) Dr ≠ 0 := by
    intro h0; apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero]
    let η : Vertex 5 → K := fun u ↦ w (Fin.removeNth m u)
    have hlow : lowEta η m = update w top4V 0 := by
      funext v; unfold lowEta; by_cases hv : v = top4V
      · simp [hv]
      · simp [hv, η, Fin.removeNth_insertNth]
    have hev := congrArg (MvPolynomial.eval η) h0
    rw [map_zero, hev_low, hlow] at hev
    have htop_ev : eval (update w top4V 0) Dr = eval w Dr := by
      have hk : killVarBT top4V Dr = Dr := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
      rw [← eval_killVarBT, hk]
    rwa [htop_ev] at hev
  -- Step 1: `cPoly 3 = cPoly 4` from `hpole34`!
  have hc34 : cPoly 3 = cPoly 4 := by
    by_contra hne
    have hDr3_0 : aeval (lowPoly 3) Dr = 0 := by
      refine hvan_open _ (cPoly 3 - cPoly 4) (sub_ne_zero.mpr hne) fun η hη ↦ ?_
      rw [map_sub, hcPoly_ev, hcPoly_ev] at hη
      have h34_ne : poleCSing Q x 3 η ≠ poleCSing Q x 4 η := sub_ne_zero.mp hη
      let num : Fin 5 → K := fun m ↦
        if m = 4 then g 3 * eval (lowEta η 4) Dr
        else if m = 3 then -(g 3 * eval (lowEta η 3) Dr) else 0
      have hres := partial_frac_sum_eq_zero_of_pole hαx num (fun m ↦ poleCSing Q x m η)
        (fun t ht ↦ by
          rw [Fin.sum_univ_five]
          dsimp only [num]; simp only [Fin.reduceEq, ite_false, ite_true, zero_div, zero_add, neg_div]
          have h := hpole34 η t ht; linear_combination h) 3
      have hfilt : Finset.univ.filter (fun m : Fin 5 ↦ poleCSing Q x m η = poleCSing Q x 3 η) ⊆ {0, 1, 2, 3} := by
        intro m hm
        have hm' := (Finset.mem_filter.mp hm).2
        fin_cases m <;> first | decide | exact absurd hm' h34_ne.symm
      have hsum_eq : ∑ m ∈ Finset.univ.filter (fun m : Fin 5 ↦ poleCSing Q x m η = poleCSing Q x 3 η), num m =
          -(g 3 * eval (lowEta η 3) Dr) := by
        rw [Finset.sum_eq_single (3 : Fin 5)]
        · simp [num]
        · intro m hm hm3
          have hm' := hfilt hm
          have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa using hm'
          rcases hcases with rfl | rfl | rfl | rfl
          · simp [num]
          · simp [num]
          · simp [num]
          · exact absurd rfl hm3
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (3 : Fin 5),
            (rfl : poleCSing Q x 3 η = poleCSing Q x 3 η)⟩) hnot
      rw [hsum_eq] at hres
      rw [hev_low]
      exact (mul_eq_zero.mp (neg_eq_zero.mp hres)).resolve_left hg3
    exact hDr_low_ne 3 hDr3_0
  -- Step 1b: From `cPoly 3 = cPoly 4` + `hpole34`, `eval (lowEta η 4) Dr = eval (lowEta η 3) Dr`,
  -- which kills `Dr.degreeOf v = 0` for EVERY `v` with `v 3 = true`!
  have hTR3 : ∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0 := by
    have h43 : ∀ η : Vertex 5 → K, eval (lowEta η 4) Dr = eval (lowEta η 3) Dr := fun η ↦ by
      have hc34_ev : poleCSing Q x 3 η = poleCSing Q x 4 η := by
        rw [← hcPoly_ev, ← hcPoly_ev, hc34]
      let bad : Finset K := Finset.univ.image (fun m : Fin 5 ↦ -poleCSing Q x m η / α)
      obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset bad
      have ht (m : Fin 5) : α * t + poleCSing Q x m η ≠ 0 := fun h0 ↦ ht_not <|
        Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by
          rw [div_eq_iff hαx]; linear_combination -h0⟩
      have h34 := hpole34 η t ht
      change g 3 * eval (lowEta η 4) Dr / (α * t + poleCSing Q x 4 η) =
        g 3 * eval (lowEta η 3) Dr / (α * t + poleCSing Q x 3 η) at h34
      rw [hc34_ev] at h34
      have hmul := (div_eq_div_iff (ht 4) (ht 4)).mp h34
      have hmul' : g 3 * eval (lowEta η 4) Dr = g 3 * eval (lowEta η 3) Dr :=
        mul_right_cancel₀ (ht 4) hmul
      exact mul_left_cancel₀ hg3 hmul'
    intro v hv3
    by_cases hvt : v = top4V
    · subst hvt; exact hDr_top
    have hkill : killVarBT v Dr = Dr := MvPolynomial.funext fun w ↦ by
      rw [eval_killVarBT]
      let u₅ : Vertex 5 := Fin.insertNth (α := fun _ ↦ Bool) (4 : Fin 5) false v
      have hu₅_3 : u₅ 3 = true := by
        show Fin.insertNth (α := fun _ ↦ Bool) (4 : Fin 5) false v ((4 : Fin 5).succAbove 3) = true
        rw [Fin.insertNth_apply_succAbove]; exact hv3
      let η₀ : Vertex 5 → K := fun u ↦ w (Fin.removeNth 4 u)
      have hlow4 (s : K) : lowEta (update η₀ u₅ s) 4 = update (update w v s) top4V 0 := by
        funext v'; unfold lowEta
        by_cases hvt' : v' = top4V
        · simp [hvt']
        · rw [ite_eq_right hvt', update_of_ne hvt']
          by_cases hv' : v' = v
          · subst hv'; simp [u₅, update_self]
          · have hne5 : Fin.insertNth (α := fun _ ↦ Bool) (4 : Fin 5) false v' ≠ u₅ := fun heq ↦ hv' (by
              have := congrArg (Fin.removeNth (4 : Fin 5)) heq
              simpa [u₅, Fin.removeNth_insertNth] using this)
            rw [update_of_ne hne5, update_of_ne hv']; simp [η₀, Fin.removeNth_insertNth]
      have hlow3 (s : K) : lowEta (update η₀ u₅ s) 3 = lowEta η₀ 3 := by
        funext v'; unfold lowEta
        by_cases hvt' : v' = top4V
        · simp [hvt']
        · rw [ite_eq_right hvt', ite_eq_right hvt']
          have hne5 : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false v' ≠ u₅ := fun heq ↦ by
            have h3 := congrFun heq 3
            rw [Fin.insertNth_apply_same, hu₅_3] at h3; exact Bool.noConfusion h3
          rw [update_of_ne hne5]
      have htop_ev (w' : Vertex 4 → K) : eval (update w' top4V 0) Dr = eval w' Dr := by
        have hk : killVarBT top4V Dr = Dr := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
        rw [← eval_killVarBT, hk]
      have h1 := h43 (update η₀ u₅ 0)
      have h2 := h43 (update η₀ u₅ (w v))
      rw [hlow4 0, hlow3 0, htop_ev] at h1
      rw [hlow4 (w v), update_eq_self, hlow3 (w v), htop_ev] at h2
      exact h1.trans h2.symm
    rw [← hkill, degreeOf_killVarBT_self]
  -- Helper: from `cPoly m1 = cPoly m2`, extract `coeff (single u 1)` equality!
  have hceq (m1 m2 : Fin 5) (heq : cPoly m1 = cPoly m2) (u : Vertex 5) :
      (if u m1 = false ∧ Fin.removeNth m1 u ≠ bot4V ∧ Fin.removeNth m1 u ≠ top4V then p_val (Fin.removeNth m1 u) else 0) =
      (if u m2 = false ∧ Fin.removeNth m2 u ≠ bot4V ∧ Fin.removeNth m2 u ≠ top4V then p_val (Fin.removeNth m2 u) else 0) := by
    have h := congrArg (fun F : MvPolynomial (Vertex 5) K ↦ F.coeff (Finsupp.single u 1)) heq
    rwa [hcoeff_cPoly, hcoeff_cPoly] at h
  -- `cPoly 3 = cPoly 4` kills ALL 7 vertices with `v 3 = true` and `v ≠ top4V`!
  have hp_v3 (v : Vertex 4) (hv3 : v 3 = true) (hvt : v ≠ top4V) : p_val v = 0 := by
    have h := hceq 4 3 hc34.symm (Fin.insertNth (α := fun _ ↦ Bool) (4 : Fin 5) false v)
    have hne_bot : v ≠ bot4V := fun hb ↦ by rw [hb] at hv3; exact Bool.noConfusion hv3
    have hbit3 : (Fin.insertNth (α := fun _ ↦ Bool) (4 : Fin 5) false v) 3 = true := by
      show (Fin.insertNth (α := fun _ ↦ Bool) (4 : Fin 5) false v) ((4 : Fin 5).succAbove 3) = true
      rw [Fin.insertNth_apply_succAbove]; exact hv3
    rw [ite_eq_left ⟨Fin.insertNth_apply_same (α := fun _ ↦ Bool) 4 false v,
        by rw [Fin.removeNth_insertNth]; exact hne_bot,
        by rw [Fin.removeNth_insertNth]; exact hvt⟩,
      ite_eq_right (fun hc ↦ Bool.noConfusion (hbit3.symm.trans hc.1)),
      Fin.removeNth_insertNth] at h
    exact h
  have hv_3cases : ∀ u : Vertex 4, u ≠ bot4V → u 0 = false → u 3 = false →
      u = singV 1 ∨ u = singV 2 ∨ u = w2V 2 := by decide
  -- Step 2: `cPoly 0 = cPoly 3` kills all 14 `p_val v`, contradicting `hθv₀`!
  have hc03 : cPoly 0 ≠ cPoly 3 := by
    intro h03
    apply hθv₀
    change p_val v₀ = 0
    by_cases hv3 : v₀ 3 = true
    · exact hp_v3 v₀ hv3 hv₀_top
    · have hv3f : v₀ 3 = false := Bool.eq_false_iff.mpr hv3
      by_cases hv0 : v₀ 0 = true
      · have h := hceq 3 0 h03.symm (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false v₀)
        have hbit0 : (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false v₀) 0 = true := by
          show (Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) false v₀) ((3 : Fin 5).succAbove 0) = true
          rw [Fin.insertNth_apply_succAbove]; exact hv0
        rw [ite_eq_left ⟨Fin.insertNth_apply_same (α := fun _ ↦ Bool) 3 false v₀,
            by rw [Fin.removeNth_insertNth]; exact hv₀_bot,
            by rw [Fin.removeNth_insertNth]; exact hv₀_top⟩,
          ite_eq_right (fun hc ↦ Bool.noConfusion (hbit0.symm.trans hc.1)),
          Fin.removeNth_insertNth] at h
        exact h
      · have hv0f : v₀ 0 = false := Bool.eq_false_iff.mpr hv0
        have hcases := hv_3cases v₀ hv₀_bot hv0f hv3f
        have hp_s2 : p_val (singV 2) = 0 := by
          have h := hceq 0 3 h03 ![false, false, false, true, false]
          rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
          rwa [show Fin.removeNth (0 : Fin 5) (![false, false, false, true, false] : Vertex 5) = singV 2 by decide] at h
        rcases hcases with rfl | rfl | rfl
        · have h := hceq 0 3 h03 ![false, false, true, false, false]
          rw [ite_eq_left (by decide), ite_eq_left (by decide),
            show Fin.removeNth (0 : Fin 5) (![false, false, true, false, false] : Vertex 5) = singV 1 by decide,
            show Fin.removeNth (3 : Fin 5) (![false, false, true, false, false] : Vertex 5) = singV 2 by decide] at h
          exact h.trans hp_s2
        · exact hp_s2
        · have h := hceq 0 3 h03 ![false, false, true, true, false]
          rw [ite_eq_left (by decide), ite_eq_right (by decide),
            show Fin.removeNth (0 : Fin 5) (![false, false, true, true, false] : Vertex 5) = w2V 2 by decide] at h
          exact h
  -- Step 3: `cPoly 0 = cPoly 2 ∧ cPoly 1 = cPoly 3` also kills all 14 `p_val v`, contradicting `hθv₀`!
  have hc02_13 (h02 : cPoly 0 = cPoly 2) (h13 : cPoly 1 = cPoly 3) : False := by
    apply hθv₀
    change p_val v₀ = 0
    by_cases hv3 : v₀ 3 = true
    · exact hp_v3 v₀ hv3 hv₀_top
    · have hv3f : v₀ 3 = false := Bool.eq_false_iff.mpr hv3
      by_cases hv0 : v₀ 0 = true
      · have h := hceq 2 0 h02.symm (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v₀)
        have hbit0 : (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v₀) 0 = true := by
          show (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v₀) ((2 : Fin 5).succAbove 0) = true
          rw [Fin.insertNth_apply_succAbove]; exact hv0
        rw [ite_eq_left ⟨Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 false v₀,
            by rw [Fin.removeNth_insertNth]; exact hv₀_bot,
            by rw [Fin.removeNth_insertNth]; exact hv₀_top⟩,
          ite_eq_right (fun hc ↦ Bool.noConfusion (hbit0.symm.trans hc.1)),
          Fin.removeNth_insertNth] at h
        exact h
      · have hv0f : v₀ 0 = false := Bool.eq_false_iff.mpr hv0
        have hcases := hv_3cases v₀ hv₀_bot hv0f hv3f
        rcases hcases with rfl | rfl | rfl
        · have h := hceq 0 2 h02 ![false, false, true, false, false]
          rw [ite_eq_left (by decide), ite_eq_right (by decide),
            show Fin.removeNth (0 : Fin 5) (![false, false, true, false, false] : Vertex 5) = singV 1 by decide] at h
          exact h
        · have h := hceq 1 3 h13 ![false, false, false, true, false]
          rw [ite_eq_left (by decide), ite_eq_right (by decide),
            show Fin.removeNth (1 : Fin 5) (![false, false, false, true, false] : Vertex 5) = singV 2 by decide] at h
          exact h
        · have h := hceq 0 2 h02 ![false, false, true, true, false]
          rw [ite_eq_left (by decide), ite_eq_right (by decide),
            show Fin.removeNth (0 : Fin 5) (![false, false, true, true, false] : Vertex 5) = w2V 2 by decide] at h
          exact h
  -- Step 4: Residue helper on `hpole03`!
  let res03 (η : Vertex 5 → K) (m : Fin 5) : K :=
    if m = 1 then g 0 * eval (lowEta η 1) Dr
    else if m = 3 then g 2 * eval (lowEta η 3) Dr
    else if m = 0 then -(g 0 * eval (lowEta η 0) Dr)
    else if m = 2 then -(g 2 * eval (lowEta η 2) Dr)
    else 0
  have hres03_eq (η : Vertex 5 → K) (m₀ : Fin 5) :
      ∑ m ∈ Finset.univ.filter (fun m : Fin 5 ↦ poleCSing Q x m η = poleCSing Q x m₀ η), res03 η m = 0 :=
    partial_frac_sum_eq_zero_of_pole hαx (res03 η) (fun m ↦ poleCSing Q x m η)
      (fun t ht ↦ by
        rw [Fin.sum_univ_five]
        dsimp only [res03]
        simp only [Fin.reduceEq, ite_false, ite_true, zero_div, add_zero, neg_div]
        have h := hpole03 η t ht
        linear_combination h) m₀
  let S03 : Finset (Fin 5) := {0, 1, 2, 3}
  have hkill_singleton (m₀ : Fin 5) (hm₀ : m₀ ∈ S03)
      (hsep : ∀ m ∈ S03, m ≠ m₀ → cPoly m₀ ≠ cPoly m) : False := by
    let Z : MvPolynomial (Vertex 5) K := ∏ m ∈ S03.erase m₀, (cPoly m₀ - cPoly m)
    have hZ_ne : Z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦
      sub_ne_zero.mpr (hsep m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm))
    have hDr0 : aeval (lowPoly m₀) Dr = 0 := by
      refine hvan_open _ Z hZ_ne fun η hη ↦ ?_
      rw [map_prod] at hη
      have hne_m (m : Fin 5) (hm : m ∈ S03) (hne : m ≠ m₀) :
          poleCSing Q x m η ≠ poleCSing Q x m₀ η := by
        have h1 := Finset.prod_ne_zero_iff.mp hη m (Finset.mem_erase.mpr ⟨hne, hm⟩)
        rw [map_sub, hcPoly_ev, hcPoly_ev] at h1
        exact (sub_ne_zero.mp h1).symm
      have hres := hres03_eq η m₀
      have hsum_single :
          ∑ m ∈ Finset.univ.filter (fun m : Fin 5 ↦ poleCSing Q x m η = poleCSing Q x m₀ η), res03 η m =
            res03 η m₀ := by
        rw [Finset.sum_eq_single m₀]
        · intro m hm hne
          by_cases hm4 : m = 4
          · subst hm4; simp [res03]
          · have hmS : m ∈ S03 := by fin_cases m <;> first | decide | exact absurd rfl hm4
            exact absurd (Finset.mem_filter.mp hm).2 (hne_m m hmS hne)
        · intro hnot
          exact absurd (by simp : m₀ ∈ Finset.univ.filter (fun m : Fin 5 ↦ poleCSing Q x m η = poleCSing Q x m₀ η)) hnot
      rw [hsum_single] at hres
      rw [hev_low]
      have hm₀_cases : m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 := by simpa [S03] using hm₀
      rcases hm₀_cases with rfl | rfl | rfl | rfl
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp (neg_eq_zero.mp hres)).resolve_left hg0
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp hres).resolve_left hg0
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp (neg_eq_zero.mp hres)).resolve_left hg2
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp hres).resolve_left hg2
    exact hDr_low_ne m₀ hDr0
  -- Step 5: Dispatch partitions of `{0, 1, 2, 3}`!
  by_cases hc01 : cPoly 0 = cPoly 1
  · by_cases hc02 : cPoly 0 = cPoly 2
    · exact hkill_singleton 3 (by decide) fun m hm hne ↦ by
        have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa [S03] using hm
        rcases hm' with rfl | rfl | rfl | rfl
        · exact hc03.symm
        · rw [← hc01]; exact hc03.symm
        · rw [← hc02]; exact hc03.symm
        · exact absurd rfl hne
    · -- `cPoly 0 = cPoly 1`, `cPoly 0 ≠ cPoly 2`, `cPoly 0 ≠ cPoly 3`:
      -- Paired residue at `cPoly 0` gives `Dr(lowEta η 1) = Dr(lowEta η 0)` for all `η`!
      let Z : MvPolynomial (Vertex 5) K := (cPoly 0 - cPoly 2) * (cPoly 0 - cPoly 3)
      have hZ_ne : Z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hc02) (sub_ne_zero.mpr hc03)
      let Ddiff : MvPolynomial (Vertex 5) K := aeval (lowPoly 1) Dr - aeval (lowPoly 0) Dr
      have hDdiff0 : Ddiff = 0 := by
        refine hvan_open Ddiff Z hZ_ne fun η hη ↦ ?_
        simp only [Z, map_mul, map_sub, hcPoly_ev] at hη
        obtain ⟨h02', h03'⟩ := mul_ne_zero_iff.mp hη
        have h01_ev : poleCSing Q x 1 η = poleCSing Q x 0 η := by
          rw [← hcPoly_ev, ← hcPoly_ev, hc01]
        have hres := hres03_eq η 0
        have hsum01 :
            ∑ m ∈ Finset.univ.filter (fun m : Fin 5 ↦ poleCSing Q x m η = poleCSing Q x 0 η), res03 η m =
              res03 η 0 + res03 η 1 := by
          have hsub : ({0, 1} : Finset (Fin 5)) ⊆
              Finset.univ.filter (fun m : Fin 5 ↦ poleCSing Q x m η = poleCSing Q x 0 η) := by
            intro m hm
            rcases Finset.mem_insert.mp hm with rfl | hm
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · rw [Finset.mem_singleton.mp hm]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01_ev⟩
          rw [← Finset.sum_subset hsub]
          · exact Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)
          · intro m hm hnot
            have hm' := (Finset.mem_filter.mp hm).2
            fin_cases m
            · exact absurd (by decide) hnot
            · exact absurd (by decide) hnot
            · exact absurd hm'.symm (sub_ne_zero.mp h02')
            · exact absurd hm'.symm (sub_ne_zero.mp h03')
            · simp [res03]
        rw [hsum01] at hres
        dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        have hmul : g 0 * (eval (lowEta η 1) Dr - eval (lowEta η 0) Dr) = 0 := by linear_combination hres
        have heq := (mul_eq_zero.mp hmul).resolve_left hg0
        simp only [Ddiff, map_sub, hev_low]; exact heq
      -- `Dr(lowEta η 1) = Dr(lowEta η 0)` kills all `v` with `v 0 = true`!
      have hTR0 : ∀ v : Vertex 4, v 0 = true → Dr.degreeOf v = 0 := by
        intro v hv0
        have h10 : ∀ η : Vertex 5 → K, eval (lowEta η 1) Dr = eval (lowEta η 0) Dr := fun η ↦ by
          have hev := congrArg (MvPolynomial.eval η) hDdiff0
          simp only [Ddiff, map_sub, map_zero, hev_low] at hev
          exact sub_eq_zero.mp hev
        by_cases hvt : v = top4V
        · subst hvt; exact hDr_top
        have hkill : killVarBT v Dr = Dr := MvPolynomial.funext fun w ↦ by
          rw [eval_killVarBT]
          let u₅ : Vertex 5 := Fin.insertNth (0 : Fin 5) false v
          have hu₅_1 : u₅ 1 = true := by
            show Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) false v ((0 : Fin 5).succAbove 0) = true
            rw [Fin.insertNth_apply_succAbove]; exact hv0
          let η₀ : Vertex 5 → K := fun u ↦ w (Fin.removeNth 0 u)
          have hlow0 (s : K) : lowEta (update η₀ u₅ s) 0 = update (update w v s) top4V 0 := by
            funext v'; unfold lowEta
            by_cases hvt' : v' = top4V
            · simp [hvt']
            · rw [ite_eq_right hvt', update_of_ne hvt']
              by_cases hv' : v' = v
              · subst hv'; simp [u₅, update_self]
              · have hne5 : Fin.insertNth (0 : Fin 5) false v' ≠ u₅ := fun heq ↦ hv' (by
                  have := congrArg (Fin.removeNth (0 : Fin 5)) heq
                  simpa [u₅, Fin.removeNth_insertNth] using this)
                rw [update_of_ne hne5, update_of_ne hv']; simp [η₀]
          have hlow1 (s : K) : lowEta (update η₀ u₅ s) 1 = lowEta η₀ 1 := by
            funext v'; unfold lowEta
            by_cases hvt' : v' = top4V
            · simp [hvt']
            · rw [ite_eq_right hvt', ite_eq_right hvt']
              have hne5 : Fin.insertNth (1 : Fin 5) false v' ≠ u₅ := fun heq ↦ by
                have h1 := congrFun heq 1
                rw [Fin.insertNth_apply_same, hu₅_1] at h1; exact Bool.noConfusion h1
              rw [update_of_ne hne5]
          have htop_ev (w' : Vertex 4 → K) : eval (update w' top4V 0) Dr = eval w' Dr := by
            have hk : killVarBT top4V Dr = Dr := by
              ext s; rw [coeff_killVarBT]; split_ifs with hs
              · rfl
              · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
            rw [← eval_killVarBT, hk]
          have h1 := h10 (update η₀ u₅ 0)
          have h2 := h10 (update η₀ u₅ (w v))
          rw [hlow0 0, hlow1 0, htop_ev] at h1
          rw [hlow0 (w v), update_eq_self, hlow1 (w v), htop_ev] at h2
          exact h1.symm.trans h2
        rw [← hkill, degreeOf_killVarBT_self]
      exact false_of_dr_two_coords_vanish_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx hDr_ne hc0
        (by decide : (0 : Fin 4) ≠ 3) hTR0 hTR3
  · by_cases hc02 : cPoly 0 = cPoly 2
    · by_cases hc13 : cPoly 1 = cPoly 3
      · exact hc02_13 hc02 hc13
      · exact hkill_singleton 1 (by decide) fun m hm hne ↦ by
          have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa [S03] using hm
          rcases hm' with rfl | rfl | rfl | rfl
          · exact Ne.symm hc01
          · exact absurd rfl hne
          · rw [← hc02]; exact Ne.symm hc01
          · exact hc13
    · exact hkill_singleton 0 (by decide) fun m hm hne ↦ by
        have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa [S03] using hm
        rcases hm' with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hc01
        · exact hc02
        · exact hc03

/-! ### Section 3: Special-Locus `P₁` Witness & Master Theorem 3 (`{0, 2, 3}` & `{0, 1, 3}`) -/

private theorem w3Spill_eq_lookup_n1c (a : Fin 6 → K) (u₅ : Vertex 5) (m : Fin 5)
    (spec : Fin 4 → Option (Fin 6))
    (hspec : ∀ q : Fin 4,
      (spec q = none ∧ ¬ (Cube.weight u₅ = 2 ∧ u₅ (m.succAbove q) = false)) ∨
      ∃ r : Fin 6, spec q = some r ∧ Cube.weight u₅ = 2 ∧ u₅ (m.succAbove q) = false ∧
        Fin.removeNth (m.succAbove q) u₅ = w2V r) :
    w3Spill a u₅ m = ![0, 0, 0, 0, 0, 0, (spec 0).elim 0 a, (spec 1).elim 0 a, (spec 2).elim 0 a, (spec 3).elim 0 a] := by
  have hQ (q : Fin 4) : w3SpillQ a u₅ m q = (spec q).elim 0 a := by
    unfold w3SpillQ
    rcases hspec q with ⟨hnone, hnot⟩ | ⟨r, hsome, hw2, hm0, hrem⟩
    · rw [hnone, Option.elim]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : Fin.insertNth (α := fun _ ↦ Bool) (m.succAbove q) false (w2V r) ≠ u₅ := fun h ↦ hnot ⟨by
        rw [← h]; exact (by decide : ∀ (j : Fin 5) (r' : Fin 6),
          Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j false (w2V r') : Vertex 5) = 2) (m.succAbove q) r,
        by rw [← h, Fin.insertNth_apply_same]⟩
      simp [hne]
    · rw [hsome, Option.elim]
      have hins : Fin.insertNth (α := fun _ ↦ Bool) (m.succAbove q) false (w2V r) = u₅ := by
        rw [← hrem]; funext j
        by_cases hj : j = m.succAbove q
        · subst hj; rw [Fin.insertNth_apply_same, hm0]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
      rw [Finset.sum_eq_single r]
      · simp [hins]
      · intro r' _ hr'
        have hne : Fin.insertNth (α := fun _ ↦ Bool) (m.succAbove q) false (w2V r') ≠ u₅ := fun h ↦ hr' (by
          have h1 : w2V r' = w2V r := by
            have := congrArg (Fin.removeNth (m.succAbove q)) (h.trans hins.symm)
            simpa [Fin.removeNth_insertNth] using this
          exact (by decide : ∀ x y : Fin 6, w2V x = w2V y → x = y) r' r h1)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
  unfold w3Spill; simp only [hQ]

set_option maxHeartbeats 800000 in
/-- On the 1-parameter special locus of `{0, 2, 3}`, `uCov15N1 g a · tauUp i = uCov15N1 g a · tauUp 0`
for ALL `i : Fin 5` and ALL `η : Vertex 5 → K`! -/
private theorem uCov15N1_dot_tauUp_eq_n1c (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (ha0 : a 0 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0)
    (ha52 : a 5 * g 0 = a 2 * g 2) (ha12 : a 1 * g 3 = a 2 * g 2)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i : Fin 5) (η : Vertex 5 → K) :
    ∑ v : Vertex 4, uCov15N1 g a v * tauUp Q b η i v =
      ∑ v : Vertex 4, uCov15N1 g a v * tauUp Q b η 0 v := by
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  have hsing0 : uCov15N1 g a (singV 0) = 0 := by
    unfold uCov15N1; rw [ite_eq_left rfl, Fin.sum_univ_def, hfr10]
    have hs3 := w3Spill_eq_lookup_n1c a ![true, true, false, false, false] 3 ![none, none, some 5, some 5] (by decide)
    have hs0 := w3Spill_eq_lookup_n1c a ![true, true, false, false, false] 0 ![none, some 5, some 5, some 5] (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vw2Vec, hs3, hs0]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1]; field_simp [h2]; ring
  have hsing1 : uCov15N1 g a (singV 1) = -(a 2 * g 2) := by
    unfold uCov15N1
    rw [ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
    have hs3 := w3Spill_eq_lookup_n1c a ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
    have hs0 := w3Spill_eq_lookup_n1c a ![true, false, true, false, false] 0 ![some 5, none, some 4, some 4] (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vw2Vec, hs3, hs0]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1, ha4]; field_simp [h2]; linear_combination -ha52
  have hsing2 : uCov15N1 g a (singV 2) = 0 := by
    unfold uCov15N1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
    have hs4 := w3Spill_eq_lookup_n1c a ![true, false, false, true, false] 4 ![none, some 4, some 4, none] (by decide)
    have hs0 := w3Spill_eq_lookup_n1c a ![true, false, false, true, false] 0 ![some 4, some 4, none, some 3] (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vw2Vec, hs4, hs0]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1, ha3, ha4]; field_simp [h3]; ring
  have hsing3 : uCov15N1 g a (singV 3) = 0 := by
    unfold uCov15N1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
      Fin.sum_univ_def, hfr10]
    have hs3 := w3Spill_eq_lookup_n1c a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have hs0 := w3Spill_eq_lookup_n1c a ![true, false, false, false, true] 0 ![some 3, some 3, some 3, none] (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vw2Vec, hs3, hs0]
    dsimp [uCov10, T10, A10Mat, A10MatInv]; rw [hg1, ha3]; field_simp [h2]; ring
  have hw23_val (k : Fin 10) : uCov15N1 g a (w23V k) = uCov10 g k := uCov15N1_apply_w23V g a k
  have hsum7 (m' : Fin 5) :
      ∑ v : Vertex 4, uCov15N1 g a v * tauUp Q b η m' v =
        -(a 2 * g 2) * η (Fin.insertNth (α := fun _ ↦ Bool) m' true (singV 1)) +
        -(g 0 * g 2) * η (Fin.insertNth (α := fun _ ↦ Bool) m' true (w2V 1)) +
        -(g 0 * g 3) * η (Fin.insertNth (α := fun _ ↦ Bool) m' true (w2V 2)) +
        -(g 2 * g 3) * η (Fin.insertNth (α := fun _ ↦ Bool) m' true (w2V 5)) +
        g 0 * (∑ r : Fin 6, a r * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 0) false (w2V r)) +
               ∑ p : Fin 4, g p * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 0) false (lagW3 p))) +
        g 2 * (∑ r : Fin 6, a r * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 2) false (w2V r)) +
               ∑ p : Fin 4, g p * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 2) false (lagW3 p))) +
        g 3 * (∑ r : Fin 6, a r * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 3) false (w2V r)) +
               ∑ p : Fin 4, g p * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 3) false (lagW3 p))) := by
    have hsum16 (f : Vertex 4 → K) :
        ∑ v : Vertex 4, f v =
          f top4V + f bot4V + f (singV 0) + f (singV 1) + f (singV 2) + f (singV 3) +
          f (w2V 0) + f (w2V 1) + f (w2V 2) + f (w2V 3) + f (w2V 4) + f (w2V 5) +
          f (lagW3 0) + f (lagW3 1) + f (lagW3 2) + f (lagW3 3) := by
      have hS16 : (Finset.univ : Finset (Vertex 4)) =
          ({top4V, bot4V, singV 0, singV 1, singV 2, singV 3,
            w2V 0, w2V 1, w2V 2, w2V 3, w2V 4, w2V 5,
            lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4)) := by decide
      rw [hS16]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; ring
    rw [hsum16]
    rw [uCov15N1_top, uCov15N1_bot, hsing0, hsing1, hsing2, hsing3]
    conv_lhs =>
      rw [show w2V 0 = w23V 0 from rfl, show w2V 1 = w23V 1 from rfl, show w2V 2 = w23V 2 from rfl,
        show w2V 3 = w23V 3 from rfl, show w2V 4 = w23V 4 from rfl, show w2V 5 = w23V 5 from rfl,
        show lagW3 0 = w23V 6 from rfl, show lagW3 1 = w23V 7 from rfl,
        show lagW3 2 = w23V 8 from rfl, show lagW3 3 = w23V 9 from rfl]
    simp only [hw23_val]
    have hu0 : uCov10 g 0 = 0 := by simp [uCov10, hg1]
    have hu1 : uCov10 g 1 = -(g 0 * g 2) := rfl
    have hu2 : uCov10 g 2 = -(g 0 * g 3) := rfl
    have hu3 : uCov10 g 3 = 0 := by simp [uCov10, hg1]
    have hu4 : uCov10 g 4 = 0 := by simp [uCov10, hg1]
    have hu5 : uCov10 g 5 = -(g 2 * g 3) := rfl
    have hu6 : uCov10 g 6 = g 0 := rfl
    have hu7 : uCov10 g 7 = 0 := by simp [uCov10, hg1]
    have hu8 : uCov10 g 8 = g 2 := rfl
    have hu9 : uCov10 g 9 = g 3 := rfl
    rw [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9]
    have hlt_s1 : tauUp Q b η m' (singV 1) = η (Fin.insertNth (α := fun _ ↦ Bool) m' true (singV 1)) := by
      unfold tauUp; rw [ite_eq_left ((by decide : ∀ j : Fin 5, Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j true (singV 1) : Vertex 5) < 4) m')]
    have hlt_w1 : tauUp Q b η m' (w23V 1) = η (Fin.insertNth (α := fun _ ↦ Bool) m' true (w2V 1)) := by
      change tauUp Q b η m' (w2V 1) = _
      unfold tauUp; rw [ite_eq_left ((by decide : ∀ j : Fin 5, Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j true (w2V 1) : Vertex 5) < 4) m')]
    have hlt_w2 : tauUp Q b η m' (w23V 2) = η (Fin.insertNth (α := fun _ ↦ Bool) m' true (w2V 2)) := by
      change tauUp Q b η m' (w2V 2) = _
      unfold tauUp; rw [ite_eq_left ((by decide : ∀ j : Fin 5, Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j true (w2V 2) : Vertex 5) < 4) m')]
    have hlt_w5 : tauUp Q b η m' (w23V 5) = η (Fin.insertNth (α := fun _ ↦ Bool) m' true (w2V 5)) := by
      change tauUp Q b η m' (w2V 5) = _
      unfold tauUp; rw [ite_eq_left ((by decide : ∀ j : Fin 5, Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j true (w2V 5) : Vertex 5) < 4) m')]
    have hw6 : tauUp Q b η m' (w23V 6) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 0) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 0) false (lagW3 p)) := hW23 η m' 0
    have hw8 : tauUp Q b η m' (w23V 8) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 2) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 2) false (lagW3 p)) := hW23 η m' 2
    have hw9 : tauUp Q b η m' (w23V 9) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 3) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (α := fun _ ↦ Bool) (m'.succAbove 3) false (lagW3 p)) := hW23 η m' 3
    rw [hlt_s1, hlt_w1, hlt_w2, hlt_w5, hw6, hw8, hw9]; ring
  rw [hsum7 i, hsum7 0]
  have hsucc (m : Fin 5) (q : Fin 4) :
      m.succAbove q = match m, q with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4
        | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4
        | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4
        | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 := by
    revert m q; decide
  have hη_ins (m' : Fin 5) (b' : Bool) (v : Vertex 4) :
      η (Fin.insertNth (α := fun _ ↦ Bool) m' b' v) =
        η (match m' with
          | 0 => ![b', v 0, v 1, v 2, v 3]
          | 1 => ![v 0, b', v 1, v 2, v 3]
          | 2 => ![v 0, v 1, b', v 2, v 3]
          | 3 => ![v 0, v 1, v 2, b', v 3]
          | 4 => ![v 0, v 1, v 2, v 3, b']) := by
    congr 1; revert m' b' v; decide
  fin_cases i
  · rfl
  · simp only [Fin.sum_univ_six, Fin.sum_univ_four, ha0, ha3, ha4, hg1, zero_mul, zero_add, add_zero, hsucc, hη_ins]
    simp [singV, w2V, lagW3, bot4V, top4V]
    linear_combination (η ![false, true, true, false, false] - η ![true, false, true, false, false]) * ha52
  · simp only [Fin.sum_univ_six, Fin.sum_univ_four, ha0, ha3, ha4, hg1, zero_mul, zero_add, add_zero, hsucc, hη_ins]
    simp [singV, w2V, lagW3, bot4V, top4V]
    linear_combination (η ![false, true, true, false, false] - η ![true, false, true, false, false]) * ha52
  · simp only [Fin.sum_univ_six, Fin.sum_univ_four, ha0, ha3, ha4, hg1, zero_mul, zero_add, add_zero, hsucc, hη_ins]
    simp [singV, w2V, lagW3, bot4V, top4V]
    linear_combination (η ![false, true, true, false, false] - η ![true, false, true, false, false]) * ha52
  · simp only [Fin.sum_univ_six, Fin.sum_univ_four, ha0, ha3, ha4, hg1, zero_mul, zero_add, add_zero, hsucc, hη_ins]
    simp [singV, w2V, lagW3, bot4V, top4V]
    linear_combination (η ![false, true, true, false, false] - η ![true, false, true, false, false]) * ha52 +
      (η ![false, true, false, false, true] - η ![false, true, false, true, false]) * ha12

private theorem pderiv_aeval_chain_n1c (f df : Fin 10 → MvPolynomial (Fin 10) K)
    (k : Fin 10) (hpdf : ∀ a, pderiv k (f a) = df a) (F : MvPolynomial (Fin 10) K) :
    pderiv k (aeval f F) = ∑ a : Fin 10, df a * aeval f (pderiv a F) := by
  induction F using MvPolynomial.induction_on with
  | C α => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p b ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ih, hpdf]
    simp only [map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : ∑ a : Fin 10, df a * (aeval f p * aeval f (pderiv a (X b : MvPolynomial (Fin 10) K))) =
        aeval f p * df b := by
      rw [Finset.sum_eq_single b]
      · simp [pderiv_X, mul_comm]
      · intro a _ hab; simp [pderiv_X, Pi.single_apply, hab, Ne.symm hab]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [h1]
    refine congrArg (aeval f p * df b + ·) (Finset.sum_congr rfl fun a _ ↦ by ring)

set_option maxHeartbeats 1600000 in
/-- Compact `S1N1` semi-invariant classification when `pderiv k₀ P = 0` (`a = 0` on `{0, 2, 3}`). -/
private theorem multiaffine_S1N1_semiInv_of_pderiv_eq_zero_n1c [CharZero K]
    {g : Fin 4 → K} (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hTsemi : ∀ i ∈ S1N1, ∀ j ∈ S1N1, aeval (T10Poly g i j) P = C (c i / c j) * P)
    (k₀ : Fin 10) (hpk0 : pderiv k₀ P = 0) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) := by
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  let V : Submodule K (Fin 10 → K) :=
    { carrier := {v | ∑ a : Fin 10, C (v a) * pderiv a P = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        show ∑ a : Fin 10, C (u a + v a) * pderiv a P = 0
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]; rw [hu, hv, add_zero]
      smul_mem' := fun r {v} hv ↦ by
        show ∑ a : Fin 10, C (r * v a) * pderiv a P = 0
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]; rw [hv, mul_zero] }
  have hT_exp {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) (v : Fin 10 → K) (a : Fin 10) :
      T10 g i j v a = ∑ k : Fin 10, v k * T10 g i j (e10 k) a := by
    have hA_exp (i' : Fin 5) (w : Fin 10 → K) (a' : Fin 10) :
        A10Mat g i' w a' = ∑ m : Fin 10, w m * A10Mat g i' (e10 m) a' := by
      rw [Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      fin_cases i' <;> fin_cases a' <;> (simp [A10Mat, e10]; try ring)
    have hAinv_exp (j' : Fin 5) (hj' : j' ∈ S1N1) (w : Fin 10 → K) (m : Fin 10) :
        A10MatInv g j' w m = ∑ k : Fin 10, w k * A10MatInv g j' (e10 k) m := by
      rw [Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hj_cases : j' = 0 ∨ j' = 3 ∨ j' = 4 := (by decide : ∀ j'' : Fin 5, j'' ∈ S1N1 → j'' = 0 ∨ j'' = 3 ∨ j'' = 4) j' hj'
      rcases hj_cases with rfl | rfl | rfl <;> fin_cases m <;> (simp [A10MatInv, e10]; try ring)
    unfold T10
    rw [hA_exp i (A10MatInv g j v) a]
    simp_rw [hAinv_exp j hj v, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hA_exp i (A10MatInv g j (e10 k)) a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hT_mem {v : Fin 10 → K} (hv : v ∈ V) {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) :
      T10 g i j v ∈ V := by
    show ∑ a : Fin 10, C (T10 g i j v a) * pderiv a P = 0
    have hpd_chain (k : Fin 10) :
        pderiv k (aeval (T10Poly g i j) P) =
          ∑ a : Fin 10, C (T10 g i j (e10 k) a) * aeval (T10Poly g i j) (pderiv a P) := by
      have hT_pd (a : Fin 10) : pderiv k (T10Poly g i j a) = C (T10 g i j (e10 k) a) := by
        unfold T10Poly linPoly10
        rw [map_sum]; simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Pi.single_eq_of_ne hbk]
        · intro h; exact absurd (Finset.mem_univ k) h
      exact pderiv_aeval_chain_n1c (T10Poly g i j) (fun a ↦ C (T10 g i j (e10 k) a)) k hT_pd P
    have hinv_T (F : MvPolynomial (Fin 10) K) : aeval (T10Poly g j i) (aeval (T10Poly g i j) F) = F := by
      refine MvPolynomial.funext fun w ↦ ?_
      have hev (i' j' : Fin 5) (hi' : i' ∈ S1N1) (hj' : j' ∈ S1N1) (w' : Fin 10 → K) (a : Fin 10) :
          eval w' (T10Poly g i' j' a) = T10 g i' j' w' a := by
        unfold T10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
        rw [hT_exp hi' hj' w' a]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [eval_aeval_n1c]
      have h1' : (fun a ↦ eval w (T10Poly g j i a)) = T10 g j i w := funext (hev j i hj hi w)
      rw [h1', eval_aeval_n1c]
      have h2' : (fun a ↦ eval (T10 g j i w) (T10Poly g i j a)) = T10 g i j (T10 g j i w) :=
        funext (hev i j hi hj _)
      rw [h2']; unfold T10; rw [A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hj, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi]
    have hsum0 : ∑ a : Fin 10, C (T10 g i j v a) * aeval (T10Poly g i j) (pderiv a P) = 0 := by
      have h1 : ∑ k : Fin 10, C (v k) * pderiv k (aeval (T10Poly g i j) P) = 0 := by
        rw [hTsemi i hi j hj]
        have h2 : ∑ k : Fin 10, C (v k) * pderiv k (C (c i / c j) * P) =
            C (c i / c j) * ∑ k : Fin 10, C (v k) * pderiv k P := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; ring
        rw [h2, hv, mul_zero]
      rw [← h1]
      simp_rw [hpd_chain, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hT_exp hi hj v a, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    have h2 := congrArg (aeval (T10Poly g j i)) hsum0
    rw [map_zero, map_sum] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, hinv_T]
  have he10_same (a : Fin 10) : e10 (K := K) a a = 1 := by fin_cases a <;> rfl
  have he10_ne (a b : Fin 10) (h : b ≠ a) : e10 (K := K) a b = 0 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl
  have hk0_mem : e10 k₀ ∈ V := by
    show ∑ a : Fin 10, C (e10 k₀ a) * pderiv a P = 0
    rw [Finset.sum_eq_single k₀]
    · rw [he10_same, map_one, one_mul, hpk0]
    · intro a _ ha; rw [he10_ne k₀ a ha, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have he4_to_e3 (he4 : e10 4 ∈ V) : e10 3 ∈ V := by
    have h1 : T10 g 0 3 (T10 g 4 0 (e10 4)) ∈ V := hT_mem (hT_mem he4 hS4 hS0) hS0 hS3
    have heq : T10 g 0 3 (T10 g 4 0 (e10 4)) = (g 3 / g 2) • e10 3 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rw [heq] at h1
    have h2' := V.smul_mem (g 2 / g 3) h1
    rwa [smul_smul, div_mul_div_cancel₀ h3, div_self h2, one_smul] at h2'
  have he8_to_e4 (he8 : e10 8 ∈ V) : e10 4 ∈ V := by
    have hv1 : T10 g 0 3 (e10 8) - e10 8 ∈ V := V.sub_mem (hT_mem he8 hS0 hS3) he8
    have hv2 : T10 g 4 3 (T10 g 0 3 (e10 8) - e10 8) - (T10 g 0 3 (e10 8) - e10 8) ∈ V :=
      V.sub_mem (hT_mem hv1 hS4 hS3) hv1
    have heq : T10 g 4 3 (T10 g 0 3 (e10 8) - e10 8) - (T10 g 0 3 (e10 8) - e10 8) = (g 2)⁻¹ • e10 4 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rw [heq] at hv2
    have h2' := V.smul_mem (g 2) hv2
    rwa [smul_smul, mul_inv_cancel₀ h2, one_smul] at h2'
  have he2_to_e4 (he2 : e10 2 ∈ V) : e10 4 ∈ V := by
    have hv : T10 g 3 0 (e10 2) - T10 g 4 0 (e10 2) ∈ V :=
      V.sub_mem (hT_mem he2 hS3 hS0) (hT_mem he2 hS4 hS0)
    have heq : T10 g 3 0 (e10 2) - T10 g 4 0 (e10 2) = e10 4 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rwa [heq] at hv
  have he3_mem : e10 3 ∈ V := by
    have hk0_cases : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 ∨ k₀ = 4 ∨
        k₀ = 5 ∨ k₀ = 6 ∨ k₀ = 7 ∨ k₀ = 8 ∨ k₀ = 9 :=
      (by decide : ∀ x : Fin 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
        x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9) k₀
    rcases hk0_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := hT_mem hk0_mem hS3 hS0
      have heq : T10 g 3 0 (e10 0) = e10 3 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rwa [heq] at h1
    · refine he4_to_e3 ?_
      have hv := V.sub_mem (hT_mem hk0_mem hS4 hS0) (hT_mem hk0_mem hS3 hS0)
      have heq : T10 g 4 0 (e10 1) - T10 g 3 0 (e10 1) = e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rwa [heq] at hv
    · exact he4_to_e3 (he2_to_e4 hk0_mem)
    · exact hk0_mem
    · exact he4_to_e3 hk0_mem
    · refine he4_to_e3 ?_
      have hv1 := hT_mem hk0_mem hS3 hS0
      have hv2 := V.sub_mem (hT_mem hv1 hS4 hS0) (hT_mem hv1 hS3 hS0)
      have heq : T10 g 4 0 (T10 g 3 0 (e10 5)) - T10 g 3 0 (T10 g 3 0 (e10 5)) = (g 3 / g 0) • e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv2
      have h2' := V.smul_mem (g 0 / g 3) hv2
      rwa [smul_smul, div_mul_div_cancel₀ h3, div_self h0, one_smul] at h2'
    · refine he4_to_e3 (he8_to_e4 ?_)
      have hv := hT_mem hk0_mem hS0 hS3
      have heq : T10 g 0 3 (e10 6) = (g 0 / g 2) • e10 8 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (g 2 / g 0) hv
      rwa [smul_smul, div_mul_div_cancel₀ h0, div_self h2, one_smul] at h2'
    · refine he4_to_e3 ?_
      have hv := V.sub_mem (hT_mem hk0_mem hS4 hS3) hk0_mem
      have heq : T10 g 4 3 (e10 7) - e10 7 = (g 2)⁻¹ • e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (g 2) hv
      rwa [smul_smul, mul_inv_cancel₀ h2, one_smul] at h2'
    · exact he4_to_e3 (he8_to_e4 hk0_mem)
    · refine he4_to_e3 (he2_to_e4 ?_)
      have hv := V.add_mem (V.sub_mem (hT_mem hk0_mem hS4 hS0) (hT_mem hk0_mem hS3 hS0)) hk0_mem
      have heq : (T10 g 4 0 (e10 9) - T10 g 3 0 (e10 9)) + e10 9 = -(g 0)⁻¹ • e10 2 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (-g 0) hv
      rwa [smul_smul, neg_mul_neg, mul_inv_cancel₀ h0, one_smul] at h2'
  let v1 := e10 (K := K) 3
  let v2 := T10 g 0 3 v1
  let v3 := T10 g 3 0 v1
  let v4 := T10 g 4 0 v1
  let v5 := T10 g 0 3 v2
  let v6 := T10 g 4 3 v2
  let v7 := T10 g 0 4 v2
  let v8 := T10 g 3 0 v3
  let v9 := T10 g 3 0 v4
  have hv_mem : v1 ∈ V ∧ v2 ∈ V ∧ v3 ∈ V ∧ v4 ∈ V ∧ v5 ∈ V ∧ v6 ∈ V ∧ v7 ∈ V ∧ v8 ∈ V ∧ v9 ∈ V :=
    ⟨he3_mem, hT_mem he3_mem hS0 hS3, hT_mem he3_mem hS3 hS0, hT_mem he3_mem hS4 hS0,
     hT_mem (hT_mem he3_mem hS0 hS3) hS0 hS3, hT_mem (hT_mem he3_mem hS0 hS3) hS4 hS3,
     hT_mem (hT_mem he3_mem hS0 hS3) hS0 hS4, hT_mem (hT_mem he3_mem hS3 hS0) hS3 hS0,
     hT_mem (hT_mem he3_mem hS4 hS0) hS3 hS0⟩
  have hH9_sub : ∀ w : Fin 10 → K, (∑ a : Fin 10, uCov10 g a * w a = 0) → w ∈ V := by
    intro w hw_orth
    by_contra hnot
    have hq_ne : V.mkQ w ≠ 0 := fun h0' ↦ hnot ((Submodule.Quotient.mk_eq_zero V).mp h0')
    let bQ := Module.Basis.ofVectorSpace K ((Fin 10 → K) ⧸ V)
    have hex : ∃ idx, bQ.repr (V.mkQ w) idx ≠ 0 := by
      by_contra hall; push Not at hall; apply hq_ne
      exact bQ.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm)
    obtain ⟨idx, hidx⟩ := hex
    let φ : (Fin 10 → K) →ₗ[K] K := ((Finsupp.lapply idx).comp bQ.repr.toLinearMap).comp V.mkQ
    let u : Fin 10 → K := fun a ↦ φ (e10 a)
    have hφ_eq (x : Fin 10 → K) : φ x = ∑ a : Fin 10, u a * x a := by
      have hx : x = ∑ a : Fin 10, x a • e10 a := by
        funext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
        · simp [he10_same]
        · intro a _ hab; simp [he10_ne a b (Ne.symm hab)]
        · intro h; exact absurd (Finset.mem_univ b) h
      conv_lhs => rw [hx]
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hu_V (x : Fin 10 → K) (hx : x ∈ V) : ∑ a : Fin 10, u a * x a = 0 := by
      rw [← hφ_eq]; dsimp only [φ]
      rw [LinearMap.comp_apply]
      change ((Finsupp.lapply idx).comp bQ.repr.toLinearMap) (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero V).mpr hx, map_zero]
    have hv2_eq : v2 = e10 0 := by
      funext a; fin_cases a <;> simp [v2, v1, T10, A10Mat, A10MatInv, e10, hg1]
    have hv3_eq : v3 = ![0, -(g 2 / g 0), 0, 0, 0, 0, -(g 2 ^ 2 / g 0), 0, 0, 0] := by
      funext a; fin_cases a <;> simp [v3, v1, T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h0] <;> ring
    have hv4_eq : v4 = ![0, -(g 2 / g 0), -(g 2 / g 0), 0, 0, 1, -(g 2 ^ 2 / g 0), 0, 0, 0] := by
      funext a; fin_cases a <;> simp [v4, v1, T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h0] <;> ring
    have e1 := hu_V v1 hv_mem.1
    have e2 := hu_V v2 hv_mem.2.1
    have e3 := hu_V v3 hv_mem.2.2.1
    have e4 := hu_V v4 hv_mem.2.2.2.1
    have e5 := hu_V v5 hv_mem.2.2.2.2.1
    have e6 := hu_V v6 hv_mem.2.2.2.2.2.1
    have e7 := hu_V v7 hv_mem.2.2.2.2.2.2.1
    have e8 := hu_V v8 hv_mem.2.2.2.2.2.2.2.1
    have e9 := hu_V v9 hv_mem.2.2.2.2.2.2.2.2
    rw [hv2_eq] at e2
    rw [hv3_eq] at e3
    rw [hv4_eq] at e4
    simp only [v5, v6, v7, v8, v9, hv2_eq, hv3_eq, hv4_eq] at e5 e6 e7 e8 e9
    simp [Fin.sum_univ_def, hfr10, v1, T10, A10Mat, A10MatInv, e10, hg1] at e1 e2 e3 e4 e5 e6 e7 e8 e9
    set l : K := u 9 / g 3
    have hu_eq (a : Fin 10) : u a = l * uCov10 g a := by
      have hu3 : u 3 = 0 := by linear_combination e1
      have hu0 : u 0 = 0 := by linear_combination e2
      have hu7 : u 7 = 0 := by
        have h1 : (-(g 2 ^ 2 * g 0)) * u 7 = 0 := by field_simp [h0, h2, h3] at e8; linear_combination e8
        exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h2) h0))
      have hu2 : u 2 = -(g 0 * u 9) := by
        have h1 : (-(g 0 / g 3)) * (u 2 + g 0 * u 9) = 0 := by
          field_simp [h0, h2, h3] at e7 ⊢; linear_combination e7
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h0 h3))
        linear_combination h2'
      have hu4 : u 4 = 0 := by
        have h1 : (-g 0) * u 4 = 0 := by
          field_simp [h0, h2, h3] at e6; linear_combination e6 - g 2 * hu0 + g 0 * hu2
        exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr h0)
      have hu6 : u 6 = g 0 * l := by
        have h1 : (-(g 0 * g 3)) * (g 3 * u 6 + u 2) = 0 := by
          field_simp [h0, h2, h3] at e9
          linear_combination e9 - g 2 * g 3 * hu0 + g 0 * g 2 * hu4 + g 0 * g 2 ^ 2 * hu7
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero h0 h3))
        dsimp only [l]; field_simp [h3]; linear_combination h2' - hu2
      have hu1 : u 1 = -(g 0 * g 2 * l) := by
        have h1 : (-(g 2 / g 0)) * (u 1 + g 2 * u 6) = 0 := by
          field_simp [h0, h2, h3] at e3 ⊢; linear_combination e3
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h2 h0))
        linear_combination h2' - g 2 * hu6
      have hu8 : u 8 = g 2 * l := by
        have h1 : (-(g 0 / g 2)) * (u 1 + g 0 * u 8) = 0 := by
          field_simp [h0, h2, h3] at e5 ⊢; linear_combination e5
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h0 h2))
        have h3' : g 0 * (u 8 - g 2 * l) = 0 := by linear_combination h2' - hu1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_left h0)
      have hu5 : u 5 = -(g 2 * g 3 * l) := by
        have h1 : u 5 - (g 2 / g 0) * u 2 = 0 := by
          field_simp [h0, h2, h3] at e4 e3 ⊢; linear_combination e4 - e3
        have h2' : u 5 = (g 2 / g 0) * u 2 := sub_eq_zero.mp h1
        rw [h2', hu2]; dsimp only [l]; field_simp [h0, h3]
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
          a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 :=
        (by decide : ∀ x : Fin 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
          x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9) a
      rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [uCov10]
      · rw [hu0, hg1]; ring
      · rw [hu1]; ring
      · rw [hu2]; dsimp only [l]; field_simp [h3]
      · rw [hu3, hg1]; ring
      · rw [hu4, hg1]; ring
      · rw [hu5]; ring
      · rw [hu6]; ring
      · rw [hu7, hg1]; ring
      · rw [hu8]; ring
      · dsimp only [l]; field_simp [h3]
    apply hidx
    change φ w = 0
    rw [hφ_eq w]
    calc ∑ a : Fin 10, u a * w a = l * ∑ a : Fin 10, uCov10 g a * w a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [hu_eq a]; ring
      _ = 0 := by rw [hw_orth, mul_zero]
  have htrans (w : Fin 10 → K) (hw : ∑ a : Fin 10, uCov10 g a * w a = 0) (x : Fin 10 → K) :
      eval (x + w) P = eval x P := by
    let f : Polynomial K :=
      MvPolynomial.eval₂ Polynomial.C (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) P
    have hf_ev (t : K) : f.eval t = eval (x + t • w) P := by
      have hgen (F : MvPolynomial (Fin 10) K) :
          (MvPolynomial.eval₂ Polynomial.C (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) F).eval t =
            eval (x + t • w) F := by
        induction F using MvPolynomial.induction_on with
        | C α => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p a ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_X, map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
          ring
      exact hgen P
    have hf_deriv : f.derivative = 0 := Polynomial.funext fun t ↦ by
      have hd_ev : f.derivative.eval t =
          eval (x + t • w) (∑ a : Fin 10, C (w a) * pderiv a P) := by
        have hpe (F : MvPolynomial (Fin 10) K) :
            (MvPolynomial.eval₂ Polynomial.C
              (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) F).eval t =
              eval (x + t • w) F := by
          induction F using MvPolynomial.induction_on with
          | C α => simp
          | add p' q' hp' hq' => simp only [eval₂_add, Polynomial.eval_add, map_add, hp', hq']
          | mul_X p' a ih' =>
            simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_X, map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih']
            ring
        have hgen (F : MvPolynomial (Fin 10) K) :
            (MvPolynomial.eval₂ Polynomial.C (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) F).derivative.eval t =
              eval (x + t • w) (∑ a : Fin 10, C (w a) * pderiv a F) := by
          induction F using MvPolynomial.induction_on with
          | C α => simp
          | add p q hp hq =>
            simp only [eval₂_add, Polynomial.derivative_add, Polynomial.eval_add, map_add,
              mul_add, Finset.sum_add_distrib, hp, hq]
          | mul_X p b ih =>
            simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, Polynomial.derivative_add,
              Polynomial.derivative_C, Polynomial.derivative_X, zero_add, mul_one, mul_zero,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              Polynomial.eval_zero, zero_mul, ih, hpe, Derivation.leibniz, pderiv_X, smul_eq_mul,
              map_sum, map_add, map_mul, eval_C, eval_X]
            have hsum_split :
                ∑ a : Fin 10, w a * (eval (x + t • w) p *
                  eval (x + t • w) (Pi.single (M := fun _ : Fin 10 ↦ MvPolynomial (Fin 10) K) a 1 b) +
                  (x b + t * w b) * eval (x + t • w) (pderiv a p)) =
                eval (x + t • w) p * w b +
                  (x b + t * w b) * ∑ a : Fin 10, w a * eval (x + t • w) (pderiv a p) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_eq_single b]
                · simp [mul_comm]
                · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
                · intro h; exact absurd (Finset.mem_univ b) h
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_split ⊢
            rw [hsum_split]; ring
        exact hgen P
      rw [hd_ev, hH9_sub w hw, map_zero, Polynomial.eval_zero]
    have hf_const : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hf_deriv
    have h0_ev := congrArg (Polynomial.eval 0) hf_const
    rw [hf_ev 0, zero_smul, add_zero, Polynomial.eval_C] at h0_ev
    have h1 := congrArg (Polynomial.eval 1) hf_const
    rw [hf_ev 1, one_smul, Polynomial.eval_C, ← h0_ev] at h1
    exact h1
  have hP_eq : P = C (eval (e10 6) P / g 0 ^ d) * (P1Poly g) ^ d := by
    refine MvPolynomial.funext fun x ↦ ?_
    set lam : K := eval x (P1Poly g) / g 0
    have hw_orth : ∑ a : Fin 10, uCov10 g a * (x a - (lam • e10 6) a) = 0 := by
      have hP1 : eval x (P1Poly g) = ∑ a : Fin 10, uCov10 g a * x a := by
        unfold P1Poly; simp only [map_sum, map_mul, eval_C, eval_X]
      have h6 : uCov10 g 6 = g 0 := rfl
      have hsum : ∑ a : Fin 10, uCov10 g a * (x a - (lam • e10 6) a) =
          (∑ a : Fin 10, uCov10 g a * x a) - lam * uCov10 g 6 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        rw [Finset.sum_eq_single 6]
        · simp [he10_same]; ring
        · intro a _ ha; simp [he10_ne 6 a ha]
        · intro h; exact absurd (Finset.mem_univ 6) h
      rw [hsum, ← hP1, h6]; dsimp only [lam]; rw [div_mul_cancel₀ _ h0, sub_self]
    have htr := htrans (x - lam • e10 6) hw_orth (lam • e10 6)
    rw [add_sub_cancel] at htr
    have hhom_ev := eval_smul_of_isHomog_n1c hPhom lam (e10 6)
    rw [htr, hhom_ev, map_mul, map_pow, eval_C]
    dsimp only [lam]; rw [div_pow]; ring
  have he6_ne : eval (e10 6) P ≠ 0 := fun h0' ↦ hP_ne (by rw [hP_eq, h0', zero_div, map_zero, zero_mul])
  have hd_le1 : d ≤ 1 := by
    have hcoeff_d : P.coeff (Finsupp.single 6 d) = eval (e10 6) P := by
      let f : Polynomial K := MvPolynomial.eval₂ Polynomial.C
        (fun a : Fin 10 ↦ if a = 6 then Polynomial.X else 0) P
      have hf_ev (t : K) : f.eval t = t ^ d * eval (e10 6) P := by
        have h1_gen (F' : MvPolynomial (Fin 10) K) :
            (MvPolynomial.eval₂ Polynomial.C (fun a : Fin 10 ↦ if a = 6 then Polynomial.X else 0) F').eval t =
              eval (t • e10 6) F' := by
          induction F' using MvPolynomial.induction_on with
          | C α => simp
          | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p a ih =>
            simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
            by_cases ha : a = 6
            · subst ha; simp [he10_same]
            · simp [ha, he10_ne 6 a ha]
        rw [h1_gen P, eval_smul_of_isHomog_n1c hPhom t (e10 6)]
      have hf_eq : f = Polynomial.C (eval (e10 6) P) * Polynomial.X ^ d :=
        Polynomial.funext fun t ↦ by rw [hf_ev t, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      have hf_coeff : f.coeff d = P.coeff (Finsupp.single 6 d) := by
        dsimp only [f]; conv_lhs => rw [P.as_sum]
        rw [eval₂_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (Finsupp.single 6 d)]
        · rw [eval₂_monomial, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
            Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro s hs hne
          rw [eval₂_monomial]
          by_cases hother : ∃ a : Fin 10, a ≠ 6 ∧ s a ≠ 0
          · obtain ⟨a, ha6, hsa⟩ := hother
            have hprod0 : (s.prod fun b e ↦ (if b = 6 then (Polynomial.X : Polynomial K) else 0) ^ e) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsa) (by dsimp only; rw [ite_eq_right ha6, zero_pow hsa])
            rw [hprod0, mul_zero, Polynomial.coeff_zero]
          · push Not at hother
            have hs_eq : s = Finsupp.single 6 (s 6) := by
              ext a; by_cases ha : a = 6
              · subst ha; simp
              · rw [Finsupp.single_eq_of_ne ha]; exact hother a ha
            have hsd : s 6 ≠ d := fun heq ↦ hne (by rw [hs_eq, heq])
            rw [hs_eq, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right hsd.symm]
        · intro hnot
          have h0' : P.coeff (Finsupp.single 6 d) = 0 := MvPolynomial.notMem_support_iff.mp hnot
          rw [h0', eval₂_monomial, map_zero, zero_mul, Polynomial.coeff_zero]
      rw [← hf_coeff, hf_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    have hmem : Finsupp.single (6 : Fin 10) d ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_d]; exact he6_ne)
    have hle := (monomial_le_degreeOf (6 : Fin 10) hmem).trans (hMA 6)
    simpa [Finsupp.single_eq_same] using hle
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · left; refine ⟨rfl, eval (e10 6) P, he6_ne, ?_⟩; simpa using hP_eq
  · right; refine ⟨rfl, eval (e10 6) P / g 0, div_ne_zero he6_ne h0, ?_⟩; simpa using hP_eq

private theorem pderiv_top4V_ne_zero_n1c {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) :
    pderiv top4V Q ≠ 0 := by
  intro h0
  have hmem : top4V ∈ Q.vars := hC.fullSupport top4V
  rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
  obtain ⟨m, hm_supp, hm_pos⟩ := hmem
  have hm1 : m top4V = 1 :=
    le_antisymm ((MvPolynomial.monomial_le_degreeOf top4V hm_supp).trans (hC.multiAffine top4V))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
  have hcoeff : (pderiv top4V Q).coeff (m - Finsupp.single top4V 1) = Q.coeff m := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext v; by_cases hv : v = top4V
      · subst hv; simp [hm1]
      · simp [hv]
    rw [hadd]; simp [hm1]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact mem_support_iff.mp hm_supp hcoeff.symm

private theorem degreeOf_shiftPolyBT_le_n1c {σ : Type*} [DecidableEq σ] (U : σ → K)
    {P : MvPolynomial σ K} {u : σ} {n : ℕ} (h : P.degreeOf u ≤ n) :
    (shiftPolyBT U P).degreeOf u ≤ n := by
  unfold shiftPolyBT
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra hgt; push Not at hgt
  have h0 : (eval₂ C (fun v ↦ X v + C (U v)) P).coeff s = 0 := by
    rw [P.as_sum, eval₂_sum, coeff_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht_le : t u ≤ n := (monomial_le_degreeOf u ht).trans h
    have hmon_le : (eval₂ C (fun v ↦ X v + C (U v)) (monomial t (P.coeff t))).degreeOf u ≤ t u := by
      rw [eval₂_monomial]
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      have hprod_le : ∀ (S : Finset σ),
          (∏ v ∈ S, (X v + C (U v) : MvPolynomial σ K) ^ t v).degreeOf u ≤
            ∑ v ∈ S, if v = u then t v else 0 := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          refine (degreeOf_mul_le u _ _).trans (Nat.add_le_add ?_ ih)
          refine (degreeOf_pow_le u _ _).trans ?_
          have hbase : (X a + C (U a) : MvPolynomial σ K).degreeOf u ≤ if a = u then 1 else 0 := by
            refine (degreeOf_add_le u _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
            by_cases hau : a = u
            · subst hau; rw [degreeOf_X]
            · rw [degreeOf_X, ite_eq_right (Ne.symm hau), ite_eq_right hau]
          calc t a * (X a + C (U a) : MvPolynomial σ K).degreeOf u
              ≤ t a * (if a = u then 1 else 0) := Nat.mul_le_mul_left _ hbase
            _ = if a = u then t a else 0 := by split_ifs <;> ring
      refine (hprod_le t.support).trans ?_
      by_cases hu : u ∈ t.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hb; simp [hb]
        · intro h'; exact absurd hu h'
      · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right (fun h' : b = u ↦ hu (h' ▸ hb)))]
        exact Nat.zero_le _
    by_contra hne
    have hle := (monomial_le_degreeOf u (mem_support_iff.mpr hne)).trans hmon_le
    omega
  exact mem_support_iff.mp hs h0

private theorem s2_layered_setup_n1c {Q : MvPolynomial (Vertex 4) K}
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
      have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
      simp [lower4, ext0, hw4, topProfile_top4V]
    · dsimp only [b]; rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp
  have hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := fun m ↦ by
    rw [hlower4, hlayerA, hx']; exact hAx
  have hlow : lowVal Q b = fun _ ↦ x4Val Q x := by
    funext m; unfold lowVal; rw [hlower4, hlayerA, hlayerB, hx']
    have hA_eq : eval x (allDegA Q) = eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
      have hs : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
    have hB_eq : eval x (allDegB Q) = eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
      have hs : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
      simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
    have hd : eval (midTriple x) (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    rw [hA_eq] at hAx ⊢; rw [hB_eq]
    show _ = -eval (midTriple x) (allDegBeta Q) / eval (midTriple x) (allDegAlpha Q)
    rw [div_eq_div_iff hAx hαx]; linear_combination (-1 : K) * hd
  have hU_all (i : Fin 5) : upLimB b (lowVal Q b) i = U := by
    rw [hlow]; funext v
    have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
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

set_option maxHeartbeats 600000 in
private theorem A10Mat_add_n1c (g : Fin 4 → K) (i : Fin 5) (u v : Fin 10 → K) (k : Fin 10) :
    A10Mat g i (u + v) k = A10Mat g i u k + A10Mat g i v k := by
  fin_cases i <;> fin_cases k <;> (simp [A10Mat]; try ring)

set_option maxHeartbeats 600000 in
private theorem A10Mat_smul_n1c (g : Fin 4 → K) (i : Fin 5) (c : K) (u : Fin 10 → K) (k : Fin 10) :
    A10Mat g i (c • u) k = c * A10Mat g i u k := by
  fin_cases i <;> fin_cases k <;> (simp [A10Mat]; try ring)

private theorem A10Mat_sum_n1c (g : Fin 4 → K) (i : Fin 5) (s : Finset (Fin 10))
    (f : Fin 10 → Fin 10 → K) (k : Fin 10) :
    A10Mat g i (∑ j ∈ s, f j) k = ∑ j ∈ s, A10Mat g i (f j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A10Mat_smul_n1c g i 0 0 k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, A10Mat_add_n1c, ih]

private theorem eval_A10Poly_eq_A10Mat_n1c (g : Fin 4 → K) (i : Fin 5) (w : Fin 10 → K) (k : Fin 10) :
    eval w (A10Poly g i k) = A10Mat g i w k := by
  unfold A10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
  have he10_same (a : Fin 10) : e10 (K := K) a a = 1 := by fin_cases a <;> rfl
  have he10_ne (a b : Fin 10) (h : b ≠ a) : e10 (K := K) a b = 0 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl
  have hw : w = ∑ j : Fin 10, w j • e10 j := by
    funext a; rw [Finset.sum_apply, Finset.sum_eq_single a]
    · simp [he10_same]
    · intro b _ hba; simp [he10_ne b a (Ne.symm hba)]
    · intro h; exact absurd (Finset.mem_univ a) h
  conv_rhs => rw [hw]
  rw [A10Mat_sum_n1c]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [A10Mat_smul_n1c, mul_comm]

private theorem eval_A10InvPoly_eq_A10MatInv_n1c (g : Fin 4 → K) {i : Fin 5} (hi : i ∈ S1N1)
    (w : Fin 10 → K) (k : Fin 10) :
    eval w (A10InvPoly g i k) = A10MatInv g i w k := by
  unfold A10InvPoly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [Fin.sum_univ_def, hfr10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hi' : i = 0 ∨ i = 3 ∨ i = 4 := (by decide : ∀ j : Fin 5, j ∈ S1N1 → j = 0 ∨ j = 3 ∨ j = 4) i hi
  rcases hi' with rfl | rfl | rfl <;> fin_cases k <;> (simp [A10MatInv, e10]; try ring)

set_option maxHeartbeats 1200000 in
/-- **Special-Locus `P₁` Factorization Witness on `{0, 2, 3}` (BOTH `a ≠ 0` and `a = 0`):**
On the 1-parameter special locus (`c = 0`, `g 1 = 0, g 0, g 2, g 3 ≠ 0`, `a 0 = a 3 = a 4 = 0`,
`a 5 * g 0 = a 2 * g 2`, `a 1 * g 3 = a 2 * g 2`), there exists a shift `c₀ : K`, minimal order
`k₀ ≥ 1`, and scalar `ρ ≠ 0` such that `H c₀ k₀ = C ρ * linFormV (uCov15N1 g a) * L` or
`L = C ρ * linFormV (uCov15N1 g a) * H c₀ k₀`! -/
private theorem exists_p1_witness_n1_special_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg1 : g 1 = 0) (hg_0 : g 0 ≠ 0) (hg_2 : g 2 ≠ 0) (hg_3 : g 3 ≠ 0)
    (ha0 : a 0 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0)
    (ha52 : a 5 * g 0 = a 2 * g 2) (ha12 : a 1 * g 3 = a 2 * g 2)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    let U := layU Q (x 0) (x 1) (x 2) (x 3)
    ∃ (a_ord : ℕ) (ha1 : 1 ≤ a_ord)
      (_ha_lt : ∀ m < a_ord, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0)
      (c₀ : K) (k₀ : ℕ) (hk1 : 1 ≤ k₀)
      (_hk_lt : ∀ m < k₀, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0)
      (ρ : K), ρ ≠ 0 ∧
      ((homogPartBT k₀ (shiftPolyBT U (topAt c₀ Q)) =
          C ρ * linFormV (uCov15N1 g a) * homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ∧
        homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0) ∨
       (homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) =
          C ρ * linFormV (uCov15N1 g a) * homogPartBT k₀ (shiftPolyBT U (topAt c₀ Q)) ∧
        homogPartBT k₀ (shiftPolyBT U (topAt c₀ Q)) ≠ 0)) := by
  classical
  intro U
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set b := layB (x 0) (x 1) (x 2) (x 3)
  obtain ⟨hreg, hU_all, hAU, hBU⟩ := s2_layered_setup_n1c hCQ hΔ hA1 hB1 hαx hAx
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hSURJ : ∀ i ∈ S1N1, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v := fun _ hi ↦
    surj_n1 Q b a g hg1 hg_0 hg_2 hg_3 hW23 hi
  let Λ : MvPolynomial (Vertex 4) K := linFormV (uCov15N1 g a)
  have hΛ_eq : Λ = ∑ v : Vertex 4, C (uCov15N1 g a v) * X v := rfl
  have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_n1c hCQ))
  set a_ord : ℕ := Nat.find hexA
  have hL_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT U (pderiv top4V Q)) = 0 := fun n hn ↦ by
    by_contra hne; exact Nat.find_min hexA hn hne
  have ha1 : 1 ≤ a_ord := by
    by_contra h0; have : a_ord = 0 := by omega
    rw [this] at hL_ne
    have h0' : homogPartBT 0 (shiftPolyBT U (pderiv top4V Q)) = 0 := by
      ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · have hs0 : s = 0 := by
          ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra hne
          have hv := Finsupp.mem_support_iff.mpr hne
          have hle := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
          have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
        subst hs0
        rw [← constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT_n1c]
        simpa using hAU
      · rfl
    exact hL_ne h0'
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))
  have hLhom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v _).trans
      (degreeOf_shiftPolyBT_le_n1c U ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans
      (degreeOf_shiftPolyBT_le_n1c U (le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))))
  -- Off-pole series leading cross identity for ANY `c : K` and minimal `k`:
  set fSer : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) :
      PowerSeries.coeff 0 (fSer η i w) = U w := by
    have h := congrFun (coeff_zero_offUpSer Q b η i) w
    dsimp only [fSer]; rw [h, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) :
      (fun w ↦ PowerSeries.coeff 1 (fSer η i w)) = tauUp Q b η i :=
    funext fun w ↦ coeff_one_upSer Q b hreg η i w
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 :=
    fun i l ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i l
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (fSer η i) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (fSer η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (fSer η j) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (fSer η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i j
  -- Core classification at any shift `c` and minimal `k`:
  have hcore (c : K) (k : ℕ) (hk_ne : homogPartBT k (shiftPolyBT U (topAt c Q)) ≠ 0)
      (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT U (topAt c Q)) = 0) :
      (∃ μ : K, μ ≠ 0 ∧ homogPartBT k (shiftPolyBT U (topAt c Q)) = C μ * L) ∨
      (∃ ρ : K, ρ ≠ 0 ∧
        (homogPartBT k (shiftPolyBT U (topAt c Q)) = C ρ * Λ * L ∨
         L = C ρ * Λ * homogPartBT k (shiftPolyBT U (topAt c Q)))) := by
    set H := homogPartBT k (shiftPolyBT U (topAt c Q))
    have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
    have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
      refine (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_n1c U ?_)
      unfold topAt
      refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
      exact (MvPolynomial.degreeOf_mul_le v _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
    have hH_top : H.degreeOf top4V = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans
        (degreeOf_shiftPolyBT_le_n1c U ?_))
      unfold topAt
      refine (MvPolynomial.degreeOf_add_le top4V _ _).trans (max_le
        (Nat.le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
      exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add, degreeOf_pderiv_self_eq_zero_bt (hMA top4V)])
    have hpair_all (i j : Fin 5) (η : Vertex 5 → K) :
        eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) L := by
      have h := lowestPart_degSlope_order Q c U k a_ord hk_lt ha_lt (fSer η i) (fSer η j)
        (hf0 η i) (hf0 η j) (hser η i j)
      rw [hf1, hf1] at h; exact h
    let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
    set G := gcd H L with hG_def
    obtain ⟨H', hH_eq⟩ := gcd_dvd_left H L
    obtain ⟨L', hL_eq⟩ := gcd_dvd_right H L
    rw [← hG_def] at hH_eq hL_eq
    have hG_ne : G ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, zero_mul])
    have hH'_ne : H' ≠ 0 := fun h0 ↦ hk_ne (by rw [hH_eq, h0, mul_zero])
    have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
    have hrel : IsRelPrime H' L' := by
      intro d hd1 hd2
      have hdG : G * d ∣ G := dvd_gcd (hH_eq ▸ mul_dvd_mul_left G hd1) (hL_eq ▸ mul_dvd_mul_left G hd2)
      obtain ⟨q, hq⟩ := hdG
      exact isUnit_iff_exists_inv.mpr ⟨q, mul_left_cancel₀ hG_ne (by rw [← mul_assoc, ← hq, mul_one])⟩
    obtain ⟨dG, dH', _, _, hH'hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hHhom)
    obtain ⟨_, dL', _, _, hL'hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hLhom)
    have hG_top : G.degreeOf top4V = 0 := by
      have h1 := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
    have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
      have h1 := hH_MA v; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at h1; omega
    have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
      have h1 := hL_MA v; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
    have hH'_top : H'.degreeOf top4V = 0 := by
      have h1 := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at h1; omega
    have hL'_top : L'.degreeOf top4V = 0 := by
      have h1 := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1; omega
    have h_poly_ne_S1N1 (P : MvPolynomial (Vertex 4) K) (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0)
        (m' : Fin 5) (hm' : m' ∈ S1N1) : aeval (tauUpPoly Q b m') P ≠ 0 := by
      obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
      obtain ⟨η, hη⟩ := hSURJ m' hm' w
      intro h0; have hev := congrArg (MvPolynomial.eval η) h0
      rw [map_zero, eval_aeval_n1c] at hev
      have hτ : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' := funext fun v ↦ eval_tauUpPoly Q b η m' v
      rw [hτ] at hev
      have hagree : eval (tauUp Q b η m') P = eval w P := by
        rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
        congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v = top4V
        · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hP_top ▸ monomial_le_degreeOf top4V hs)
          rw [h0', pow_zero, pow_zero]
        · rw [hη v hv]
      rw [hagree] at hev; exact hw hev
    have hG_poly_ne := h_poly_ne_S1N1 G hG_ne hG_top
    have hL'_S1N1_ne := h_poly_ne_S1N1 L' hL'_ne hL'_top
    have hpair_S1N1 (i : Fin 5) (hi : i ∈ S1N1) (j : Fin 5) (hj : j ∈ S1N1) (η : Vertex 5 → K) :
        eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
          eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L' := by
      have hpoly0 : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
          (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' -
            aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L') = 0 := by
        refine MvPolynomial.funext fun η' ↦ ?_
        simp only [map_mul, map_sub, map_zero, eval_aeval_n1c]
        have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
          funext fun v ↦ eval_tauUpPoly Q b η' m' v
        simp only [hτ]
        have h1 := hpair_all i j η'
        rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
        linear_combination h1
      have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left (mul_ne_zero (hG_poly_ne i hi) (hG_poly_ne j hj))
      have hev := congrArg (MvPolynomial.eval η) hdiff0
      simp only [map_sub, map_mul, map_zero, eval_aeval_n1c] at hev
      have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
        funext fun v ↦ eval_tauUpPoly Q b η m' v
      simp only [hτ] at hev
      exact sub_eq_zero.mp hev
    have htrans_S1N1 : ∀ {e : Vertex 4 → K}, e ∈ kerImgClosure S1N1 Q b →
        ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' :=
      transInv_of_kerImgClosure_n1c hSURJ hH'_top hL'_top hH'_ne hL'_ne hH'hom hrel hpair_S1N1
    have hfinish_of_pair {αH αL : K} (hαH : αH ≠ 0) (hαL : αL ≠ 0)
        (hpair_Λ : (H' = C αH ∧ L' = C αL) ∨ (H' = C αH * Λ ∧ L' = C αL) ∨ (H' = C αH ∧ L' = C αL * Λ)) :
        (∃ μ : K, μ ≠ 0 ∧ H = C μ * L) ∨ (∃ ρ : K, ρ ≠ 0 ∧ (H = C ρ * Λ * L ∨ L = C ρ * Λ * H)) := by
      rcases hpair_Λ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
        rw [hH_eq, hL_eq, h1, h2, ← mul_assoc, mul_comm (C (αH / αL)) G, mul_assoc, ← map_mul, div_mul_cancel₀ _ hαL]
      · right; refine ⟨αH / αL, div_ne_zero hαH hαL, Or.inl ?_⟩
        rw [hH_eq, hL_eq, h1, h2]
        have hC' : (C (αH / αL) : MvPolynomial (Vertex 4) K) * C αL = C αH := by
          rw [← map_mul, div_mul_cancel₀ _ hαL]
        calc G * (C αH * Λ) = G * (C (αH / αL) * C αL * Λ) := by rw [hC']
          _ = C (αH / αL) * Λ * (G * C αL) := by ring
      · right; refine ⟨αL / αH, div_ne_zero hαL hαH, Or.inr ?_⟩
        rw [hH_eq, hL_eq, h1, h2]
        have hC' : (C (αL / αH) : MvPolynomial (Vertex 4) K) * C αH = C αL := by
          rw [← map_mul, div_mul_cancel₀ _ hαH]
        calc G * (C αL * Λ) = G * (C (αL / αH) * C αH * Λ) := by rw [hC']
          _ = C (αL / αH) * Λ * (G * C αH) := by ring
    by_cases ha_ne : ∃ k' : Fin 6, a k' ≠ 0
    · -- `a ≠ 0` on the special locus: `uCov15N1_codim1` pins `H', L'` to `{C α, C α * Λ}`!
      have hcodim := uCov15N1_codim1 Q b a g hg1 hg_0 hg_2 hg_3 hW23 ha_ne
      have hpoly_Λ (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous dP)
          (hPMA : ∀ v, P.degreeOf v ≤ 1) (hPtop : P.degreeOf top4V = 0)
          (hP_tr : ∀ v ∈ kerImgClosure S1N1 Q b, ∀ w, eval (w + v) P = eval w P) :
          (dP = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (dP = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * Λ) := by
        let e0 : Vertex 4 → K := Pi.single (lagW3 0) 1
        have hP_eq : P = C (eval e0 P / g 0 ^ dP) * Λ ^ dP := by
          refine MvPolynomial.funext fun w ↦ ?_
          set lam : K := eval w Λ / g 0
          let u : Vertex 4 → K := update (w - lam • e0) top4V 0
          have hu_top : u top4V = 0 := update_self _ _ _
          have hu_orth : ∑ v : Vertex 4, uCov15N1 g a v * u v = 0 := by
            have hΛw : eval w Λ = ∑ v : Vertex 4, uCov15N1 g a v * w v := eval_linFormV (uCov15N1 g a) w
            have hsum : ∑ v : Vertex 4, uCov15N1 g a v * u v =
                (∑ v : Vertex 4, uCov15N1 g a v * w v) - lam * g 0 := by
              have hrep (v : Vertex 4) : uCov15N1 g a v * u v =
                  uCov15N1 g a v * w v - lam * (uCov15N1 g a v * e0 v) := by
                by_cases hv : v = top4V
                · subst hv; rw [uCov15N1_top]; ring
                · dsimp only [u]; rw [update_of_ne hv]; simp [Pi.sub_apply, Pi.smul_apply]; ring
              simp_rw [hrep, Finset.sum_sub_distrib, ← Finset.mul_sum]
              congr 1; congr 1
              rw [Finset.sum_eq_single (lagW3 0)]
              · change uCov15N1 g a (w23V 6) * e0 (lagW3 0) = g 0
                rw [uCov15N1_apply_w23V]; simp [e0, uCov10]
              · intro v _ hv; simp [e0, Pi.single_eq_of_ne hv]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hsum, ← hΛw]; dsimp only [lam]; rw [div_mul_cancel₀ _ hg_0, sub_self]
          have htr := hP_tr u (hcodim u hu_top hu_orth) (lam • e0)
          have hagree : eval (lam • e0 + u) P = eval w P := by
            rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
            congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hv : v = top4V
            · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hPtop ▸ monomial_le_degreeOf top4V hs)
              rw [h0', pow_zero, pow_zero]
            · dsimp only [u]; simp [update_of_ne hv]
          rw [hagree, eval_smul_of_isHomog_n1c hPhom lam e0] at htr
          rw [htr, map_mul, map_pow, eval_C]
          dsimp only [lam]; rw [div_pow]; ring
        have he0_ne : eval e0 P ≠ 0 := fun h0' ↦ hP_ne (by rw [hP_eq, h0', zero_div, map_zero, zero_mul])
        have hd_le1 : dP ≤ 1 := by
          let f : Polynomial K := MvPolynomial.eval₂ Polynomial.C
            (fun v : Vertex 4 ↦ if v = lagW3 0 then Polynomial.X else 0) P
          have hf_ev (t : K) : f.eval t = t ^ dP * eval e0 P := by
            have h1_gen (F' : MvPolynomial (Vertex 4) K) :
                (MvPolynomial.eval₂ Polynomial.C (fun v : Vertex 4 ↦ if v = lagW3 0 then Polynomial.X else 0) F').eval t =
                  eval (t • e0) F' := by
              induction F' using MvPolynomial.induction_on with
              | C α => simp
              | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
              | mul_X p v ih =>
                simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
                by_cases hv : v = lagW3 0
                · subst hv; simp [e0]
                · simp [hv, e0]
            rw [h1_gen P, eval_smul_of_isHomog_n1c hPhom t e0]
          have hf_eq : f = Polynomial.C (eval e0 P) * Polynomial.X ^ dP :=
            Polynomial.funext fun t ↦ by rw [hf_ev t, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
          have hf_coeff : f.coeff dP = P.coeff (Finsupp.single (lagW3 0) dP) := by
            dsimp only [f]; conv_lhs => rw [P.as_sum]
            rw [eval₂_sum, Polynomial.finsetSum_coeff]
            rw [Finset.sum_eq_single (Finsupp.single (lagW3 0) dP)]
            · rw [eval₂_monomial, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
                Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
            · intro s hs hne; rw [eval₂_monomial]
              by_cases hother : ∃ v : Vertex 4, v ≠ lagW3 0 ∧ s v ≠ 0
              · obtain ⟨v, hv0, hsv⟩ := hother
                have hprod0 : (s.prod fun u e ↦ (if u = lagW3 0 then (Polynomial.X : Polynomial K) else 0) ^ e) = 0 :=
                  Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsv) (by dsimp only; rw [ite_eq_right hv0, zero_pow hsv])
                rw [hprod0, mul_zero, Polynomial.coeff_zero]
              · push Not at hother
                have hs_eq : s = Finsupp.single (lagW3 0) (s (lagW3 0)) := by
                  ext v; by_cases hv : v = lagW3 0
                  · subst hv; simp
                  · rw [Finsupp.single_eq_of_ne hv]; exact hother v hv
                have hsd : s (lagW3 0) ≠ dP := fun heq ↦ hne (by rw [hs_eq, heq])
                rw [hs_eq, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
                  Polynomial.coeff_C_mul_X_pow, ite_eq_right hsd.symm]
            · intro hnot
              rw [MvPolynomial.notMem_support_iff.mp hnot, eval₂_monomial, map_zero, zero_mul, Polynomial.coeff_zero]
          have hmem : Finsupp.single (lagW3 0) dP ∈ P.support :=
            MvPolynomial.mem_support_iff.mpr (by rw [← hf_coeff, hf_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]; exact he0_ne)
          simpa [Finsupp.single_eq_same] using (monomial_le_degreeOf (lagW3 0) hmem).trans (hPMA _)
        rcases (show dP = 0 ∨ dP = 1 by omega) with rfl | rfl
        · exact Or.inl ⟨rfl, eval e0 P, he0_ne, by simpa using hP_eq⟩
        · exact Or.inr ⟨rfl, eval e0 P / g 0, div_ne_zero he0_ne hg_0, by simpa using hP_eq⟩
      rcases hpoly_Λ H' dH' hH'_ne hH'hom hH'_MA hH'_top (fun v hv w ↦ (htrans_S1N1 hv w).1) with
          ⟨_, αH, hαH, hH'C⟩ | ⟨_, αH, hαH, hH'Λ⟩ <;>
      rcases hpoly_Λ L' dL' hL'_ne hL'hom hL'_MA hL'_top (fun v hv w ↦ (htrans_S1N1 hv w).2) with
          ⟨_, αL, hαL, hL'C⟩ | ⟨_, αL, hαL, hL'Λ⟩
      · exact hfinish_of_pair hαH hαL (Or.inl ⟨hH'C, hL'C⟩)
      · exact hfinish_of_pair hαH hαL (Or.inr (Or.inr ⟨hH'C, hL'Λ⟩))
      · exact hfinish_of_pair hαH hαL (Or.inr (Or.inl ⟨hH'Λ, hL'C⟩))
      · exfalso
        have hu : IsUnit Λ := hrel ⟨C αH, by rw [hH'Λ, mul_comm]⟩ ⟨C αL, by rw [hL'Λ, mul_comm]⟩
        obtain ⟨w, hw⟩ := hu.exists_right_inv
        have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hw
        simp [Λ, linFormV] at hev
    · -- `a = 0`: `bot4V` and `singV 0..3` are killed by `kerImgClosure S1N1 Q b`, reducing to `Fin 10`!
      push Not at ha_ne
      have hW23_0 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
          tauUp Q b η i (lagW3 q) =
            ∑ r' : Fin 6, (0 : K) * η (Fin.insertNth (i.succAbove q) false (w2V r')) +
            ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
        intro η i q; rw [hW23 η i q]; simp_rw [ha_ne]
      have hbot_ker : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 Q b :=
        bot4V_mem_kerImgClosure_n1 Q b (fun _ ↦ 0) g hW23_0
      have hsing_ker (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 Q b := by
        have hsp0 : ∀ u₅ i' j', vw2Vec g (fun _ : Fin 6 ↦ (0 : K)) u₅ j' i' = 0 := fun u₅ i' j' ↦ by
          have hw0 (m' : Fin 5) : w3Spill (fun _ : Fin 6 ↦ (0 : K)) u₅ m' = 0 := by
            funext k'; fin_cases k' <;> simp [w3Spill, w3SpillQ]
          funext k'; unfold vw2Vec; rw [hw0 i', hw0 j']
          fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [T10, A10Mat, A10MatInv]
        fin_cases p
        · have h1 := w1Lift_mem_kerImgClosure_n1 Q b (fun _ ↦ (0 : K)) g hg1 hg_0 hg_2 hg_3 hW23_0
            hS4 hS3 (u₅ := ![true, false, false, false, true]) (by decide) (by decide) (by decide)
          rw [hsp0, embed10_zero, add_zero] at h1
          rwa [show Fin.removeNth (4 : Fin 5) ![true, false, false, false, true] = singV 0 by decide] at h1
        · have h1 := w1Lift_mem_kerImgClosure_n1 Q b (fun _ ↦ (0 : K)) g hg1 hg_0 hg_2 hg_3 hW23_0
            hS4 hS3 (u₅ := ![false, true, false, false, true]) (by decide) (by decide) (by decide)
          rw [hsp0, embed10_zero, add_zero] at h1
          rwa [show Fin.removeNth (4 : Fin 5) ![false, true, false, false, true] = singV 1 by decide] at h1
        · have h1 := w1Lift_mem_kerImgClosure_n1 Q b (fun _ ↦ (0 : K)) g hg1 hg_0 hg_2 hg_3 hW23_0
            hS4 hS3 (u₅ := ![false, false, true, false, true]) (by decide) (by decide) (by decide)
          rw [hsp0, embed10_zero, add_zero] at h1
          rwa [show Fin.removeNth (4 : Fin 5) ![false, false, true, false, true] = singV 2 by decide] at h1
        · have h1 := w1Lift_mem_kerImgClosure_n1 Q b (fun _ ↦ (0 : K)) g hg1 hg_0 hg_2 hg_3 hW23_0
            hS3 hS0 (u₅ := ![false, false, false, true, true]) (by decide) (by decide) (by decide)
          rw [hsp0, embed10_zero, add_zero] at h1
          rwa [show Fin.removeNth (3 : Fin 5) ![false, false, false, true, true] = singV 3 by decide] at h1
      have hdeg0_ker (v : Vertex 4) (hv : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 Q b) :
          H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
        have hkill (P : MvPolynomial (Vertex 4) K)
            (hPtr : ∀ w, eval (w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K)) P = eval w P) :
            P.degreeOf v = 0 := by
          have heq : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
            rw [eval_killVarBT]
            have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
              funext u; by_cases hu : u = v
              · subst hu; simp [update_self]
              · simp [hu]
            rw [← hupd]; exact hPtr w
          rw [← heq]; exact degreeOf_killVarBT_self v P
        exact ⟨hkill H' fun w ↦ (htrans_S1N1 (Submodule.smul_mem _ (-w v) hv) w).1,
               hkill L' fun w ↦ (htrans_S1N1 (Submodule.smul_mem _ (-w v) hv) w).2⟩
      obtain ⟨hH'_bot, hL'_bot⟩ := hdeg0_ker bot4V hbot_ker
      have hH'_w1 (p : Fin 4) : H'.degreeOf (singV p) = 0 := (hdeg0_ker (singV p) (hsing_ker p)).1
      have hL'_w1 (p : Fin 4) : L'.degreeOf (singV p) = 0 := (hdeg0_ker (singV p) (hsing_ker p)).2
      set P_H := restrictW23 H'
      set P_L := restrictW23 L'
      have hH'_ren : rename w23V P_H = H' := rename_w23V_restrictW23 hH'_bot hH'_top hH'_w1
      have hL'_ren : rename w23V P_L = L' := rename_w23V_restrictW23 hL'_bot hL'_top hL'_w1
      have hPH_ne : P_H ≠ 0 := fun h0 ↦ hH'_ne (by rw [← hH'_ren, h0, map_zero])
      have hPL_ne : P_L ≠ 0 := fun h0 ↦ hL'_ne (by rw [← hL'_ren, h0, map_zero])
      have hPH_hom : P_H.IsHomogeneous dH' := isHomogeneous_of_rename_w23V (by rw [hH'_ren]; exact hH'hom)
      have hPL_hom : P_L.IsHomogeneous dL' := isHomogeneous_of_rename_w23V (by rw [hL'_ren]; exact hL'hom)
      have hPH_MA (k' : Fin 10) : P_H.degreeOf k' ≤ 1 := by rw [← degreeOf_rename_w23V, hH'_ren]; exact hH'_MA (w23V k')
      have hPL_MA (k' : Fin 10) : P_L.degreeOf k' ≤ 1 := by rw [← degreeOf_rename_w23V, hL'_ren]; exact hL'_MA (w23V k')
      have hrel10 : IsRelPrime P_H P_L := by
        intro D hDH hDL
        have hD_H' : rename w23V D ∣ H' := by obtain ⟨M, hM⟩ := hDH; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hH'_ren]⟩
        have hD_L' : rename w23V D ∣ L' := by obtain ⟨M, hM⟩ := hDL; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hL'_ren]⟩
        obtain ⟨W, hW⟩ := (hrel hD_H' hD_L').exists_right_inv
        refine isUnit_iff_exists_inv.mpr ⟨restrictW23 W, ?_⟩
        have h1 := congrArg restrictW23 hW
        have hmul : restrictW23 (rename w23V D * W) = restrictW23 (rename w23V D) * restrictW23 W :=
          map_mul (aeval _) _ _
        have hone : restrictW23 (1 : MvPolynomial (Vertex 4) K) = 1 := map_one (aeval _)
        rw [hmul, hone, restrictW23_rename_w23V] at h1
        exact h1
      have hP1_eq_Λ : rename w23V (P1Poly g) = Λ := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [eval_rename, hΛ_eq, map_sum]
        have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        have hset : (Finset.univ : Finset (Vertex 4)) =
            ({top4V, bot4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
        have hd1 : Disjoint ({top4V, bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
            (Finset.univ.image w23V) := by decide
        have hd2 : Disjoint ({top4V, bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
        rw [hset, Finset.sum_union hd1, Finset.sum_union hd2]
        have h0_tb : ∑ v ∈ ({top4V, bot4V} : Finset (Vertex 4)), eval w (C (uCov15N1 g a v) * X v) = 0 := by
          rw [Finset.sum_pair (by decide : top4V ≠ bot4V)]
          simp [uCov15N1_top, uCov15N1_bot]
        have h0_s : ∑ v ∈ Finset.univ.image singV, eval w (C (uCov15N1 g a v) * X v) = 0 := by
          rw [Finset.sum_image (fun x' _ y' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) x' y' h')]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hsp0 : ∀ u₅ i' j', vw2Vec g a u₅ j' i' = 0 := fun u₅ i' j' ↦ by
            have ha0' : a = fun _ ↦ 0 := funext ha_ne
            rw [ha0']
            have hw0 (m' : Fin 5) : w3Spill (fun _ : Fin 6 ↦ (0 : K)) u₅ m' = 0 := by
              funext k'; fin_cases k' <;> simp [w3Spill, w3SpillQ]
            funext k'; unfold vw2Vec; rw [hw0 i', hw0 j']
            fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [T10, A10Mat, A10MatInv]
          fin_cases p <;> simp [uCov15N1, singV, hsp0]
        rw [h0_tb, h0_s, zero_add, zero_add, Finset.sum_image (fun x' _ y' _ h' ↦ w23V_injective h')]
        unfold P1Poly; rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [map_mul, eval_C, eval_X, Function.comp_apply, uCov15N1_apply_w23V]
      have hA_ev (m' : Fin 5) (P : MvPolynomial (Fin 10) K) (z : Fin 10 → K) :
          eval (tauUp Q b (embedEdge z) m') (rename w23V P) = eval z (aeval (A10Poly g m') P) := by
        rw [eval_rename, eval_aeval_A10Poly]
        refine congrArg (fun f ↦ eval f P) (funext fun k' ↦ ?_)
        have hτ := tauUp_embedEdge_eq Q b (fun _ ↦ 0) g hW23_0 z m'
        have hk := congrFun hτ (w23V k')
        exact hk.trans (embed10_apply_w23V _ k')
      have hA10_inv_eq (i : Fin 5) (hi : i ∈ S1N1) (P : MvPolynomial (Fin 10) K) :
          aeval (A10InvPoly g i) (aeval (A10Poly g i) P) = P := by
        refine MvPolynomial.funext fun z ↦ ?_
        rw [eval_aeval_n1c, eval_aeval_n1c]
        have h1 : (fun k ↦ eval z (A10InvPoly g i k)) = A10MatInv g i z :=
          funext (eval_A10InvPoly_eq_A10MatInv_n1c g hi z)
        have h2 : (fun a ↦ eval (A10MatInv g i z) (A10Poly g i a)) = A10Mat g i (A10MatInv g i z) :=
          funext (eval_A10Poly_eq_A10Mat_n1c g i (A10MatInv g i z))
        rw [h1, h2, A10Mat_A10MatInv_n1 hg1 hg_0 hg_2 hg_3 hi]
      have hA10_inv_eq' (i : Fin 5) (hi : i ∈ S1N1) (P : MvPolynomial (Fin 10) K) :
          aeval (A10Poly g i) (aeval (A10InvPoly g i) P) = P := by
        refine MvPolynomial.funext fun z ↦ ?_
        rw [eval_aeval_n1c, eval_aeval_n1c]
        have h1 : (fun k ↦ eval z (A10Poly g i k)) = A10Mat g i z :=
          funext (eval_A10Poly_eq_A10Mat_n1c g i z)
        have h2 : (fun a ↦ eval (A10Mat g i z) (A10InvPoly g i a)) = A10MatInv g i (A10Mat g i z) :=
          funext (eval_A10InvPoly_eq_A10MatInv_n1c g hi (A10Mat g i z))
        rw [h1, h2, A10MatInv_A10Mat_n1 hg1 hg_0 hg_2 hg_3 hi]
      have hA10_hom (i : Fin 5) {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
          (aeval (A10Poly g i) P).IsHomogeneous d := by
        have hlin (k' : Fin 10) : (A10Poly g i k').IsHomogeneous 1 := by
          unfold A10Poly linPoly10
          refine IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
          simpa only [zero_add] using (isHomogeneous_C (σ := Fin 10) (A10Mat g i (e10 r) k')).mul (isHomogeneous_X K r)
        conv_lhs => rw [P.as_sum, map_sum]
        refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
        rw [aeval_monomial, Finsupp.prod]
        have hprod : (∏ j ∈ m.support, A10Poly g i j ^ m j).IsHomogeneous (∑ j ∈ m.support, m j) := by
          induction m.support using Finset.induction_on with
          | empty => simp [isHomogeneous_one (Fin 10) K]
          | @insert j s hjs ih =>
            rw [Finset.prod_insert hjs, Finset.sum_insert hjs]
            simpa only [one_mul] using ((hlin j).pow (m j)).mul ih
        have hm_sum : ∑ j ∈ m.support, m j = d := isHomog_sum_eq_n1c hP (mem_support_iff.mp hm)
        rw [hm_sum] at hprod; rw [algebraMap_eq]
        simpa only [zero_add] using (isHomogeneous_C (σ := Fin 10) (P.coeff m)).mul hprod
      have hfac_of_G (i : Fin 5) (hGi : aeval (tauUpPoly Q b i) G ≠ 0) :
          ∃ ci : K, aeval (A10Poly g i) P_H = C ci * aeval (A10Poly g 0) P_H ∧
                    aeval (A10Poly g i) P_L = C ci * aeval (A10Poly g 0) P_L := by
        have hcr : aeval (A10Poly g i) P_H * aeval (A10Poly g 0) P_L =
            aeval (A10Poly g 0) P_H * aeval (A10Poly g i) P_L := by
          have hpoly0 : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b 0) G) *
              (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b 0) L' -
                aeval (tauUpPoly Q b 0) H' * aeval (tauUpPoly Q b i) L') = 0 := by
            refine MvPolynomial.funext fun η' ↦ ?_
            simp only [map_mul, map_sub, map_zero, eval_aeval_n1c]
            have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
              funext fun v ↦ eval_tauUpPoly Q b η' m' v
            simp only [hτ]
            have h1 := hpair_all i 0 η'
            rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
            linear_combination h1
          have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left (mul_ne_zero hGi (hG_poly_ne 0 hS0))
          refine MvPolynomial.funext fun z ↦ ?_
          have hev := congrArg (MvPolynomial.eval (embedEdge z)) hdiff0
          simp only [map_sub, map_mul, map_zero, eval_aeval_n1c] at hev
          have hτ (m' : Fin 5) : (fun v ↦ eval (embedEdge z) (tauUpPoly Q b m' v)) = tauUp Q b (embedEdge z) m' :=
            funext fun v ↦ eval_tauUpPoly Q b (embedEdge z) m' v
          simp only [hτ, ← hH'_ren, ← hL'_ren, hA_ev] at hev
          simp only [map_mul]; exact sub_eq_zero.mp hev
        have hrel0 : IsRelPrime (aeval (A10Poly g 0) P_H) (aeval (A10Poly g 0) P_L) := by
          intro D hDH hDL
          have hD1 : aeval (A10InvPoly g 0) D ∣ P_H := by
            obtain ⟨M, hM⟩ := hDH; exact ⟨aeval (A10InvPoly g 0) M, by rw [← map_mul, ← hM, hA10_inv_eq 0 hS0]⟩
          have hD2 : aeval (A10InvPoly g 0) D ∣ P_L := by
            obtain ⟨M, hM⟩ := hDL; exact ⟨aeval (A10InvPoly g 0) M, by rw [← map_mul, ← hM, hA10_inv_eq 0 hS0]⟩
          obtain ⟨W, hW⟩ := (hrel10 hD1 hD2).exists_right_inv
          refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g 0) W, ?_⟩
          have h1 := congrArg (aeval (A10Poly g 0)) hW
          rw [map_mul, map_one, hA10_inv_eq' 0 hS0] at h1; exact h1
        have hA0L_ne : aeval (A10Poly g 0) P_L ≠ 0 := fun h0 ↦ hPL_ne (by
          rw [← hA10_inv_eq 0 hS0 P_L, h0, map_zero])
        obtain ⟨M, hM⟩ : aeval (A10Poly g 0) P_L ∣ aeval (A10Poly g i) P_L :=
          hrel0.symm.dvd_of_dvd_mul_left ⟨aeval (A10Poly g i) P_H, by rw [mul_comm (aeval (A10Poly g 0) P_L), hcr]⟩
        have hM_hom : M.IsHomogeneous 0 := by
          by_cases hM0 : M = 0
          · rw [hM0]; exact MvPolynomial.isHomogeneous_zero _ _ 0
          · obtain ⟨d1, d2, hsum, h1, h2⟩ := isHomogeneous_of_mul_isHomogeneous hA0L_ne hM0
              (by rw [← hM]; exact hA10_hom i hPL_hom)
            obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hA0L_ne
            have hsd1 := isHomog_sum_eq_n1c h1 (MvPolynomial.mem_support_iff.mp hs)
            have hsd2 := isHomog_sum_eq_n1c (hA10_hom 0 hPL_hom) (MvPolynomial.mem_support_iff.mp hs)
            have : d2 = 0 := by omega
            rwa [this] at h2
        set m₀ : K := M.coeff 0
        have hM_C : M = C m₀ := by
          ext s; rw [coeff_C]
          by_cases hs : s = 0
          · subst hs; simp [m₀]
          · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
            have hsd := isHomog_sum_eq_n1c hM_hom hne
            obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
            have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
            have hsum_eq : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl
            omega
        refine ⟨m₀, ?_, by rw [hM, hM_C, mul_comm]⟩
        rw [hM, hM_C] at hcr
        exact mul_right_cancel₀ hA0L_ne (by linear_combination hcr)
      have hclass_both :
          ((dH' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α) ∨ (dH' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α * P1Poly g)) ∧
          ((dL' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α) ∨ (dL' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α * P1Poly g)) := by
        by_cases hG12 : aeval (tauUpPoly Q b 1) G ≠ 0 ∧ aeval (tauUpPoly Q b 2) G ≠ 0
        · have hG_all (i : Fin 5) : aeval (tauUpPoly Q b i) G ≠ 0 := by
            fin_cases i
            · exact hG_poly_ne 0 hS0
            · exact hG12.1
            · exact hG12.2
            · exact hG_poly_ne 3 hS3
            · exact hG_poly_ne 4 hS4
          choose c_fac hcH hcL using fun i : Fin 5 ↦ hfac_of_G i (hG_all i)
          have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := fun h0' ↦ hPL_ne (by
            have h0L : aeval (A10Poly g i) P_L = 0 := by rw [hcL i, h0', map_zero, zero_mul]
            rw [← hA10_inv_eq i hi P_L, h0L, map_zero])
          exact ⟨multiaffine_gamma_semiInv_classify_n1 hg1 hg_0 hg_2 hg_3 hPH_ne hPH_hom hPH_MA
              (hc_ne 0 hS0) (hc_ne 3 hS3) (hc_ne 4 hS4) hcH,
            multiaffine_gamma_semiInv_classify_n1 hg1 hg_0 hg_2 hg_3 hPL_ne hPL_hom hPL_MA
              (hc_ne 0 hS0) (hc_ne 3 hS3) (hc_ne 4 hS4) hcL⟩
        · have hG_dep : ∃ k₀ : Fin 10, 1 ≤ G.degreeOf (w23V k₀) := by
            by_contra hall0; push Not at hall0
            obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, aeval (tauUpPoly Q b i₀) G = 0 := by
              by_cases h1 : aeval (tauUpPoly Q b 1) G = 0
              · exact ⟨1, h1⟩
              · exact ⟨2, by by_contra h2; exact hG12 ⟨h1, h2⟩⟩
            obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
            let η : Vertex 5 → K := fun u₅ ↦ if u₅ i₀ = true then w (Fin.removeNth i₀ u₅) else 0
            have hagree (v : Vertex 4) (hv : Cube.weight v ≤ 1) : tauUp Q b η i₀ v = w v := by
              have hlt4 : Cube.weight (Fin.insertNth i₀ true v : Vertex 5) < 4 :=
                (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), Cube.weight v' ≤ 1 →
                  Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) i₀ v hv
              unfold tauUp; rw [ite_eq_left hlt4]
              dsimp only [η]; rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) i₀ true v),
                Fin.removeNth_insertNth]
            have hev := congrArg (MvPolynomial.eval η) hi₀
            rw [map_zero, eval_aeval_n1c] at hev
            have hτ : (fun v ↦ eval η (tauUpPoly Q b i₀ v)) = tauUp Q b η i₀ :=
              funext fun v ↦ eval_tauUpPoly Q b η i₀ v
            rw [hτ] at hev
            have hG_eq : eval (tauUp Q b η i₀) G = eval w G := by
              rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
              congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
              by_cases hv : Cube.weight v ≤ 1
              · rw [hagree v hv]
              · have hdeg0 : G.degreeOf v = 0 := by
                  by_cases hvt : v = top4V
                  · exact hvt ▸ hG_top
                  · obtain ⟨k', rfl⟩ : ∃ k' : Fin 10, w23V k' = v := by
                      have hmem : v ∈ Finset.univ.image w23V :=
                        (by decide : ∀ u : Vertex 4, ¬ Cube.weight u ≤ 1 → u ≠ top4V →
                          u ∈ Finset.univ.image w23V) v hv hvt
                      obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hmem
                      exact ⟨k', hk'⟩
                    have := hall0 k'; omega
                have h0' : s v = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ monomial_le_degreeOf v hs)
                rw [h0', pow_zero, pow_zero]
            rw [hG_eq] at hev; exact hw hev
          obtain ⟨k₀, hk₀⟩ := hG_dep
          have hpd_of_deg0 {F : MvPolynomial (Fin 10) K} (hd0 : F.degreeOf k₀ = 0) : pderiv k₀ F = 0 := by
            ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv]
            have hc0 : F.coeff (s + Finsupp.single k₀ 1) = 0 := by
              by_contra hne
              have hle := (monomial_le_degreeOf k₀ (mem_support_iff.mpr hne)).trans_eq hd0
              simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
            simp [hc0]
          have hpH0 : pderiv k₀ P_H = 0 := by
            have h1 := hH_MA (w23V k₀); rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at h1
            have h0' : P_H.degreeOf k₀ = 0 := by rw [← degreeOf_rename_w23V, hH'_ren]; omega
            exact hpd_of_deg0 h0'
          have hpL0 : pderiv k₀ P_L = 0 := by
            have h1 := hL_MA (w23V k₀); rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at h1
            have h0' : P_L.degreeOf k₀ = 0 := by rw [← degreeOf_rename_w23V, hL'_ren]; omega
            exact hpd_of_deg0 h0'
          let c_fac : Fin 5 → K := fun i ↦
            if hi : i ∈ S1N1 then Classical.choose (hfac_of_G i (hG_poly_ne i hi)) else 0
          have hcS (i : Fin 5) (hi : i ∈ S1N1) :
              aeval (A10Poly g i) P_H = C (c_fac i) * aeval (A10Poly g 0) P_H ∧
              aeval (A10Poly g i) P_L = C (c_fac i) * aeval (A10Poly g 0) P_L := by
            dsimp only [c_fac]; rw [dite_eq_left hi]; exact Classical.choose_spec (hfac_of_G i (hG_poly_ne i hi))
          have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := fun h0' ↦ hPL_ne (by
            have h0L : aeval (A10Poly g i) P_L = 0 := by rw [(hcS i hi).2, h0', map_zero, zero_mul]
            rw [← hA10_inv_eq i hi P_L, h0L, map_zero])
          have hTsemi_of (P : MvPolynomial (Fin 10) K)
              (hA : ∀ i ∈ S1N1, aeval (A10Poly g i) P = C (c_fac i) * aeval (A10Poly g 0) P)
              (i : Fin 5) (hi : i ∈ S1N1) (j : Fin 5) (hj : j ∈ S1N1) :
              aeval (T10Poly g i j) P = C (c_fac i / c_fac j) * P := by
            refine MvPolynomial.funext fun w ↦ ?_
            have h1 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA i hi)
            have h2 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA j hj)
            rw [eval_aeval_A10Poly, map_mul, eval_C, eval_aeval_A10Poly] at h1 h2
            rw [A10Mat_A10MatInv_n1 hg1 hg_0 hg_2 hg_3 hj] at h2
            have hevT : eval w (aeval (T10Poly g i j) P) = eval (T10 g i j w) P := by
              rw [eval_aeval_n1c]; refine congrArg (fun f ↦ eval f P) (funext fun a' ↦ ?_)
              unfold T10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
              have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
              fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | exact absurd hj (by decide) |
                (rw [Fin.sum_univ_def, hfr10];
                 simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero];
                 fin_cases a' <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> ring)
            rw [hevT, map_mul, eval_C]; unfold T10; rw [h1]
            have hcj := hc_ne j hj
            field_simp [hcj]; linear_combination -c_fac i * h2
          exact ⟨multiaffine_S1N1_semiInv_of_pderiv_eq_zero_n1c hg1 hg_0 hg_2 hg_3 hPH_ne hPH_hom hPH_MA
              (hTsemi_of P_H fun i hi ↦ (hcS i hi).1) k₀ hpH0,
            multiaffine_S1N1_semiInv_of_pderiv_eq_zero_n1c hg1 hg_0 hg_2 hg_3 hPL_ne hPL_hom hPL_MA
              (hTsemi_of P_L fun i hi ↦ (hcS i hi).2) k₀ hpL0⟩
      rcases hclass_both with ⟨⟨_, αH, hαH, hPH_eq⟩ | ⟨_, αH, hαH, hPH_eq⟩,
          ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, αL, hαL, hPL_eq⟩⟩
      · exact hfinish_of_pair hαH hαL (Or.inl ⟨by rw [← hH'_ren, hPH_eq, rename_C],
          by rw [← hL'_ren, hPL_eq, rename_C]⟩)
      · exact hfinish_of_pair hαH hαL (Or.inr (Or.inr ⟨by rw [← hH'_ren, hPH_eq, rename_C],
          by rw [← hL'_ren, hPL_eq, map_mul, rename_C, hP1_eq_Λ]⟩))
      · exact hfinish_of_pair hαH hαL (Or.inr (Or.inl ⟨by rw [← hH'_ren, hPH_eq, map_mul, rename_C, hP1_eq_Λ],
          by rw [← hL'_ren, hPL_eq, rename_C]⟩))
      · exfalso
        have hu : IsUnit (P1Poly g) := hrel10 ⟨C αH, by rw [hPH_eq, mul_comm]⟩ ⟨C αL, by rw [hPL_eq, mul_comm]⟩
        obtain ⟨w, hw⟩ := hu.exists_right_inv
        have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hw
        simp [P1Poly] at hev
  -- Run `hcore` at `c = 0`; if proportional (`H = C μ * L`), shift to `c = -μ` (`k₁ > a_ord`)!
  have hge1_of_min (c : K) (k : ℕ) (hk_ne : homogPartBT k (shiftPolyBT U (topAt c Q)) ≠ 0) : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    rw [this] at hk_ne
    have htop0 : eval U (topAt c Q) = 0 := by
      unfold topAt; rw [map_add, map_mul, eval_C, hBU, hAU, mul_zero, add_zero]
    have h0' : homogPartBT 0 (shiftPolyBT U (topAt c Q)) = 0 := by
      ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · have hs0 : s = 0 := by
          ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra hne
          have hv := Finsupp.mem_support_iff.mpr hne
          have hle := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
          have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
        subst hs0; rw [← constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT_n1c]
        simpa using htop0
      · rfl
    exact hk_ne h0'
  have hex_k0 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt 0 Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCQ 0 h0))
  set k₀ : ℕ := Nat.find hex_k0
  have hk0_ne : homogPartBT k₀ (shiftPolyBT U (topAt 0 Q)) ≠ 0 := Nat.find_spec hex_k0
  have hk0_lt : ∀ n < k₀, homogPartBT n (shiftPolyBT U (topAt 0 Q)) = 0 := fun n hn ↦ by
    by_contra hne; exact Nat.find_min hex_k0 hn hne
  rcases hcore 0 k₀ hk0_ne hk0_lt with ⟨μ, _, hprop⟩ | ⟨ρ, hρ, hHL⟩
  · have hsh_eq : shiftPolyBT U (topAt (-μ) Q) =
        shiftPolyBT U (topAt 0 Q) - C μ * shiftPolyBT U (pderiv top4V Q) := by
      have htop_eq : topAt (-μ) Q = topAt 0 Q - C μ * pderiv top4V Q := by
        unfold topAt; simp [map_neg]; ring
      rw [htop_eq]; unfold shiftPolyBT; simp only [eval₂_sub, eval₂_mul, eval₂_C]
    have hex_k1 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt (-μ) Q)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCQ (-μ) h0))
    set k₁ : ℕ := Nat.find hex_k1
    have hk1_ne : homogPartBT k₁ (shiftPolyBT U (topAt (-μ) Q)) ≠ 0 := Nat.find_spec hex_k1
    have hk1_lt : ∀ n < k₁, homogPartBT n (shiftPolyBT U (topAt (-μ) Q)) = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hex_k1 hn hne
    have hk0_eq_a : k₀ = a_ord := by
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk0_ne
      have h1 := isHomog_sum_eq_n1c (homogPartBT_isHomogeneous k₀ _) (MvPolynomial.mem_support_iff.mp hs)
      have h2' : (C μ * L).IsHomogeneous a_ord := by
        simpa using (isHomogeneous_C (Vertex 4) μ).mul (homogPartBT_isHomogeneous a_ord _)
      have h2 := isHomog_sum_eq_n1c (hprop ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
      omega
    have hk1_gt : a_ord < k₁ := by
      by_contra hle; push Not at hle
      have hhom_sub (n : ℕ) : homogPartBT n (shiftPolyBT U (topAt (-μ) Q)) =
          homogPartBT n (shiftPolyBT U (topAt 0 Q)) - C μ * homogPartBT n (shiftPolyBT U (pderiv top4V Q)) := by
        rw [hsh_eq]; ext s
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul,
          coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT,
          AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
        split_ifs <;> ring
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hk1_ne (by rw [hhom_sub, hk0_lt k₁ (by omega), ha_lt k₁ hlt, mul_zero, sub_self])
      · rw [heq, hhom_sub] at hk1_ne
        have hL' : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) = L := rfl
        rw [hL', ← hk0_eq_a, hprop, sub_self] at hk1_ne; exact hk1_ne rfl
    rcases hcore (-μ) k₁ hk1_ne hk1_lt with ⟨μ', _, hprop'⟩ | ⟨ρ, hρ, hHL⟩
    · exfalso
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk1_ne
      have h1 := isHomog_sum_eq_n1c (homogPartBT_isHomogeneous k₁ _) (MvPolynomial.mem_support_iff.mp hs)
      have h2' : (C μ' * L).IsHomogeneous a_ord := by
        simpa using (isHomogeneous_C (Vertex 4) μ').mul (homogPartBT_isHomogeneous a_ord _)
      have h2 := isHomog_sum_eq_n1c (hprop' ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
      omega
    · refine ⟨a_ord, ha1, ha_lt, -μ, k₁, hge1_of_min (-μ) k₁ hk1_ne, hk1_lt, ρ, hρ, ?_⟩
      rcases hHL with h1 | h2
      · exact Or.inl ⟨h1, hL_ne⟩
      · exact Or.inr ⟨h2, hk1_ne⟩
  · refine ⟨a_ord, ha1, ha_lt, 0, k₀, hge1_of_min 0 k₀ hk0_ne, hk0_lt, ρ, hρ, ?_⟩
    rcases hHL with h1 | h2
    · exact Or.inl ⟨h1, hL_ne⟩
    · exact Or.inr ⟨h2, hk0_ne⟩

private theorem sum_vertex4_split_n1c {M : Type*} [AddCommMonoid M] (f : Vertex 4 → M) :
    ∑ v : Vertex 4, f v =
      f bot4V + (∑ p : Fin 4, f (singV p)) + (∑ r : Fin 6, f (w2V r)) +
        (∑ q : Fin 4, f (lagW3 q)) + f top4V := by
  have huniv : (Finset.univ : Finset (Vertex 4)) =
      {bot4V, singV 0, singV 1, singV 2, singV 3,
       w2V 0, w2V 1, w2V 2, w2V 3, w2V 4, w2V 5,
       lagW3 0, lagW3 1, lagW3 2, lagW3 3, top4V} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_four]
  ac_rfl

private theorem tauUp_layB_lagW3_eq_w123_n1c {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
    tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (singV p)) +
      ∑ r : Fin 6, (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r)) +
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
  rw [tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hα hA η i q, sum_vertex4_split_n1c]
  have hbot : eval (splitProfX Q x) (pderiv bot4V Q) = 0 :=
    eval_pderiv_bot4V_splitProfX_eq_zero hMA hα
  have hbot_term : (if bot4V = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv bot4V Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false bot4V)) = 0 := by rw [hbot]; simp
  have htop_term : (if top4V = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv top4V Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false top4V)) = 0 := by simp
  rw [hbot_term, htop_term, zero_add, add_zero]
  have h1 : (∑ p : Fin 4, if singV p = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (singV p))) =
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (singV p)) :=
    Finset.sum_congr rfl fun p _ ↦ ite_eq_right (by revert p; decide)
  have h2 : (∑ r : Fin 6, if w2V r = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r))) =
      ∑ r : Fin 6, (-eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (w2V r)) :=
    Finset.sum_congr rfl fun r _ ↦ ite_eq_right (by revert r; decide)
  have h3 : (∑ p : Fin 4, if lagW3 p = top4V then (0 : K) else
      (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p))) =
      ∑ p : Fin 4, (-eval (splitProfX Q x) (pderiv (lagW3 p) Q) / eval x (allDegA Q)) *
        η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    Finset.sum_congr rfl fun p _ ↦ ite_eq_right (by revert p; decide)
  rw [h1, h2, h3]

/-- **Theorem 3 (`{0, 2, 3}` Unconditional Closure on `SingData Q` → Lane `J_c`):**
For EVERY `SingData Q` with `clearedGradX Q (lagW3 1) = 0` and `clearedGradX Q (lagW3 q) ≠ 0`
for `q ∈ {0, 2, 3}`, `R := complementPoly Q` MUST lie in Lane `J_c`
(`∃ c : K, S2GZeroNorm (commonTranslatePoly c (complementPoly Q))`)! -/
theorem exists_s2GZeroNorm_of_sing_w3SuppEq_023 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hg1 : clearedGradX Q (lagW3 1) = 0)
    (hg0 : clearedGradX Q (lagW3 0) ≠ 0)
    (hg2 : clearedGradX Q (lagW3 2) ≠ 0)
    (hg3 : clearedGradX Q (lagW3 3) ≠ 0) :
    ∃ c : K, S2GZeroNorm (commonTranslatePoly c (complementPoly Q)) := by
  classical
  by_cases hθ0 : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V → poleThetaPoly Q v = 0
  · exact exists_s2GZeroNorm_complementPoly_of_poleThetaPoly_zero hQ hα hΔ hW0 hW0R hSing hθ0
  · exfalso
    push Not at hθ0
    obtain ⟨v₀, hv₀_bot, hv₀_top, hθv₀_ne⟩ := hθ0
    have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
    have hMA : IsMultiAffine Q := hCQ.multiAffine
    obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCQ
    have hren_ne {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0) : rename (Fin.succ : Fin 3 → Fin 4) F ≠ 0 :=
      fun h0 ↦ hF (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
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
      rename Fin.succ (poleThetaPoly Q v₀) *
      clearedGradX Q (lagW3 0) * clearedGradX Q (lagW3 2) * clearedGradX Q (lagW3 3)
    have hP_big_ne : P_big ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hren_ne hα) hA_ne) (hren_ne hDp_ne)) (hren_ne hθv₀_ne)) hg0) hg2) hg3
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_big_ne
    have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
    simp only [P_big, map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
    obtain ⟨⟨⟨⟨⟨⟨hαx, hAx⟩, hDp_m⟩, hθv₀_m⟩, hgx0⟩, hgx2⟩, hgx3⟩ := hx
    have hDr_ne := hDp_spec (midTriple x) hDp_m
    have hθv₀_x : eval (poleZ (xShift0 Q x 0)) (pderiv v₀ (pderiv top4V Q)) ≠ 0 := by
      rw [eval_poleThetaPoly hMA hαx v₀] at hθv₀_m
      exact right_ne_zero_of_mul hθv₀_m
    set c_vec : Fin 4 → K := fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)
    set a_vec : Fin 6 → K := fun r ↦ -eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)
    set g_vec : Fin 4 → K := fun q ↦ -eval (splitProfX Q x) (pderiv (lagW3 q) Q) / eval x (allDegA Q)
    have hg_1 : g_vec 1 = 0 := by
      have hcg := congrArg (MvPolynomial.eval x) hg1
      rw [map_zero, eval_clearedGradX Q (lagW3 1) x hαx] at hcg
      have hsp1 : eval (splitProfX Q x) (pderiv (lagW3 1) Q) = 0 :=
        (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
      dsimp only [g_vec]; rw [hsp1, neg_zero, zero_div]
    have hg_0 : g_vec 0 ≠ 0 := by
      rw [eval_clearedGradX Q (lagW3 0) x hαx] at hgx0
      exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx0)) hAx
    have hg_2 : g_vec 2 ≠ 0 := by
      rw [eval_clearedGradX Q (lagW3 2) x hαx] at hgx2
      exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx2)) hAx
    have hg_3 : g_vec 3 ≠ 0 := by
      rw [eval_clearedGradX Q (lagW3 3) x hαx] at hgx3
      exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx3)) hAx
    have hcsum : ∑ p : Fin 4, c_vec p = 0 := by
      have hw := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hαx
      rw [hW0, map_zero, mul_zero] at hw
      have hsum0 : ∑ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0 :=
        (mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hαx)
      have heq : ∑ p : Fin 4, c_vec p =
          -(∑ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q)) / eval x (allDegA Q) := by
        dsimp only [c_vec]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; ring
      rw [heq, hsum0, neg_zero, zero_div]
    have hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
        tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
          ∑ p : Fin 4, c_vec p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
          ∑ r : Fin 6, a_vec r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
          ∑ p : Fin 4, g_vec p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
      tauUp_layB_lagW3_eq_w123_n1c hMA hΔ hαx hAx
    -- Step 1: Certificate theorem `World2S2ZCertHole1.n1_on_special_locus_of_s2ZClosureBlockedPerturbed`
    -- forces `c = 0` AND the 1-parameter special locus in one shot!
    have hS2Z : S2ZClosureBlockedPerturbed Q := s2ZClosureBlockedPerturbed_of_S2 hCQ hΔ hA1 hB1
    have hcsum' : c_vec 0 + c_vec 1 + c_vec 2 + c_vec 3 = 0 := by
      simpa [Fin.sum_univ_four] using hcsum
    have hAx' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by
      rwa [show (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x by funext i; fin_cases i <;> rfl]
    obtain ⟨hc0_vec, ha0, ha3, ha4, ha52, ha12⟩ :=
      n1_on_special_locus_of_s2ZClosureBlockedPerturbed hS2Z hαx hAx' hcsum'
        hg_1 hg_0 hg_2 hg_3 hW123
    have hc_split (p : Fin 4) : eval (splitProfX Q x) (pderiv (singV p) Q) = 0 := by
      have hp := hc0_vec p
      dsimp only [c_vec] at hp
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hp).resolve_right hAx)
    have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
        tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
          ∑ r : Fin 6, a_vec r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
          ∑ p : Fin 4, g_vec p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := fun η i q ↦ by
      have h := hW123 η i q
      simp only [hc0_vec, zero_mul, Finset.sum_const_zero, zero_add] at h
      exact h
    -- Step 2: Extract `P₁` factorization witness on the special locus!
    obtain ⟨a_ord, ha1, ha_lt, c₀, k₀, hk1, hk_lt, ρ, hρ, hHL⟩ :=
      exists_p1_witness_n1_special_of_sing hQ hΔ hA1 hB1 hαx hAx
        hg_1 hg_0 hg_2 hg_3 ha0 ha3 ha4 ha52 ha12 hW23
    have hsurj_full (m : Fin 5) (hm : m ∈ S1N1) (w : Vertex 4 → K) (hwt : w top4V = 0) :
        ∃ η : Vertex 5 → K, tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η m = w := by
      obtain ⟨η, hη⟩ := surj_n1 Q (layB (x 0) (x 1) (x 2) (x 3)) a_vec g_vec hg_1 hg_0 hg_2 hg_3 hW23 hm w
      refine ⟨η, funext fun v ↦ ?_⟩
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, hwt]
      · exact hη v hv
    have hvinv (i j : Fin 5) (η : Vertex 5 → K) :
        ∑ w : Vertex 4, uCov15N1 g_vec a_vec w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i w =
          ∑ w : Vertex 4, uCov15N1 g_vec a_vec w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j w :=
      (uCov15N1_dot_tauUp_eq_n1c Q _ a_vec g_vec hg_1 hg_0 hg_2 hg_3 ha0 ha3 ha4 ha52 ha12 hW23 i η).trans
        (uCov15N1_dot_tauUp_eq_n1c Q _ a_vec g_vec hg_1 hg_0 hg_2 hg_3 ha0 ha3 ha4 ha52 ha12 hW23 j η).symm
    have hv_w3 (q : Fin 4) : uCov15N1 g_vec a_vec (lagW3 q) = g_vec q := by
      have hw23 : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by fin_cases q <;> rfl
      rw [hw23, uCov15N1_apply_w23V]; fin_cases q <;> rfl
    -- Step 3: Apply `polePath_p1_sum_eq_of_sing` on `(3, 4)` and `(0, 3)` and close via residue elimination!
    refine false_of_poleC_023_residue_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx hDr_ne
      hc_split hv₀_bot hv₀_top hθv₀_x hg_0 hg_2 hg_3 ?_ ?_
    · intro η t ht
      have h34 := polePath_p1_sum_eq_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx
        ha1 hk1 ha_lt c₀ hk_lt (hsurj_full 3 (by decide)) (hsurj_full 4 (by decide))
        hρ (uCov15N1_top g_vec a_vec) (hvinv 3 4) hHL η t ht
      simp_rw [hv_w3] at h34
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at h34
      simp only [hg_1, zero_mul, zero_div, add_zero] at h34
      have hs30 : (3 : Fin 5).succAbove 0 = 0 := by decide
      have hs32 : (3 : Fin 5).succAbove 2 = 2 := by decide
      have hs33 : (3 : Fin 5).succAbove 3 = 4 := by decide
      have hs40 : (4 : Fin 5).succAbove 0 = 0 := by decide
      have hs42 : (4 : Fin 5).succAbove 2 = 2 := by decide
      have hs43 : (4 : Fin 5).succAbove 3 = 3 := by decide
      rw [hs30, hs32, hs33, hs40, hs42, hs43] at h34
      linear_combination h34
    · intro η t ht
      have h03 := polePath_p1_sum_eq_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx
        ha1 hk1 ha_lt c₀ hk_lt (hsurj_full 0 (by decide)) (hsurj_full 3 (by decide))
        hρ (uCov15N1_top g_vec a_vec) (hvinv 0 3) hHL η t ht
      simp_rw [hv_w3] at h03
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at h03
      simp only [hg_1, zero_mul, zero_div, add_zero] at h03
      have hs00 : (0 : Fin 5).succAbove 0 = 1 := by decide
      have hs02 : (0 : Fin 5).succAbove 2 = 3 := by decide
      have hs03 : (0 : Fin 5).succAbove 3 = 4 := by decide
      have hs30 : (3 : Fin 5).succAbove 0 = 0 := by decide
      have hs32 : (3 : Fin 5).succAbove 2 = 2 := by decide
      have hs33 : (3 : Fin 5).succAbove 3 = 4 := by decide
      rw [hs00, hs02, hs03, hs30, hs32, hs33] at h03
      linear_combination h03

/-- **Corollary (`{0, 2, 3}` Closure on `SingData Q` modulo Lane `J_c`):**
Given `hJc : ∀ Q', S2GZeroNorm Q' → False`, every `{0, 2, 3}` `SingData Q` yields `False`. -/
theorem false_of_sing_w3SuppEq_023 [CharZero K] [IsAlgClosed K]
    (hJc : ∀ Q' : MvPolynomial (Vertex 4) K, S2GZeroNorm Q' → False)
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hg1 : clearedGradX Q (lagW3 1) = 0)
    (hg0 : clearedGradX Q (lagW3 0) ≠ 0)
    (hg2 : clearedGradX Q (lagW3 2) ≠ 0)
    (hg3 : clearedGradX Q (lagW3 3) ≠ 0) :
    False := by
  obtain ⟨c, hc⟩ := exists_s2GZeroNorm_of_sing_w3SuppEq_023 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hg1 hg0 hg2 hg3
  exact hJc _ hc

/-- **Mirror Theorem (`{0, 1, 3}` Closure on `SingData Q` → Lane `J_c` via `revDirPoly`):**
For EVERY `SingData Q` with `clearedGradX Q (lagW3 2) = 0` and `clearedGradX Q (lagW3 q) ≠ 0`
for `q ∈ {0, 1, 3}`, `complementPoly (revDirPoly Q)` lies in Lane `J_c`! -/
theorem exists_s2GZeroNorm_of_sing_w3SuppEq_013 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hg2 : clearedGradX Q (lagW3 2) = 0)
    (hg0 : clearedGradX Q (lagW3 0) ≠ 0)
    (hg1 : clearedGradX Q (lagW3 1) ≠ 0)
    (hg3 : clearedGradX Q (lagW3 3) ≠ 0) :
    ∃ c : K, S2GZeroNorm (commonTranslatePoly c (complementPoly (revDirPoly Q))) := by
  refine exists_s2GZeroNorm_of_sing_w3SuppEq_023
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
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg2)
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg3)
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg1)
    (by rw [clearedGradX_revDirPoly, revVertex_lagW3]; exact hg0)

/-- **Corollary (`{0, 1, 3}` Closure on `SingData Q` modulo Lane `J_c`):**
Given `hJc : ∀ Q', S2GZeroNorm Q' → False`, every `{0, 1, 3}` `SingData Q` yields `False`. -/
theorem false_of_sing_w3SuppEq_013 [CharZero K] [IsAlgClosed K]
    (hJc : ∀ Q' : MvPolynomial (Vertex 4) K, S2GZeroNorm Q' → False)
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hg2 : clearedGradX Q (lagW3 2) = 0)
    (hg0 : clearedGradX Q (lagW3 0) ≠ 0)
    (hg1 : clearedGradX Q (lagW3 1) ≠ 0)
    (hg3 : clearedGradX Q (lagW3 3) ≠ 0) :
    False := by
  obtain ⟨c, hc⟩ := exists_s2GZeroNorm_of_sing_w3SuppEq_013 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hg2 hg0 hg1 hg3
  exact hJc _ hc

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
