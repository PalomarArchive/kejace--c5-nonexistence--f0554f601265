/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZA10SemiInvEngine
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3N1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TFirstOrder

/-!
# World II, Subcase S2, `DoublePoleVanishPartialW3` (`r ≥ 2`): Base `S₁₄` + Theorem 9 Engines

Sections 1–4 of the unified `r ≥ 2` engine:
1. Translation Invariance & Universal Two-Coordinate `Dr` Kills (`false_of_dr_two_coords_vanish_r_ge_2`,
   `false_of_dr_nonadj_eq_r_ge_2`).
2. Universal Codim-1 Squarefree Lemma (Theorem 3a), Asymmetric `S₁₄` Closure (`kerImgClosureAsym`),
   and Universal Adjoint Push (`exists_dual_push_of_mem_perp`).
3. Universal `K₄` Squarefree Theorem on `{1, 2, 3}` Face 0 (Theorem 3a'', `eq_zero_of_I0_W3_ord2_123`).
4. Universal `inv₁(all5) ≤ 1` Decoupling (Theorem 9, `inv1_all5_decouple` + specializations).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Section 1: Translation Invariance & Universal Two-Coordinate `Dr` Kill -/

theorem isHomog_sum_eq_s14 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

theorem eval_aeval_s14 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    MvPolynomial.eval x (aeval f P) = MvPolynomial.eval (fun a ↦ MvPolynomial.eval x (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

theorem eval_shiftPolyBT_s14 {σ : Type*} [DecidableEq σ] (base w : σ → K) (F : MvPolynomial σ K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

theorem midProf_add_s14 (m Δ : Fin 3 → K) (v : Vertex 4) :
    midProf (fun i ↦ m i + Δ i) v = midProf m v + midProf Δ v := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hw : weightFin5 v = 0 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 4 := Fin.ext h; simp [midProf, hw]

theorem midProf_smul_s14 (t : K) (Δ : Fin 3 → K) (v : Vertex 4) :
    midProf (fun i ↦ t * Δ i) v = t * midProf Δ v := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · have hw : weightFin5 v = 0 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, hw]
  · have hw : weightFin5 v = 4 := Fin.ext h; simp [midProf, hw]

theorem eval₂_poly_ray_coeff_s14 {σ : Type*} [Fintype σ] [DecidableEq σ]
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
      isHomog_sum_eq_s14 (homogPartBT_isHomogeneous d F) (MvPolynomial.mem_support_iff.mp hs)
    rw [coeff_homogPartBT, ite_eq_left hsd]; congr 1
    exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero]

theorem eval₂_poly_ray_eval_s14 {σ : Type*} (F : MvPolynomial σ K) (w : σ → K) (t : K) :
    (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) * Polynomial.X) F).eval t =
      eval (fun v ↦ t * w v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a v ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, eval_X, ih]; ring

/-- **Theorem 4.1 (Universal Translation Invariance of `Dr`, all `r ≥ 1`):**
if `homogPartBT k (shiftPolyBT (midProf m') F) = 0` for all `k < r` and all `m' : Fin 3 → K`,
then `Dr(m) := homogPartBT r (shiftPolyBT (midProf m) F)` is translation-invariant along every
layered direction `midProf Δm`: `eval (w + midProf Δm) Dr = eval w Dr`! -/
theorem eval_homogPartBT_trans_of_globalMinOrder [Infinite K]
    {F : MvPolynomial (Vertex 4) K} {r : ℕ}
    (hvan : ∀ (m' : Fin 3 → K) (k : ℕ), k < r → homogPartBT k (shiftPolyBT (midProf m') F) = 0)
    (m Δm : Fin 3 → K) (w : Vertex 4 → K) :
    eval (fun v ↦ w v + midProf Δm v) (homogPartBT r (shiftPolyBT (midProf m) F)) =
      eval w (homogPartBT r (shiftPolyBT (midProf m) F)) := by
  -- Compare `F(midProf (m + t·Δm) + t·w)` with `F(midProf m + t·(w + midProf Δm))` as polynomials in `t`!
  -- Wait: for every `s ∈ K`, expanding `t ↦ F(midProf (m + s·Δm) + t·w)` vanishes to order `< r` in `t`,
  -- so `t^r` divides `F(midProf (m + t·Δm) + t·w)`? Even cleaner: expand `F(midProf m + u·midProf Δm + t·w)`
  -- as a bivariate polynomial in `(u, t)` — its degree-`< r` part in `t` is identically 0 for ALL `u ∈ K`,
  -- so its `t^r` coeff at `u` is `Dr(m + u·Δm)(w)`, whose `u^0` coeff is `Dr(m)(w)`!
  -- On the other hand, setting `u = t` gives `F(midProf m + t·(w + midProf Δm))`, whose `t^r` coeff is
  -- `Dr(m)(w + midProf Δm)` AND equals the sum over `a + b = r` of `[u^a t^b] F(midProf m + u·midProf Δm + t·w)`!
  -- Since `[t^b] F(midProf (m + u·Δm) + t·w) = 0` for ALL `b < r` and ALL `u`, every `b < r` term is 0,
  -- leaving ONLY `(a, b) = (0, r)`, which is `Dr(m)(w)`!
  let P2 : MvPolynomial (Fin 2) K :=
    MvPolynomial.eval₂ MvPolynomial.C
      (fun v ↦ MvPolynomial.C (midProf m v) + MvPolynomial.C (midProf Δm v) * X 0 +
        MvPolynomial.C (w v) * X 1) F
  have hP2_eval (u t : K) : eval ![u, t] P2 =
      eval (fun v ↦ midProf m v + u * midProf Δm v + t * w v) F := by
    have hgen (F' : MvPolynomial (Vertex 4) K) :
        eval ![u, t] (MvPolynomial.eval₂ MvPolynomial.C
          (fun v ↦ MvPolynomial.C (midProf m v) + MvPolynomial.C (midProf Δm v) * X 0 +
            MvPolynomial.C (w v) * X 1) F') =
        eval (fun v ↦ midProf m v + u * midProf Δm v + t * w v) F' := by
      induction F' using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih =>
        simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ih]; ring
    exact hgen F
  -- For any fixed `u : K`, the univariate polynomial `t ↦ eval ![u, t] P2` has `coeff k = 0` for `k < r`
  -- and `coeff r = eval w (homogPartBT r (shiftPolyBT (midProf (m + u·Δm)) F))`.
  have hP2_coeff (a b : ℕ) (hb : b < r) : P2.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
    -- Fix `u : K`; the univariate polynomial `q_u(t) = ∑_k (∑_a c(a, k) u^a) t^k` vanishes for `k < r`!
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
        rw [h1, hP2_eval, eval₂_poly_ray_eval_s14, eval_shiftPolyBT_s14]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
        rw [midProf_add_s14, midProf_smul_s14]; ring
      rw [hq_eq, eval₂_poly_ray_coeff_s14, hvan _ b hb, map_zero]
    -- `hcoeff_u u = 0` for all `u : K` means the univariate polynomial in `u` is 0, so its `u^a` coeff is 0!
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
  -- Now compare `t ↦ eval ![t, t] P2` (which gives `Dr(w + midProf Δm)`) with `t ↦ eval ![0, t] P2` (`Dr(w)`)!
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
        rw [h1, hP2_eval, eval₂_poly_ray_eval_s14, eval_shiftPolyBT_s14]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ by ring)
    rw [heq, eval₂_poly_ray_coeff_s14]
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
        rw [h1, hP2_eval, eval₂_poly_ray_eval_s14, eval_shiftPolyBT_s14]
        refine congrArg (fun f ↦ eval f F) (funext fun v ↦ by ring)
    rw [heq, eval₂_poly_ray_coeff_s14]
  rw [← hDiag_eq, ← hAxis_eq]
  -- Both `qDiag.coeff r` and `qAxis.coeff r` equal `P2.coeff (Finsupp.single 1 r)`!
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

/-- Evaluating `botTopC11 R` and `botTopC10 R` at `midProf m` recovers `allDegAlpha R` and `allDegBeta R` at `m`. -/
theorem eval_midProf_botTopC11_C10 {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (m : Fin 3 → K) :
    MvPolynomial.eval (midProf m) (botTopC11 R) = MvPolynomial.eval m (allDegAlpha R) ∧
    MvPolynomial.eval (midProf m) (botTopC10 R) = MvPolynomial.eval m (allDegBeta R) := by
  set mp := midProf m
  have hY_eq (m₀ : K) : topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0 = update mp bot4V m₀ := by
    funext w
    by_cases hwb : w = bot4V
    · subst hwb; simp [topProfile, (show Cube.weight (bot4V : Vertex 4) = 0 by decide)]
    · rw [update_of_ne hwb]; unfold topProfile mp midProf
      have h0 : Cube.weight w ≠ 0 := fun h ↦
        hwb ((by decide : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V) w h)
      have hle := Cube.CountingCompletion.weight_le w
      rcases (show Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
          Cube.weight w = 4 by omega) with hc | hc | hc | hc
      · have hf : weightFin5 w = 1 := Fin.ext hc; simp [hc, hf]
      · have hf : weightFin5 w = 2 := Fin.ext hc; simp [hc, hf]
      · have hf : weightFin5 w = 3 := Fin.ext hc; simp [hc, hf]
      · have hf : weightFin5 w = 4 := Fin.ext hc; simp [hc, hf]
  have hA_m0 (m₀ : K) : MvPolynomial.eval (update mp bot4V m₀) (pderiv top4V R) =
      MvPolynomial.eval m (allDegAlpha R) * m₀ + MvPolynomial.eval m (allDegGamma R) := by
    rw [← hY_eq, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA m₀ (m 0) (m 1) (m 2)).1]
    have hs' : ((![m₀, m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by
      funext i; fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs']; rfl
  have hB_m0 (m₀ : K) : MvPolynomial.eval (update mp bot4V m₀) (killVarBT top4V R) =
      MvPolynomial.eval m (allDegBeta R) * m₀ + MvPolynomial.eval m (allDegDelta R) := by
    have htop0 : update (topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0) top4V 0 =
        topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, (show Cube.weight (top4V : Vertex 4) = 4 by decide)]
      · rw [update_of_ne hv]
    rw [← hY_eq, eval_killVarBT, htop0, ← eval_topB,
      (eval_diag_topA_topB_eq_allDeg hMA m₀ (m 0) (m 1) (m 2)).2]
    have hs' : ((![m₀, m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by
      funext i; fin_cases i <;> rfl
    simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs']; rfl
  constructor
  · have h := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt top4V bot4V R).trans (hMA bot4V)) mp 1
    have h0 := hA_m0 0; have h1 := hA_m0 1
    rw [h1, h0] at h; unfold botTopC11; linear_combination -h
  · have h := eval_update_of_degreeOf_le_one
      ((degreeOf_killVarBT_le top4V bot4V R).trans (hMA bot4V)) mp 1
    have h0 := hB_m0 0; have h1 := hB_m0 1
    rw [h1, h0] at h; unfold botTopC10; linear_combination -h

/-- At `r ≥ 2`, `W₁ = 0` (`hvanQ`) forces the pure `(singV p)^r` coefficient of `Dr` to vanish! -/
theorem coeff_single_singV_eq_zero_of_r_ge_2 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMAQ : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {m : Fin 3 → K} (hαR : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hvan : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q))) = 0)
    (p : Fin 4) :
    (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))).coeff
      (Finsupp.single (singV p) r) = 0 := by
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMAQ
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 hΔ
  -- Consider the univariate polynomial `f(t) := (botTopDisc R)(midProf m + t * e_{singV p})`.
  set e : Vertex 4 → K := Pi.single (singV p) 1
  set f : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (e v) * Polynomial.X)
      (shiftPolyBT (midProf m) (botTopDisc R))
  have hf_coeff (d : ℕ) : f.coeff d =
      (homogPartBT d (shiftPolyBT (midProf m) (botTopDisc R))).coeff (Finsupp.single (singV p) d) := by
    rw [eval₂_poly_ray_coeff_s14, eval_eq']
    set H := homogPartBT d (shiftPolyBT (midProf m) (botTopDisc R))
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
          have hsd := isHomog_sum_eq_s14 hH_hom (MvPolynomial.mem_support_iff.mp hs)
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
    · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun (heq : s = Finsupp.single (singV p) d) ↦ hmem (heq ▸ hs))]
      have h0' : H.coeff (Finsupp.single (singV p) d) = 0 :=
        Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hmem)
      exact h0'.symm
  rw [← hf_coeff r]
  -- Expand `f` explicitly using multiaffinity of `C11, C10, C01, C00` in `singV p`!
  set c11 := MvPolynomial.eval (midProf m) (botTopC11 R)
  set c10 := MvPolynomial.eval (midProf m) (botTopC10 R)
  set c01 := MvPolynomial.eval (midProf m) (botTopC01 R)
  set c00 := MvPolynomial.eval (midProf m) (botTopC00 R)
  set c11' := MvPolynomial.eval (midProf m) (pderiv (singV p) (botTopC11 R))
  set c10' := MvPolynomial.eval (midProf m) (pderiv (singV p) (botTopC10 R))
  set c01' := MvPolynomial.eval (midProf m) (pderiv (singV p) (botTopC01 R))
  set c00' := MvPolynomial.eval (midProf m) (pderiv (singV p) (botTopC00 R))
  have hlin_eval (P : MvPolynomial (Vertex 4) K) (hP : P.degreeOf (singV p) ≤ 1) (t : K) :
      MvPolynomial.eval (fun v ↦ t * e v + midProf m v) P =
        MvPolynomial.eval (midProf m) P + t * MvPolynomial.eval (midProf m) (pderiv (singV p) P) := by
    have hupd : (fun v ↦ t * e v + midProf m v) = update (midProf m) (singV p) (midProf m (singV p) + t) := by
      funext v; by_cases hv : v = singV p
      · subst hv; simp [e, update_self]; ring
      · simp [e, Pi.single_eq_of_ne hv, update_of_ne hv]
    rw [hupd]
    have h1 := eval_update_of_degreeOf_le_one hP (midProf m) (midProf m (singV p) + t)
    have h0 := eval_update_of_degreeOf_le_one hP (midProf m) (midProf m (singV p))
    rw [update_eq_self] at h0
    linear_combination h1 - h0
  have hC11_ma : (botTopC11 R).degreeOf (singV p) ≤ 1 :=
    (pderiv_degreeOf_le_bt bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMAR _))
  have hC10_ma : (botTopC10 R).degreeOf (singV p) ≤ 1 :=
    (pderiv_degreeOf_le_bt bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMAR _))
  have hC01_ma : (botTopC01 R).degreeOf (singV p) ≤ 1 :=
    (degreeOf_killVarBT_le bot4V _ _).trans ((pderiv_degreeOf_le_bt top4V _ _).trans (hMAR _))
  have hC00_ma : (botTopC00 R).degreeOf (singV p) ≤ 1 :=
    (degreeOf_killVarBT_le bot4V _ _).trans ((degreeOf_killVarBT_le top4V _ _).trans (hMAR _))
  have hf_eq : f =
      (Polynomial.C c11 + Polynomial.C c11' * Polynomial.X) *
        (Polynomial.C c00 + Polynomial.C c00' * Polynomial.X) -
      (Polynomial.C c10 + Polynomial.C c10' * Polynomial.X) *
        (Polynomial.C c01 + Polynomial.C c01' * Polynomial.X) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [eval₂_poly_ray_eval_s14, eval_shiftPolyBT_s14]
    unfold botTopDisc
    simp only [map_sub, map_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [hlin_eval _ hC11_ma t, hlin_eval _ hC00_ma t, hlin_eval _ hC10_ma t, hlin_eval _ hC01_ma t]
    ring
  -- Coefficient of `t^d` for `d ≥ 3` is 0; for `d = 2` it is `c11' * c00' - c10' * c01'`.
  have hf_poly : f =
      Polynomial.C (c11 * c00 - c10 * c01) +
      Polynomial.C (c11 * c00' + c11' * c00 - c10 * c01' - c10' * c01) * Polynomial.X +
      Polynomial.C (c11' * c00' - c10' * c01') * Polynomial.X ^ 2 := by
    rw [hf_eq]; simp only [map_sub, map_add, map_mul]; ring
  rcases eq_or_lt_of_le hr2 with rfl | hgt
  · -- `r = 2`: use `f.coeff 0 = 0`, `f.coeff 1 = 0`, and `c11 * c10' = c10 * c11'` (from `hvanQ`)!
    have hc0 : c11 * c00 - c10 * c01 = 0 := by
      have h0 : f.coeff 0 = 0 := by rw [hf_coeff 0, hvan 0 (by omega), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [hf_poly] at h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] at h0
      simpa using h0
    have hc1 : c11 * c00' + c11' * c00 - c10 * c01' - c10' * c01 = 0 := by
      have h1 : f.coeff 1 = 0 := by rw [hf_coeff 1, hvan 1 (by omega), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [hf_poly] at h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] at h1
      simpa using h1
    have hC11_C10 := eval_midProf_botTopC11_C10 hMAR m
    have hc11_ne : c11 ≠ 0 := by
      dsimp only [c11]; rw [hC11_C10.1]; exact hαR
    -- Extract `c11 * c10' - c10 * c11' = 0` from `eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish`!
    have hp_sing : c11 * c10' - c10 * c11' = 0 := by
      let x0 : K := 0
      let x : Fin 4 → K := ![x0, m 0, m 1, m 2]
      have hmidx : midTriple x = m := by funext i; fin_cases i <;> rfl
      have hαx : eval (midTriple x) (allDegAlpha R) ≠ 0 := by rw [hmidx]; exact hαR
      have hs0 := eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hMAQ hvanQ
        (x := xShift0 R x 0) (by rwa [midTriple_xShift0]) p
      have hs1 := eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hMAQ hvanQ
        (x := xShift0 R x 1) (by rwa [midTriple_xShift0]) p
      have hlin0 := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (singV p) bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
      have hlin1 := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt (singV p) bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + 1)
      rw [← splitProfX_xShift0] at hlin1
      rw [update_eq_self] at hlin0
      have hp0_eq : poleW0 R x = splitProfX R (xShift0 R x 0) := by
        rw [splitProfX_xShift0, add_zero, update_eq_self]
      rw [← hp0_eq] at hs0
      have hbot_p : eval (poleW0 R x) (pderiv bot4V (pderiv (singV p) R)) = 0 := by
        linear_combination hs1 - hs0 - hlin1 + hlin0
      -- Relate `pderiv bot4V (pderiv (singV p) R)` to `pderiv (singV p) (botTopC10 R + X top4V * botTopC11 R)`!
      have hpb : pderiv bot4V (pderiv (singV p) R) =
          pderiv (singV p) (botTopC10 R) + X top4V * pderiv (singV p) (botTopC11 R) := by
        rw [pderiv_comm_s1b bot4V (singV p) R, pderiv_bot4V_eq_botTop hMAR, map_add,
          Derivation.leibniz, pderiv_X,
          Pi.single_eq_of_ne ((by decide : ∀ p' : Fin 4, top4V ≠ singV p') p)]
        simp [smul_eq_mul]
      rw [hpb, map_add, map_mul, eval_X] at hbot_p
      have h_agree (F' : MvPolynomial (Vertex 4) K) (hb0 : F'.degreeOf bot4V = 0)
          (ht0 : F'.degreeOf top4V = 0) :
          eval (poleW0 R x) F' = eval (midProf m) F' := by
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
          · have hpw : poleW0 R x v = midProf m v := by
              rw [hp0_eq, splitProfX_eq_weightFin5]
              have hle := Cube.CountingCompletion.weight_le v
              have hne0 : Cube.weight v ≠ 0 := fun hw ↦ hvb ((by decide : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V) v hw)
              have hne4 : Cube.weight v ≠ 4 := fun hw ↦ hvt ((by decide : ∀ u : Vertex 4, Cube.weight u = 4 → u = top4V) v hw)
              rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with h | h | h
              · have hw : weightFin5 v = 1 := Fin.ext h; simp [midProf, xShift0, x, hw]
              · have hw : weightFin5 v = 2 := Fin.ext h; simp [midProf, xShift0, x, hw]
              · have hw : weightFin5 v = 3 := Fin.ext h; simp [midProf, xShift0, x, hw]
            rw [hpw]
      have h10_ag : eval (poleW0 R x) (pderiv (singV p) (botTopC10 R)) = c10' :=
        h_agree _
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC10_deg_bot_top hMAR).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC10_deg_bot_top hMAR).2))
      have h11_ag : eval (poleW0 R x) (pderiv (singV p) (botTopC11 R)) = c11' :=
        h_agree _
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC11_deg_bot_top hMAR).1))
          (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans_eq (botTopC11_deg_bot_top hMAR).2))
      have htop_val : poleW0 R x top4V = -c10 / c11 := by
        rw [hp0_eq, splitProfX_eq_weightFin5]
        have hw : weightFin5 top4V = 4 := by decide
        simp only [hw, x4Val, midTriple_xShift0, hmidx]
        dsimp only [c10, c11]; rw [hC11_C10.1, hC11_C10.2]; rfl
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
        Polynomial.coeff_C_mul_X_pow]
      simp
    rw [hc2_eq]
    have hmul : c11 * (c11' * c00' - c10' * c01') = 0 := by
      have h1 : c11 * (c11 * c00' - c10 * c01') = 0 := by
        linear_combination c11 * hc1 - c11' * hc0 + c01 * hp_sing
      have h2 : c11 * c00' - c10 * c01' = 0 := (mul_eq_zero.mp h1).resolve_left hc11_ne
      linear_combination c11' * h2 - c01' * hp_sing
    exact (mul_eq_zero.mp hmul).resolve_left hc11_ne
  · -- `r ≥ 3`: `f` has degree `≤ 2`, so `f.coeff r = 0`!
    rw [hf_poly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    have h0 : r ≠ 0 := by omega
    have h1 : r ≠ 1 := by omega
    have h2 : 2 ≠ r := by omega
    simp [h0, h1, h2.symm]

/-- **Universal Two-Coordinate `Dr` Kill (All `r ≥ 2`, ZERO `DualDr` / `TQ` Needed!):**
Inside `DoublePoleVanishData Q` with `2 ≤ r = globalMinOrderBT hCR`, if at a point `m : Fin 3 → K`
(with `eval m (allDegAlpha R) ≠ 0` and `Dr ≠ 0`) `Dr` is independent of `{v : v q₁ = true}` AND
`{v : v q₂ = true}` for ANY two distinct coordinates `q₁ ≠ q₂ : Fin 4`, then `False`! -/
theorem false_of_dr_two_coords_vanish_r_ge_2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
    {m : Fin 3 → K}
    (hαR : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    (hDr_ne : homogPartBT
      (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
      (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q))) ≠ 0)
    {q₁ q₂ : Fin 4} (hne : q₁ ≠ q₂)
    (hq₁ : ∀ v : Vertex 4, v q₁ = true →
      (homogPartBT
        (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
        (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))).degreeOf v = 0)
    (hq₂ : ∀ v : Vertex 4, v q₂ = true →
      (homogPartBT
        (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
        (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))).degreeOf v = 0) :
    False := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  set r := globalMinOrderBT hCR
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))
  have hvan_all : ∀ (m' : Fin 3 → K) (k : ℕ), k < r →
      homogPartBT k (shiftPolyBT (midProf m') (botTopDisc R)) = 0 :=
    fun m' k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hk m'
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  -- `bot4V` does not appear in `Dr`.
  have hDr_bot : Dr.degreeOf bot4V = 0 := by
    have hbt : (botTopDisc R).degreeOf bot4V = 0 := by
      unfold botTopDisc
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le bot4V _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le bot4V _ _).trans (by rw [(botTopC11_deg_bot_top hMAR).1, (botTopC00_deg_bot_top R).1])
      · exact (degreeOf_mul_le bot4V _ _).trans (by rw [(botTopC10_deg_bot_top hMAR).1, (botTopC01_deg_bot_top hMAR).1])
    have hk : killVarBT bot4V (shiftPolyBT (midProf m) (botTopDisc R)) = shiftPolyBT (midProf m) (botTopDisc R) :=
      MvPolynomial.funext fun w ↦ by
        rw [eval_killVarBT, eval_shiftPolyBT_s14, eval_shiftPolyBT_s14]
        have hk0 : killVarBT bot4V (botTopDisc R) = botTopDisc R := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne'; have := monomial_le_degreeOf bot4V (mem_support_iff.mpr (Ne.symm hne')); omega
        rw [← hk0, eval_killVarBT, eval_killVarBT]
        exact congrArg (fun f ↦ eval f (botTopDisc R)) (funext fun v ↦ by by_cases hv : v = bot4V <;> simp [hv])
    exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans_eq (by rw [← hk, degreeOf_killVarBT_self]))
  -- Pick the two complementary coordinates `p₁ ≠ p₂` outside `{q₁, q₂}`!
  let other2 : Fin 4 → Fin 4 → Fin 4 × Fin 4
    | 0, 1 | 1, 0 => (2, 3)
    | 0, 2 | 2, 0 => (1, 3)
    | 0, 3 | 3, 0 => (1, 2)
    | 1, 2 | 2, 1 => (0, 3)
    | 1, 3 | 3, 1 => (0, 2)
    | 2, 3 | 3, 2 => (0, 1)
    | _, _        => (0, 1)
  have hother2_ok : ∀ a b : Fin 4, a ≠ b →
      let p := other2 a b
      p.1 ≠ p.2 ∧ p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b ∧
      ∀ v : Vertex 4, v a = false → v b = false → v ≠ bot4V →
        v = singV p.1 ∨ v = singV p.2 ∨ (Cube.weight v = 2) := by
    decide
  set p₁ := (other2 q₁ q₂).1
  set p₂ := (other2 q₁ q₂).2
  obtain ⟨hp12, hp1q1, hp1q2, hp2q1, hp2q2, hsurv⟩ := hother2_ok q₁ q₂ hne
  -- Evaluate `Dr` at any `w` using Translation Invariance to zero out weight-2 and shift `singV p₂ ↦ 0`!
  have hDr_eq_sub (w : Vertex 4 → K) :
      eval w Dr = (Dr.coeff (Finsupp.single (singV p₁) r)) * (w (singV p₁) - w (singV p₂)) ^ r := by
    let v₂ : Vertex 4 := fun i ↦ decide (i = p₁ ∨ i = p₂)
    have hv₂_wt : Cube.weight v₂ = 2 :=
      (by decide : ∀ a b : Fin 4, a ≠ b → Cube.weight (fun i ↦ decide (i = a ∨ i = b)) = 2) p₁ p₂ hp12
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
    have htr := eval_homogPartBT_trans_of_globalMinOrder hvan_all m ![-w (singV p₂), -w v₂, 0] w
    rw [← htr]
    have h_only_p1 (v : Vertex 4) (hv : Dr.degreeOf v ≠ 0) :
        w v + midProf ![-w (singV p₂), -w v₂, 0] v =
          (Pi.single (singV p₁) (w (singV p₁) - w (singV p₂)) : Vertex 4 → K) v := by
      rcases hv_only v hv with rfl | rfl | rfl
      · have hw : weightFin5 (singV p₁) = 1 :=
          (by decide : ∀ p : Fin 4, weightFin5 (singV p) = 1) p₁
        simp [midProf, hw, Pi.single_eq_same]; ring
      · have hw : weightFin5 (singV p₂) = 1 :=
          (by decide : ∀ p : Fin 4, weightFin5 (singV p) = 1) p₂
        have hne' : singV p₂ ≠ singV p₁ :=
          (by decide : ∀ a b : Fin 4, a ≠ b → singV b ≠ singV a) p₁ p₂ hp12
        simp [midProf, hw, Pi.single_eq_of_ne hne']
      · have hw : weightFin5 v₂ = 2 := Fin.ext hv₂_wt
        have hne' : v₂ ≠ singV p₁ := fun h' ↦ by
          have := congrArg Cube.weight h'; rw [hv₂_wt] at this
          have h1' : Cube.weight (singV p₁) = 1 :=
            (by decide : ∀ p : Fin 4, Cube.weight (singV p) = 1) p₁
          omega
        simp [midProf, hw, Pi.single_eq_of_ne hne']
    have hev_eq : eval (fun v ↦ w v + midProf ![-w (singV p₂), -w v₂, 0] v) Dr =
        eval (Pi.single (singV p₁) (w (singV p₁) - w (singV p₂)) : Vertex 4 → K) Dr := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hd : Dr.degreeOf v = 0
      · have hle := monomial_le_degreeOf v hs; rw [hd] at hle
        have h0' : s v = 0 := by omega
        rw [h0', pow_zero, pow_zero]
      · rw [h_only_p1 v hd]
    rw [hev_eq, eval_eq']
    have hterm (s : Vertex 4 →₀ ℕ) (hs : s ∈ Dr.support) :
        Dr.coeff s * (∏ v : Vertex 4, ((Pi.single (singV p₁) (w (singV p₁) - w (singV p₂)) : Vertex 4 → K) v) ^ s v) =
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
          have hsd := isHomog_sum_eq_s14 hDr_hom (MvPolynomial.mem_support_iff.mp hs)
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
    · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun (heq : s = Finsupp.single (singV p₁) r) ↦ hmem (heq ▸ hs))]
      have h0' : Dr.coeff (Finsupp.single (singV p₁) r) = 0 :=
        Classical.not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hmem)
      rw [h0', zero_mul]
  -- Now `coeff (Finsupp.single (singV p₁) r) Dr = 0` by `coeff_single_singV_eq_zero_of_r_ge_2`, forcing `Dr = 0`!
  have hcoeff0 : Dr.coeff (Finsupp.single (singV p₁) r) = 0 :=
    coeff_single_singV_eq_zero_of_r_ge_2 (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
      h.hΔ h.hvanQ hαR hr2 (hvan_all m) p₁
  exact hDr_ne (MvPolynomial.funext fun w ↦ by rw [hDr_eq_sub w, hcoeff0, zero_mul, map_zero])

/-- **Universal Non-Adjacent Face Kill (`m₁ + 2 ≤ m₂`):**
if `eval (lowEta η m₁) Dr = c * eval (lowEta η m₂) Dr` (`c ≠ 0`, `m₁.1 + 2 ≤ m₂.1`) for all `η`,
then `Dr` is independent of TWO distinct coordinates (`q₁ = ⟨m₁.1, _⟩` and `q₂ = ⟨m₂.1 - 1, _⟩`),
immediately contradicting `false_of_dr_two_coords_vanish_r_ge_2`! -/
theorem false_of_dr_nonadj_eq_r_ge_2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
    {m : Fin 3 → K}
    (hαR : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    (hDr_ne : homogPartBT
      (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
      (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q))) ≠ 0)
    {m₁ m₂ : Fin 5} (hgap : m₁.1 + 2 ≤ m₂.1) {c : K} (hc : c ≠ 0)
    (heq : ∀ η : Vertex 5 → K,
      eval (lowEta η m₁) (homogPartBT
        (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
        (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))) =
      c * eval (lowEta η m₂) (homogPartBT
        (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
        (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q))))) :
    False := by
  set Dr := homogPartBT
    (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
    (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hDr_top : Dr.degreeOf top4V = 0 := by
    have hbt : (botTopDisc (complementPoly Q)).degreeOf top4V = 0 := by
      unfold botTopDisc
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le top4V _ _).trans (by
          rw [(botTopC11_deg_bot_top hCR.multiAffine).2, (botTopC00_deg_bot_top (complementPoly Q)).2])
      · exact (degreeOf_mul_le top4V _ _).trans (by
          rw [(botTopC10_deg_bot_top hCR.multiAffine).2, (botTopC01_deg_bot_top hCR.multiAffine).2])
    have hk : killVarBT top4V (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q))) =
        shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)) :=
      MvPolynomial.funext fun w ↦ by
        rw [eval_killVarBT, eval_shiftPolyBT_s14, eval_shiftPolyBT_s14]
        have hk0 : killVarBT top4V (botTopDisc (complementPoly Q)) = botTopDisc (complementPoly Q) := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
        rw [← hk0, eval_killVarBT, eval_killVarBT]
        exact congrArg (fun f ↦ eval f (botTopDisc (complementPoly Q)))
          (_root_.funext fun v ↦ by by_cases hv : v = top4V <;> simp [hv])
    exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ top4V _).trans_eq (by rw [← hk, degreeOf_killVarBT_self]))
  set q₁ : Fin 4 := ⟨m₁.1, by omega⟩
  set q₂ : Fin 4 := ⟨m₂.1 - 1, by omega⟩
  have hq12 : q₁ ≠ q₂ := fun h' ↦ by
    have := congrArg Fin.val h'; dsimp only [q₁, q₂] at this; omega
  have hbit_m2 (v : Vertex 4) (hv : v q₂ = true) :
      (Fin.insertNth (α := fun _ ↦ Bool) m₁ false v) m₂ = true := by
    have hdec : ∀ (a b : Fin 5) (q : Fin 4), a.1 + 2 ≤ b.1 → q.1 + 1 = b.1 →
        ∀ (u : Vertex 4), u q = true → (Fin.insertNth (α := fun _ ↦ Bool) a false u) b = true := by
      decide
    exact hdec m₁ m₂ q₂ hgap (by dsimp only [q₂]; omega) v hv
  have hbit_m1 (v : Vertex 4) (hv : v q₁ = true) :
      (Fin.insertNth (α := fun _ ↦ Bool) m₂ false v) m₁ = true := by
    have hdec : ∀ (a b : Fin 5) (q : Fin 4), a.1 + 2 ≤ b.1 → q.1 = a.1 →
        ∀ (u : Vertex 4), u q = true → (Fin.insertNth (α := fun _ ↦ Bool) b false u) a = true := by
      decide
    exact hdec m₁ m₂ q₁ hgap rfl v hv
  have hkill_q2 (v : Vertex 4) (hv : v q₂ = true) : Dr.degreeOf v = 0 := by
    have hkill : killVarBT v Dr = Dr := MvPolynomial.funext fun w ↦ by
      rw [eval_killVarBT]
      let u₀ : Vertex 5 := Fin.insertNth m₁ false v
      let η₁ : Vertex 5 → K := fun u ↦ if u m₁ = false then w (Fin.removeNth m₁ u) else 0
      let η₂ : Vertex 5 → K := update η₁ u₀ 0
      have hL1_1 : lowEta η₁ m₁ = update w top4V 0 := by
        funext u; unfold lowEta; by_cases hu : u = top4V
        · simp [hu]
        · simp [hu, η₁]
      have hL1_2 : lowEta η₂ m₁ = update (update w v 0) top4V 0 := by
        funext u; unfold lowEta; by_cases hu : u = top4V
        · simp [hu]
        · rw [ite_eq_right hu, update_of_ne hu]
          by_cases huv : u = v
          · subst huv; simp [η₂, u₀, update_self]
          · have hne_u : Fin.insertNth (α := fun _ ↦ Bool) m₁ false u ≠ u₀ := fun h' ↦
              huv (by have := congrArg (Fin.removeNth m₁) h'; simpa [u₀] using this)
            simp [η₂, update_of_ne hne_u, η₁, update_of_ne huv]
      have hL2_eq : lowEta η₁ m₂ = lowEta η₂ m₂ := by
        funext u; unfold lowEta; by_cases hu : u = top4V
        · simp [hu]
        · rw [ite_eq_right hu, ite_eq_right hu]
          have hne_u : Fin.insertNth (α := fun _ ↦ Bool) m₂ false u ≠ u₀ := fun h' ↦ by
            have hb := congrArg (fun f : Vertex 5 ↦ f m₂) h'
            dsimp only [u₀] at hb
            rw [Fin.insertNth_apply_same, hbit_m2 v hv] at hb
            exact Bool.false_ne_true hb
          simp [η₂, update_of_ne hne_u]
      have he1 := heq η₁; have he2 := heq η₂
      rw [hL2_eq] at he1
      have htop_ev (w' : Vertex 4 → K) : eval (update w' top4V 0) Dr = eval w' Dr := by
        have hk : killVarBT top4V Dr = Dr := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
        rw [← eval_killVarBT, hk]
      have h12 : eval (lowEta η₁ m₁) Dr = eval (lowEta η₂ m₁) Dr := he1.trans he2.symm
      rw [hL1_1, hL1_2, htop_ev, htop_ev] at h12
      exact h12.symm
    rw [← hkill, degreeOf_killVarBT_self]
  have hkill_q1 (v : Vertex 4) (hv : v q₁ = true) : Dr.degreeOf v = 0 := by
    have hkill : killVarBT v Dr = Dr := MvPolynomial.funext fun w ↦ by
      rw [eval_killVarBT]
      let u₀ : Vertex 5 := Fin.insertNth m₂ false v
      let η₁ : Vertex 5 → K := fun u ↦ if u m₂ = false then w (Fin.removeNth m₂ u) else 0
      let η₂ : Vertex 5 → K := update η₁ u₀ 0
      have hL2_1 : lowEta η₁ m₂ = update w top4V 0 := by
        funext u; unfold lowEta; by_cases hu : u = top4V
        · simp [hu]
        · simp [hu, η₁]
      have hL2_2 : lowEta η₂ m₂ = update (update w v 0) top4V 0 := by
        funext u; unfold lowEta; by_cases hu : u = top4V
        · simp [hu]
        · rw [ite_eq_right hu, update_of_ne hu]
          by_cases huv : u = v
          · subst huv; simp [η₂, u₀, update_self]
          · have hne_u : Fin.insertNth (α := fun _ ↦ Bool) m₂ false u ≠ u₀ := fun h' ↦
              huv (by have := congrArg (Fin.removeNth m₂) h'; simpa [u₀] using this)
            simp [η₂, update_of_ne hne_u, η₁, update_of_ne huv]
      have hL1_eq : lowEta η₁ m₁ = lowEta η₂ m₁ := by
        funext u; unfold lowEta; by_cases hu : u = top4V
        · simp [hu]
        · rw [ite_eq_right hu, ite_eq_right hu]
          have hne_u : Fin.insertNth (α := fun _ ↦ Bool) m₁ false u ≠ u₀ := fun h' ↦ by
            have hb := congrArg (fun f : Vertex 5 ↦ f m₁) h'
            dsimp only [u₀] at hb
            rw [Fin.insertNth_apply_same, hbit_m1 v hv] at hb
            exact Bool.false_ne_true hb
          simp [η₂, update_of_ne hne_u]
      have he1 := heq η₁; have he2 := heq η₂
      rw [hL1_eq] at he1
      have htop_ev (w' : Vertex 4 → K) : eval (update w' top4V 0) Dr = eval w' Dr := by
        have hk : killVarBT top4V Dr = Dr := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
        rw [← eval_killVarBT, hk]
      have h12 : eval (lowEta η₁ m₂) Dr = eval (lowEta η₂ m₂) Dr :=
        mul_left_cancel₀ hc (he1.symm.trans he2)
      rw [hL2_1, hL2_2, htop_ev, htop_ev] at h12
      exact h12.symm
    rw [← hkill, degreeOf_killVarBT_self]
  exact false_of_dr_two_coords_vanish_r_ge_2 h hr2 hαR hDr_ne hq12 hkill_q1 hkill_q2

/-- If `Dr(lowEta η q.succ) = Dr(lowEta η q.castSucc)` for all `η`, then `Dr` is independent
of every `v : Vertex 4` with `v q = true`. -/
theorem dr_coord_vanish_of_adj_eq [Infinite K]
    {Dr : MvPolynomial (Vertex 4) K} (hDr_top : Dr.degreeOf top4V = 0)
    (q : Fin 4)
    (heq : ∀ η : Vertex 5 → K,
      eval (lowEta η q.succ) Dr = eval (lowEta η q.castSucc) Dr) :
    ∀ v : Vertex 4, v q = true → Dr.degreeOf v = 0 := by
  have hbit : ∀ (q' : Fin 4) (u : Vertex 4), u q' = true →
      (Fin.insertNth (α := fun _ ↦ Bool) q'.castSucc false u) q'.succ = true := by
    decide
  intro v hv
  have hkill : killVarBT v Dr = Dr := MvPolynomial.funext fun w ↦ by
    rw [eval_killVarBT]
    let u₀ : Vertex 5 := Fin.insertNth q.castSucc false v
    let η₁ : Vertex 5 → K := fun u ↦ if u q.castSucc = false then w (Fin.removeNth q.castSucc u) else 0
    let η₂ : Vertex 5 → K := update η₁ u₀ 0
    have hL1 : lowEta η₁ q.castSucc = update w top4V 0 := by
      funext u; unfold lowEta; by_cases hu : u = top4V <;> simp [hu, η₁]
    have hL2 : lowEta η₂ q.castSucc = update (update w v 0) top4V 0 := by
      funext u; unfold lowEta; by_cases hu : u = top4V
      · simp [hu]
      · rw [ite_eq_right hu, update_of_ne hu]
        by_cases huv : u = v
        · subst huv; simp [η₂, u₀, update_self]
        · have hne_u : Fin.insertNth (α := fun _ ↦ Bool) q.castSucc false u ≠ u₀ := fun h' ↦
            huv (by have := congrArg (Fin.removeNth q.castSucc) h'; simpa [u₀] using this)
          simp [η₂, update_of_ne hne_u, η₁, update_of_ne huv]
    have hLs_eq : lowEta η₁ q.succ = lowEta η₂ q.succ := by
      funext u; unfold lowEta; by_cases hu : u = top4V
      · simp [hu]
      · rw [ite_eq_right hu, ite_eq_right hu]
        have hne_u : Fin.insertNth (α := fun _ ↦ Bool) q.succ false u ≠ u₀ := fun h' ↦ by
          have hb := congrArg (fun f : Vertex 5 ↦ f q.succ) h'
          dsimp only [u₀] at hb
          rw [Fin.insertNth_apply_same, hbit q v hv] at hb
          exact Bool.false_ne_true hb
        simp [η₂, update_of_ne hne_u]
    have htop_ev (w' : Vertex 4 → K) : eval (update w' top4V 0) Dr = eval w' Dr := by
      have hk : killVarBT top4V Dr = Dr := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
      rw [← eval_killVarBT, hk]
    have h12 : eval (lowEta η₁ q.castSucc) Dr = eval (lowEta η₂ q.castSucc) Dr := by
      rw [← heq η₁, ← heq η₂, hLs_eq]
    rw [hL1, hL2, htop_ev, htop_ev] at h12
    exact h12.symm
  rw [← hkill, degreeOf_killVarBT_self]

/-! ### Section 2: Universal Codim-1 Squarefree Lemma (Theorem 3a) & Asymmetric `S₁₄` Closure -/

/-- **Theorem 3a Core (`linForm_sq_not_dvd_of_multiAffine`):**
No squared nonconstant linear form `ℓ = ∑ c_v X v` (`∃ v₀, c v₀ ≠ 0`) divides a nonzero
multiaffine polynomial `G`! -/
theorem linForm_sq_not_dvd_of_multiAffine {σ : Type*} [Fintype σ] [DecidableEq σ]
    {c : σ → K} {v₀ : σ} (hv₀ : c v₀ ≠ 0)
    {G : MvPolynomial σ K} (hG_ne : G ≠ 0) (hMA : ∀ v : σ, G.degreeOf v ≤ 1) :
    ¬ ((∑ v : σ, C (c v) * X v) ^ 2 ∣ G) := by
  intro ⟨Q, hQ⟩
  set ℓ : MvPolynomial σ K := ∑ v : σ, C (c v) * X v
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
  have hℓ_deg : ℓ.degreeOf v₀ = 1 := by
    have hle : ℓ.degreeOf v₀ ≤ 1 := by
      refine (degreeOf_sum_le v₀ _ _).trans (Finset.sup_le fun v _ ↦ ?_)
      refine (degreeOf_mul_le v₀ _ _).trans ?_
      rw [degreeOf_C, zero_add]
      by_cases hv : v = v₀
      · subst hv; rw [MvPolynomial.degreeOf_X]; simp
      · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hv)]; omega
    have hcoeff : ℓ.coeff (Finsupp.single v₀ 1) = c v₀ := by
      dsimp only [ℓ]; rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single v₀]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
      · intro v _ hne
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right (fun h ↦ hne (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ v₀) hnot
    have hge : 1 ≤ ℓ.degreeOf v₀ := by
      have hm := MvPolynomial.monomial_le_degreeOf v₀ (MvPolynomial.mem_support_iff.mpr (hcoeff.symm ▸ hv₀))
      simpa using hm
    omega
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hℓ_deg; omega
  have hdeg_sq : (ℓ ^ 2).degreeOf v₀ = 2 := by
    rw [sq, MvPolynomial.degreeOf_mul_eq hℓ_ne hℓ_ne, hℓ_deg]
  have hdeg_G : G.degreeOf v₀ = (ℓ ^ 2).degreeOf v₀ + Q.degreeOf v₀ := by
    rw [hQ, MvPolynomial.degreeOf_mul_eq (pow_ne_zero 2 hℓ_ne) hQ_ne]
  have h1 := hMA v₀
  omega

/-- **Theorem 3a (Universal Codim-1 Squarefree `G`-Cancellation — All `r ≥ 2`):**
Let `i₀` be a surjective face (`G(τ_{i₀}) ≠ 0`) and `j` a rank-14 face whose image ideal is
generated by a nonconstant linear form `ℓ_j = ∑ c_v X v` (`ℓ_j(τ_j) = 0`, and every polynomial
vanishing on `τ_j` is divisible by `ℓ_j`). If `H = G * H'`, `L = G * L'` with `G` multiaffine
and `H, L` satisfy `hpair(i₀, j)` and `hDr_pair(i₀, j)`, then EITHER:
- `W_{i₀, j}(H', L') = 0` identically, OR
- `∑ q : Fin 4, c (lagW3 q) * eval (lowEta η (j.succAbove q)) Dr = 0` for all `η`! -/
theorem hpair_or_dr_sum_of_codim1_face [Infinite K]
    {R : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {i₀ j : Fin 5}
    {H L G H' L' Dr : MvPolynomial (Vertex 4) K}
    (hH_eq : H = G * H') (hL_eq : L = G * L')
    (hG_ne : G ≠ 0) (hG_MA : ∀ v : Vertex 4, G.degreeOf v ≤ 1)
    (hG_i0 : aeval (tauUpPoly R b i₀) G ≠ 0)
    (c_rel : Vertex 4 → K) {v₀ : Vertex 4} (hv₀ : c_rel v₀ ≠ 0)
    (hℓ_van : aeval (tauUpPoly R b j) (∑ v : Vertex 4, C (c_rel v) * X v) = 0)
    (hℓ_dvd : ∀ P : MvPolynomial (Vertex 4) K,
      aeval (tauUpPoly R b j) P = 0 → (∑ v : Vertex 4, C (c_rel v) * X v) ∣ P)
    (hpair : ∀ η : Vertex 5 → K,
      eval (tauUp R b η i₀) H * eval (tauUp R b η j) L =
        eval (tauUp R b η j) H * eval (tauUp R b η i₀) L)
    (hDr_pair : ∀ η : Vertex 5 → K,
      ∑ q : Fin 4,
        (eval (tauUp R b η j) L * eval (tauUp R b η i₀) (pderiv (lagW3 q) H) -
          eval (tauUp R b η j) H * eval (tauUp R b η i₀) (pderiv (lagW3 q) L)) *
        eval (lowEta η (i₀.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (tauUp R b η i₀) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
          eval (tauUp R b η i₀) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
        eval (lowEta η (j.succAbove q)) Dr) :
    (∀ η : Vertex 5 → K,
      eval (tauUp R b η i₀) H' * eval (tauUp R b η j) L' =
        eval (tauUp R b η j) H' * eval (tauUp R b η i₀) L') ∨
    (∀ η : Vertex 5 → K,
      ∑ q : Fin 4, c_rel (lagW3 q) * eval (lowEta η (j.succAbove q)) Dr = 0) := by
  have hev_τ (m : Fin 5) (P : MvPolynomial (Vertex 4) K) (η : Vertex 5 → K) :
      eval η (aeval (tauUpPoly R b m) P) = eval (tauUp R b η m) P := by
    rw [eval_aeval_s14]; exact congrArg (fun f ↦ eval f P) (funext fun v ↦ eval_tauUpPoly R b η m v)
  by_cases hG_j : aeval (tauUpPoly R b j) G ≠ 0
  · -- `G(τ_j) ≠ 0`: divide `hpair` directly in the integral domain `MvPolynomial (Vertex 5) K`!
    left
    have hpoly : aeval (tauUpPoly R b i₀) G * aeval (tauUpPoly R b j) G *
        (aeval (tauUpPoly R b i₀) H' * aeval (tauUpPoly R b j) L' -
          aeval (tauUpPoly R b j) H' * aeval (tauUpPoly R b i₀) L') = 0 :=
      MvPolynomial.funext fun η ↦ by
        simp only [map_mul, map_sub, map_zero, hev_τ]
        have hp := hpair η
        rw [hH_eq, hL_eq] at hp
        simp only [map_mul] at hp
        linear_combination hp
    have hW0 := (mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero hG_i0 hG_j)
    intro η
    have hη := congrArg (MvPolynomial.eval η) hW0
    simp only [map_sub, map_mul, map_zero, hev_τ] at hη
    exact sub_eq_zero.mp hη
  · -- `G(τ_j) = 0`: `ℓ ∣ G`, so `G = ℓ * G0` with `G0(τ_j) ≠ 0` by `linForm_sq_not_dvd_of_multiAffine`!
    push Not at hG_j
    set ℓ : MvPolynomial (Vertex 4) K := ∑ v : Vertex 4, C (c_rel v) * X v
    obtain ⟨G0, hG0⟩ := hℓ_dvd G hG_j
    have hG0_j : aeval (tauUpPoly R b j) G0 ≠ 0 := by
      intro h0
      obtain ⟨Q, hQ⟩ := hℓ_dvd G0 h0
      exact linForm_sq_not_dvd_of_multiAffine hv₀ hG_ne hG_MA ⟨Q, by rw [hG0, hQ, sq, mul_assoc]⟩
    have hpd_ℓ (u : Vertex 4) : pderiv u ℓ = C (c_rel u) := by
      dsimp only [ℓ]; rw [map_sum, Finset.sum_eq_single u]
      · rw [pderiv_C_mul, pderiv_X, Pi.single_eq_same, mul_one]
      · intro v _ hne; rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    -- Build the `MvPolynomial (Vertex 5) K` for `∑ q, c_rel (lagW3 q) * Dr(lowEta η (j.succAbove q))`!
    let lowPoly (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
      if v = top4V then 0 else X (Fin.insertNth m false v)
    have hev_low (m : Fin 5) (η : Vertex 5 → K) (P : MvPolynomial (Vertex 4) K) :
        eval η (aeval (lowPoly m) P) = eval (lowEta η m) P := by
      rw [eval_aeval_s14]; refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
      unfold lowEta; dsimp only [lowPoly]; split_ifs <;> simp
    set S_Dr : MvPolynomial (Vertex 5) K :=
      ∑ q : Fin 4, C (c_rel (lagW3 q)) * aeval (lowPoly (j.succAbove q)) Dr
    set W_poly : MvPolynomial (Vertex 5) K :=
      aeval (tauUpPoly R b i₀) H' * aeval (tauUpPoly R b j) L' -
        aeval (tauUpPoly R b j) H' * aeval (tauUpPoly R b i₀) L'
    have hprod0 : aeval (tauUpPoly R b i₀) G * aeval (tauUpPoly R b j) G0 * W_poly * S_Dr = 0 := by
      refine MvPolynomial.funext fun η ↦ ?_
      simp only [W_poly, S_Dr, map_mul, map_sub, map_sum, map_zero, eval_C, hev_τ, hev_low]
      have hℓj_η : eval (tauUp R b η j) ℓ = 0 := by
        rw [← hev_τ, hℓ_van, map_zero]
      have hHj0 : eval (tauUp R b η j) H = 0 := by
        rw [hH_eq, hG0, map_mul, map_mul, hℓj_η, zero_mul, zero_mul]
      have hLj0 : eval (tauUp R b η j) L = 0 := by
        rw [hL_eq, hG0, map_mul, map_mul, hℓj_η, zero_mul, zero_mul]
      have hdp := hDr_pair η
      rw [hHj0, hLj0] at hdp
      simp only [zero_mul, sub_self, Finset.sum_const_zero] at hdp
      have hpd_fac (F : MvPolynomial (Vertex 4) K) (q : Fin 4) :
          eval (tauUp R b η j) (pderiv (lagW3 q) (ℓ * G0 * F)) =
            c_rel (lagW3 q) * eval (tauUp R b η j) G0 * eval (tauUp R b η j) F := by
        rw [Derivation.leibniz, Derivation.leibniz, hpd_ℓ]
        simp only [smul_eq_mul, map_add, map_mul, eval_C, hℓj_η, zero_mul]; ring
      have hrhs_eq :
          (∑ q : Fin 4,
            (eval (tauUp R b η i₀) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
              eval (tauUp R b η i₀) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
            eval (lowEta η (j.succAbove q)) Dr) =
          -(eval (tauUp R b η i₀) G * eval (tauUp R b η j) G0 *
            (eval (tauUp R b η i₀) H' * eval (tauUp R b η j) L' -
              eval (tauUp R b η j) H' * eval (tauUp R b η i₀) L') *
            ∑ q : Fin 4, c_rel (lagW3 q) * eval (lowEta η (j.succAbove q)) Dr) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hH_eq, hL_eq, hG0, hpd_fac H' q, hpd_fac L' q]
        simp only [map_mul, ← hG0]
        ring
      rw [hrhs_eq] at hdp
      linear_combination hdp
    have hfac := (mul_eq_zero.mp (by rw [mul_assoc] at hprod0; exact hprod0)).resolve_left
      (mul_ne_zero hG_i0 hG0_j)
    rcases mul_eq_zero.mp hfac with hW0 | hS0
    · left; intro η
      have hη := congrArg (MvPolynomial.eval η) hW0
      simp only [W_poly, map_sub, map_mul, map_zero, hev_τ] at hη
      exact sub_eq_zero.mp hη
    · right; intro η
      have hη := congrArg (MvPolynomial.eval η) hS0
      simp only [S_Dr, map_sum, map_mul, eval_C, map_zero, hev_low] at hη
      exact hη

/-- **Asymmetric `S_out × S_in` `kerImgClosure`:** smallest subspace of `Vertex 4 → K` closed under
`τ_j η ∈ E ⟹ τ_i η ∈ E` for `i ∈ S_out`, `j ∈ S_in` (used with `S_out = S_max`, `S_in = S₁₄`!). -/
def kerImgStepAsym (S_out S_in : Finset (Fin 5)) (Q : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) : ℕ → Submodule K (Vertex 4 → K)
  | 0 => ⊥
  | n + 1 =>
    kerImgStepAsym S_out S_in Q b n ⊔
      ⨆ i ∈ S_out, ⨆ j ∈ S_in,
        ((kerImgStepAsym S_out S_in Q b n).comap (tauUpLin Q b j)).map (tauUpLin Q b i)

/-- The monotone union of `kerImgStepAsym` over all `n : ℕ`. -/
def kerImgClosureAsym (S_out S_in : Finset (Fin 5)) (Q : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) : Submodule K (Vertex 4 → K) :=
  ⨆ n : ℕ, kerImgStepAsym S_out S_in Q b n

theorem kerImgStepAsym_mono (S_out S_in : Finset (Fin 5)) (Q : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) : Monotone (kerImgStepAsym S_out S_in Q b) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

theorem mem_kerImgClosureAsym_iff {S_out S_in : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {w : Vertex 4 → K} :
    w ∈ kerImgClosureAsym S_out S_in Q b ↔ ∃ n : ℕ, w ∈ kerImgStepAsym S_out S_in Q b n := by
  have hd : Directed (· ≤ ·) (kerImgStepAsym S_out S_in Q b) :=
    (kerImgStepAsym_mono S_out S_in Q b).directed_le
  exact Submodule.mem_iSup_of_directed _ hd

theorem kerImgClosureAsym_lift {S_out S_in : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) {η : Vertex 5 → K}
    (hη : tauUp Q b η j ∈ kerImgClosureAsym S_out S_in Q b) :
    tauUp Q b η i ∈ kerImgClosureAsym S_out S_in Q b := by
  obtain ⟨n, hn⟩ := mem_kerImgClosureAsym_iff.mp hη
  refine mem_kerImgClosureAsym_iff.mpr ⟨n + 1, ?_⟩
  rw [kerImgStepAsym]
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))

/-- **Translation-invariance of coprime `(H', L')` along `kerImgClosureAsym S_out S_in`:**
Whenever `S_out` are surjective faces, `L'` does not vanish identically on any `j ∈ S_in`, and
`H', L'` are coprime polynomials off `top4V` satisfying `hpair` on `S_out × S_in`, BOTH `H'` and
`L'` are translation-invariant along EVERY `v ∈ kerImgClosureAsym S_out S_in R b`! -/
theorem transInv_of_hpair_asym [Infinite K]
    {S_out S_in : Finset (Fin 5)} {R : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (hSURJ : ∀ i ∈ S_out, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp R b η i v = w v)
    {H' L' : MvPolynomial (Vertex 4) K}
    (hH'_top : H'.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hL'_ne : L' ≠ 0) (hRP : IsRelPrime H' L')
    (hL'_in : ∀ j ∈ S_in, aeval (tauUpPoly R b j) L' ≠ 0)
    (hpair : ∀ i ∈ S_out, ∀ j ∈ S_in, ∀ η : Vertex 5 → K,
      eval (tauUp R b η i) H' * eval (tauUp R b η j) L' =
        eval (tauUp R b η j) H' * eval (tauUp R b η i) L') :
    ∀ v ∈ kerImgClosureAsym S_out S_in R b, ∀ w : Vertex 4 → K,
      eval (w + v) H' = eval w H' ∧ eval (w + v) L' = eval w L' := by
  have hev_top (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0)
      (w₁ w₂ : Vertex 4 → K) (hag : ∀ u, u ≠ top4V → w₁ u = w₂ u) : eval w₁ P = eval w₂ P := by
    rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hu : u = top4V
    · subst hu; have hle := monomial_le_degreeOf top4V hs; rw [hPt] at hle
      have h0' : s top4V = 0 := by omega
      rw [h0', pow_zero, pow_zero]
    · rw [hag u hu]
  -- Algebraic core: if `H'(w + t·v) L'(w) = H'(w) L'(w + t·v)` for all `w, t`, then `H', L'` are `v`-invariant!
  have htrans_of_cross (v : Vertex 4 → K)
      (hcr : ∀ (w : Vertex 4 → K) (t : K),
        eval (w + t • v) H' * eval w L' = eval w H' * eval (w + t • v) L') :
      ∀ w : Vertex 4 → K, eval (w + v) H' = eval w H' ∧ eval (w + v) L' = eval w L' := by
    -- In `MvPolynomial (Vertex 4) K`, `shiftPolyBT (t • v) H' * L' = H' * shiftPolyBT (t • v) L'`.
    have hshift_eq (t : K) :
        shiftPolyBT (t • v) H' * L' = H' * shiftPolyBT (t • v) L' :=
      MvPolynomial.funext fun w ↦ by
        simp only [map_mul, eval_shiftPolyBT_s14]
        have hadd : (fun u ↦ w u + (t • v) u) = w + t • v := rfl
        rw [hadd]; exact hcr w t
    have hL'_dvd (t : K) : L' ∣ shiftPolyBT (t • v) L' :=
      hRP.symm.dvd_of_dvd_mul_left ⟨shiftPolyBT (t • v) H', by linear_combination (hshift_eq t).symm⟩
    -- Since `shiftPolyBT (t • v) L'` has the same total degree as `L'`, the quotient is a constant `c(t) ∈ K`!
    -- Wait: evaluating at `w` and taking `t ↦ c(t)` shows `c(t)` is a polynomial in `t` with `c(0) = 1`
    -- and `c(t₁ + t₂) = c(t₁) * c(t₂)` (no! Even simpler: `shiftPolyBT (t • v)` preserves the top-degree
    -- homogeneous part of `L'`, so `c(t) = 1` IMMEDIATELY!!).
    obtain ⟨Q_L, hQL⟩ := hL'_dvd 1
    have hshift1_eq : shiftPolyBT ((1 : K) • v) L' = L' * Q_L := hQL
    -- Compare top homogeneous part of `shiftPolyBT v L'` and `L'`!
    have hdeg_le (P : MvPolynomial (Vertex 4) K) : (shiftPolyBT v P).totalDegree ≤ P.totalDegree := by
      unfold shiftPolyBT
      conv_lhs => rw [MvPolynomial.as_sum P]
      rw [MvPolynomial.eval₂_sum]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      rw [eval₂_monomial]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have hterm : ∑ u ∈ m.support, ((X u + C (v u) : MvPolynomial (Vertex 4) K) ^ m u).totalDegree ≤
          ∑ u ∈ m.support, m u := by
        refine Finset.sum_le_sum fun u _ ↦ (MvPolynomial.totalDegree_pow _ _).trans ?_
        have hlin : (X u + C (v u) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
        nlinarith
      exact hterm.trans (MvPolynomial.le_totalDegree hm)
    have hQL_ne : Q_L ≠ 0 := fun h0 ↦ by
      rw [one_smul, h0, mul_zero] at hshift1_eq
      exact hL'_ne (by
        have := congrArg (shiftPolyBT (-v)) hshift1_eq
        rw [show shiftPolyBT (-v) 0 = 0 from eval₂_zero _ _] at this
        have hinv : shiftPolyBT (-v) (shiftPolyBT v L') = L' := MvPolynomial.funext fun w ↦ by
          rw [eval_shiftPolyBT_s14, eval_shiftPolyBT_s14]
          exact congrArg (fun f ↦ eval f L') (funext fun u ↦ by simp)
        rwa [hinv] at this)
    have hQL_td : Q_L.totalDegree = 0 := by
      have h1 := hdeg_le L'
      rw [one_smul] at hshift1_eq
      rw [hshift1_eq, MvPolynomial.totalDegree_mul_of_isDomain hL'_ne hQL_ne] at h1
      omega
    have hQL_C : Q_L = C (Q_L.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQL_td
    -- Check `Q_L.coeff 0 = 1` by comparing a top-degree monomial of `L'`!
    have htop_ex : ∃ m ∈ L'.support, m.sum (fun _ e ↦ e) = L'.totalDegree := by
      have hne_s : L'.support.Nonempty := MvPolynomial.support_nonempty.mpr hL'_ne
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image L'.support (fun s ↦ s.sum fun _ e ↦ e) hne_s
      refine ⟨m, hm, le_antisymm (MvPolynomial.le_totalDegree hm) ?_⟩
      rw [MvPolynomial.totalDegree]; exact Finset.sup_le fun s hs ↦ hmax s hs
    obtain ⟨m₀, hm₀_supp, hm₀_deg⟩ := htop_ex
    have hcoeff_top : (shiftPolyBT v L').coeff m₀ = L'.coeff m₀ := by
      have hsum : shiftPolyBT v L' = ∑ m ∈ L'.support,
          C (L'.coeff m) * ∏ u ∈ m.support, (X u + C (v u)) ^ m u := by
        unfold shiftPolyBT; conv_lhs => rw [MvPolynomial.as_sum L']
        rw [MvPolynomial.eval₂_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [eval₂_monomial, Finsupp.prod]
      rw [hsum, MvPolynomial.coeff_sum]
      have hmon_top (m : Vertex 4 →₀ ℕ) (hm : m ∈ L'.support) :
          (C (L'.coeff m) * ∏ u ∈ m.support, (X u + C (v u)) ^ m u).coeff m₀ =
            if m = m₀ then L'.coeff m₀ else 0 := by
        have hrem : ((∏ u ∈ m.support, (X u + C (v u) : MvPolynomial (Vertex 4) K) ^ m u) -
            monomial m 1).coeff m₀ = 0 := by
          have hpow_le (u : Vertex 4) (k : ℕ) :
              ∀ s ∈ ((X u + C (v u) : MvPolynomial (Vertex 4) K) ^ k - X u ^ k).support,
                s.sum (fun _ e ↦ e) < k := by
            intro s hs
            induction k generalizing s with
            | zero => simp at hs
            | succ n ih =>
              have hexp : (X u + C (v u) : MvPolynomial (Vertex 4) K) ^ (n + 1) - X u ^ (n + 1) =
                  X u * ((X u + C (v u)) ^ n - X u ^ n) + C (v u) * (X u + C (v u)) ^ n := by ring
              rw [hexp] at hs
              rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
              · have hs_mem : u ∈ s.support := by
                  by_contra hnot
                  have hc : (X u * ((X u + C (v u)) ^ n - X u ^ n)).coeff s = 0 := by
                    rw [MvPolynomial.coeff_X_mul', ite_eq_right hnot]
                  exact MvPolynomial.mem_support_iff.mp h1 hc
                have hs_ge : 1 ≤ s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs_mem)
                have hsub_supp : s - Finsupp.single u 1 ∈ ((X u + C (v u)) ^ n - X u ^ n).support := by
                  rw [MvPolynomial.mem_support_iff] at h1 ⊢
                  rwa [MvPolynomial.coeff_X_mul', ite_eq_left hs_mem] at h1
                have hlt := ih _ hsub_supp
                have hsum_eq : (s - Finsupp.single u 1).sum (fun _ e ↦ e) + 1 = s.sum (fun _ e ↦ e) := by
                  have hadd : (s - Finsupp.single u 1) + Finsupp.single u 1 = s := by
                    ext a; by_cases ha : a = u
                    · subst ha; simp; omega
                    · simp [ha]
                  conv_rhs => rw [← hadd]
                  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
                omega
              · have htd : (C (v u) * (X u + C (v u) : MvPolynomial (Vertex 4) K) ^ n).totalDegree ≤ n := by
                  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                  rw [MvPolynomial.totalDegree_C, zero_add]
                  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
                  have hlin : (X u + C (v u) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
                    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
                  nlinarith
                have := (MvPolynomial.le_totalDegree h2).trans htd; omega
          have hprod_lt : ∀ S : Finset (Vertex 4),
              ∀ s ∈ ((∏ u ∈ S, (X u + C (v u) : MvPolynomial (Vertex 4) K) ^ m u) -
                ∏ u ∈ S, X u ^ m u).support,
                s.sum (fun _ e ↦ e) < ∑ u ∈ S, m u := by
            intro S; induction S using Finset.induction with
            | empty => intro s hs; simp at hs
            | insert a S ha ih =>
              intro s hs
              rw [Finset.prod_insert ha, Finset.prod_insert ha] at hs
              rw [Finset.sum_insert ha]
              set A := (X a + C (v a) : MvPolynomial (Vertex 4) K) ^ m a
              set A0 := (X a : MvPolynomial (Vertex 4) K) ^ m a
              set B := ∏ u ∈ S, (X u + C (v u) : MvPolynomial (Vertex 4) K) ^ m u
              set B0 := ∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K) ^ m u
              have hdiff : A * B - A0 * B0 = (A - A0) * B + A0 * (B - B0) := by ring
              rw [hdiff] at hs
              have hB_td : B.totalDegree ≤ ∑ u ∈ S, m u := by
                refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
                refine (MvPolynomial.totalDegree_pow _ _).trans ?_
                have hlin : (X u + C (v u) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
                  (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
                nlinarith
              have hA0_td : A0.totalDegree ≤ m a := by
                refine (MvPolynomial.totalDegree_pow _ _).trans ?_; simp
              rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
              · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1) with ⟨s1, hs1, s2, hs2, rfl⟩
                rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
                have hlt1 := hpow_le a (m a) s1 hs1
                have hle2 := (MvPolynomial.le_totalDegree hs2).trans hB_td
                omega
              · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with ⟨s1, hs1, s2, hs2, rfl⟩
                rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
                have hle1 := (MvPolynomial.le_totalDegree hs1).trans hA0_td
                have hlt2 := ih s2 hs2
                omega
          have hmon_eq : (∏ u ∈ m.support, (X u : MvPolynomial (Vertex 4) K) ^ m u) = monomial m 1 := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul]; rfl
          rw [← hmon_eq]
          by_contra hne
          have hlt := hprod_lt m.support m₀ (MvPolynomial.mem_support_iff.mpr hne)
          have hle := MvPolynomial.le_totalDegree hm
          rw [Finsupp.sum] at hle; omega
        have hc1 : (∏ u ∈ m.support, (X u + C (v u) : MvPolynomial (Vertex 4) K) ^ m u).coeff m₀ =
            (monomial m (1 : K)).coeff m₀ := by
          have := hrem; rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at this
          exact sub_eq_zero.mp this
        rw [MvPolynomial.coeff_C_mul, hc1, MvPolynomial.coeff_monomial]
        by_cases hmeq : m = m₀
        · subst hmeq; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hmeq, ite_eq_right hmeq, mul_zero]
      rw [Finset.sum_congr rfl hmon_top, Finset.sum_eq_single m₀]
      · rw [ite_eq_left rfl]
      · intro m _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hm₀_supp hnot
    have hQL_1 : Q_L.coeff 0 = 1 := by
      have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff m₀) hshift1_eq
      rw [one_smul, hcoeff_top, hQL_C, mul_comm, MvPolynomial.coeff_C_mul] at hc
      exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hm₀_supp) (by linear_combination hc.symm)
    have hL'_inv : shiftPolyBT v L' = L' := by
      rw [one_smul] at hshift1_eq
      rw [hshift1_eq, hQL_C, hQL_1, map_one, mul_one]
    have hH'_inv : shiftPolyBT v H' = H' := by
      have hs := hshift_eq 1
      rw [one_smul, hL'_inv] at hs
      have hsub : (shiftPolyBT v H' - H') * L' = 0 := by linear_combination hs
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hL'_ne)
    intro w
    have h1 := congrArg (MvPolynomial.eval w) hH'_inv
    have h2 := congrArg (MvPolynomial.eval w) hL'_inv
    rw [eval_shiftPolyBT_s14] at h1 h2
    have hadd : (fun u ↦ w u + v u) = w + v := rfl
    rw [hadd] at h1 h2
    exact ⟨h1, h2⟩
  -- Build the `K`-submodule `InvSub` of directions preserving `H'` and `L'` under ALL `t • v`!
  set InvSub : Submodule K (Vertex 4 → K) :=
    { carrier := {v | ∀ (t : K) (w : Vertex 4 → K),
        eval (w + t • v) H' = eval w H' ∧ eval (w + t • v) L' = eval w L'}
      zero_mem' := fun t w ↦ by simp
      add_mem' := fun {v₁ v₂} h1 h2 t w ↦ by
        have ha : w + t • (v₁ + v₂) = (w + t • v₁) + t • v₂ := by funext u; simp [add_assoc]
        rw [ha]
        exact ⟨(h2 t (w + t • v₁)).1.trans (h1 t w).1, (h2 t (w + t • v₁)).2.trans (h1 t w).2⟩
      smul_mem' := fun c {v} hv t w ↦ by
        have hs : w + t • (c • v) = w + (t * c) • v := by funext u; simp [mul_assoc]
        rw [hs]; exact hv (t * c) w }
  -- Prove `kerImgClosureAsym S_out S_in R b ≤ InvSub` by induction on `n`!
  have hle : kerImgClosureAsym S_out S_in R b ≤ InvSub := by
    rw [kerImgClosureAsym, iSup_le_iff]
    intro n; induction n with
    | zero => rw [kerImgStepAsym]; exact bot_le
    | succ n ih =>
      rw [kerImgStepAsym]; refine sup_le ih ?_
      refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ ?_
      rintro _ ⟨η, hη_in, rfl⟩
      have hη_inv : ∀ (t : K) (w : Vertex 4 → K),
          eval (w + t • tauUp R b η j) H' = eval w H' ∧
          eval (w + t • tauUp R b η j) L' = eval w L' := ih hη_in
      -- Show `tauUp R b η i ∈ InvSub` via `htrans_of_cross` applied to `s • tauUp R b η i`!
      intro s
      refine htrans_of_cross (s • tauUp R b η i) fun w t ↦ ?_
      -- First prove the polynomial identity in `η₀ : Vertex 5 → K`:
      -- `H'(τ_i(η₀) + (t*s) • τ_i(η)) * L'(τ_i(η₀)) = H'(τ_i(η₀)) * L'(τ_i(η₀) + (t*s) • τ_i(η))`!
      have hlin (m : Fin 5) (η₀ : Vertex 5 → K) (α : K) :
          tauUp R b (η₀ + α • η) m = tauUp R b η₀ m + α • tauUp R b η m := by
        change (tauUpLin R b m) (η₀ + α • η) = _
        rw [LinearMap.map_add, LinearMap.map_smul]; rfl
      -- Polynomial identity in `η₀`: multiplying by `L'(τ_j(η₀))` cancels!
      let shiftP (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 5) K :=
        aeval (tauUpPoly R b i) (shiftPolyBT ((t * s) • tauUp R b η i) P)
      have hev_τ (m : Fin 5) (P : MvPolynomial (Vertex 4) K) (η₀ : Vertex 5 → K) :
          eval η₀ (aeval (tauUpPoly R b m) P) = eval (tauUp R b η₀ m) P := by
        rw [eval_aeval_s14]; exact congrArg (fun f ↦ eval f P) (funext fun u ↦ eval_tauUpPoly R b η₀ m u)
      have hpoly0 : aeval (tauUpPoly R b j) L' *
          (shiftP H' * aeval (tauUpPoly R b i) L' - aeval (tauUpPoly R b i) H' * shiftP L') = 0 := by
        refine MvPolynomial.funext fun η₀ ↦ ?_
        simp only [map_mul, map_sub, map_zero, shiftP, hev_τ, eval_shiftPolyBT_s14]
        have hadd (P : MvPolynomial (Vertex 4) K) :
            eval (fun u ↦ tauUp R b η₀ i u + ((t * s) • tauUp R b η i) u) P =
              eval (tauUp R b (η₀ + (t * s) • η) i) P := by
          rw [hlin i η₀ (t * s)]; rfl
        rw [hadd H', hadd L']
        have h1 := hpair i hi j hj (η₀ + (t * s) • η)
        have h2 := hpair i hi j hj η₀
        rw [hlin j η₀ (t * s), (hη_inv (t * s) (tauUp R b η₀ j)).1,
            (hη_inv (t * s) (tauUp R b η₀ j)).2] at h1
        linear_combination eval (tauUp R b η₀ i) L' * h1 - eval (tauUp R b (η₀ + (t * s) • η) i) L' * h2
      have hW0 := (mul_eq_zero.mp hpoly0).resolve_left (hL'_in j hj)
      -- Since `i ∈ S_out` is surjective onto `Vertex 4 \ {top4V}`, pick `η₀` with `τ_i(η₀) = w` off `top4V`!
      obtain ⟨η₀, hη₀⟩ := hSURJ i hi w
      have hη₀_ev := congrArg (MvPolynomial.eval η₀) hW0
      simp only [map_sub, map_mul, map_zero, shiftP, hev_τ, eval_shiftPolyBT_s14] at hη₀_ev
      have hH_eq1 : eval (tauUp R b η₀ i) H' = eval w H' := hev_top H' hH'_top _ _ hη₀
      have hL_eq1 : eval (tauUp R b η₀ i) L' = eval w L' := hev_top L' hL'_top _ _ hη₀
      have hH_eq2 : eval (fun u ↦ tauUp R b η₀ i u + ((t * s) • tauUp R b η i) u) H' =
          eval (w + t • (s • tauUp R b η i)) H' :=
        hev_top H' hH'_top _ _ fun u hu ↦ by simp [hη₀ u hu, mul_assoc]
      have hL_eq2 : eval (fun u ↦ tauUp R b η₀ i u + ((t * s) • tauUp R b η i) u) L' =
          eval (w + t • (s • tauUp R b η i)) L' :=
        hev_top L' hL'_top _ _ fun u hu ↦ by simp [hη₀ u hu, mul_assoc]
      rw [hH_eq1, hL_eq1, hH_eq2, hL_eq2] at hη₀_ev
      exact sub_eq_zero.mp hη₀_ev
  intro v hv w
  have h1 := hle hv 1 w
  rwa [one_smul] at h1

/-- Bridge from `World2S2ZCertEngine.LiftProgValid S_out S_in` into `kerImgClosureAsym S_out S_in`. -/
theorem mem_kerImgClosureAsym_of_liftProg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    {S_out S_in : Finset (Fin 5)}
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S_out S_in G [] prog)
    (U_same : Finset (Fin 15))
    (finalComb : Fin 15 → List (Nat × K)) (scale : Fin 15 → K)
    (hscale : ∀ r ∉ U_same, scale r ≠ 0)
    (hfinal : ∀ r ∉ U_same, ∀ r' : Fin 15,
      ((finalComb r).map fun p ↦ p.2 * ((runLiftProg G prog).getD p.1 0) r').sum =
        if r' = r then scale r else 0)
    (w : Vertex 4 → K) (hw_top : w top4V = 0) (hw_same : ∀ r ∈ U_same, w (v4Low r) = 0) :
    w ∈ kerImgClosureAsym S_out S_in Q b :=
  mem_subspace_of_liftProg hG (kerImgClosureAsym S_out S_in Q b)
    (fun i hi j hj _ hη ↦ kerImgClosureAsym_lift hi hj hη)
    prog hvalid U_same finalComb scale hscale hfinal w hw_top
    (fun u hu ↦ by obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu; exact hw_same r hr)

/-- Every vector in `kerImgClosureAsym S_out S_in Q b` vanishes at `top4V`. -/
theorem kerImgClosureAsym_top_eq_zero {S_out S_in : Finset (Fin 5)}
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {u : Vertex 4 → K} (hu : u ∈ kerImgClosureAsym S_out S_in Q b) :
    u top4V = 0 := by
  have hle : kerImgClosureAsym S_out S_in Q b ≤
      { carrier := {v | v top4V = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} h1 h2 ↦ show a top4V + b top4V = 0 by rw [h1, h2, add_zero]
        smul_mem' := fun c {x} h ↦ show c * x top4V = 0 by rw [h, mul_zero] } := by
    rw [kerImgClosureAsym, iSup_le_iff]
    intro n; induction n with
    | zero => rw [kerImgStepAsym]; exact bot_le
    | succ n ih =>
      rw [kerImgStepAsym]; refine sup_le ih ?_
      refine iSup₂_le fun i _ ↦ iSup₂_le fun j _ ↦ ?_
      rintro _ ⟨η, _, rfl⟩
      exact tauUp_top Q b η i
  exact hle hu

/-- Every vector in `kerImgClosure S Q b` vanishes at `top4V`. -/
theorem kerImgClosure_top_eq_zero {S : Finset (Fin 5)}
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {u : Vertex 4 → K} (hu : u ∈ kerImgClosure S Q b) :
    u top4V = 0 := by
  have hle : kerImgClosure S Q b ≤
      { carrier := {v | v top4V = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} h1 h2 ↦ show a top4V + b top4V = 0 by rw [h1, h2, add_zero]
        smul_mem' := fun c {x} h ↦ show c * x top4V = 0 by rw [h, mul_zero] } := by
    rw [kerImgClosure, iSup_le_iff]
    intro n; induction n with
    | zero => rw [kerImgStep]; exact bot_le
    | succ n ih =>
      rw [kerImgStep]; refine sup_le ih ?_
      refine iSup₂_le fun i _ ↦ iSup₂_le fun j _ ↦ ?_
      rintro _ ⟨η, _, rfl⟩
      exact tauUp_top Q b η i
  exact hle hu

/-- **Finite-Dimensional Duality Criterion (`mem_subspace_of_forall_dual_eq_zero`):**
for any `E : Submodule K (Vertex 4 → K)` supported off `top4V` and any `w : Vertex 4 → K` with
`w top4V = 0`, if every covector `c : Fin 15 → K` vanishing on `E` satisfies
`∑ r : Fin 15, c r * w (v4Low r) = 0`, then `w ∈ E`!
(Eliminates explicit `15 × 15` right-inverses for parametric `(a, g)` families!) -/
theorem mem_subspace_of_forall_dual_eq_zero (E : Submodule K (Vertex 4 → K))
    (hE_top : ∀ u ∈ E, u top4V = 0)
    {w : Vertex 4 → K} (hw_top : w top4V = 0)
    (hdual : ∀ c : Fin 15 → K,
      (∀ u ∈ E, ∑ r : Fin 15, c r * u (v4Low r) = 0) →
      ∑ r : Fin 15, c r * w (v4Low r) = 0) :
    w ∈ E := by
  classical
  by_contra hnot
  have hq_ne : E.mkQ w ≠ 0 := fun h0 ↦ hnot ((Submodule.Quotient.mk_eq_zero E).mp h0)
  let bQ := Module.Basis.ofVectorSpace K ((Vertex 4 → K) ⧸ E)
  have hex : ∃ idx, bQ.repr (E.mkQ w) idx ≠ 0 := by
    by_contra hall; push Not at hall
    apply hq_ne
    exact bQ.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm)
  obtain ⟨idx, hidx⟩ := hex
  let φ : (Vertex 4 → K) →ₗ[K] K := ((Finsupp.lapply idx).comp bQ.repr.toLinearMap).comp E.mkQ
  have hφ_E : ∀ u ∈ E, φ u = 0 := fun u hu ↦ by
    dsimp only [φ]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hu, map_zero]
  have hφ_w : φ w ≠ 0 := hidx
  have hdecomp (u : Vertex 4 → K) (hu : u top4V = 0) :
      u = ∑ r : Fin 15, u (v4Low r) • Pi.single (v4Low r) (1 : K) := by
    funext v
    rw [Finset.sum_apply]
    by_cases hv : v = top4V
    · subst hv; rw [hu]
      symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Pi.smul_apply, Pi.single_eq_of_ne (v4Low_ne_top r).symm, smul_zero]
    · obtain ⟨r₀, rfl⟩ := v4Low_of_ne_top v hv
      symm
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hne
        rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h ↦ hne (v4Low_injective h.symm)), smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
  have hφ_eq (u : Vertex 4 → K) (hu : u top4V = 0) :
      φ u = ∑ r : Fin 15, φ (Pi.single (v4Low r) (1 : K)) * u (v4Low r) := by
    conv_lhs => rw [hdecomp u hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h0 := hdual (fun r ↦ φ (Pi.single (v4Low r) (1 : K))) fun u hu ↦ by
    rw [← hφ_eq u (hE_top u hu)]; exact hφ_E u hu
  rw [← hφ_eq w hw_top] at h0
  exact hφ_w h0

/-- Covector orthogonality on `kerImgClosureAsym`: if `c : Fin 15 → K` vanishes on `E`, then
for any `i ∈ S_out`, `j ∈ S_in` and `η : Fin 26 → K` with `tauMat G j *ᵥ η ∈ E` (specifically
`tauMat G j *ᵥ η = 0`), we have `∑ r, c r * (tauMat G i *ᵥ η) r = 0`! -/
theorem dual_tauMat_of_ker {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    {S_out S_in : Finset (Fin 5)} {c : Fin 15 → K}
    (hc : ∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0)
    {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) {x : Fin 26 → K}
    (hker : tauMat G j *ᵥ x = 0) :
    ∑ r : Fin 15, c r * (tauMat G i *ᵥ x) r = 0 := by
  have hη : tauUp Q b (embedV5 x) j ∈ kerImgClosureAsym S_out S_in Q b := by
    have h0 : tauUp Q b (embedV5 x) j = 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; exact tauUp_top Q b (embedV5 x) j
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        have hr := congrFun (hG (embedV5 x) j) r
        rw [restrictV5_embedV5, hker] at hr
        exact hr
    rw [h0]; exact Submodule.zero_mem _
  have hmem := kerImgClosureAsym_lift hi hj hη
  have hsum := hc _ hmem
  have heq : ∀ r : Fin 15, tauUp Q b (embedV5 x) i (v4Low r) = (tauMat G i *ᵥ x) r := fun r ↦ by
    have hr := congrFun (hG (embedV5 x) i) r
    rwa [restrictV5_embedV5] at hr
  simpa only [heq] using hsum

/-- Symmetric `dual_tauMat_of_mem`: if `c` vanishes on `kerImgClosureAsym S_out S_in Q b`, and
`∀ w, w top4V = 0 → (∀ u ∈ E, ...) → ...`, even better: if `tauUp Q b (embedV5 x) j ∈ E`
(e.g. `embedV4 (tauMat G j *ᵥ x) ∈ E`), then `∑ r, c r * (tauMat G i *ᵥ x) r = 0`! -/
theorem dual_tauMat_of_mem {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    {S_out S_in : Finset (Fin 5)} {c : Fin 15 → K}
    (hc : ∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0)
    {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) {x : Fin 26 → K}
    (hmemj : embedV4 (tauMat G j *ᵥ x) ∈ kerImgClosureAsym S_out S_in Q b) :
    ∑ r : Fin 15, c r * (tauMat G i *ᵥ x) r = 0 := by
  have hη : tauUp Q b (embedV5 x) j = embedV4 (tauMat G j *ᵥ x) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, embedV4_top]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      have hr := congrFun (hG (embedV5 x) j) r
      rw [restrictV5_embedV5] at hr
      rw [embedV4_v4Low]; exact hr
  have hmem := kerImgClosureAsym_lift hi hj (hη.symm ▸ hmemj)
  have hsum := hc _ hmem
  have heq : ∀ r : Fin 15, tauUp Q b (embedV5 x) i (v4Low r) = (tauMat G i *ᵥ x) r := fun r ↦ by
    have hr := congrFun (hG (embedV5 x) i) r
    rwa [restrictV5_embedV5] at hr
  simpa only [heq] using hsum

/-- Key 2-line upgrade for `mem_subspace_of_forall_dual_eq_zero`: if `c` vanishes on `E := kerImgClosureAsym S_out S_in Q b`,
and `c` already vanishes on some known subspace `F ≤ E` (Wait: even better! For ANY `u = embedV4 y` that we
have proved `u ∈ E`, `dual_tauMat_of_mem` lifts it!). Specifically, if for every `c` vanishing on `E` we have
`c^T (tauMat G j *ᵥ x) = 0` (i.e. `embedV4 (tauMat G j *ᵥ x) ∈ E`), then `c^T (tauMat G i *ᵥ x) = 0`!
In fact, this means the subspace `V_dual := {c | ∀ u ∈ E, c · u = 0}` is CLOSED under the exact
adjoint implication: `(∀ c ∈ V_dual, c · (τ_j x) = 0) → (∀ c ∈ V_dual, c · (τ_i x) = 0)`! -/
theorem mem_kerImgClosureAsym_embedV4_lift {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    {S_out S_in : Finset (Fin 5)}
    {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) {x : Fin 26 → K}
    (hmemj : embedV4 (tauMat G j *ᵥ x) ∈ kerImgClosureAsym S_out S_in Q b) :
    embedV4 (tauMat G i *ᵥ x) ∈ kerImgClosureAsym S_out S_in Q b := by
  have heq (m : Fin 5) : tauUp Q b (embedV5 x) m = embedV4 (tauMat G m *ᵥ x) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, embedV4_top]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      have hr := congrFun (hG (embedV5 x) m) r
      rw [restrictV5_embedV5] at hr
      rw [embedV4_v4Low]; exact hr
  rw [← heq i]
  exact kerImgClosureAsym_lift hi hj (heq j ▸ hmemj)

/-- **Ultra-Clean Dual Closure Principle (`forall_dual_tauMat_lift`):**
for `E = kerImgClosureAsym S_out S_in Q b`, let `P : (Fin 15 → K) → Prop` be the property
`∀ c, (∀ u ∈ E, ∑ r, c r * u (v4Low r) = 0) → ...`. In particular, for any `r₀ : Fin 15`,
`(∀ c, c ∈ E^⊥ → c r₀ = 0) ↔ embedV4 (Pi.single r₀ 1) ∈ E`!
So if we prove `c r = 0` for all `r` in the support of `tauMat G j *ᵥ x` (for ALL `c ∈ E^⊥`),
then `embedV4 (tauMat G j *ᵥ x) ∈ E`, and hence `∑ r, c r * (tauMat G i *ᵥ x) r = 0` for ALL `c ∈ E^⊥`! -/
theorem dual_tauMat_of_forall_dual {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    {S_out S_in : Finset (Fin 5)}
    {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) {x : Fin 26 → K}
    (hdual_j : ∀ c : Fin 15 → K,
      (∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0) →
      ∑ r : Fin 15, c r * (tauMat G j *ᵥ x) r = 0) :
    ∀ c : Fin 15 → K,
      (∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0) →
      ∑ r : Fin 15, c r * (tauMat G i *ᵥ x) r = 0 := by
  have hmemj : embedV4 (tauMat G j *ᵥ x) ∈ kerImgClosureAsym S_out S_in Q b :=
    mem_subspace_of_forall_dual_eq_zero (kerImgClosureAsym S_out S_in Q b)
      (fun u hu ↦ kerImgClosureAsym_top_eq_zero hu) (embedV4_top _) fun c hc ↦ by
        simpa only [embedV4_v4Low] using hdual_j c hc
  intro c hc
  exact dual_tauMat_of_mem hG hc hi hj hmemj

/-- Same dual closure principle for symmetric `kerImgClosure S Q b` (since `kerImgClosure S = kerImgClosureAsym S S`). -/
theorem kerImgClosure_eq_asym {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} :
    kerImgClosure S Q b = kerImgClosureAsym S S Q b := by
  have hstep : ∀ n, kerImgStep S Q b n = kerImgStepAsym S S Q b n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [kerImgStep, kerImgStepAsym, ih]
  simp only [kerImgClosure, kerImgClosureAsym, hstep]

/-- Column specialization of `dual_tauMat_of_forall_dual`: if `tauMat G j · col` is orthogonal to
all `c ∈ E^⊥`, then `tauMat G i · col` is also orthogonal to all `c ∈ E^⊥`. -/
theorem dual_tauMat_col_of_forall_dual {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    {S_out S_in : Finset (Fin 5)}
    {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) (col : Fin 26)
    (hdual_j : ∀ c : Fin 15 → K,
      (∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0) →
      ∑ r : Fin 15, c r * tauMat G j r col = 0) :
    ∀ c : Fin 15 → K,
      (∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0) →
      ∑ r : Fin 15, c r * tauMat G i r col = 0 := by
  have hcol (m : Fin 5) (r : Fin 15) :
      (tauMat G m *ᵥ Pi.single col (1 : K)) r = tauMat G m r col := by
    rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]
  have h := dual_tauMat_of_forall_dual hG hi hj (x := Pi.single col (1 : K)) fun c hc ↦ by
    simpa only [hcol j] using hdual_j c hc
  intro c hc
  simpa only [hcol i] using h c hc

/-! ### Section 3: Universal `K₄` Squarefree Theorem on `{1, 2, 3}` Face 0 (Theorem 3a'') -/

theorem lagW3_injective : Function.Injective lagW3 := by decide

/-- Exact polynomial expansion of `tauUpPoly Q b i (v4Low r)` in terms of `tauMat (lowGrad Q b) i`. -/
theorem tauUpPoly_v4Low_eq_sum_tauMat [Infinite K] (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (i : Fin 5) (r : Fin 15) :
    tauUpPoly Q b i (v4Low r) =
      ∑ c : Fin 26, C (tauMat (lowGrad Q b) i r c) * X (v5Init c) := by
  refine MvPolynomial.funext fun η ↦ ?_
  rw [eval_tauUpPoly, map_sum]
  have hhr := congrFun (tauUp_eq_tauMat Q b η i) r
  dsimp only [restrictV4, restrictV5] at hhr
  rw [hhr, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ by simp [restrictV5]

/-- For `r : Fin 11`, `tauUpPoly Q b i (v4Low r)` is the single coordinate `X (v5Init (tauLowCol i r))`. -/
theorem tauUpPoly_v4Low_lt11 [Infinite K] (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (i : Fin 5) (r : Fin 11) :
    tauUpPoly Q b i (v4Low ⟨r.1, by omega⟩) = X (v5Init (tauLowCol i r)) := by
  refine MvPolynomial.funext fun η ↦ ?_
  rw [eval_tauUpPoly, eval_X]
  have hhr := congrFun (tauUp_eq_tauMat Q b η i) ⟨r.1, by omega⟩
  rw [tauMat_mulVec_lt11] at hhr
  exact hhr

/-- For `q : Fin 4`, `tauUpPoly Q b i (lagW3 q)` is the exact lower-face gradient linear form. -/
theorem tauUpPoly_lagW3_eq_sum [Infinite K] (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (i : Fin 5) (q : Fin 4) :
    tauUpPoly Q b i (lagW3 q) =
      ∑ s : Fin 15, C (lowGrad Q b (i.succAbove q) s) * X (v5Init (tauW3Col (i.succAbove q) s)) := by
  refine MvPolynomial.funext fun η ↦ ?_
  rw [eval_tauUpPoly, map_sum, ← v4Low_lagW3 q]
  have hhr := congrFun (tauUp_eq_tauMat Q b η i) ⟨q.1 + 11, by omega⟩
  rw [tauMat_mulVec_w3] at hhr
  dsimp only [restrictV4, restrictV5] at hhr
  rw [hhr]
  refine Finset.sum_congr rfl fun s _ ↦ by simp

/-- View `MvPolynomial (Vertex 5) K` as a univariate polynomial in `X u` over
`MvPolynomial (Vertex 5) K`. -/
def toPolyVar (u : Vertex 5) :
    MvPolynomial (Vertex 5) K →ₐ[K] Polynomial (MvPolynomial (Vertex 5) K) :=
  MvPolynomial.aeval fun v ↦ if v = u then Polynomial.X else Polynomial.C (MvPolynomial.X v)

theorem toPolyVar_C (u : Vertex 5) (a : K) :
    toPolyVar (K := K) u (C a) = Polynomial.C (C a) := by
  simp [toPolyVar, MvPolynomial.algebraMap_eq]

theorem toPolyVar_X_eq (u : Vertex 5) : toPolyVar (K := K) u (X u) = Polynomial.X := by
  simp [toPolyVar]

theorem toPolyVar_X_ne {u v : Vertex 5} (h : v ≠ u) :
    toPolyVar (K := K) u (X v) = Polynomial.C (X v) := by
  simp [toPolyVar, h]

theorem toPolyVar_of_deg0 {u : Vertex 5} {f : MvPolynomial (Vertex 5) K}
    (hf : f.degreeOf u = 0) :
    toPolyVar u f = Polynomial.C f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmu : m u = 0 := Nat.eq_zero_of_le_zero (hf ▸ MvPolynomial.monomial_le_degreeOf u hm)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, toPolyVar_C]
  congr 1
  rw [Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvu : v ≠ u := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hv) hmu
  rw [map_pow, map_pow, toPolyVar_X_ne hvu]

theorem toPolyVar_eval_self (u : Vertex 5) (f : MvPolynomial (Vertex 5) K) :
    (toPolyVar u f).eval (X u) = f := by
  classical
  let ψ : Polynomial (MvPolynomial (Vertex 5) K) →ₐ[K] MvPolynomial (Vertex 5) K :=
    (Polynomial.aeval (R := MvPolynomial (Vertex 5) K) (X u)).restrictScalars K
  have hcomp : ψ.comp (toPolyVar (K := K) u) = AlgHom.id K (MvPolynomial (Vertex 5) K) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toPolyVar, MvPolynomial.aeval_X, ψ]
    by_cases hv : v = u
    · subst hv; simp
    · simp [hv]
  have h := AlgHom.congr_fun hcomp f
  simpa [ψ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h

/-- Splitting any multiaffine `G : MvPolynomial (Vertex 4) K` along a single variable `v`:
`G = killVarBT v G + X v * pderiv v G`. -/
theorem multiAffine_split_var {G : MvPolynomial (Vertex 4) K} (v : Vertex 4)
    (hma : G.degreeOf v ≤ 1) :
    G = killVarBT v G + X v * pderiv v G := by
  classical
  have hcoeff_Xp (m : Vertex 4 →₀ ℕ) :
      (X v * pderiv v G).coeff m = (m v : K) * G.coeff m := by
    by_cases hmv : m v = 0
    · rw [hmv, Nat.cast_zero, zero_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hx
      have hxv : x.1 v = 0 := by
        have h := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) hadd
        simp only [Finsupp.add_apply] at h; omega
      have hne : x.1 ≠ Finsupp.single v 1 := fun h ↦ by
        have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) h
        simp [Finsupp.single_eq_same] at this; omega
      rw [MvPolynomial.coeff_X, ite_eq_right hne.symm, zero_mul]
    · set m' : Vertex 4 →₀ ℕ := m - Finsupp.single v 1
      have hm_eq : m' + Finsupp.single v 1 = m := by
        ext u; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hu : v = u
        · subst hu; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hu]; omega
      rw [← hm_eq, mul_comm, MvPolynomial.coeff_mul_X, MvPolynomial.coeff_pderiv]
      have hmv' : (m' v + 1 : ℕ) = m v := by
        have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) hm_eq
        simpa [Finsupp.add_apply, Finsupp.single_eq_same] using this
      rw [hm_eq, ← hmv', Nat.cast_add, Nat.cast_one, mul_comm]
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_killVarBT, hcoeff_Xp]
  by_cases hm_supp : m ∈ G.support
  · have hle : m v ≤ 1 := (MvPolynomial.monomial_le_degreeOf v hm_supp).trans hma
    by_cases hmv : m v = 0
    · rw [ite_eq_left hmv, hmv, Nat.cast_zero, zero_mul, add_zero]
    · have hm1 : m v = 1 := by omega
      rw [ite_eq_right hmv, hm1, Nat.cast_one, one_mul, zero_add]
  · have h0 : G.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm_supp
    by_cases hmv : m v = 0
    · rw [ite_eq_left hmv, h0, mul_zero, add_zero]
    · rw [ite_eq_right hmv, h0, mul_zero, add_zero]

/-- If `f : MvPolynomial (Vertex 4) K` has `f.degreeOf v ≤ 1` and `pderiv v f = 0`, then `f.degreeOf v = 0`. -/
theorem degreeOf_eq_zero_of_pderiv_eq_zero_of_le_one {f : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (hma : f.degreeOf v ≤ 1) (hp : pderiv v f = 0) :
    f.degreeOf v = 0 := by
  have hsplit := multiAffine_split_var v hma
  rw [hp, mul_zero, add_zero] at hsplit
  rw [hsplit]
  exact degreeOf_killVarBT_self v f

/-- `pderiv u` preserves `degreeOf v ≤ 1` for all `u, v`. -/
theorem degreeOf_pderiv_le_of_le_one {f : MvPolynomial (Vertex 4) K} {u v : Vertex 4}
    (hma : f.degreeOf v ≤ 1) :
    (pderiv u f).degreeOf v ≤ 1 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single u 1) ≠ 0 := fun h0 ↦ hm (by rw [h0, zero_mul])
  have hle := (MvPolynomial.monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)).trans hma
  have hm_le : m v ≤ (m + Finsupp.single u 1 : Vertex 4 →₀ ℕ) v := by
    rw [Finsupp.add_apply]; omega
  exact hm_le.trans hle

/-- `pderiv u` preserves `degreeOf v = 0`. -/
theorem degreeOf_pderiv_eq_zero_of_eq_zero {f : MvPolynomial (Vertex 4) K} {u v : Vertex 4}
    (h0 : f.degreeOf v = 0) :
    (pderiv u f).degreeOf v = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single u 1) ≠ 0 := fun h0 ↦ hm (by rw [h0, zero_mul])
  have hle : (m + Finsupp.single u 1 : Vertex 4 →₀ ℕ) v ≤ 0 := h0 ▸ MvPolynomial.monomial_le_degreeOf v
    (MvPolynomial.mem_support_iff.mpr hne)
  rw [Finsupp.add_apply] at hle; omega

/-- `killVarBT u` preserves `degreeOf v ≤ k`. -/
theorem degreeOf_killVarBT_le {f : MvPolynomial (Vertex 4) K} {u v : Vertex 4} {k : ℕ}
    (hk : f.degreeOf v ≤ k) :
    (killVarBT u f).degreeOf v ≤ k := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, coeff_killVarBT] at hm
  have hne : f.coeff m ≠ 0 := by
    by_cases hmu : m u = 0
    · rwa [ite_eq_left hmu] at hm
    · rw [ite_eq_right hmu] at hm; exact absurd rfl hm
  exact (MvPolynomial.monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)).trans hk

/-- If `F : MvPolynomial (Vertex 4) K` has `F.degreeOf v = 0` for all `v` whose `f v` has
`degreeOf u ≠ 0`, then `(aeval f F).degreeOf u = 0`. -/
theorem degreeOf_aeval_eq_zero_of_forall {f : Vertex 4 → MvPolynomial (Vertex 5) K}
    {F : MvPolynomial (Vertex 4) K} {u : Vertex 5}
    (hf : ∀ v : Vertex 4, F.degreeOf v ≠ 0 → (f v).degreeOf u = 0) :
    (aeval f F).degreeOf u = 0 := by
  classical
  have hpoly : toPolyVar u (aeval f F) = Polynomial.C (aeval f F) := by
    conv_lhs => rw [F.as_sum]
    conv_rhs => rw [F.as_sum]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq, toPolyVar_C]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hv_deg : F.degreeOf v ≠ 0 := by
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := MvPolynomial.monomial_le_degreeOf v hm
      omega
    rw [map_pow, map_pow, map_pow, aeval_X, toPolyVar_of_deg0 (hf v hv_deg)]
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  by_contra hpos
  have hmu_ge : 1 ≤ m u := by omega
  have hcoeff_u : ((toPolyVar u (aeval f F)).coeff (m u)).coeff (m - Finsupp.single u (m u)) =
      (aeval f F).coeff m := by
    have hgen (P : MvPolynomial (Vertex 5) K) (d : ℕ) (n : Vertex 5 →₀ ℕ) (hnu : n u = 0) :
        ((toPolyVar u P).coeff d).coeff n = P.coeff (n + Finsupp.single u d) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (n + Finsupp.single u d)]
      · rw [MvPolynomial.monomial_eq, map_mul, toPolyVar_C]
        have hprod : toPolyVar u ((n + Finsupp.single u d).prod fun v k ↦ (X v : MvPolynomial (Vertex 5) K) ^ k) =
            Polynomial.C (n.prod fun v k ↦ (X v : MvPolynomial (Vertex 5) K) ^ k) * Polynomial.X ^ d := by
          have hsd : (Finsupp.single u d).prod (fun v k ↦ (X v : MvPolynomial (Vertex 5) K) ^ k) = X u ^ d :=
            Finsupp.prod_single_index (pow_zero _)
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            map_mul, hsd, map_pow, toPolyVar_X_eq]
          congr 1
          rw [Finsupp.prod, map_prod, map_prod]
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hvu : v ≠ u := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hv) hnu
          rw [map_pow, map_pow, toPolyVar_X_ne hvu]
        rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
          ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro k hk hne
        rw [MvPolynomial.monomial_eq, map_mul, toPolyVar_C]
        set k' : Vertex 5 →₀ ℕ := k - Finsupp.single u (k u)
        have hk_eq : k' + Finsupp.single u (k u) = k := by
          ext v; simp only [k', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hv : u = v
          · subst hv; rw [ite_eq_left rfl]; omega
          · rw [ite_eq_right hv]; omega
        have hk'u : k' u = 0 := by
          simp [k', Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hprod : toPolyVar u (k.prod fun v e ↦ (X v : MvPolynomial (Vertex 5) K) ^ e) =
            Polynomial.C (k'.prod fun v e ↦ (X v : MvPolynomial (Vertex 5) K) ^ e) * Polynomial.X ^ (k u) := by
          conv_lhs => rw [← hk_eq]
          have hsk : (Finsupp.single u (k u)).prod (fun v e ↦ (X v : MvPolynomial (Vertex 5) K) ^ e) = X u ^ (k u) :=
            Finsupp.prod_single_index (pow_zero _)
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            map_mul, hsk, map_pow, toPolyVar_X_eq]
          congr 1
          rw [Finsupp.prod, map_prod, map_prod]
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hvu : v ≠ u := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hv) hk'u
          rw [map_pow, map_pow, toPolyVar_X_ne hvu]
        rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases hku : d = k u
        · rw [ite_eq_left hku, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
          have hkne : k' ≠ n := fun h ↦ hne (by rw [← hk_eq, h, hku])
          rw [ite_eq_right hkne]
        · rw [ite_eq_right hku, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · intro hnot
        have h0 : P.coeff (n + Finsupp.single u d) = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, MvPolynomial.monomial_eq, map_zero, zero_mul, map_zero, Polynomial.coeff_zero,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hnu : (m - Finsupp.single u (m u)) u = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hm_eq : (m - Finsupp.single u (m u)) + Finsupp.single u (m u) = m := by
      ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hv : u = v
      · subst hv; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hv]; omega
    rw [hgen (aeval f F) (m u) (m - Finsupp.single u (m u)) hnu, hm_eq]
  rw [hpoly, Polynomial.coeff_C, ite_eq_right (by omega : m u ≠ 0),
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_u
  exact (MvPolynomial.mem_support_iff.mp hm) hcoeff_u.symm

/-- **Private-Edge Second-Derivative Lemma (`aeval_pderiv2_eq_zero_of_private_edge`):**
if `f : Vertex 4 → MvPolynomial (Vertex 5) K` has a private edge `(w, u)` shared ONLY by
`(w, lagW3 p, lagW3 q)` (`p ≠ q`, `w ≠ top4V, lagW3 p, lagW3 q`) with `f w = X u`,
`f (lagW3 p) = C A_p * X u + R_p`, `f (lagW3 q) = C A_q * X u + R_q` (`A_p ≠ 0`, `A_q ≠ 0`,
`R_p, R_q` and all other `f v` free of `u`), then for ANY multiaffine `G` free of `top4V`:
`aeval f G = 0 ∧ aeval f (pderiv (lagW3 p) G) = 0 ∧ aeval f (pderiv (lagW3 q) G) = 0`
implies `aeval f (pderiv (lagW3 p) (pderiv (lagW3 q) G)) = 0`! -/
theorem aeval_pderiv2_eq_zero_of_private_edge
    {f : Vertex 4 → MvPolynomial (Vertex 5) K}
    {p q : Fin 4} (hpq : p ≠ q)
    {w : Vertex 4} (_hw_top : w ≠ top4V) (_hw_p : w ≠ lagW3 p) (_hw_q : w ≠ lagW3 q)
    {u : Vertex 5} {A_p A_q : K} (hAp : A_p ≠ 0) (hAq : A_q ≠ 0)
    {R_p R_q : MvPolynomial (Vertex 5) K}
    (hRp_deg : R_p.degreeOf u = 0) (hRq_deg : R_q.degreeOf u = 0)
    (hfw : f w = X u)
    (hfp : f (lagW3 p) = C A_p * X u + R_p)
    (hfq : f (lagW3 q) = C A_q * X u + R_q)
    (hf_other : ∀ v : Vertex 4, v ≠ top4V → v ≠ w → v ≠ lagW3 p → v ≠ lagW3 q →
      (f v).degreeOf u = 0)
    {G : MvPolynomial (Vertex 4) K}
    (hG_ma : ∀ v : Vertex 4, G.degreeOf v ≤ 1)
    (hG_top : G.degreeOf top4V = 0)
    (hG0 : aeval f G = 0)
    (hGp0 : aeval f (pderiv (lagW3 p) G) = 0)
    (hGq0 : aeval f (pderiv (lagW3 q) G) = 0) :
    aeval f (pderiv (lagW3 p) (pderiv (lagW3 q) G)) = 0 := by
  -- Decompose `G` along `(lagW3 p, lagW3 q, w)` using multiaffinity!
  set xp := lagW3 p
  set xq := lagW3 q
  have hxp_ne_xq : xp ≠ xq := fun h ↦ hpq (lagW3_injective h)
  -- `G = P₀ + X xp * P₁ + X xq * P₂ + X xp * X xq * P₁₂`
  set P12 := pderiv xp (pderiv xq G)
  set P2  := killVarBT xp (pderiv xq G)
  set P1  := killVarBT xq (pderiv xp G)
  set P0  := killVarBT xp (killVarBT xq G)
  -- Further decompose each `P_S = A_S + X w * B_S`
  set A12 := killVarBT w P12; set B12 := pderiv w P12
  set A2  := killVarBT w P2;  set B2  := pderiv w P2
  set A1  := killVarBT w P1;  set B1  := pderiv w P1
  set A0  := killVarBT w P0;  set B0  := pderiv w P0
  have hP12_ma : ∀ v, P12.degreeOf v ≤ 1 := fun v ↦
    degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one (hG_ma v))
  have hP2_ma : ∀ v, P2.degreeOf v ≤ 1 := fun v ↦
    degreeOf_killVarBT_le (degreeOf_pderiv_le_of_le_one (hG_ma v))
  have hP1_ma : ∀ v, P1.degreeOf v ≤ 1 := fun v ↦
    degreeOf_killVarBT_le (degreeOf_pderiv_le_of_le_one (hG_ma v))
  have hP0_ma : ∀ v, P0.degreeOf v ≤ 1 := fun v ↦
    degreeOf_killVarBT_le (degreeOf_killVarBT_le (hG_ma v))
  have hP12_eq : P12 = A12 + X w * B12 := multiAffine_split_var w (hP12_ma w)
  have hP2_eq  : P2  = A2  + X w * B2  := multiAffine_split_var w (hP2_ma w)
  have hP1_eq  : P1  = A1  + X w * B1  := multiAffine_split_var w (hP1_ma w)
  have hP0_eq  : P0  = A0  + X w * B0  := multiAffine_split_var w (hP0_ma w)
  have hpq_split : pderiv xq G = P2 + X xp * P12 :=
    multiAffine_split_var xp (degreeOf_pderiv_le_of_le_one (hG_ma xp))
  have hqp_split : pderiv xp G = P1 + X xq * P12 := by
    have h := multiAffine_split_var (G := pderiv xp G) xq (degreeOf_pderiv_le_of_le_one (hG_ma xq))
    rwa [pderiv_comm_s1b xq xp G] at h
  have hG_split : G = P0 + X xp * P1 + X xq * P2 + X xp * X xq * P12 := by
    have h1 := multiAffine_split_var xq (hG_ma xq)
    have h2 := multiAffine_split_var xp (degreeOf_killVarBT_le (hG_ma xp) (u := xq))
    have hpk : pderiv xp (killVarBT xq G) = P1 := by
      ext m
      rw [MvPolynomial.coeff_pderiv, coeff_killVarBT, coeff_killVarBT, MvPolynomial.coeff_pderiv]
      have hmv : (m + Finsupp.single xp 1 : Vertex 4 →₀ ℕ) xq = m xq := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxp_ne_xq.symm, add_zero]
      rw [hmv]
      by_cases hmx : m xq = 0
      · rw [ite_eq_left hmx, ite_eq_left hmx]
      · rw [ite_eq_right hmx, ite_eq_right hmx, zero_mul]
    rw [hpk] at h2
    rw [h1, h2, hpq_split]; ring
  -- Every `A_S, B_S` has `degreeOf = 0` at `top4V, w, xp, xq`, so `aeval f _` has `degreeOf u = 0`!
  have hdeg0_aeval (F : MvPolynomial (Vertex 4) K)
      (ht : F.degreeOf top4V = 0) (hw0 : F.degreeOf w = 0)
      (hp0 : F.degreeOf xp = 0) (hq0 : F.degreeOf xq = 0) :
      (aeval f F).degreeOf u = 0 :=
    degreeOf_aeval_eq_zero_of_forall fun v hv ↦
      hf_other v (fun h ↦ hv (h ▸ ht)) (fun h ↦ hv (h ▸ hw0))
        (fun h ↦ hv (h ▸ hp0)) (fun h ↦ hv (h ▸ hq0))
  have hdp_zero (F : MvPolynomial (Vertex 4) K) (v : Vertex 4) (h : F.degreeOf v ≤ 1) :
      (pderiv v F).degreeOf v = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hne : F.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hm (by rw [h0, zero_mul])
    have hle := (MvPolynomial.monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)).trans h
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hP12_t : P12.degreeOf top4V = 0 :=
    degreeOf_pderiv_eq_zero_of_eq_zero (degreeOf_pderiv_eq_zero_of_eq_zero hG_top)
  have hP12_p : P12.degreeOf xp = 0 := hdp_zero _ xp (degreeOf_pderiv_le_of_le_one (hG_ma xp))
  have hP12_q : P12.degreeOf xq = 0 :=
    degreeOf_pderiv_eq_zero_of_eq_zero (hdp_zero G xq (hG_ma xq))
  have hP2_t : P2.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq (degreeOf_pderiv_eq_zero_of_eq_zero hG_top)))
  have hP2_p : P2.degreeOf xp = 0 := degreeOf_killVarBT_self xp _
  have hP2_q : P2.degreeOf xq = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq (hdp_zero G xq (hG_ma xq))))
  have hP1_t : P1.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq (degreeOf_pderiv_eq_zero_of_eq_zero hG_top)))
  have hP1_p : P1.degreeOf xp = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq (hdp_zero G xp (hG_ma xp))))
  have hP1_q : P1.degreeOf xq = 0 := degreeOf_killVarBT_self xq _
  have hP0_t : P0.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (degreeOf_killVarBT_le (Nat.le_of_eq hG_top)))
  have hP0_p : P0.degreeOf xp = 0 := degreeOf_killVarBT_self xp _
  have hP0_q : P0.degreeOf xq = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq (degreeOf_killVarBT_self xq G)))
  -- Apply `toPolyVar u` to `aeval f` of each `A_S, B_S`!
  have hC_A12 := toPolyVar_of_deg0 (hdeg0_aeval A12
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP12_t)))
    (degreeOf_killVarBT_self w P12)
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP12_p)))
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP12_q))))
  have hC_B12 := toPolyVar_of_deg0 (hdeg0_aeval B12
    (degreeOf_pderiv_eq_zero_of_eq_zero hP12_t) (hdp_zero P12 w (hP12_ma w))
    (degreeOf_pderiv_eq_zero_of_eq_zero hP12_p) (degreeOf_pderiv_eq_zero_of_eq_zero hP12_q))
  have hC_A2 := toPolyVar_of_deg0 (hdeg0_aeval A2
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP2_t)))
    (degreeOf_killVarBT_self w P2)
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP2_p)))
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP2_q))))
  have hC_B2 := toPolyVar_of_deg0 (hdeg0_aeval B2
    (degreeOf_pderiv_eq_zero_of_eq_zero hP2_t) (hdp_zero P2 w (hP2_ma w))
    (degreeOf_pderiv_eq_zero_of_eq_zero hP2_p) (degreeOf_pderiv_eq_zero_of_eq_zero hP2_q))
  have hC_A1 := toPolyVar_of_deg0 (hdeg0_aeval A1
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP1_t)))
    (degreeOf_killVarBT_self w P1)
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP1_p)))
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP1_q))))
  have hC_B1 := toPolyVar_of_deg0 (hdeg0_aeval B1
    (degreeOf_pderiv_eq_zero_of_eq_zero hP1_t) (hdp_zero P1 w (hP1_ma w))
    (degreeOf_pderiv_eq_zero_of_eq_zero hP1_p) (degreeOf_pderiv_eq_zero_of_eq_zero hP1_q))
  have hC_A0 := toPolyVar_of_deg0 (hdeg0_aeval A0
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP0_t)))
    (degreeOf_killVarBT_self w P0)
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP0_p)))
    (Nat.eq_zero_of_le_zero (degreeOf_killVarBT_le (Nat.le_of_eq hP0_q))))
  have hC_B0 := toPolyVar_of_deg0 (hdeg0_aeval B0
    (degreeOf_pderiv_eq_zero_of_eq_zero hP0_t) (hdp_zero P0 w (hP0_ma w))
    (degreeOf_pderiv_eq_zero_of_eq_zero hP0_p) (degreeOf_pderiv_eq_zero_of_eq_zero hP0_q))
  have hC_Rp := toPolyVar_of_deg0 hRp_deg
  have hC_Rq := toPolyVar_of_deg0 hRq_deg
  have hT_w : toPolyVar u (f w) = Polynomial.X := by rw [hfw, toPolyVar_X_eq]
  have hT_p : toPolyVar u (f xp) = Polynomial.C (C A_p) * Polynomial.X + Polynomial.C R_p := by
    rw [hfp, map_add, map_mul, toPolyVar_C, toPolyVar_X_eq, hC_Rp]
  have hT_q : toPolyVar u (f xq) = Polynomial.C (C A_q) * Polynomial.X + Polynomial.C R_q := by
    rw [hfq, map_add, map_mul, toPolyVar_C, toPolyVar_X_eq, hC_Rq]
  -- Extract coefficients of `toPolyVar u (aeval f G) = 0`, `toPolyVar u (aeval f (pderiv xp G)) = 0`,
  -- and `toPolyVar u (aeval f (pderiv xq G)) = 0`!
  have hEqG : toPolyVar u (aeval f G) = 0 := by rw [hG0, map_zero]
  have hEqGp : toPolyVar u (aeval f (pderiv xp G)) = 0 := by rw [hGp0, map_zero]
  have hEqGq : toPolyVar u (aeval f (pderiv xq G)) = 0 := by rw [hGq0, map_zero]
  rw [hG_split, hP0_eq, hP1_eq, hP2_eq, hP12_eq] at hEqG
  simp only [map_add, map_mul, aeval_X, hC_A0, hC_B0, hC_A1, hC_B1, hC_A2, hC_B2, hC_A12, hC_B12,
    hT_w, hT_p, hT_q] at hEqG
  rw [hqp_split, hP1_eq, hP12_eq] at hEqGp
  simp only [map_add, map_mul, aeval_X, hC_A1, hC_B1, hC_A12, hC_B12, hT_w, hT_q] at hEqGp
  rw [hpq_split, hP2_eq, hP12_eq] at hEqGq
  simp only [map_add, map_mul, aeval_X, hC_A2, hC_B2, hC_A12, hC_B12, hT_w, hT_p] at hEqGq
  have hnorm_G :
      Polynomial.C (aeval f A0) + Polynomial.X * Polynomial.C (aeval f B0) +
      (Polynomial.C (C A_p) * Polynomial.X + Polynomial.C R_p) *
        (Polynomial.C (aeval f A1) + Polynomial.X * Polynomial.C (aeval f B1)) +
      (Polynomial.C (C A_q) * Polynomial.X + Polynomial.C R_q) *
        (Polynomial.C (aeval f A2) + Polynomial.X * Polynomial.C (aeval f B2)) +
      (Polynomial.C (C A_p) * Polynomial.X + Polynomial.C R_p) *
        (Polynomial.C (C A_q) * Polynomial.X + Polynomial.C R_q) *
        (Polynomial.C (aeval f A12) + Polynomial.X * Polynomial.C (aeval f B12)) =
      Polynomial.C (aeval f A0 + R_p * aeval f A1 + R_q * aeval f A2 + R_p * R_q * aeval f A12) +
      Polynomial.C (aeval f B0 + C A_p * aeval f A1 + R_p * aeval f B1 + C A_q * aeval f A2 +
        R_q * aeval f B2 + (C A_p * R_q + C A_q * R_p) * aeval f A12 + R_p * R_q * aeval f B12) *
          Polynomial.X +
      Polynomial.C (C A_p * aeval f B1 + C A_q * aeval f B2 + C A_p * C A_q * aeval f A12 +
        (C A_p * R_q + C A_q * R_p) * aeval f B12) * Polynomial.X ^ 2 +
      Polynomial.C (C A_p * C A_q * aeval f B12) * Polynomial.X ^ 3 := by
    simp only [map_add, map_mul]; ring
  rw [hnorm_G] at hEqG
  -- Coefficient 3 of `hEqG` gives `C A_p * C A_q * aeval f B12 = 0`!
  have hc3 : C A_p * C A_q * aeval f B12 = 0 := by
    have h3 := congrArg (fun P : Polynomial (MvPolynomial (Vertex 5) K) ↦ P.coeff 3) hEqG
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h3
    simpa using h3
  have hB12 : aeval f B12 = 0 := by
    have hApq : C (A_p * A_q) ≠ (0 : MvPolynomial (Vertex 5) K) := by
      rw [map_ne_zero]; exact mul_ne_zero hAp hAq
    rw [← map_mul] at hc3
    exact (mul_eq_zero.mp hc3).resolve_left hApq
  -- Now extract coeff 2 of `hEqG`, coeff 1 of `hEqGp`, coeff 1 of `hEqGq`!
  have hc2 : C A_p * aeval f B1 + C A_q * aeval f B2 + C A_p * C A_q * aeval f A12 = 0 := by
    have h2 := congrArg (fun P : Polynomial (MvPolynomial (Vertex 5) K) ↦ P.coeff 2) hEqG
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, hB12, mul_zero, add_zero] at h2
    simpa using h2
  have hc1p : aeval f B1 + C A_q * aeval f A12 = 0 := by
    have hnorm :
        Polynomial.C (aeval f A1) + Polynomial.X * Polynomial.C (aeval f B1) +
        (Polynomial.C (C A_q) * Polynomial.X + Polynomial.C R_q) *
          (Polynomial.C (aeval f A12) + Polynomial.X * Polynomial.C (aeval f B12)) =
        Polynomial.C (aeval f A1 + R_q * aeval f A12) +
        Polynomial.C (aeval f B1 + C A_q * aeval f A12 + R_q * aeval f B12) * Polynomial.X +
        Polynomial.C (C A_q * aeval f B12) * Polynomial.X ^ 2 := by
      simp only [map_add, map_mul]; ring
    rw [hnorm] at hEqGp
    have h1 := congrArg (fun P : Polynomial (MvPolynomial (Vertex 5) K) ↦ P.coeff 1) hEqGp
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, hB12, mul_zero, add_zero] at h1
    simpa using h1
  have hc1q : aeval f B2 + C A_p * aeval f A12 = 0 := by
    have hnorm :
        Polynomial.C (aeval f A2) + Polynomial.X * Polynomial.C (aeval f B2) +
        (Polynomial.C (C A_p) * Polynomial.X + Polynomial.C R_p) *
          (Polynomial.C (aeval f A12) + Polynomial.X * Polynomial.C (aeval f B12)) =
        Polynomial.C (aeval f A2 + R_p * aeval f A12) +
        Polynomial.C (aeval f B2 + C A_p * aeval f A12 + R_p * aeval f B12) * Polynomial.X +
        Polynomial.C (C A_p * aeval f B12) * Polynomial.X ^ 2 := by
      simp only [map_add, map_mul]; ring
    rw [hnorm] at hEqGq
    have h1 := congrArg (fun P : Polynomial (MvPolynomial (Vertex 5) K) ↦ P.coeff 1) hEqGq
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, hB12, mul_zero, add_zero] at h1
    simpa using h1
  have hA12_mul : C (A_p * A_q) * aeval f A12 = 0 := by
    rw [map_mul]
    linear_combination C A_p * hc1p + C A_q * hc1q - hc2
  have hA12 : aeval f A12 = 0 :=
    (mul_eq_zero.mp hA12_mul).resolve_left
      (show C (A_p * A_q) ≠ (0 : MvPolynomial (Vertex 5) K) by
        rw [map_ne_zero]; exact mul_ne_zero hAp hAq)
  change aeval f P12 = 0
  rw [hP12_eq, map_add, map_mul, hA12, hB12, mul_zero, add_zero]

/-- Decidable `K₄` private-edge incidence table for Face 0 (`i = 0`): for each pair `p < q`
in `Fin 4`, returns `(r_edge : Fin 11, s_p : Fin 15, s_q : Fin 15)` such that
`tauLowCol 0 r_edge = tauW3Col (p.succ) s_p = tauW3Col (q.succ) s_q` and `s_p, s_q ∈ {12, 13, 14}`! -/
private def face0Edge : Fin 4 → Fin 4 → Fin 11 × Fin 15 × Fin 15
  | 0, 1 => (5,  12, 12)
  | 0, 2 => (6,  13, 12)
  | 0, 3 => (7,  14, 12)
  | 1, 2 => (8,  13, 13)
  | 1, 3 => (9,  14, 13)
  | 2, 3 => (10, 14, 14)
  | _, _ => (5,  12, 12)

private theorem face0Edge_hits : ∀ p q : Fin 4, p < q →
    let e := face0Edge p q
    tauW3Col ((0 : Fin 5).succAbove p) e.2.1 = tauLowCol 0 e.1 ∧
    tauW3Col ((0 : Fin 5).succAbove q) e.2.2 = tauLowCol 0 e.1 ∧
    12 ≤ e.2.1.1 ∧ 12 ≤ e.2.2.1 := by decide

private theorem face0Edge_private : ∀ p q : Fin 4, p < q →
    let e := face0Edge p q
    (∀ r : Fin 11, r ≠ e.1 → tauLowCol 0 r ≠ tauLowCol 0 e.1) ∧
    (∀ t : Fin 4, t ≠ p → t ≠ q → ∀ s : Fin 15,
      tauW3Col ((0 : Fin 5).succAbove t) s ≠ tauLowCol 0 e.1) := by decide

/-- If `F : MvPolynomial (Vertex 4) K` is free of `top4V` and all 4 `lagW3 q`, and
`aeval (tauUpPoly Q b 0) F = 0`, then `F = 0`! -/
theorem eq_zero_of_aeval_face0_free_w3 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {F : MvPolynomial (Vertex 4) K}
    (hF_top : F.degreeOf top4V = 0)
    (hF_w3 : ∀ q : Fin 4, F.degreeOf (lagW3 q) = 0)
    (h0 : aeval (tauUpPoly Q b 0) F = 0) :
    F = 0 := by
  let ψ : MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    MvPolynomial.aeval (fun u : Vertex 5 ↦ MvPolynomial.X (Fin.removeNth 0 u))
  have hψ_eq : ψ (aeval (tauUpPoly Q b 0) F) = F := by
    conv_lhs => rw [F.as_sum]
    conv_rhs => rw [F.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    have hψC : ψ (C (F.coeff m)) = C (F.coeff m) := by simp [ψ, MvPolynomial.algebraMap_eq]
    rw [hψC]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hv_deg : F.degreeOf v ≠ 0 := by
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := MvPolynomial.monomial_le_degreeOf v hm
      omega
    have hv_top : v ≠ top4V := fun h ↦ hv_deg (h ▸ hF_top)
    obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv_top
    have hr_lt : r.1 < 11 := by
      by_contra hge
      let q : Fin 4 := ⟨r.1 - 11, by omega⟩
      have hr_eq : r = ⟨q.1 + 11, by omega⟩ := Fin.ext (by dsimp only [q]; omega)
      rw [hr_eq, v4Low_lagW3 q] at hv_deg
      exact hv_deg (hF_w3 q)
    let r' : Fin 11 := ⟨r.1, hr_lt⟩
    have hr_eq : v4Low r = v4Low ⟨r'.1, by omega⟩ := rfl
    rw [map_pow, map_pow, aeval_X, hr_eq, tauUpPoly_v4Low_lt11, v5Init_tauLowCol]
    simp only [ψ, aeval_X, Fin.removeNth_insertNth]
  rw [← hψ_eq, h0, map_zero]

/-- **Theorem 3a'' (`eq_zero_of_I0_W3_ord2_123`):**
For ANY `Q, b` whose lower-face gradients on faces `m ∈ {1, 2, 3, 4}` have `g₁, g₂, g₃ ≠ 0`
(i.e. `lowGrad Q b m s ≠ 0` for all `m ∈ {1, 2, 3, 4}` and `s ∈ {12, 13, 14}` — holds for
ARBITRARY `a : Fin 6 → K`, ARBITRARY `c : Fin 4 → K`, ARBITRARY `g₀ : K` including `g₀ = 0`!),
the order-2 `W₃`-annihilation ideal `I₀^{(W₃, 2)}` on Face 0 is **identically `{0}`** in ALL
degrees `d = 0..15`! -/
theorem eq_zero_of_I0_W3_ord2_123 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (hg123 : ∀ (q : Fin 4) (s : Fin 15), 12 ≤ s.1 → lowGrad Q b ((0 : Fin 5).succAbove q) s ≠ 0)
    {G : MvPolynomial (Vertex 4) K}
    (hG_ma : ∀ v : Vertex 4, G.degreeOf v ≤ 1)
    (hG_top : G.degreeOf top4V = 0)
    (hG0 : aeval (tauUpPoly Q b 0) G = 0)
    (hGp0 : ∀ q : Fin 4, aeval (tauUpPoly Q b 0) (pderiv (lagW3 q) G) = 0) :
    G = 0 := by
  -- Step 1: Private-edge step for ANY multiaffine `H` free of `top4V` and any `p ≠ q`!
  have hstep : ∀ (H : MvPolynomial (Vertex 4) K),
      (∀ v, H.degreeOf v ≤ 1) → H.degreeOf top4V = 0 →
      ∀ (p q : Fin 4), p ≠ q →
      aeval (tauUpPoly Q b 0) H = 0 →
      aeval (tauUpPoly Q b 0) (pderiv (lagW3 p) H) = 0 →
      aeval (tauUpPoly Q b 0) (pderiv (lagW3 q) H) = 0 →
      aeval (tauUpPoly Q b 0) (pderiv (lagW3 p) (pderiv (lagW3 q) H)) = 0 := by
    intro H hH_ma hH_top p q hpq hH0 hHp hHq
    suffices hlt : ∀ (p q : Fin 4), p < q →
        aeval (tauUpPoly Q b 0) (pderiv (lagW3 p) H) = 0 →
        aeval (tauUpPoly Q b 0) (pderiv (lagW3 q) H) = 0 →
        aeval (tauUpPoly Q b 0) (pderiv (lagW3 p) (pderiv (lagW3 q) H)) = 0 by
      rcases lt_or_gt_of_ne hpq with h | h
      · exact hlt p q h hHp hHq
      · rw [pderiv_comm_s1b]; exact hlt q p h hHq hHp
    intro p q hpq hHp hHq
    let e := face0Edge p q
    obtain ⟨hit_p, hit_q, hsp12, hsq12⟩ := face0Edge_hits p q hpq
    obtain ⟨hpriv_low, hpriv_w3⟩ := face0Edge_private p q hpq
    set w : Vertex 4 := v4Low ⟨e.1.1, by omega⟩
    set u : Vertex 5 := v5Init (tauLowCol 0 e.1)
    set A_p : K := lowGrad Q b ((0 : Fin 5).succAbove p) e.2.1
    set A_q : K := lowGrad Q b ((0 : Fin 5).succAbove q) e.2.2
    have hAp : A_p ≠ 0 := hg123 p e.2.1 hsp12
    have hAq : A_q ≠ 0 := hg123 q e.2.2 hsq12
    have hw_top : w ≠ top4V := v4Low_ne_top _
    have hw_p : w ≠ lagW3 p := by
      intro h; rw [← v4Low_lagW3 p] at h
      have h1 := congrArg Fin.val (v4Low_injective h); dsimp at h1; omega
    have hw_q : w ≠ lagW3 q := by
      intro h; rw [← v4Low_lagW3 q] at h
      have h1 := congrArg Fin.val (v4Low_injective h); dsimp at h1; omega
    let mkR (t : Fin 4) (s₀ : Fin 15) : MvPolynomial (Vertex 5) K :=
      ∑ s ∈ Finset.univ.erase s₀,
        C (lowGrad Q b ((0 : Fin 5).succAbove t) s) * X (v5Init (tauW3Col ((0 : Fin 5).succAbove t) s))
    have hR_eq (t : Fin 4) (s₀ : Fin 15) (hhit : tauW3Col ((0 : Fin 5).succAbove t) s₀ = tauLowCol 0 e.1) :
        tauUpPoly Q b 0 (lagW3 t) =
          C (lowGrad Q b ((0 : Fin 5).succAbove t) s₀) * X u + mkR t s₀ := by
      rw [tauUpPoly_lagW3_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), hhit]
    have hR_deg (t : Fin 4) (s₀ : Fin 15) (hhit : tauW3Col ((0 : Fin 5).succAbove t) s₀ = tauLowCol 0 e.1) :
        (mkR t s₀).degreeOf u = 0 := by
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le u _ _).trans (Finset.sup_le fun s hs ↦ ?_))
      have hs_ne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
      have hcol_ne : tauW3Col ((0 : Fin 5).succAbove t) s ≠ tauLowCol 0 e.1 := fun h ↦
        hs_ne (tauW3Col_injective _ (h.trans hhit.symm))
      have hv_ne : v5Init (tauW3Col ((0 : Fin 5).succAbove t) s) ≠ u := fun h ↦
        hcol_ne (v5Init_injective h)
      refine (MvPolynomial.degreeOf_mul_le u _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X, ite_eq_right hv_ne.symm]
    have hfw : tauUpPoly Q b 0 w = X u := tauUpPoly_v4Low_lt11 Q b 0 e.1
    have hf_other : ∀ v : Vertex 4, v ≠ top4V → v ≠ w → v ≠ lagW3 p → v ≠ lagW3 q →
        (tauUpPoly Q b 0 v).degreeOf u = 0 := by
      intro v hv_top hv_w hv_p hv_q
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv_top
      by_cases hr : r.1 < 11
      · let r' : Fin 11 := ⟨r.1, hr⟩
        have hr_ne : r' ≠ e.1 := fun h ↦
          hv_w (congrArg v4Low (Fin.ext (show r.1 = e.1.1 from congrArg Fin.val h)))
        have hcol_ne : tauLowCol 0 r' ≠ tauLowCol 0 e.1 := hpriv_low r' hr_ne
        have hv_ne : v5Init (tauLowCol 0 r') ≠ u := fun h ↦ hcol_ne (v5Init_injective h)
        change (tauUpPoly Q b 0 (v4Low ⟨r'.1, by omega⟩)).degreeOf u = 0
        rw [tauUpPoly_v4Low_lt11, MvPolynomial.degreeOf_X, ite_eq_right hv_ne.symm]
      · let t : Fin 4 := ⟨r.1 - 11, by omega⟩
        have hr_eq : v4Low r = lagW3 t := by
          rw [← v4Low_lagW3 t]; congr 1; exact Fin.ext (by dsimp only [t]; omega)
        have ht_p : t ≠ p := fun h ↦ hv_p (by rw [hr_eq, h])
        have ht_q : t ≠ q := fun h ↦ hv_q (by rw [hr_eq, h])
        rw [hr_eq, tauUpPoly_lagW3_eq_sum]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le u _ _).trans (Finset.sup_le fun s _ ↦ ?_))
        have hcol_ne : tauW3Col ((0 : Fin 5).succAbove t) s ≠ tauLowCol 0 e.1 := hpriv_w3 t ht_p ht_q s
        have hv_ne : v5Init (tauW3Col ((0 : Fin 5).succAbove t) s) ≠ u := fun h ↦
          hcol_ne (v5Init_injective h)
        refine (MvPolynomial.degreeOf_mul_le u _ _).trans ?_
        rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X, ite_eq_right hv_ne.symm]
    exact aeval_pderiv2_eq_zero_of_private_edge (ne_of_lt hpq) hw_top hw_p hw_q hAp hAq
      (hR_deg p e.2.1 hit_p) (hR_deg q e.2.2 hit_q) hfw
      (hR_eq p e.2.1 hit_p) (hR_eq q e.2.2 hit_q) hf_other hH_ma hH_top hH0 hHp hHq
  -- Step 2: Descend to Levels 2, 3, 4!
  have hL2 : ∀ p q : Fin 4, p ≠ q →
      aeval (tauUpPoly Q b 0) (pderiv (lagW3 p) (pderiv (lagW3 q) G)) = 0 :=
    fun p q hpq ↦ hstep G hG_ma hG_top p q hpq hG0 (hGp0 p) (hGp0 q)
  have hL3 : ∀ p q r : Fin 4, p ≠ q → p ≠ r → q ≠ r →
      aeval (tauUpPoly Q b 0) (pderiv (lagW3 p) (pderiv (lagW3 q) (pderiv (lagW3 r) G))) = 0 :=
    fun p q r hpq hpr hqr ↦
      hstep (pderiv (lagW3 r) G) (fun v ↦ degreeOf_pderiv_le_of_le_one (hG_ma v))
        (degreeOf_pderiv_eq_zero_of_eq_zero hG_top) p q hpq (hGp0 r) (hL2 p r hpr) (hL2 q r hqr)
  have hL4_ae : aeval (tauUpPoly Q b 0)
      (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv (lagW3 3) G)))) = 0 :=
    hstep (pderiv (lagW3 2) (pderiv (lagW3 3) G))
      (fun v ↦ degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one (hG_ma v)))
      (degreeOf_pderiv_eq_zero_of_eq_zero (degreeOf_pderiv_eq_zero_of_eq_zero hG_top))
      0 1 (by decide) (hL2 2 3 (by decide)) (hL3 0 2 3 (by decide) (by decide) (by decide))
      (hL3 1 2 3 (by decide) (by decide) (by decide))
  -- Helper: `pderiv v (pderiv v H) = 0` for multiaffine `H`!
  have hpderiv_self (H : MvPolynomial (Vertex 4) K) (v : Vertex 4) (hH : H.degreeOf v ≤ 1) :
      pderiv v (pderiv v H) = 0 := by
    have h0 : (pderiv v H).degreeOf v = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hne : H.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hm (by rw [h0, zero_mul])
      have hle := (MvPolynomial.monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)).trans hH
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    exact pderiv_eq_zero_of_degreeOf_eq_zero h0
  -- Helper: if `H` is multiaffine, free of `top4V`, `aeval H = 0`, and `∀ q, pderiv (lagW3 q) H = 0`, then `H = 0`!
  have hascend (H : MvPolynomial (Vertex 4) K) (hH_ma : ∀ v, H.degreeOf v ≤ 1)
      (hH_top : H.degreeOf top4V = 0) (hH0 : aeval (tauUpPoly Q b 0) H = 0)
      (hHd : ∀ q : Fin 4, pderiv (lagW3 q) H = 0) : H = 0 :=
    eq_zero_of_aeval_face0_free_w3 hH_top
      (fun q ↦ degreeOf_eq_zero_of_pderiv_eq_zero_of_le_one (hH_ma _) (hHd q)) hH0
  -- Step 3: Ascend Level 4 → Level 3 → Level 2 → Level 1 → Level 0!
  have h4 : pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv (lagW3 3) G))) = 0 := by
    refine hascend _ (fun v ↦ degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one
        (degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one (hG_ma v)))))
      (degreeOf_pderiv_eq_zero_of_eq_zero (degreeOf_pderiv_eq_zero_of_eq_zero
        (degreeOf_pderiv_eq_zero_of_eq_zero (degreeOf_pderiv_eq_zero_of_eq_zero hG_top))))
      hL4_ae fun q ↦ ?_
    fin_cases q
    · exact hpderiv_self _ _ (degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one
        (degreeOf_pderiv_le_of_le_one (hG_ma _))))
    · change pderiv (lagW3 1) (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv (lagW3 3) G)))) = 0
      rw [pderiv_comm_s1b (lagW3 1) (lagW3 0)]
      rw [hpderiv_self _ _ (degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one (hG_ma _))), map_zero]
    · change pderiv (lagW3 2) (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv (lagW3 3) G)))) = 0
      rw [pderiv_comm_s1b (lagW3 2) (lagW3 0), pderiv_comm_s1b (lagW3 2) (lagW3 1)]
      rw [hpderiv_self _ _ (degreeOf_pderiv_le_of_le_one (hG_ma _)), map_zero, map_zero]
    · change pderiv (lagW3 3) (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv (lagW3 3) G)))) = 0
      rw [pderiv_comm_s1b (lagW3 3) (lagW3 0), pderiv_comm_s1b (lagW3 3) (lagW3 1), pderiv_comm_s1b (lagW3 3) (lagW3 2)]
      rw [hpderiv_self _ _ (hG_ma _), map_zero, map_zero, map_zero]
  have h4_all : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      pderiv (lagW3 a) (pderiv (lagW3 b) (pderiv (lagW3 c) (pderiv (lagW3 d) G))) = 0 := by
    have hfront : ∀ (x y z w : Fin 4),
        pderiv (lagW3 y) (pderiv (lagW3 x) (pderiv (lagW3 z) (pderiv (lagW3 w) G))) =
          pderiv (lagW3 x) (pderiv (lagW3 y) (pderiv (lagW3 z) (pderiv (lagW3 w) G))) :=
      fun _ _ _ _ ↦ pderiv_comm_s1b _ _ _
    have hmid : ∀ (x y z w : Fin 4),
        pderiv (lagW3 x) (pderiv (lagW3 z) (pderiv (lagW3 y) (pderiv (lagW3 w) G))) =
          pderiv (lagW3 x) (pderiv (lagW3 y) (pderiv (lagW3 z) (pderiv (lagW3 w) G))) :=
      fun x _ _ _ ↦ congrArg (pderiv (lagW3 x)) (pderiv_comm_s1b _ _ _)
    have hback : ∀ (x y z w : Fin 4),
        pderiv (lagW3 x) (pderiv (lagW3 y) (pderiv (lagW3 w) (pderiv (lagW3 z) G))) =
          pderiv (lagW3 x) (pderiv (lagW3 y) (pderiv (lagW3 z) (pderiv (lagW3 w) G))) :=
      fun x y _ _ ↦ congrArg (pderiv (lagW3 x)) (congrArg (pderiv (lagW3 y)) (pderiv_comm_s1b _ _ _))
    have hsort3 : ∀ (b c d : Fin 4), b ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ c → b ≠ d → c ≠ d →
        pderiv (lagW3 0) (pderiv (lagW3 b) (pderiv (lagW3 c) (pderiv (lagW3 d) G))) = 0 := by
      intro b c d hb0 hc0 hd0 hbc hbd hcd
      have hbc_lt : ∀ (x y : Fin 4), x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x ≠ y →
          pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 x) (pderiv (lagW3 y) G))) = 0 := by
        intro x y hx0 hy0 hx1 hy1 hxy
        have hcases : (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) :=
          (by decide : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x ≠ y →
            (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) x y hx0 hy0 hx1 hy1 hxy
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h4
        · rw [hback]; exact h4
      have h1_in : b = 1 ∨ c = 1 ∨ d = 1 :=
        (by decide : ∀ b c d : Fin 4, b ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ c → b ≠ d → c ≠ d →
          b = 1 ∨ c = 1 ∨ d = 1) b c d hb0 hc0 hd0 hbc hbd hcd
      rcases h1_in with rfl | rfl | rfl
      · exact hbc_lt c d hc0 hd0 hbc.symm hbd.symm hcd
      · rw [hmid]; exact hbc_lt b d hb0 hd0 hbc hcd.symm hbd
      · rw [hback, hmid]; exact hbc_lt b c hb0 hc0 hbd hcd hbc
    intro a b c d hab hac had hbc hbd hcd
    have h0_in : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 :=
      (by decide : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) a b c d hab hac had hbc hbd hcd
    rcases h0_in with rfl | rfl | rfl | rfl
    · exact hsort3 b c d hab.symm hac.symm had.symm hbc hbd hcd
    · rw [hfront]; exact hsort3 a c d hab hbc.symm hbd.symm hac had hcd
    · rw [hmid, hfront]; exact hsort3 a b d hac hbc hcd.symm hab had hbd
    · rw [hback, hmid, hfront]; exact hsort3 a b c had hbd hcd hab hac hbc
  have h3 : ∀ p q r : Fin 4, p ≠ q → p ≠ r → q ≠ r →
      pderiv (lagW3 p) (pderiv (lagW3 q) (pderiv (lagW3 r) G)) = 0 := by
    intro p q r hpq hpr hqr
    refine hascend _ (fun v ↦ degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one
        (degreeOf_pderiv_le_of_le_one (hG_ma v))))
      (degreeOf_pderiv_eq_zero_of_eq_zero (degreeOf_pderiv_eq_zero_of_eq_zero
        (degreeOf_pderiv_eq_zero_of_eq_zero hG_top)))
      (hL3 p q r hpq hpr hqr) fun s ↦ ?_
    by_cases hsp : s = p
    · subst hsp; exact hpderiv_self _ _ (degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one (hG_ma _)))
    · by_cases hsq : s = q
      · subst hsq; rw [pderiv_comm_s1b (lagW3 s) (lagW3 p),
          hpderiv_self _ _ (degreeOf_pderiv_le_of_le_one (hG_ma _)), map_zero]
      · by_cases hsr : s = r
        · subst hsr; rw [pderiv_comm_s1b (lagW3 s) (lagW3 p), pderiv_comm_s1b (lagW3 s) (lagW3 q),
            hpderiv_self _ _ (hG_ma _), map_zero, map_zero]
        · exact h4_all s p q r hsp hsq hsr hpq hpr hqr
  have h2 : ∀ p q : Fin 4, p ≠ q → pderiv (lagW3 p) (pderiv (lagW3 q) G) = 0 := by
    intro p q hpq
    refine hascend _ (fun v ↦ degreeOf_pderiv_le_of_le_one (degreeOf_pderiv_le_of_le_one (hG_ma v)))
      (degreeOf_pderiv_eq_zero_of_eq_zero (degreeOf_pderiv_eq_zero_of_eq_zero hG_top))
      (hL2 p q hpq) fun r ↦ ?_
    by_cases hrp : r = p
    · subst hrp; exact hpderiv_self _ _ (degreeOf_pderiv_le_of_le_one (hG_ma _))
    · by_cases hrq : r = q
      · subst hrq; rw [pderiv_comm_s1b (lagW3 r) (lagW3 p), hpderiv_self _ _ (hG_ma _), map_zero]
      · exact h3 r p q hrp hrq hpq
  have h1 : ∀ p : Fin 4, pderiv (lagW3 p) G = 0 := by
    intro p
    refine hascend _ (fun v ↦ degreeOf_pderiv_le_of_le_one (hG_ma v))
      (degreeOf_pderiv_eq_zero_of_eq_zero hG_top) (hGp0 p) fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp; exact hpderiv_self _ _ (hG_ma _)
    · exact h2 q p hqp
  exact hascend G hG_ma hG_top hG0 h1

/-! ### Section 4: Universal `inv₁(all5) ≤ 1` Decoupling (Theorem 9) -/

/-- The canonical `1`-parameter invariant covector `inv1Cov k a g : Fin 15 → K` (corresponding to
`P₁(g, a, k)` with `W₃`-block `g` and `W₂`-block `-g_p g_q`). -/
def inv1Cov (k : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Fin 15 → K
  | 0  => -(k 0 * g 0)
  | 1  => -(a 5 * g 1)
  | 2  => -(a 5 * g 0)
  | 3  => -(a 4 * g 0)
  | 4  => -(a 3 * g 0)
  | 5  => -(g 0 * g 1)
  | 6  => -(g 0 * g 2)
  | 7  => -(g 0 * g 3)
  | 8  => -(g 1 * g 2)
  | 9  => -(g 1 * g 3)
  | 10 => -(g 2 * g 3)
  | 11 => g 0
  | 12 => g 1
  | 13 => g 2
  | 14 => g 3

/-- Helper extracting the exact 2-term equation `∑ r, c r * (tauMat G i r col - tauMat G j r col) = 0`. -/
theorem cov_tauMat_diff_eq_zero {G : Fin 5 → Fin 15 → K} {c : Fin 15 → K}
    {i j : Fin 5} (h : ∀ col : Fin 26, ∑ r : Fin 15, c r * tauMat G i r col =
      ∑ r : Fin 15, c r * tauMat G j r col) (col : Fin 26) :
    ∑ r : Fin 15, c r * (tauMat G i r col - tauMat G j r col) = 0 := by
  have hcol := h col
  calc ∑ r : Fin 15, c r * (tauMat G i r col - tauMat G j r col)
      = (∑ r : Fin 15, c r * tauMat G i r col) - (∑ r : Fin 15, c r * tauMat G j r col) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ mul_sub _ _ _
    _ = 0 := sub_eq_zero.mpr hcol

/-- **Theorem 9 (`inv1_all5_decouple`):**
Universal `W₃`/`W₂`/`W₁` decoupling of degree-1 `all5`-invariants over **ALL**
`(k, a, g) ∈ K⁴ × K⁶ × (K⁴ \ {0})` with **ZERO genericity assumption**!
Every covector `c : Fin 15 → K` satisfying `c^T τ_i = c^T τ_j` for all `i, j : Fin 5`
(with `G m = cagVec k a g`) satisfies `c = λ • inv1Cov k a g` for a UNIQUE scalar `λ : K`,
and whenever `λ ≠ 0` the exact decoupling identities hold across all 4 `W₁`-blocks, all 6
`W₂`-blocks, and `W₀`! -/
theorem inv1_all5_decouple (k : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hg_ne : ∃ p : Fin 4, g p ≠ 0) {c : Fin 15 → K}
    (hinv : ∀ (i j : Fin 5) (col : Fin 26),
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) i r col =
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) j r col) :
    ∃ l : K,
      (∀ r : Fin 15, c r = l * inv1Cov k a g r) ∧
      (l ≠ 0 →
        (a 5 * g 1 = a 4 * g 2 ∧ a 4 * g 2 = a 3 * g 3) ∧
        (a 5 * g 0 = a 2 * g 2 ∧ a 2 * g 2 = a 1 * g 3) ∧
        (a 4 * g 0 = a 2 * g 1 ∧ a 2 * g 1 = a 0 * g 3) ∧
        (a 3 * g 0 = a 1 * g 1 ∧ a 1 * g 1 = a 0 * g 2) ∧
        (k 0 * g 0 = k 1 * g 1 ∧ k 1 * g 1 = k 2 * g 2 ∧ k 2 * g 2 = k 3 * g 3)) := by
  have heq (i j : Fin 5) (col : Fin 26) :
      ∑ r : Fin 15, c r * (tauMat (fun _ ↦ cagVec k a g) i r col -
        tauMat (fun _ ↦ cagVec k a g) j r col) = 0 :=
    cov_tauMat_diff_eq_zero (hinv i j) col
  have h2term (i j : Fin 5) (col : Fin 26) (r₁ : Fin 11) (q₂ : Fin 4) (s₂ : Fin 15)
      (hchk :
        (col = tauLowCol i r₁ ∧ col ≠ tauLowCol j r₁) ∧
        (∀ r : Fin 11, r ≠ r₁ → (col = tauLowCol i r ↔ col = tauLowCol j r)) ∧
        (tauW3Src (i.succAbove q₂) col = some s₂ ∧ tauW3Src (j.succAbove q₂) col = none) ∧
        (∀ q : Fin 4, q ≠ q₂ → tauW3Src (i.succAbove q) col = tauW3Src (j.succAbove q) col)) :
      c ⟨r₁.1, by omega⟩ + c ⟨q₂.1 + 11, by omega⟩ * cagVec k a g s₂ = 0 := by
    obtain ⟨⟨hr1_i, hr1_j⟩, hlow_eq, ⟨hw3_i, hw3_j⟩, hw3_eq⟩ := hchk
    have hsum := heq i j col
    set r1' : Fin 15 := ⟨r₁.1, by omega⟩
    set r2' : Fin 15 := ⟨q₂.1 + 11, by omega⟩
    have hr12 : r1' ≠ r2' := fun h' ↦ by
      have := congrArg Fin.val h'; dsimp only [r1', r2'] at this; omega
    have hother (r : Fin 15) (h1 : r ≠ r1') (h2 : r ≠ r2') :
        c r * (tauMat (fun _ ↦ cagVec k a g) i r col - tauMat (fun _ ↦ cagVec k a g) j r col) = 0 := by
      unfold tauMat; simp only [Matrix.of_apply]
      by_cases hlt : r.1 < 11
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        have hr_ne : (⟨r.1, hlt⟩ : Fin 11) ≠ r₁ := fun h' ↦
          h1 (Fin.ext (show r.1 = r₁.1 from congrArg Fin.val h'))
        have hiff := hlow_eq ⟨r.1, hlt⟩ hr_ne
        by_cases hc : col = tauLowCol i ⟨r.1, hlt⟩
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), sub_self, mul_zero]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc), sub_self, mul_zero]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
        have hq_ne : (⟨r.1 - 11, by omega⟩ : Fin 4) ≠ q₂ := fun h' ↦
          h2 (Fin.ext (by have := congrArg Fin.val h'; dsimp only [r2'] at *; omega))
        rw [hw3_eq _ hq_ne, sub_self, mul_zero]
    have hsum2 : ∑ r : Fin 15, c r * (tauMat (fun _ ↦ cagVec k a g) i r col -
          tauMat (fun _ ↦ cagVec k a g) j r col) =
        c r1' * (tauMat (fun _ ↦ cagVec k a g) i r1' col - tauMat (fun _ ↦ cagVec k a g) j r1' col) +
        c r2' * (tauMat (fun _ ↦ cagVec k a g) i r2' col - tauMat (fun _ ↦ cagVec k a g) j r2' col) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1'),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2'⟩)]
      have h0 : ∑ r ∈ (Finset.univ.erase r1').erase r2',
          c r * (tauMat (fun _ ↦ cagVec k a g) i r col - tauMat (fun _ ↦ cagVec k a g) j r col) = 0 :=
        Finset.sum_eq_zero fun r hr ↦
          hother r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
      rw [h0, add_zero]
    rw [hsum2] at hsum
    have ht1 : tauMat (fun _ ↦ cagVec k a g) i r1' col - tauMat (fun _ ↦ cagVec k a g) j r1' col = 1 := by
      unfold tauMat; simp only [Matrix.of_apply, r1', dite_eq_left r₁.2, Fin.eta,
        ite_eq_left hr1_i, ite_eq_right hr1_j, sub_zero]
    have ht2 : tauMat (fun _ ↦ cagVec k a g) i r2' col - tauMat (fun _ ↦ cagVec k a g) j r2' col =
        cagVec k a g s₂ := by
      unfold tauMat; simp only [Matrix.of_apply, r2',
        dite_eq_right (show ¬ q₂.1 + 11 < 11 by omega)]
      have hqeq : (⟨q₂.1 + 11 - 11, by omega⟩ : Fin 4) = q₂ :=
        Fin.ext (show q₂.1 + 11 - 11 = q₂.1 by omega)
      rw [hqeq, hw3_i, hw3_j]; simp
    rw [ht1, ht2, mul_one] at hsum
    exact hsum
  -- Evaluate the exact 2-term equations on `(0, 1), (1, 2), (2, 3), (3, 4)`!
  have e01_1  : c 0 + c 11 * k 0 = 0 := h2term 0 1 1 0 0 1 (by decide)
  have e01_7  : c 2 + c 11 * a 5 = 0 := h2term 0 1 7 2 0 10 (by decide)
  have e01_8  : c 3 + c 11 * a 4 = 0 := h2term 0 1 8 3 0 9 (by decide)
  have e01_9  : c 4 + c 11 * a 3 = 0 := h2term 0 1 9 4 0 8 (by decide)
  have e01_19 : c 7 + c 11 * g 3 = 0 := h2term 0 1 19 7 0 14 (by decide)
  have e01_20 : c 6 + c 11 * g 2 = 0 := h2term 0 1 20 6 0 13 (by decide)
  have e01_21 : c 5 + c 11 * g 1 = 0 := h2term 0 1 21 5 0 12 (by decide)
  have e12_2  : c 0 + c 12 * k 1 = 0 := h2term 1 2 2 0 1 2 (by decide)
  have e12_6  : c 1 + c 12 * a 5 = 0 := h2term 1 2 6 1 1 10 (by decide)
  have e12_11 : c 3 + c 12 * a 2 = 0 := h2term 1 2 11 3 1 7 (by decide)
  have e12_12 : c 4 + c 12 * a 1 = 0 := h2term 1 2 12 4 1 6 (by decide)
  have e12_17 : c 9 + c 12 * g 3 = 0 := h2term 1 2 17 9 1 14 (by decide)
  have e12_18 : c 8 + c 12 * g 2 = 0 := h2term 1 2 18 8 1 13 (by decide)
  have e12_24 : c 5 + c 12 * g 0 = 0 := h2term 1 2 24 5 1 11 (by decide)
  have e23_3  : c 0 + c 13 * k 2 = 0 := h2term 2 3 3 0 2 3 (by decide)
  have e23_7  : c 1 + c 13 * a 4 = 0 := h2term 2 3 7 1 2 9 (by decide)
  have e23_10 : c 2 + c 13 * a 2 = 0 := h2term 2 3 10 2 2 7 (by decide)
  have e23_14 : c 4 + c 13 * a 0 = 0 := h2term 2 3 14 4 2 5 (by decide)
  have e23_16 : c 10 + c 13 * g 3 = 0 := h2term 2 3 16 10 2 14 (by decide)
  have e23_20 : c 8 + c 13 * g 1 = 0 := h2term 2 3 20 8 2 12 (by decide)
  have e23_23 : c 6 + c 13 * g 0 = 0 := h2term 2 3 23 6 2 11 (by decide)
  have e34_4  : c 0 + c 14 * k 3 = 0 := h2term 3 4 4 0 3 4 (by decide)
  have e34_8  : c 1 + c 14 * a 3 = 0 := h2term 3 4 8 1 3 8 (by decide)
  have e34_11 : c 2 + c 14 * a 1 = 0 := h2term 3 4 11 2 3 6 (by decide)
  have e34_13 : c 3 + c 14 * a 0 = 0 := h2term 3 4 13 3 3 5 (by decide)
  have e34_17 : c 10 + c 14 * g 2 = 0 := h2term 3 4 17 10 3 13 (by decide)
  have e34_19 : c 9 + c 14 * g 1 = 0 := h2term 3 4 19 9 3 12 (by decide)
  have e34_22 : c 7 + c 14 * g 0 = 0 := h2term 3 4 22 7 3 11 (by decide)
  -- Step 1: `W₃` cross-ratios `c_{11+p} * g q = c_{11+q} * g p`!
  have hcr01 : c 11 * g 1 = c 12 * g 0 := by linear_combination e01_21 - e12_24
  have hcr02 : c 11 * g 2 = c 13 * g 0 := by linear_combination e01_20 - e23_23
  have hcr03 : c 11 * g 3 = c 14 * g 0 := by linear_combination e01_19 - e34_22
  have hcr12 : c 12 * g 2 = c 13 * g 1 := by linear_combination e12_18 - e23_20
  have hcr13 : c 12 * g 3 = c 14 * g 1 := by linear_combination e12_17 - e34_19
  have hcr23 : c 13 * g 3 = c 14 * g 2 := by linear_combination e23_16 - e34_17
  obtain ⟨p₀, hp₀⟩ := hg_ne
  let l : K := c ⟨p₀.1 + 11, by omega⟩ / g p₀
  have hW3 : c 11 = l * g 0 ∧ c 12 = l * g 1 ∧ c 13 = l * g 2 ∧ c 14 = l * g 3 := by
    have hdiv (x y : K) (hxy : x * g p₀ = c ⟨p₀.1 + 11, by omega⟩ * y) : x = l * y := by
      have : x * g p₀ = (l * y) * g p₀ := by
        dsimp only [l]; rw [mul_right_comm, div_mul_cancel₀ _ hp₀]; exact hxy
      exact mul_right_cancel₀ hp₀ this
    have hp0_cases : p₀ = 0 ∨ p₀ = 1 ∨ p₀ = 2 ∨ p₀ = 3 :=
      (by decide : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) p₀
    rcases hp0_cases with rfl | rfl | rfl | rfl
    · refine ⟨by dsimp only [l]; exact (div_mul_cancel₀ _ hp₀).symm,
        hdiv _ _ hcr01.symm,
        hdiv _ _ hcr02.symm,
        hdiv _ _ hcr03.symm⟩
    · refine ⟨hdiv _ _ hcr01,
        by dsimp only [l]; exact (div_mul_cancel₀ _ hp₀).symm,
        hdiv _ _ hcr12.symm,
        hdiv _ _ hcr13.symm⟩
    · refine ⟨hdiv _ _ hcr02, hdiv _ _ hcr12,
        by dsimp only [l]; exact (div_mul_cancel₀ _ hp₀).symm,
        hdiv _ _ hcr23.symm⟩
    · refine ⟨hdiv _ _ hcr03, hdiv _ _ hcr13, hdiv _ _ hcr23,
        by dsimp only [l]; exact (div_mul_cancel₀ _ hp₀).symm⟩
  rcases hW3 with ⟨hc11, hc12, hc13, hc14⟩
  refine ⟨l, ?_, ?_⟩
  · intro r
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 :=
      (by decide : ∀ r' : Fin 15, r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨
        r' = 6 ∨ r' = 7 ∨ r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11 ∨ r' = 12 ∨ r' = 13 ∨ r' = 14) r
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [inv1Cov]
    · linear_combination e01_1 - k 0 * hc11
    · linear_combination e12_6 - a 5 * hc12
    · linear_combination e01_7 - a 5 * hc11
    · linear_combination e01_8 - a 4 * hc11
    · linear_combination e01_9 - a 3 * hc11
    · linear_combination e01_21 - g 1 * hc11
    · linear_combination e01_20 - g 2 * hc11
    · linear_combination e01_19 - g 3 * hc11
    · linear_combination e12_18 - g 2 * hc12
    · linear_combination e12_17 - g 3 * hc12
    · linear_combination e23_16 - g 3 * hc13
    · exact hc11
    · exact hc12
    · exact hc13
    · exact hc14
  · intro hl
    have hcancel {x y : K} (h : l * x = l * y) : x = y := mul_left_cancel₀ hl h
    refine ⟨⟨hcancel (by linear_combination e12_6 - e23_7 - a 5 * hc12 + a 4 * hc13),
             hcancel (by linear_combination e23_7 - e34_8 - a 4 * hc13 + a 3 * hc14)⟩,
            ⟨hcancel (by linear_combination e01_7 - e23_10 - a 5 * hc11 + a 2 * hc13),
             hcancel (by linear_combination e23_10 - e34_11 - a 2 * hc13 + a 1 * hc14)⟩,
            ⟨hcancel (by linear_combination e01_8 - e12_11 - a 4 * hc11 + a 2 * hc12),
             hcancel (by linear_combination e12_11 - e34_13 - a 2 * hc12 + a 0 * hc14)⟩,
            ⟨hcancel (by linear_combination e01_9 - e12_12 - a 3 * hc11 + a 1 * hc12),
             hcancel (by linear_combination e12_12 - e23_14 - a 1 * hc12 + a 0 * hc13)⟩,
            ⟨hcancel (by linear_combination e01_1 - e12_2 - k 0 * hc11 + k 1 * hc12),
             hcancel (by linear_combination e12_2 - e23_3 - k 1 * hc12 + k 2 * hc13),
             hcancel (by linear_combination e23_3 - e34_4 - k 2 * hc13 + k 3 * hc14)⟩⟩

/-- Specialization of Theorem 9 to `{0, 2, 3}` (`g 1 = 0`, `g 0, g 2, g 3 ≠ 0`):
a nonzero `all5`-invariant forces `a` onto the exact 1-parameter special locus
`a 0 = a 3 = a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 2 * g 2 = a 1 * g 3`. -/
theorem inv1_all5_special_023 {k : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (_hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {c : Fin 15 → K} (hc_ne : c ≠ 0)
    (hinv : ∀ (i j : Fin 5) (col : Fin 26),
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) i r col =
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) j r col) :
    a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 2 * g 2 = a 1 * g 3 := by
  obtain ⟨l, hcl, hdec⟩ := inv1_all5_decouple k a g ⟨0, hg0⟩ hinv
  have hl : l ≠ 0 := fun h0 ↦ hc_ne (funext fun r ↦ by rw [hcl r, h0, zero_mul]; rfl)
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, _, _⟩ := hdec hl
  rw [hg1, mul_zero] at h1a h3a h3b
  have ha4 : a 4 = 0 := (mul_eq_zero.mp h3a).resolve_right hg0
  have ha0 : a 0 = 0 := (mul_eq_zero.mp h3b.symm).resolve_right hg3
  have ha3 : a 3 = 0 := by rw [ha4, zero_mul] at h1b; exact (mul_eq_zero.mp h1b.symm).resolve_right hg3
  exact ⟨ha0, ha3, ha4, h2a, h2b⟩

/-- Specialization of Theorem 9 to `{1, 2, 3}` (`g 0 = 0`, `g 1, g 2, g 3 ≠ 0`):
a nonzero `all5`-invariant forces `a` onto the exact 1-parameter special locus
`a 0 = a 1 = a 2 = 0 ∧ a 5 * g 1 = a 4 * g 2 ∧ a 4 * g 2 = a 3 * g 3`. -/
theorem inv1_all5_special_123 {k : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {c : Fin 15 → K} (hc_ne : c ≠ 0)
    (hinv : ∀ (i j : Fin 5) (col : Fin 26),
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) i r col =
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) j r col) :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 5 * g 1 = a 4 * g 2 ∧ a 4 * g 2 = a 3 * g 3 := by
  obtain ⟨l, hcl, hdec⟩ := inv1_all5_decouple k a g ⟨1, hg1⟩ hinv
  have hl : l ≠ 0 := fun h0 ↦ hc_ne (funext fun r ↦ by rw [hcl r, h0, zero_mul]; rfl)
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, _, _⟩ := hdec hl
  rw [hg0, mul_zero] at h2a h3a
  have ha2 : a 2 = 0 := (mul_eq_zero.mp h2a.symm).resolve_right hg2
  have ha1 : a 1 = 0 := by rw [ha2, zero_mul] at h2b; exact (mul_eq_zero.mp h2b.symm).resolve_right hg3
  have ha0 : a 0 = 0 := by rw [ha2, zero_mul] at h3b; exact (mul_eq_zero.mp h3b.symm).resolve_right hg3
  exact ⟨ha0, ha1, ha2, h1a, h1b⟩

/-- Specialization of Theorem 9 to `{0, 3}` (`g 1 = g 2 = 0`, `g 0, g 3 ≠ 0`):
a nonzero `all5`-invariant forces `a 0 = a 1 = a 3 = a 4 = a 5 = 0` (`a 2` free). -/
theorem inv1_all5_special_03 {k : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    {c : Fin 15 → K} (hc_ne : c ≠ 0)
    (hinv : ∀ (i j : Fin 5) (col : Fin 26),
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) i r col =
      ∑ r : Fin 15, c r * tauMat (fun _ ↦ cagVec k a g) j r col) :
    a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 := by
  obtain ⟨l, hcl, hdec⟩ := inv1_all5_decouple k a g ⟨0, hg0⟩ hinv
  have hl : l ≠ 0 := fun h0 ↦ hc_ne (funext fun r ↦ by rw [hcl r, h0, zero_mul]; rfl)
  obtain ⟨⟨_, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, _, _⟩ := hdec hl
  rw [hg2, mul_zero] at h1b h2a h2b
  rw [hg1, mul_zero] at h3a h3b
  exact ⟨(mul_eq_zero.mp h3b.symm).resolve_right hg3,
    (mul_eq_zero.mp h2b.symm).resolve_right hg3,
    (mul_eq_zero.mp h1b.symm).resolve_right hg3,
    (mul_eq_zero.mp h3a).resolve_right hg0,
    (mul_eq_zero.mp h2a).resolve_right hg0⟩


/-! ### Section 6: Universal Dual-Push Engine & Unconditional `{1, 2, 3}` `r ≥ 2` Closure -/

/-- **Universal Adjoint Push Lemma (`exists_dual_push_of_mem_perp`):**
for ANY `E = kerImgClosureAsym S_out S_in Q b`, ANY covector `c : Fin 15 → K` vanishing on `E`,
and ANY `i ∈ S_out`, `j ∈ S_in` (with **NO** rank/surjectivity assumption on `j`!), there exists
a covector `cp : Fin 15 → K` ALSO vanishing on `E` such that `cp^T (tauMat G j) = c^T (tauMat G i)`
on every column `col : Fin 26`! -/
theorem exists_dual_push_of_mem_perp {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η)
    {S_out S_in : Finset (Fin 5)}
    {c : Fin 15 → K}
    (hc : ∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0)
    {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) :
    ∃ cp : Fin 15 → K,
      (∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, cp r * u (v4Low r) = 0) ∧
      ∀ col : Fin 26,
        ∑ r : Fin 15, cp r * tauMat G j r col = ∑ r : Fin 15, c r * tauMat G i r col := by
  classical
  set E := kerImgClosureAsym S_out S_in Q b
  -- Linear map `T_j : (Fin 26 → K) →ₗ[K] (Vertex 4 → K) ⧸ E` sending `x ↦ E.mkQ (tauUp Q b (embedV5 x) j)`
  let embedV5Lin : (Fin 26 → K) →ₗ[K] (Vertex 5 → K) :=
    { toFun := embedV5
      map_add' := embedV5_add
      map_smul' := fun r x ↦ embedV5_smul r x }
  let Tj : (Fin 26 → K) →ₗ[K] ((Vertex 4 → K) ⧸ E) :=
    E.mkQ.comp ((tauUpLin Q b j).comp embedV5Lin)
  let cLin : (Vertex 4 → K) →ₗ[K] K :=
    { toFun := fun u ↦ ∑ r : Fin 15, c r * u (v4Low r)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun α u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring }
  let ψ : (Fin 26 → K) →ₗ[K] K := cLin.comp ((tauUpLin Q b i).comp embedV5Lin)
  -- `ker Tj ≤ ker ψ`: if `tauUp Q b (embedV5 x) j ∈ E`, then `tauUp Q b (embedV5 x) i ∈ E`, so `ψ x = 0`!
  have hker_le : LinearMap.ker Tj ≤ LinearMap.ker ψ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hmemj : tauUp Q b (embedV5 x) j ∈ E :=
      (Submodule.Quotient.mk_eq_zero E).mp hx
    exact hc _ (kerImgClosureAsym_lift hi hj hmemj)
  -- Factor `ψ` through `LinearMap.range Tj`, then extend from `LinearMap.range Tj` to all of `(Vertex 4 → K) ⧸ E`!
  let φ0 : (LinearMap.range Tj) →ₗ[K] K :=
    { toFun := fun y ↦ ψ (Classical.choose y.2)
      map_add' := fun y₁ y₂ ↦ by
        have h1 := Classical.choose_spec y₁.2
        have h2 := Classical.choose_spec y₂.2
        have h12 := Classical.choose_spec (y₁ + y₂).2
        have hdiff : Classical.choose (y₁ + y₂).2 - (Classical.choose y₁.2 + Classical.choose y₂.2) ∈ LinearMap.ker Tj := by
          rw [LinearMap.mem_ker, map_sub, map_add, h1, h2, h12, Submodule.coe_add, sub_self]
        have h0 := hker_le hdiff
        rw [LinearMap.mem_ker, map_sub, map_add] at h0
        exact sub_eq_zero.mp h0
      map_smul' := fun α y ↦ by
        have h1 := Classical.choose_spec y.2
        have h2 := Classical.choose_spec (α • y).2
        have hdiff : Classical.choose (α • y).2 - α • Classical.choose y.2 ∈ LinearMap.ker Tj := by
          rw [LinearMap.mem_ker, map_sub, map_smul, h1, h2, Submodule.coe_smul, sub_self]
        have h0 := hker_le hdiff
        rw [LinearMap.mem_ker, map_sub, map_smul] at h0
        exact sub_eq_zero.mp h0 }
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Tj)
  let proj : ((Vertex 4 → K) ⧸ E) →ₗ[K] LinearMap.range Tj :=
    (LinearMap.range Tj).projectionOnto C hC
  let φ : (Vertex 4 → K) →ₗ[K] K := (φ0.comp proj).comp E.mkQ
  let cp : Fin 15 → K := fun r ↦ φ (Pi.single (v4Low r) (1 : K))
  have hφ_eq (u : Vertex 4 → K) (hu : u top4V = 0) :
      φ u = ∑ r : Fin 15, cp r * u (v4Low r) := by
    have hdecomp : u = ∑ r : Fin 15, u (v4Low r) • Pi.single (v4Low r) (1 : K) := by
      funext v; rw [Finset.sum_apply]
      by_cases hv : v = top4V
      · subst hv; rw [hu]; symm
        refine Finset.sum_eq_zero fun r _ ↦ by
          rw [Pi.smul_apply, Pi.single_eq_of_ne (v4Low_ne_top r).symm, smul_zero]
      · obtain ⟨r₀, rfl⟩ := v4Low_of_ne_top v hv
        symm; rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne; rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h ↦ hne (v4Low_injective h.symm)), smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    conv_lhs => rw [hdecomp]
    rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨cp, fun u hu ↦ ?_, fun col ↦ ?_⟩
  · rw [← hφ_eq u (kerImgClosureAsym_top_eq_zero hu)]
    dsimp only [φ]; rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hu, map_zero]
  · let x : Fin 26 → K := Pi.single col (1 : K)
    have hmat (m : Fin 5) (r : Fin 15) : tauUp Q b (embedV5 x) m (v4Low r) = tauMat G m r col := by
      have hr := congrFun (hG (embedV5 x) m) r
      rw [restrictV5_embedV5] at hr
      dsimp only [restrictV4] at hr
      rw [hr, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]
    have hL : ∑ r : Fin 15, cp r * tauMat G j r col = φ (tauUp Q b (embedV5 x) j) := by
      rw [hφ_eq _ (tauUp_top Q b (embedV5 x) j)]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hmat j r]
    have hR : ∑ r : Fin 15, c r * tauMat G i r col = ψ x := by
      dsimp only [ψ, cLin, embedV5Lin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [← hmat i r]; rfl
    rw [hL, hR]
    dsimp only [φ]
    have hmem : E.mkQ (tauUp Q b (embedV5 x) j) ∈ LinearMap.range Tj := ⟨x, rfl⟩
    change φ0 (proj (Tj x)) = ψ x
    have hproj : proj (Tj x) = ⟨Tj x, hmem⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨Tj x, hmem⟩
    rw [hproj]
    dsimp only [φ0, LinearMap.coe_mk, AddHom.coe_mk]
    have hspec := Classical.choose_spec hmem
    have hdiff : Classical.choose hmem - x ∈ LinearMap.ker Tj := by
      rw [LinearMap.mem_ker, map_sub, hspec]; exact sub_self _
    have h0 := hker_le hdiff
    rw [LinearMap.mem_ker, map_sub] at h0
    exact sub_eq_zero.mp h0


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
