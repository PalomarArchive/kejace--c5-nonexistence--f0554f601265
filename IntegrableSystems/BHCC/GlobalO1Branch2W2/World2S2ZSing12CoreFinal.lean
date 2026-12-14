/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFinalNorm
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreDenseJets
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLayerDegrees

/-!
# Unconditional `Sing {1,2}` Core Elimination Theorem

This module completes the unconditional, all-ratio, all-order elimination of the `Sing {1,2}` core
(`c = 0`, `a = 0`, `g₀ = g₃ = 0`, `g₁ ≠ 0`, `g₂ ≠ 0`, arbitrary ratio `ρ = g₂ / g₁ ≠ 0`) under the
double-VAN condition (`deltaMap 1` and `deltaMap 2` vanishing on `hatA Q d, hatB Q d`):

* `false_of_sing12_core_doubleVAN`: combines:
  1. `corePhiData_of_core` (`World2S2ZSing12CoreFinalGeo`): rational graph `x₄ = φ(x₃) = p(x₃)/q(x₃)`.
  2. `sing12_core_order_ge_four` and `sing12_core_const_phi_order_ge_five`
     (`World2S2ZSing12CoreFinalNorm`): pointwise order `≥ 4` for `centerA, centerB` (all `ρ ≠ 0`)
     and order `≥ 5` for `c₀ * centerA + centerB` when `φ = c₀` is constant (`ρ = -1`).
  3. `graph_fourth_power_of_dense_jets` (`World2S2ZSing12CoreDenseJets`) and
     `multiaffine_layer_degree` / `multiaffine_l1_derivative_layer_degree`
     (`World2S2ZSing12CoreLayerDegrees`).
  4. `fourth_power_exhaustion` & `constant_phi_derivative_kill` (`World2S2ZSing12CoreLayer`):
     - Nonconstant `φ`: both `allDegAlpha` and `allDegBeta` exhaust `(q(u₂) u₃ - p(u₂))⁴`,
       contradicting `α p(u₃) + β q(u₃) = 0` with `p/q` nonconstant.
     - Constant `φ = c₀`: the `l₁`-derivative of `c₀ A + B` has layer degree `≤ 3` in `u₃` yet is
       divisible by `(u₃ - c₀)⁴`, forcing `∂_{l₁}(c₀ A + B) = 0` on the Hamming layer and hence
       `normG Q x₀ 1 = 0`, contradicting `normG Q x₀ 1 ≠ 0`.
* `false_of_sing12_core_not_links12_23`: equivalent wrapper formulated via negated `LINK(12)` and
  `LINK(23)` existential predicates.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core

open MvPolynomial Matrix IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open UnitLinks

variable {K : Type*} [Field K]

/-! ### Section 1: Layer Polynomial in `u₃` (`toPolyU3`) and Normal Jets -/

/-- View a 4-layer polynomial `G ∈ K[u₀, u₁, u₂, u₃]` as a univariate polynomial in `u₃` over
`K[u₀, u₁, u₂]`. -/
def toPolyU3 : MvPolynomial (Fin 4) K →ₐ[K] Polynomial (MvPolynomial (Fin 3) K) :=
  aeval ![Polynomial.C (X 0), Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X]

private theorem toPolyU3_X_castSucc (i : Fin 3) :
    toPolyU3 (K := K) (X i.castSucc) = Polynomial.C (X i) := by
  fin_cases i <;> simp [toPolyU3]

private theorem toPolyU3_X3 :
    toPolyU3 (K := K) (X 3) = Polynomial.X := by
  simp [toPolyU3]

private theorem toPolyU3_C (a : K) :
    toPolyU3 (K := K) (C a) = Polynomial.C (C a) := by
  simp [toPolyU3, Polynomial.algebraMap_eq]

private theorem toPolyU3_natDegree_le (G : MvPolynomial (Fin 4) K) :
    (toPolyU3 G).natDegree ≤ G.degreeOf 3 := by
  rw [G.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]
  have hmon : toPolyU3 (monomial m (G.coeff m)) =
      Polynomial.C (C (G.coeff m) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) * Polynomial.X ^ m 3 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
    simp only [map_mul, map_pow, toPolyU3_C,
      show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
      show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
      show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
      toPolyU3_X_castSucc, toPolyU3_X3]
    simp only [← Polynomial.C_pow, ← Polynomial.C_mul]
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 1; congr 1; ring
  rw [hmon, ← G.as_sum]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (monomial_le_degreeOf 3 hm)

private theorem eval₂_toPolyU3 (u : Fin 3 → K) (w : K) (G : MvPolynomial (Fin 4) K) :
    (toPolyU3 G).eval₂ (eval u) w = eval ![u 0, u 1, u 2, w] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Polynomial.eval₂_C]
  | add p q hp hq => simp [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
    fin_cases i <;> simp [toPolyU3, Polynomial.eval₂_C, Polynomial.eval₂_X]

private theorem eq_zero_of_toPolyU3_eq_zero [Infinite K] {G : MvPolynomial (Fin 4) K}
    (hG : toPolyU3 G = 0) : G = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  have h1 := eval₂_toPolyU3 ![x 0, x 1, x 2] (x 3) G
  rw [hG, Polynomial.eval₂_zero] at h1
  have hx : ![![x 0, x 1, x 2] 0, ![x 0, x 1, x 2] 1, ![x 0, x 1, x 2] 2, x 3] = x := by
    funext i; fin_cases i <;> rfl
  rw [hx] at h1
  exact h1.symm

private theorem iterate_derivative_comp_X_add_C (g : Polynomial K) (w : K) (j : ℕ) :
    Polynomial.derivative^[j] (g.comp (Polynomial.X + Polynomial.C w)) =
      (Polynomial.derivative^[j] g).comp (Polynomial.X + Polynomial.C w) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_comp,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]

private theorem eval_zero_iterate_derivative_X_pow_four_mul (q : Polynomial K) {j : ℕ} (hj : j < 4) :
    (Polynomial.derivative^[j] (Polynomial.X ^ 4 * q)).eval 0 = 0 := by
  have hd1 (p : Polynomial K) (k : ℕ) :
      Polynomial.derivative (Polynomial.X ^ (k + 1) * p) =
        Polynomial.X ^ k * (Polynomial.C ((k + 1 : ℕ) : K) * p + Polynomial.X * Polynomial.derivative p) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel, pow_succ]
    ring
  match j with
  | 0 => simp
  | 1 =>
    simp only [Function.iterate_one]
    rw [hd1 q 3]
    simp
  | 2 =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [hd1 q 3, hd1 _ 2]
    simp
  | 3 =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [hd1 q 3, hd1 _ 2, hd1 _ 1]
    simp

/-- Ambient fourth-order vanishing at a layered point `(u₀, u₁, u₂, w)` implies vanishing of the
first four normal `u₃`-derivatives of the Hamming-layer restriction at `(u₀, u₁, u₂, w)`. -/
private theorem normal_jets_of_order_four {R : MvPolynomial (Vertex 4) K}
    (hRtop : R.degreeOf top4V = 0) (u : Fin 3 → K) (w : K)
    (hord : regPsi (topProfile (u 0) (u 1) (u 2) (fun _ ↦ w) 0) R ∈ idealOfVars (Fin 15) K ^ 4) :
    ∀ j : ℕ, j < 4 →
      (Polynomial.derivative^[j] (toPolyU3 (layerMap (regPsi 0 R)))).eval₂ (eval u) w = 0 := by
  set U : Vertex 4 → K := topProfile (u 0) (u 1) (u 2) (fun _ ↦ w) 0
  let δ : Fin 15 → Polynomial K := fun r ↦ if r.val < 11 then 0 else Polynomial.X
  have hdvd : Polynomial.X ^ 4 ∣ aeval δ (regPsi U R) := by
    have h1 : idealOfVars (Fin 15) K ≤ Ideal.comap (aeval δ) (Ideal.span {(Polynomial.X : Polynomial K)}) := by
      rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, aeval_X, Ideal.mem_span_singleton, δ]
      split_ifs
      · exact dvd_zero _
      · exact dvd_refl _
    have h4 := ((Ideal.pow_right_mono h1 4).trans (Ideal.le_comap_pow _ 4)) hord
    rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h4
  let φR : MvPolynomial (Fin 4) K →ₐ[K] Polynomial K :=
    aeval ![Polynomial.C (u 0), Polynomial.C (u 1), Polynomial.C (u 2), Polynomial.X + Polynomial.C w]
  have hcomp_G (G : MvPolynomial (Fin 4) K) :
      ((toPolyU3 G).map (eval u)).comp (Polynomial.X + Polynomial.C w) = φR G := by
    induction G using MvPolynomial.induction_on with
    | C a => simp [φR, Polynomial.algebraMap_eq]
    | add p q hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.map_mul, Polynomial.mul_comp, map_mul, hp]
      fin_cases i <;> simp [toPolyU3, φR]
  have hident : aeval δ (regPsi U R) =
      ((toPolyU3 (layerMap (regPsi 0 R))).map (eval u)).comp (Polynomial.X + Polynomial.C w) := by
    rw [hcomp_G]
    have hL : aeval δ (regPsi U R) =
        eval₂ (algebraMap K (Polynomial K)) (fun v ↦ aeval δ (regPsi U (X v))) R := by
      rw [regPsi, ← AlgHom.comp_apply, comp_aeval, aeval_def]
      congr 1; funext v; simp [regPsi]
    have hR : φR (layerMap (regPsi 0 R)) =
        eval₂ (algebraMap K (Polynomial K)) (fun v ↦ φR (layerMap (regPsi 0 (X v)))) R := by
      rw [regPsi, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, aeval_def]
      congr 1; funext v; simp [regPsi]
    rw [hL, hR]
    refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K (Polynomial K)) hRtop fun v hv ↦ ?_
    obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    have hregU : regPsi U (X (v4Low r)) = X r + C (U (v4Low r)) := by
      simp [regPsi, regG15, v4LowIdx_v4Low]
    have hreg0 : regPsi (0 : Vertex 4 → K) (X (v4Low r)) = X r := by
      simp [regPsi, regG15, v4LowIdx_v4Low]
    rw [hregU, hreg0, layerMap, rename_X]
    simp only [map_add, aeval_X, aeval_C, Polynomial.algebraMap_eq]
    fin_cases r <;>
      simp [δ, U, topProfile, φR, layerSlot,
        show weight (v4Low 0) = 0 by decide,
        show weight (v4Low 1) = 1 by decide, show weight (v4Low 2) = 1 by decide,
        show weight (v4Low 3) = 1 by decide, show weight (v4Low 4) = 1 by decide,
        show weight (v4Low 5) = 2 by decide, show weight (v4Low 6) = 2 by decide,
        show weight (v4Low 7) = 2 by decide, show weight (v4Low 8) = 2 by decide,
        show weight (v4Low 9) = 2 by decide, show weight (v4Low 10) = 2 by decide,
        show weight (v4Low 11) = 3 by decide, show weight (v4Low 12) = 3 by decide,
        show weight (v4Low 13) = 3 by decide, show weight (v4Low 14) = 3 by decide]
  rw [hident] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  intro j hj
  rw [← Polynomial.eval_map, ← Polynomial.iterate_derivative_map]
  have h0 : ((Polynomial.derivative^[j] ((toPolyU3 (layerMap (regPsi 0 R))).map (eval u))).comp
      (Polynomial.X + Polynomial.C w)).eval 0 = 0 := by
    rw [← iterate_derivative_comp_X_add_C, hq]
    exact eval_zero_iterate_derivative_X_pow_four_mul q hj
  simpa [Polynomial.eval_comp] using h0

/-! ### Section 2: Layer Map Identification & `pderiv` Helpers -/

private theorem embedV4_layerSlot_eq (v : Fin 4 → K) (w : Vertex 4) :
    embedV4 (v ∘ layerSlot) w = ![v 0, v 1, v 2, v 3, 0] (weightFin5 w) := by
  by_cases hw : w = top4V
  · subst hw
    simp [embedV4, v4LowIdx_top4V, show weightFin5 top4V = 4 by decide]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top w hw
    rw [embedV4_v4Low]
    fin_cases r <;>
      simp [layerSlot,
        show weightFin5 (v4Low 0) = 0 by decide,
        show weightFin5 (v4Low 1) = 1 by decide, show weightFin5 (v4Low 2) = 1 by decide,
        show weightFin5 (v4Low 3) = 1 by decide, show weightFin5 (v4Low 4) = 1 by decide,
        show weightFin5 (v4Low 5) = 2 by decide, show weightFin5 (v4Low 6) = 2 by decide,
        show weightFin5 (v4Low 7) = 2 by decide, show weightFin5 (v4Low 8) = 2 by decide,
        show weightFin5 (v4Low 9) = 2 by decide, show weightFin5 (v4Low 10) = 2 by decide,
        show weightFin5 (v4Low 11) = 3 by decide, show weightFin5 (v4Low 12) = 3 by decide,
        show weightFin5 (v4Low 13) = 3 by decide, show weightFin5 (v4Low 14) = 3 by decide]

private theorem layerMap_regPsi_zero_pderiv_top4V [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    layerMap (regPsi (0 : Vertex 4 → K) (pderiv top4V Q)) = allDegA Q := by
  apply MvPolynomial.funext
  intro v
  rw [layerMap, eval_rename, eval_regPsi, add_zero]
  have hfn : embedV4 (v ∘ layerSlot) = fun w ↦ ![v 0, v 1, v 2, v 3, 0] (weightFin5 w) :=
    funext (embedV4_layerSlot_eq v)
  rw [hfn, eval_pderiv_top4V_layer_allDeg hMA]
  have hv : ![v 0, v 1, v 2, v 3] = v := by funext i; fin_cases i <;> rfl
  simp [hv]

private theorem layerMap_regPsi_zero_killVarBT_top4V [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    layerMap (regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)) = allDegB Q := by
  apply MvPolynomial.funext
  intro v
  rw [layerMap, eval_rename, eval_regPsi, add_zero]
  have hfn : embedV4 (v ∘ layerSlot) = fun w ↦ ![v 0, v 1, v 2, v 3, 0] (weightFin5 w) :=
    funext (embedV4_layerSlot_eq v)
  rw [hfn]
  have hQeq := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hevQ := congrArg (eval (fun w ↦ ![v 0, v 1, v 2, v 3, 0] (weightFin5 w))) hQeq
  have h4 : (![v 0, v 1, v 2, v 3, 0] : Fin 5 → K) 4 = 0 := rfl
  simp only [map_add, map_mul, eval_X, show weightFin5 top4V = 4 by decide, h4,
    zero_mul, add_zero] at hevQ
  rw [← hevQ, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
  simp only [map_add, map_mul, eval_rename, eval_X, h4, mul_zero, zero_add]
  exact congrArg (fun f ↦ eval f (allDegB Q)) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem pderiv_mem_idealOfVars_pow {n : ℕ} {P : MvPolynomial (Fin 15) K}
    (hP : P ∈ idealOfVars (Fin 15) K ^ (n + 1)) (i : Fin 15) :
    pderiv i P ∈ idealOfVars (Fin 15) K ^ n := by
  rw [RegCascade.mem_pow_iff_hc] at hP ⊢
  intro m hm
  ext d
  simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hdm
  · rw [coeff_pderiv]
    have hdeg : (d + Finsupp.single i 1).degree = m + 1 := by
      rw [map_add, Finsupp.degree_single, hdm]
    have h0 := congrArg (fun M : MvPolynomial (Fin 15) K ↦ M.coeff (d + Finsupp.single i 1))
      (hP (m + 1) (by omega))
    simp only [coeff_homogeneousComponent, hdeg, ite_true, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h0
    rw [h0, zero_mul]
  · rfl

private theorem pderiv_regPsi_eq (U : Vertex 4 → K) (r : Fin 15) (F : MvPolynomial (Vertex 4) K) :
    pderiv r (regPsi U F) = regPsi U (pderiv (v4Low r) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [regPsi]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp]
    have hvX : pderiv r (regPsi U (X v)) = regPsi U (pderiv (v4Low r) (X v)) := by
      by_cases hv : v = top4V
      · subst hv
        have hne : v4Low r ≠ top4V := v4Low_ne_top r
        simp [regPsi, regG15, v4LowIdx_top4V, pderiv_X, Pi.single_eq_of_ne' hne]
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        have hreg : regPsi U (X (v4Low s)) = X s + C (U (v4Low s)) := by
          simp [regPsi, regG15, v4LowIdx_v4Low]
        rw [hreg, map_add, pderiv_C, add_zero, pderiv_X, pderiv_X]
        by_cases hrs : s = r
        · subst hrs; simp
        · have hne : v4Low s ≠ v4Low r := fun hEq ↦ hrs (v4Low_injective hEq)
          simp [Pi.single_eq_of_ne hrs, Pi.single_eq_of_ne hne]
    rw [hvX, map_add, map_mul, map_mul]

/-! ### Section 3: Open Nondegeneracy Locus on `Sing {1,2}` -/

private def s12OpenPoly (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha Q) * allDegA Q *
    clearedGradX Q (lagW3 1) * clearedGradX Q (lagW3 2)

private theorem allDegA_ne_zero_of_alpha_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegA Q ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
    unfold allDegA
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
    rw [hr, hr]; ring
  rw [h0, map_zero] at h1
  exact hα (rename_injective _ (Fin.succ_injective 3) (by rw [← h1, map_zero]))

private theorem s12OpenPoly_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hT : SingW3SuppEq Q {1, 2}) :
    s12OpenPoly Q ≠ 0 := by
  have hα : allDegAlpha Q ≠ 0 := h.hα
  have hrα : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα (rename_injective _ (Fin.succ_injective 3) (by rw [hz, map_zero]))
  have hA : allDegA Q ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero hα
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hT 1).mpr (by decide)
  have hg2 : clearedGradX Q (lagW3 2) ≠ 0 := (hT 2).mpr (by decide)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hrα hA) hg1) hg2

private theorem nondeg_of_eval_s12OpenPoly {Q : MvPolynomial (Vertex 4) K}
    (hT : SingW3SuppEq Q {1, 2}) {x : Fin 4 → K} (hx : eval x (s12OpenPoly Q) ≠ 0) :
    NondegOnW3 Q {1, 2} x ∧
    normG Q x 0 = 0 ∧ normG Q x 3 = 0 ∧ normG Q x 1 ≠ 0 ∧ normG Q x 2 ≠ 0 := by
  simp only [s12OpenPoly, map_mul, eval_rename] at hx
  have h1 := left_ne_zero_of_mul hx
  have hg2_cl : eval x (clearedGradX Q (lagW3 2)) ≠ 0 := right_ne_zero_of_mul hx
  have h2 := left_ne_zero_of_mul h1
  have hg1_cl : eval x (clearedGradX Q (lagW3 1)) ≠ 0 := right_ne_zero_of_mul h1
  have hmid : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid] at h2
  have hα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul h2
  have hA : eval x (allDegA Q) ≠ 0 := right_ne_zero_of_mul h2
  have hnd : NondegOnW3 Q {1, 2} x := by
    refine ⟨hα, hA, fun q hq ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hg1_cl
    · exact hg2_cl
  have hgz (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) : normG Q x q = 0 := by
    have hev := eval_clearedGradX Q (lagW3 q) x hα
    rw [hq, map_zero] at hev
    have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hα)
    simp [normG, hp0]
  have hgn (q : Fin 4) (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) : normG Q x q ≠ 0 := by
    rw [eval_clearedGradX Q (lagW3 q) x hα] at hq
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hA
  refine ⟨hnd, hgz 0 (by_contra fun hne ↦ absurd ((hT 0).mp hne) (by decide)),
    hgz 3 (by_contra fun hne ↦ absurd ((hT 3).mp hne) (by decide)),
    hgn 1 hg1_cl, hgn 2 hg2_cl⟩

/-! ### Section 4: The Unconditional `Sing {1,2}` Core Elimination Theorem -/

/-- **Unconditional `Sing {1,2}` Core Elimination Theorem** (all ratios `ρ = g₂/g₁ ≠ 0`, all
degrees `d ≤ 16`): under `DoubleVAN` (`deltaMap 1` and `deltaMap 2` vanishing on `hatA, hatB`),
no `SingData Q` with `W₃` support `{1, 2}` can lie on the core (`normC = 0`, `normA = 0`). -/
theorem false_of_sing12_core_doubleVAN [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hcore : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      (∀ p : Fin 4, normC Q x p = 0) ∧ (∀ r : Fin 6, normA Q x r = 0))
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0) :
    False := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨phi⟩ := corePhiData_of_core h hT hcore
  -- Pick a base point `x0` in the nonempty open locus `s12OpenPoly Q ≠ 0`
  have hopen_ne : s12OpenPoly Q ≠ 0 := s12OpenPoly_ne_zero h hT
  have hx0_ex : ∃ x0 : Fin 4 → K, eval x0 (s12OpenPoly Q) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hopen_ne
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall x
  obtain ⟨x0, hx0⟩ := hx0_ex
  -- Slice `s12OpenPoly Q` at the fixed first coordinate `x0 0` to get `good ∈ K[u₀, u₁, u₂]`
  let good : MvPolynomial (Fin 3) K :=
    aeval ![C (x0 0), X 0, X 1, X 2] (s12OpenPoly Q)
  have hev_good (u : Fin 3 → K) :
      eval u good = eval ![x0 0, u 0, u 1, u 2] (s12OpenPoly Q) := by
    dsimp only [good]
    rw [RegCascade.eval_aeval_rc]
    exact congrArg (fun f ↦ eval f (s12OpenPoly Q)) (funext fun i ↦ by fin_cases i <;> simp)
  have hgood_ne : good ≠ 0 := by
    intro hz
    have h1 := congrArg (eval (midTriple x0)) hz
    rw [map_zero, hev_good] at h1
    have hvec : ![x0 0, midTriple x0 0, midTriple x0 1, midTriple x0 2] = x0 := by
      funext i; fin_cases i <;> rfl
    rw [hvec] at h1
    exact hx0 h1
  have hslice_data (u : Fin 3 → K) (hu : eval u good ≠ 0) :
      let x : Fin 4 → K := ![x0 0, u 0, u 1, u 2]
      eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧ eval x (allDegA Q) ≠ 0 ∧
      (∀ p : Fin 4, normC Q x p = 0) ∧ (∀ r : Fin 6, normA Q x r = 0) ∧
      normG Q x 0 = 0 ∧ normG Q x 3 = 0 ∧ normG Q x 1 ≠ 0 ∧ normG Q x 2 ≠ 0 := by
    intro x
    have hx_open : eval x (s12OpenPoly Q) ≠ 0 := by rwa [← hev_good]
    obtain ⟨hnd, hg0, hg3, hg1, hg2⟩ := nondeg_of_eval_s12OpenPoly hT hx_open
    obtain ⟨hc, ha⟩ := hcore x hnd
    exact ⟨hnd.1, hnd.2.1, hc, ha, hg0, hg3, hg1, hg2⟩
  -- Split into constant `φ` (`ρ = -1`) and nonconstant `φ`
  by_cases hconst : ∃ c0 : K, phi.p = Polynomial.C c0 * phi.q
  · -- **Case 1 (Constant `φ = c₀`):** `ord ≥ 5` for `F4 = c₀ ∂_{top} Q + kill_{top} Q`,
    -- differentiate in `l₁` (`index 12`), kill by degree `≤ 3` vs `(u₃ - c₀)⁴`, contradict `normG Q x0 1 ≠ 0`.
    obtain ⟨c0, hc0⟩ := hconst
    set F4 : MvPolynomial (Vertex 4) K := C c0 * pderiv top4V Q + killVarBT top4V Q
    have hF4_top : F4.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_C_mul_le _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le)
        (degreeOf_killVarBT_self top4V Q).le))
    have hF4_l1_top : (pderiv (v4Low 12) F4).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans hF4_top.le)
    let H : Polynomial (MvPolynomial (Fin 3) K) :=
      toPolyU3 (layerMap (pderiv 12 (regPsi (0 : Vertex 4 → K) F4)))
    have hH_dvd : (Polynomial.X - Polynomial.C (C c0 : MvPolynomial (Fin 3) K)) ^ 4 ∣ H := by
      have hd := graph_fourth_power_of_dense_jets (C c0 : MvPolynomial (Fin 3) K) 1 good
        one_ne_zero hgood_ne (fun _ _ h1 ↦ isUnit_of_dvd_one h1) H (by
        intro u hu _ j hj
        obtain ⟨hα, hA, hc, ha, hg0, hg3, hg1, hg2⟩ := hslice_data u hu
        set x : Fin 4 → K := ![x0 0, u 0, u 1, u 2]
        have hord5 := sing12_core_const_phi_order_ge_five h hT phi c0 hc0 hvan12 hvan23
          hα hA hc ha hg0 hg3 hg1 hg2
        have hF_eq : C c0 * centerA Q x + centerB Q x =
            regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) F4 := by
          simp [F4, centerA, centerB, upperPoint, map_add, map_mul, regPsi]
        rw [hF_eq] at hord5
        have hord4 : regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv (v4Low 12) F4) ∈
            idealOfVars (Fin 15) K ^ 4 := by
          rw [← pderiv_regPsi_eq]
          exact pderiv_mem_idealOfVars_pow hord5 12
        have hx4_c0 : x4Val Q x = c0 := by
          rw [phi.x4Val_eq_div hα, hc0, Polynomial.eval_mul, Polynomial.eval_C,
            mul_div_cancel_right₀ _ (phi.eval_q_ne_zero hα)]
        have hlay_eq : layU Q (x 0) (x 1) (x 2) (x 3) =
            topProfile (u 0) (u 1) (u 2) (fun _ ↦ c0) 0 := by
          simp [layU, hx4_c0, x]
        rw [hlay_eq] at hord4
        have hjet := normal_jets_of_order_four hF4_l1_top u c0 hord4 j hj
        rw [← pderiv_regPsi_eq] at hjet
        simpa [H] using hjet)
      simpa [map_one, one_mul] using hd
    have hF4_ma : ∀ r : Fin 15, (regPsi (0 : Vertex 4 → K) F4).degreeOf r ≤ 1 := by
      intro r
      have hregA : (regPsi (0 : Vertex 4 → K) (pderiv top4V Q)).degreeOf r ≤ 1 :=
        (degreeOf_regPsi_le 0 (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) r).trans
          ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))
      have hregB : (regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)).degreeOf r ≤ 1 :=
        (degreeOf_regPsi_le 0 (degreeOf_killVarBT_self top4V Q) r).trans
          ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (hMA _))
      simp only [F4, map_add, map_mul, regPsi, aeval_C, MvPolynomial.algebraMap_eq]
      exact (degreeOf_add_le r _ _).trans (max_le
        ((degreeOf_C_mul_le _ r c0).trans hregA) hregB)
    have hH_deg : H.natDegree ≤ 3 :=
      (toPolyU3_natDegree_le _).trans (multiaffine_l1_derivative_layer_degree _ hF4_ma)
    have hH_zero : H = 0 := constant_phi_derivative_kill (C c0) hH_deg hH_dvd
    have hlayer0 : layerMap (pderiv 12 (regPsi (0 : Vertex 4 → K) F4)) = 0 :=
      eq_zero_of_toPolyU3_eq_zero hH_zero
    rw [pderiv_regPsi_eq] at hlayer0
    -- Evaluate `hlayer0` at `x0` to get `eval (splitProfX Q x0) (pderiv (lagW3 1) Q) = 0`!
    obtain ⟨hnd0, -, -, hg1_0, -⟩ := nondeg_of_eval_s12OpenPoly hT hx0
    have hx4_0 : x4Val Q x0 = c0 := by
      rw [phi.x4Val_eq_div hnd0.1, hc0, Polynomial.eval_mul, Polynomial.eval_C,
        mul_div_cancel_right₀ _ (phi.eval_q_ne_zero hnd0.1)]
    have hev0 := congrArg (eval x0) hlayer0
    rw [map_zero, layerMap, eval_rename, eval_regPsi, add_zero] at hev0
    have hsp_eq : eval (splitProfX Q x0) (pderiv (v4Low 12) F4) =
        eval (embedV4 (x0 ∘ layerSlot)) (pderiv (v4Low 12) F4) := by
      change eval₂ (RingHom.id K) (splitProfX Q x0) (pderiv (v4Low 12) F4) =
        eval₂ (RingHom.id K) (embedV4 (x0 ∘ layerSlot)) (pderiv (v4Low 12) F4)
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF4_l1_top fun v hv ↦ ?_
      rw [embedV4_layerSlot_eq x0 v]
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      fin_cases r <;>
        simp [splitProfX, layerProfileLower, splitTuple,
          show weight (v4Low 0) = 0 by decide, show weightFin5 (v4Low 0) = 0 by decide,
          show weight (v4Low 1) = 1 by decide, show weightFin5 (v4Low 1) = 1 by decide,
          show weight (v4Low 2) = 1 by decide, show weightFin5 (v4Low 2) = 1 by decide,
          show weight (v4Low 3) = 1 by decide, show weightFin5 (v4Low 3) = 1 by decide,
          show weight (v4Low 4) = 1 by decide, show weightFin5 (v4Low 4) = 1 by decide,
          show weight (v4Low 5) = 2 by decide, show weightFin5 (v4Low 5) = 2 by decide,
          show weight (v4Low 6) = 2 by decide, show weightFin5 (v4Low 6) = 2 by decide,
          show weight (v4Low 7) = 2 by decide, show weightFin5 (v4Low 7) = 2 by decide,
          show weight (v4Low 8) = 2 by decide, show weightFin5 (v4Low 8) = 2 by decide,
          show weight (v4Low 9) = 2 by decide, show weightFin5 (v4Low 9) = 2 by decide,
          show weight (v4Low 10) = 2 by decide, show weightFin5 (v4Low 10) = 2 by decide,
          show weight (v4Low 11) = 3 by decide, show weightFin5 (v4Low 11) = 3 by decide,
          show weight (v4Low 12) = 3 by decide, show weightFin5 (v4Low 12) = 3 by decide,
          show weight (v4Low 13) = 3 by decide, show weightFin5 (v4Low 13) = 3 by decide,
          show weight (v4Low 14) = 3 by decide, show weightFin5 (v4Low 14) = 3 by decide]
    have hpdQ : eval (splitProfX Q x0) (pderiv (lagW3 1) Q) = 0 := by
      have hl1 : lagW3 1 = v4Low 12 := by decide
      rw [hl1]
      have hQsplit := congrArg (pderiv (v4Low 12)) (eq_killVarBT_add_X_mul_pderiv (hMA top4V))
      have hne_top : v4Low 12 ≠ top4V := v4Low_ne_top 12
      simp only [map_add, pderiv_mul, pderiv_X, Pi.single_eq_of_ne' hne_top, zero_mul, add_zero] at hQsplit
      have hevQ := congrArg (eval (splitProfX Q x0)) hQsplit
      simp only [map_add, map_mul, eval_X, map_zero, zero_add] at hevQ
      have htop_val : splitProfX Q x0 top4V = c0 := by
        simp [splitProfX, layerProfileLower, splitTuple, show weight top4V = 4 by decide, hx4_0]
      rw [htop_val] at hevQ
      rw [hevQ]
      have hF4_ev : eval (splitProfX Q x0) (pderiv (v4Low 12) F4) =
          c0 * eval (splitProfX Q x0) (pderiv (v4Low 12) (pderiv top4V Q)) +
            eval (splitProfX Q x0) (pderiv (v4Low 12) (killVarBT top4V Q)) := by
        simp [F4, map_add, pderiv_C_mul]
      rw [hsp_eq, hev0] at hF4_ev
      linear_combination -hF4_ev
    apply hg1_0
    simp [normG, hpdQ]
  · -- **Case 2 (Nonconstant `φ`):** both `fA` and `fB` have `deg_{u₃} ≤ 4` and are divisible by `E⁴`,
    -- so differentiating in `u₀` (via `ev0 1 - ev0 0`) shows `allDegAlpha` and `allDegBeta` are
    -- scalar multiples of `E⁴`, contradicting `α p(u₃) + β q(u₃) = 0` with `p/q` nonconstant.
    let pM : MvPolynomial (Fin 3) K := phi.p.eval₂ C (X 2)
    let qM : MvPolynomial (Fin 3) K := phi.q.eval₂ C (X 2)
    have hqM_ne : qM ≠ 0 := phi.eval₂_q_ne_zero (2 : Fin 3)
    have hcopM : IsRelPrime pM qM := phi.coprime_eval₂ (2 : Fin 3)
    let E : Polynomial (MvPolynomial (Fin 3) K) := Polynomial.C qM * Polynomial.X - Polynomial.C pM
    have hE_deg : E.natDegree = 1 := by
      have h1 : (Polynomial.C qM * Polynomial.X : Polynomial (MvPolynomial (Fin 3) K)).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X qM hqM_ne
      have h2 : (Polynomial.C pM : Polynomial (MvPolynomial (Fin 3) K)).natDegree = 0 :=
        Polynomial.natDegree_C pM
      rw [show E = Polynomial.C qM * Polynomial.X + (-Polynomial.C pM) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_neg, h1, h2]; omega
    let fA : Polynomial (MvPolynomial (Fin 3) K) :=
      toPolyU3 (layerMap (regPsi (0 : Vertex 4 → K) (pderiv top4V Q)))
    let fB : Polynomial (MvPolynomial (Fin 3) K) :=
      toPolyU3 (layerMap (regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)))
    have hdiv_both : E ^ 4 ∣ fA ∧ E ^ 4 ∣ fB := by
      have hev_pM (u : Fin 3 → K) : eval u pM = phi.p.eval (u 2) := by
        dsimp only [pM]
        induction phi.p using Polynomial.induction_on' with
        | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
        | monomial n c => simp [Polynomial.eval₂_monomial]
      have hev_qM (u : Fin 3 → K) : eval u qM = phi.q.eval (u 2) := by
        dsimp only [qM]
        induction phi.q using Polynomial.induction_on' with
        | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
        | monomial n c => simp [Polynomial.eval₂_monomial]
      have hjet_AB (u : Fin 3 → K) (hu : eval u good ≠ 0) :
          (∀ j < 4, (Polynomial.derivative^[j] fA).eval₂ (eval u) (eval u pM / eval u qM) = 0) ∧
          (∀ j < 4, (Polynomial.derivative^[j] fB).eval₂ (eval u) (eval u pM / eval u qM) = 0) := by
        obtain ⟨hα, hA, hc, ha, hg0, hg3, hg1, hg2⟩ := hslice_data u hu
        set x : Fin 4 → K := ![x0 0, u 0, u 1, u 2]
        obtain ⟨hordA, hordB⟩ := sing12_core_order_ge_four h hT phi hvan12 hvan23
          hα hA hc ha hg0 hg3 hg1 hg2
        have hx4 : x4Val Q x = eval u pM / eval u qM := by
          rw [phi.x4Val_eq_div hα, hev_pM, hev_qM]
          rfl
        have hlay_eq : layU Q (x 0) (x 1) (x 2) (x 3) =
            topProfile (u 0) (u 1) (u 2) (fun _ ↦ eval u pM / eval u qM) 0 := by
          have hvec : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
          simp [layU, hvec, hx4, x]
        rw [centerA, upperPoint, hlay_eq] at hordA
        rw [centerB, upperPoint, hlay_eq] at hordB
        exact ⟨normal_jets_of_order_four (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) u _ hordA,
          normal_jets_of_order_four (degreeOf_killVarBT_self top4V Q) u _ hordB⟩
      exact ⟨graph_fourth_power_of_dense_jets pM qM good hqM_ne hgood_ne hcopM fA
          (fun u hu _ j hj ↦ (hjet_AB u hu).1 j hj),
        graph_fourth_power_of_dense_jets pM qM good hqM_ne hgood_ne hcopM fB
          (fun u hu _ j hj ↦ (hjet_AB u hu).2 j hj)⟩
    have hfA_deg : fA.natDegree ≤ 4 :=
      (toPolyU3_natDegree_le _).trans (multiaffine_layer_degree _ fun r ↦
        (degreeOf_regPsi_le 0 (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) r).trans
          ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _)))
    have hfB_deg : fB.natDegree ≤ 4 :=
      (toPolyU3_natDegree_le _).trans (multiaffine_layer_degree _ fun r ↦
        (degreeOf_regPsi_le 0 (degreeOf_killVarBT_self top4V Q) r).trans
          ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (hMA _)))
    obtain ⟨cA, hcA⟩ := fourth_power_exhaustion hE_deg hfA_deg hdiv_both.1
    obtain ⟨cB, hcB⟩ := fourth_power_exhaustion hE_deg hfB_deg hdiv_both.2
    -- Identify `fA = toPolyU3 (allDegA Q)` and `fB = toPolyU3 (allDegB Q)`
    have hfA_eq : fA = toPolyU3 (allDegA Q) := by
      dsimp only [fA]; rw [layerMap_regPsi_zero_pderiv_top4V hMA]
    have hfB_eq : fB = toPolyU3 (allDegB Q) := by
      dsimp only [fB]; rw [layerMap_regPsi_zero_killVarBT_top4V hMA]
    -- Apply `ev0 1 - ev0 0` (fixing `X 1, X 2`, hence fixing `E`) to extract `allDegAlpha` & `allDegBeta`!
    let ev0 (a : K) : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
      (aeval ![C a, X 1, X 2]).toRingHom
    have hev0_C (a c : K) : ev0 a (C c) = C c := by simp [ev0]
    have hev0_X0 (a : K) : ev0 a (X 0) = C a := by simp [ev0]
    have hev0_X1 (a : K) : ev0 a (X 1) = X 1 := by simp [ev0]
    have hev0_X2 (a : K) : ev0 a (X 2) = X 2 := by simp [ev0]
    have hev0_poly (a : K) (g : Polynomial K) :
        ev0 a (g.eval₂ (C : K →+* MvPolynomial (Fin 3) K) (X 2)) =
          g.eval₂ (C : K →+* MvPolynomial (Fin 3) K) (X 2) := by
      induction g using Polynomial.induction_on' with
      | add f1 f2 h1 h2 => simp only [Polynomial.eval₂_add, map_add, h1, h2]
      | monomial n c => simp only [Polynomial.eval₂_monomial, map_mul, map_pow, hev0_C, hev0_X2]
    have hev0_E (a : K) : E.map (ev0 a) = E := by
      simp only [E, pM, qM, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        hev0_poly]
    have hev0_succ (a : K) (G : MvPolynomial (Fin 3) K) :
        (toPolyU3 (rename Fin.succ G)).map (ev0 a) = toPolyU3 (rename Fin.succ G) := by
      induction G using MvPolynomial.induction_on with
      | C c =>
        rw [rename_C, toPolyU3_C, Polynomial.map_C, hev0_C]
      | add f1 f2 h1 h2 => simp only [map_add, Polynomial.map_add, h1, h2]
      | mul_X f i hf =>
        rw [map_mul, map_mul, Polynomial.map_mul, hf]
        fin_cases i
        · change _ * (toPolyU3 (rename Fin.succ (X 0))).map (ev0 a) = _ * toPolyU3 (rename Fin.succ (X 0))
          rw [rename_X, show Fin.succ (0 : Fin 3) = (1 : Fin 3).castSucc from rfl,
            toPolyU3_X_castSucc, Polynomial.map_C, hev0_X1]
        · change _ * (toPolyU3 (rename Fin.succ (X 1))).map (ev0 a) = _ * toPolyU3 (rename Fin.succ (X 1))
          rw [rename_X, show Fin.succ (1 : Fin 3) = (2 : Fin 3).castSucc from rfl,
            toPolyU3_X_castSucc, Polynomial.map_C, hev0_X2]
        · change _ * (toPolyU3 (rename Fin.succ (X 2))).map (ev0 a) = _ * toPolyU3 (rename Fin.succ (X 2))
          rw [rename_X, show Fin.succ (2 : Fin 3) = 3 from rfl,
            toPolyU3_X3, Polynomial.map_X]
    have hdiff_AB (G1 G2 : MvPolynomial (Fin 3) K) (c : MvPolynomial (Fin 3) K)
        (hEq : toPolyU3 (rename Fin.succ G1 * X 0 + rename Fin.succ G2) = Polynomial.C c * E ^ 4) :
        toPolyU3 (rename Fin.succ G1) = Polynomial.C (ev0 1 c - ev0 0 c) * E ^ 4 := by
      have hmap (a : K) := congrArg (Polynomial.map (ev0 a)) hEq
      have hLHS (a : K) :
          (toPolyU3 (rename Fin.succ G1 * X 0 + rename Fin.succ G2)).map (ev0 a) =
            toPolyU3 (rename Fin.succ G1) * Polynomial.C (C a) + toPolyU3 (rename Fin.succ G2) := by
        rw [map_add, map_mul, show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
          toPolyU3_X_castSucc, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          hev0_succ, hev0_succ, hev0_X0]
      have hRHS (a : K) :
          (Polynomial.C c * E ^ 4).map (ev0 a) = Polynomial.C (ev0 a c) * E ^ 4 := by
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hev0_E]
      have h1 := hmap 1; rw [hLHS 1, hRHS 1] at h1
      have h0 := hmap 0; rw [hLHS 0, hRHS 0] at h0
      rw [map_one, Polynomial.C_1, mul_one] at h1
      rw [map_zero, Polynomial.C_0, mul_zero, zero_add] at h0
      rw [map_sub]
      linear_combination h1 - h0
    have hα_ex : toPolyU3 (rename Fin.succ (allDegAlpha Q)) =
        Polynomial.C (ev0 1 cA - ev0 0 cA) * E ^ 4 :=
      hdiff_AB (allDegAlpha Q) (allDegGamma Q) cA (hfA_eq.symm.trans hcA)
    have hβ_ex : toPolyU3 (rename Fin.succ (allDegBeta Q)) =
        Polynomial.C (ev0 1 cB - ev0 0 cB) * E ^ 4 :=
      hdiff_AB (allDegBeta Q) (allDegDelta Q) cB (hfB_eq.symm.trans hcB)
    -- Apply `toPolyU3 ∘ rename Fin.succ` to `allDegAlpha Q * phi.p(X 2) + allDegBeta Q * phi.q(X 2) = 0`!
    have hpoly_map (g : Polynomial K) :
        toPolyU3 (rename Fin.succ (g.eval₂ (C : K →+* MvPolynomial (Fin 3) K) (X 2))) =
          g.map (C : K →+* MvPolynomial (Fin 3) K) := by
      induction g using Polynomial.induction_on' with
      | add f1 f2 h1 h2 => simp [Polynomial.eval₂_add, map_add, Polynomial.map_add, h1, h2]
      | monomial n c =>
        rw [Polynomial.eval₂_monomial, map_mul, map_pow, rename_C, rename_X,
          show Fin.succ (2 : Fin 3) = 3 from rfl, map_mul, map_pow, toPolyU3_C, toPolyU3_X3,
          Polynomial.map_monomial, Polynomial.C_mul_X_pow_eq_monomial]
    have hrel := congrArg (fun M ↦ toPolyU3 (rename Fin.succ M)) phi.alpha_p_add_beta_q
    rw [map_zero, map_zero, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      hpoly_map, hpoly_map, hα_ex, hβ_ex] at hrel
    set a' : MvPolynomial (Fin 3) K := ev0 1 cA - ev0 0 cA
    set b' : MvPolynomial (Fin 3) K := ev0 1 cB - ev0 0 cB
    have hE4_ne : E ^ 4 ≠ 0 := by
      apply pow_ne_zero 4
      intro hE0
      rw [hE0, Polynomial.natDegree_zero] at hE_deg
      omega
    have hcancel : Polynomial.C a' * phi.p.map C + Polynomial.C b' * phi.q.map C = 0 := by
      have hfac : (Polynomial.C a' * phi.p.map C + Polynomial.C b' * phi.q.map C) * E ^ 4 = 0 := by
        linear_combination hrel
      exact (mul_eq_zero.mp hfac).resolve_right hE4_ne
    have ha'_ne : a' ≠ 0 := by
      intro ha0
      rw [ha0, Polynomial.C_0, zero_mul] at hα_ex
      have h0 := eq_zero_of_toPolyU3_eq_zero hα_ex
      exact h.hα (rename_injective _ (Fin.succ_injective 3) (by rw [h0, map_zero]))
    have hz_ex : ∃ z : Fin 3 → K, eval z a' ≠ 0 := by
      by_contra hall
      push Not at hall
      apply ha'_ne
      apply MvPolynomial.funext
      intro z
      rw [map_zero]
      exact hall z
    obtain ⟨z, hz⟩ := hz_ex
    have hevz := congrArg (Polynomial.map (eval z)) hcancel
    have hmap_comp (g : Polynomial K) :
        (g.map (C : K →+* MvPolynomial (Fin 3) K)).map (eval z) = g := by
      rw [Polynomial.map_map]
      have hid : (eval z).comp (C : K →+* MvPolynomial (Fin 3) K) = RingHom.id K := by
        ext c; simp
      rw [hid, Polynomial.map_id]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_zero,
      hmap_comp] at hevz
    apply hconst
    refine ⟨-(eval z b') / eval z a', ?_⟩
    apply mul_left_cancel₀ (show (Polynomial.C (eval z a') : Polynomial K) ≠ 0 from
      Polynomial.C_ne_zero.mpr hz)
    have hmul_c : Polynomial.C (eval z a') * Polynomial.C (-(eval z b') / eval z a') =
        -Polynomial.C (eval z b') := by
      rw [← Polynomial.C_mul, mul_div_cancel₀ _ hz, Polynomial.C_neg]
    calc
      Polynomial.C (eval z a') * phi.p = -(Polynomial.C (eval z b') * phi.q) := by
        linear_combination hevz
      _ = Polynomial.C (eval z a') * (Polynomial.C (-(eval z b') / eval z a') * phi.q) := by
        rw [← mul_assoc, hmul_c]; ring

/-- Equivalent negated-link wrapper of `false_of_sing12_core_doubleVAN`: rules out the `Sing {1,2}`
core whenever neither `LINK(12)` (`deltaMap 1`) nor `LINK(23)` (`deltaMap 2`) fires. -/
theorem false_of_sing12_core_not_links12_23 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hcore : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      (∀ p : Fin 4, normC Q x p = 0) ∧ (∀ r : Fin 6, normA Q x r = 0))
    (hno12 : ¬ ∃ d : Fin 5, deltaMap 1 (hatA Q d) ≠ 0 ∨ deltaMap 1 (hatB Q d) ≠ 0)
    (hno23 : ¬ ∃ d : Fin 5, deltaMap 2 (hatA Q d) ≠ 0 ∨ deltaMap 2 (hatB Q d) ≠ 0) :
    False := by
  refine false_of_sing12_core_doubleVAN h hT hcore ?_ ?_
  · intro d
    constructor <;> by_contra hne
    · exact hno12 ⟨d, Or.inl hne⟩
    · exact hno12 ⟨d, Or.inr hne⟩
  · intro d
    constructor <;> by_contra hne
    · exact hno23 ⟨d, Or.inl hne⟩
    · exact hno23 ⟨d, Or.inr hne⟩

#print axioms false_of_sing12_core_doubleVAN
#print axioms false_of_sing12_core_not_links12_23

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
