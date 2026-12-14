module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepKernelClassAllDeg

/-!
# Complete All-Degree Closure of World I Rank ≥ 2 (`d ≤ 16`)

This module closes **100% of the Rank-≥ 2 branch of World I** (`allDegAlpha P ≠ 0`,
`allDegDisc P = 0`, `wronskian0 P ≠ 0`, `wronskian0 (complementPoly P) ≠ 0`,
`clearedAlpha1 P ≠ 0`, `clearedA1 P = 0`, `clearedB1 P = 0`) for EVERY `AllDegCandidate P`
of arbitrary degree `d ≤ 16` over a characteristic-zero field `K` (NO `IsQuadric` and NO
`E1Edge` needed!):

1. **Universal `S₁(0) = W₀ / α` Identity (`sum_w1_pderiv_bot4V_oneStepProfY_eq_wronskian0`):**
   At any point `y = oneStepProfY P x c` with `eval y (pderiv bot4V P) = 0`:
   `α(midTriple (shift4Val P x)) * ∑ k : Fin 4, eval y (pderiv (singV k) (pderiv bot4V P)) =
      wronskian0 P (midTriple (shift4Val P x))`.
   By shift dominance in World I (`clearedW0Shift_ne_zero`), `S₁(0) ≠ 0` on a nonempty
   Zariski-open locus of `x`!
2. **Case 1 (`wronskian2 P ≠ 0`) via 8-Line Annihilation (`rank_le_one_of_worldI_wronskian2_ne_zero`):**
   From `hasLeftKernelK_of_allDeg_rank2`, `allDeg_oneStep_rank2_fullSingular_and_factor`, and
   `facet0_or_rev_of_lagW3_ne_zero`, up to `revDirPoly` we have `∀ v, v 0 = false → g v = 0`
   and `g (pairV 0 3) = 0`. Evaluating `hessFormK i = LFormK g h1 i * F` on `e₂, e₃, e₄` and
   four pairs annihilates `H_{bot4V, singV k} = 0` for all `k : Fin 4`, contradicting `S₁(0) ≠ 0`!
3. **Subcase 2a (`wronskian1 P ≠ 0`) via `REV` (`wronskian2_complementPoly_ne_zero_of_wronskian1_ne_zero`):**
   Corner reversal `complementPoly P` transforms `wronskian1 P ≠ 0` into `wronskian2 (REV P) ≠ 0`,
   reducing immediately to Case 1 (or Rank ≤ 1 for `REV P`).
4. **Subcase 2b (`wronskian1 P = 0 ∧ wronskian2 P = 0`) via `5 c₂ = 2 c₂` / `F[pair] = 0`
   (`rank_le_one_of_worldI_wronskian1_2_eq_zero`):**
   `sing_only_of_c_d_zero` forces `g` to be supported strictly on weight-1 singletons and makes
   `y(x) = (x₁, x₂, x₃, φ(x₁), φ(x₂))` an identical full singular point. Differentiating w.r.t.
   `x₂` gives `S₁(v) = c₂ * h₁(v)` (`c₂ ≠ 0`) and `∑ k, h₁ (singV k) = 0`.
   - If all 5 `L_i ≠ 0`: `F(u₂) = c₂` and `F(u₂^{(i)}) = c₂` give `5 c₂ = 2 c₂`, contradicting `CharZero K`.
   - If some `L_{i₀} = 0`: `h₁(singV) = 0` and at least 3 faces have `L_i ≠ 0`, forcing `F[pair] = 0`
     for all 10 pairs, hence `F(u₂) = 0`, contradicting `F(u₂) = c₂ ≠ 0`!
5. **Main Export (`exists_worldI_rank_le_one_of_worldI`):**
   Every World I `AllDegCandidate` (or its `REV`) has `rank(LFormK g h1) ≤ 1` at EVERY good `x`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
  (singV pairV ell zeroDiagMat singletonBlock singletonBlock_row_sub
   revVertex revInitVertex singInit revDirPoly revDirPoly_involutive
   eval_revDirPoly pderiv_revDirPoly degreeOf_revDirPoly isMultiAffine_revDirPoly
   revVertex_singV revVertex_lagW3 revVertex_involutive weight_revVertex
   consistent5_revDirPoly)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Polynomial & PowerSeries Differentiation Helpers, `S₁(0)` Identity & `revDirPoly` Symmetry -/

section WorldIS1Identity

variable {K : Type*} [Field K]

/-- The `x₂`-Wronskian `W₁(P) := α ∂₁ β - β ∂₁ α ∈ K[Fin 3]`. -/
def wronskian1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P)

private theorem coeff_zero_eval₂_PS_w1 {σ : Type*} (Q : MvPolynomial σ K) (f : σ → PowerSeries K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C f Q) =
      MvPolynomial.eval (fun v ↦ PowerSeries.coeff 0 (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hp]
    simp

/-- Exact first-order chain rule in `PowerSeries K` for ANY multivariate polynomial `Q`. -/
theorem coeff_one_eval₂_PS_w1 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPolynomial σ K) (f : σ → PowerSeries K) :
    PowerSeries.coeff 1 (eval₂ PowerSeries.C f Q) =
      ∑ v : σ, MvPolynomial.eval (fun w ↦ PowerSeries.coeff 0 (f w)) (pderiv v Q) *
        PowerSeries.coeff 1 (f v) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, map_add, hp, hq, ← Finset.sum_add_distrib, add_mul]
  | mul_X p v ih =>
    rw [eval₂_mul, eval₂_X, PowerSeries.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), ih, coeff_zero_eval₂_PS_w1]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
      add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [Finset.sum_mul]
    congr 1
    · rw [Finset.sum_eq_single v]
      · simp
      · intro x _ hxv; simp [Ne.symm hxv]
      · intro h; exact absurd (Finset.mem_univ v) h
    · refine Finset.sum_congr rfl fun x _ ↦ by ring

private theorem pderiv_comm_w1 {σ : Type*} [DecidableEq σ] (u v : σ) (Q : MvPolynomial σ K) :
    pderiv u (pderiv v Q) = pderiv v (pderiv u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, ih, Pi.single_apply]
    split_ifs <;> simp_all <;> ring

private theorem oneStepProfY_eq_weightFin5 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c : K) :
    oneStepProfY P x c =
      fun v ↦ (![x 1, x 2, x 3, x4Val P x, c] : Fin 5 → K) (weightFin5 v) := rfl

private theorem pderiv_zero_layerPoly_eq (P : MvPolynomial (Vertex 4) K) :
    pderiv (0 : Fin 5) (layerPoly P) = layerPoly (pderiv bot4V P) := by
  have hbot : ∀ v : Vertex 4, weightFin5 v = 0 ↔ v = bot4V := fun v ↦ by revert v; decide
  induction P using MvPolynomial.induction_on with
  | C a => simp [layerPoly]
  | add p q hp hq =>
    show pderiv (0 : Fin 5) (layerPoly (p + q)) = layerPoly (pderiv bot4V (p + q))
    rw [show layerPoly (p + q) = layerPoly p + layerPoly q from map_add _ p q,
      map_add, hp, hq, map_add, show layerPoly (pderiv bot4V p + pderiv bot4V q) =
        layerPoly (pderiv bot4V p) + layerPoly (pderiv bot4V q) from map_add _ _ _]
  | mul_X p v ih =>
    simp only [layerPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul,
      map_add, Pi.single_apply] at ih ⊢
    by_cases hv : v = bot4V
    · subst hv
      have hw : weightFin5 bot4V = 0 := by decide
      simp [hw, ih]
    · have hw : weightFin5 v ≠ 0 := fun h ↦ hv ((hbot v).mp h)
      simp [hv, hw, ih]

private theorem pderiv_four_layerPoly_eq (P : MvPolynomial (Vertex 4) K) :
    pderiv (4 : Fin 5) (layerPoly P) = layerPoly (pderiv top4V P) := by
  have htop : ∀ v : Vertex 4, weightFin5 v = 4 ↔ v = top4V := fun v ↦ by revert v; decide
  induction P using MvPolynomial.induction_on with
  | C a => simp [layerPoly]
  | add p q hp hq =>
    show pderiv (4 : Fin 5) (layerPoly (p + q)) = layerPoly (pderiv top4V (p + q))
    rw [show layerPoly (p + q) = layerPoly p + layerPoly q from map_add _ p q,
      map_add, hp, hq, map_add, show layerPoly (pderiv top4V p + pderiv top4V q) =
        layerPoly (pderiv top4V p) + layerPoly (pderiv top4V q) from map_add _ _ _]
  | mul_X p v ih =>
    simp only [layerPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul,
      map_add, Pi.single_apply] at ih ⊢
    by_cases hv : v = top4V
    · subst hv
      have hw : weightFin5 top4V = 4 := by decide
      simp [hw, ih]
    · have hw : weightFin5 v ≠ 4 := fun h ↦ hv ((htop v).mp h)
      simp [hv, hw, ih]

private theorem layerPoly_pderiv_bot4V_eq {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    layerPoly (pderiv bot4V P) =
      rename midToFin5 (allDegAlpha P) * X 4 + rename midToFin5 (allDegBeta P) := by
  rw [← pderiv_zero_layerPoly_eq, layerPoly_eq_allDegDecomp hMA]
  have hdeg (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 5) (rename midToFin5 G) = 0 := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      have hne : midToFin5 j ≠ 0 := by fin_cases j <;> decide
      simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hne, ih]
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hdeg,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 0),
    mul_zero, add_zero, zero_add, mul_one]
  ring

private theorem layerPoly_pderiv_top4V_eq {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    layerPoly (pderiv top4V P) =
      rename midToFin5 (allDegAlpha P) * X 0 + rename midToFin5 (allDegGamma P) := by
  rw [← pderiv_four_layerPoly_eq, layerPoly_eq_allDegDecomp hMA]
  have hdeg (G : MvPolynomial (Fin 3) K) : pderiv (4 : Fin 5) (rename midToFin5 G) = 0 := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      have hne : midToFin5 j ≠ 4 := by fin_cases j <;> decide
      simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hne, ih]
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hdeg, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 4), mul_zero, add_zero, mul_one]

private theorem pderiv_midToFin5_rename (k : Fin 3) (G : MvPolynomial (Fin 3) K) :
    pderiv (midToFin5 k) (rename midToFin5 G) = rename midToFin5 (pderiv k G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
    have hinj : Function.Injective midToFin5 := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp [midToFin5] at h ⊢
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : midToFin5 j ≠ midToFin5 k := fun h ↦ hjk (hinj h)
      simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hne]

private theorem eval_layerPoly_eq (Q : MvPolynomial (Vertex 4) K) (z : Fin 5 → K) :
    MvPolynomial.eval z (layerPoly Q) = MvPolynomial.eval (fun v ↦ z (weightFin5 v)) Q :=
  eval_layerPoly Q z

/-- Exact evaluation of `∂_{bot4V} P` on `oneStepProfY P x c`. -/
theorem eval_pderiv_bot4V_oneStepProfY {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (c : K) :
    MvPolynomial.eval (oneStepProfY P x c) (pderiv bot4V P) =
      MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) * c +
      MvPolynomial.eval (midTriple (shift4Val P x)) (allDegBeta P) := by
  let z : Fin 5 → K := ![x 1, x 2, x 3, x4Val P x, c]
  have hz_mid : (z ∘ midToFin5) = midTriple (shift4Val P x) := by funext i; fin_cases i <;> rfl
  rw [oneStepProfY_eq_weightFin5, ← eval_layerPoly_eq, layerPoly_pderiv_bot4V_eq hMA,
    map_add, map_mul, eval_rename, eval_rename, eval_X, hz_mid]
  rfl

/-- Exact evaluation of `h₁(bot4V) = ∂_{bot4V} ∂_{top4V} P(oneStepProfY P x 0) = α(midTriple (shift4Val P x))`. -/
theorem eval_pderiv_bot4V_pderiv_top4V_oneStepProfY {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) :
    MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
      MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) := by
  let z : Fin 5 → K := ![x 1, x 2, x 3, x4Val P x, 0]
  have hz_mid : (z ∘ midToFin5) = midTriple (shift4Val P x) := by funext i; fin_cases i <;> rfl
  have hdeg (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 5) (rename midToFin5 G) = 0 := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      have hne : midToFin5 j ≠ 0 := by fin_cases j <;> decide
      simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hne, ih]
  rw [oneStepProfY_eq_weightFin5, ← eval_layerPoly_eq, ← pderiv_zero_layerPoly_eq,
    layerPoly_pderiv_top4V_eq hMA, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    hdeg, hdeg, Pi.single_eq_same, smul_zero, mul_one, add_zero, add_zero, eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f (allDegAlpha P)) hz_mid

/-- **Universal `S₁(0) = W₀ / α` Identity (ALL degrees `d ≤ 16`):**
at ANY point `y = oneStepProfY P x c` where `∂_{bot4V} P(y) = 0`:
`α(midTriple (shift4Val P x)) * ∑ k : Fin 4, ∂_{singV k} ∂_{bot4V} P(y) =
  W₀(midTriple (shift4Val P x))`! -/
theorem sum_w1_pderiv_bot4V_oneStepProfY_eq_wronskian0
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (c : K)
    (hbot : MvPolynomial.eval (oneStepProfY P x c) (pderiv bot4V P) = 0) :
    MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) *
        (∑ k : Fin 4, MvPolynomial.eval (oneStepProfY P x c) (pderiv (singV k) (pderiv bot4V P))) =
      MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) := by
  let z : Fin 5 → K := ![x 1, x 2, x 3, x4Val P x, c]
  have hz_mid : (z ∘ midToFin5) = midTriple (shift4Val P x) := by funext i; fin_cases i <;> rfl
  have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 0) =
      {singV 0, singV 1, singV 2, singV 3} := by
    ext v; revert v; decide
  have hsum_eq : (∑ k : Fin 4, MvPolynomial.eval (oneStepProfY P x c) (pderiv (singV k) (pderiv bot4V P))) =
      MvPolynomial.eval z (pderiv (midToFin5 0) (layerPoly (pderiv bot4V P))) := by
    rw [pderiv_midToFin5_layerPoly, map_sum, hset,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_four]
    simp only [eval_allDegLayerGrad, oneStepProfY_eq_weightFin5, z]
    ring
  rw [hsum_eq, layerPoly_pderiv_bot4V_eq hMA, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ midToFin5 0), mul_zero, zero_add,
    pderiv_midToFin5_rename, pderiv_midToFin5_rename, map_add, smul_eq_mul, map_mul, eval_rename,
    eval_rename, eval_X]
  rw [hz_mid]
  rw [eval_pderiv_bot4V_oneStepProfY hMA] at hbot
  unfold wronskian0
  simp only [map_sub, map_mul]
  have hz4 : z 4 = c := rfl
  rw [hz4]
  linear_combination MvPolynomial.eval (midTriple (shift4Val P x)) (pderiv 0 (allDegAlpha P)) * hbot

/-- Cleared numerator of `wronskian0 P (midTriple (shift4Val P x))` in `K[Fin 4]`. -/
def clearedW0Shift (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P)
    (rename (fun i : Fin 3 ↦ match i with | 0 => (2 : Fin 5) | 1 => 3 | 2 => 4) (wronskian0 P))

theorem eval_clearedW0Shift (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0) :
    MvPolynomial.eval x (clearedW0Shift P) =
      (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^
        (rename (fun i : Fin 3 ↦ match i with | 0 => (2 : Fin 5) | 1 => 3 | 2 => 4)
          (wronskian0 P)).totalDegree *
      MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) := by
  unfold clearedW0Shift
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  congr 1
  exact congrArg (fun f ↦ MvPolynomial.eval f (wronskian0 P)) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem eval_aeval_poly_w1 {σ : Type*} [Fintype σ]
    (f : σ → Polynomial K) (p : MvPolynomial σ K) (t : K) :
    (aeval f p).eval t = MvPolynomial.eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

/-- **Shift Dominance in World I (`CharZero K`):**
if `allDegAlpha P ≠ 0` and `wronskian0 P ≠ 0`, then `clearedW0Shift P ≠ 0`!
(Since `φ_P(x₁, x₂, x₃)` genuinely depends on `x₁`, it takes infinitely many values as `x₁`
varies for fixed generic `(x₂, x₃)`, avoiding the finitely many roots of `t ↦ W₀(x₂, x₃, t)`.) -/
theorem clearedW0Shift_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hW0 : wronskian0 P ≠ 0) :
    clearedW0Shift P ≠ 0 := by
  classical
  -- Step 1: Pick `u : Fin 3 → K` where `W₀(u) ≠ 0`, AND `v : Fin 3 → K` where
  -- `W₀(v 1, v 2, u 2) ≠ 0` and `(α * W₀)(v) ≠ 0`!
  -- Even simpler: pick `y : Fin 3 → K` where `W₀(y 0, y 1, y 2) ≠ 0`, wait: we need `(x₂, x₃)`
  -- so `t ↦ W₀(x₂, x₃, t)` is nonzero AND `x₁ ↦ (α * W₀)(x₁, x₂, x₃)` is nonzero!
  -- Look at the product polynomial `G(x₁, x₂, x₃, t) = α(x₁, x₂, x₃) * W₀(x₁, x₂, x₃) * W₀(x₂, x₃, t)` in `K[Fin 4]`!
  let G1 : MvPolynomial (Fin 4) K := rename (Fin.castSucc : Fin 3 → Fin 4) (allDegAlpha P * wronskian0 P)
  let G2 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (wronskian0 P)
  have hG1 : G1 ≠ 0 := fun h0 ↦ mul_ne_zero hα hW0
    ((MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)) (by simpa [G1] using h0))
  have hG2 : G2 ≠ 0 := fun h0 ↦ hW0
    ((MvPolynomial.rename_injective _ (Fin.succ_injective 3)) (by simpa [G2] using h0))
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1 hG2)
  rw [map_mul, mul_ne_zero_iff] at hz
  -- Set `x₂ := z 1`, `x₃ := z 2`. Then `q(t) := W₀(x₂, x₃, t)` is nonzero (since `q(z 3) ≠ 0`)!
  let qLine : Fin 3 → Polynomial K := ![Polynomial.C (z 1), Polynomial.C (z 2), Polynomial.X]
  let qPoly : Polynomial K := aeval qLine (wronskian0 P)
  have hq_eval (t : K) : qPoly.eval t = MvPolynomial.eval ![z 1, z 2, t] (wronskian0 P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun f ↦ MvPolynomial.eval f (wronskian0 P)) (funext fun i ↦ by fin_cases i <;> simp [qLine])
  have hq_ne : qPoly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (z 3)) h0
    rw [hq_eval, Polynomial.eval_zero] at hev
    have h2 : MvPolynomial.eval ![z 1, z 2, z 3] (wronskian0 P) ≠ 0 := by
      have := hz.2; simp only [G2, eval_rename] at this
      have heq : (z ∘ (Fin.succ : Fin 3 → Fin 4)) = ![z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
      rwa [heq] at this
    exact h2 hev
  -- Also `x₁ ↦ α(x₁, z 1, z 2)` and `x₁ ↦ W₀(x₁, z 1, z 2)` are nonzero polynomials!
  let xLine : Fin 3 → Polynomial K := ![Polynomial.X, Polynomial.C (z 1), Polynomial.C (z 2)]
  let αPoly : Polynomial K := aeval xLine (allDegAlpha P)
  let βPoly : Polynomial K := aeval xLine (allDegBeta P)
  let w0Poly : Polynomial K := aeval xLine (wronskian0 P)
  have hα_eval (t : K) : αPoly.eval t = MvPolynomial.eval ![t, z 1, z 2] (allDegAlpha P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun f ↦ MvPolynomial.eval f (allDegAlpha P)) (funext fun i ↦ by fin_cases i <;> simp [xLine])
  have hβ_eval (t : K) : βPoly.eval t = MvPolynomial.eval ![t, z 1, z 2] (allDegBeta P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun f ↦ MvPolynomial.eval f (allDegBeta P)) (funext fun i ↦ by fin_cases i <;> simp [xLine])
  have hw0_eval (t : K) : w0Poly.eval t = MvPolynomial.eval ![t, z 1, z 2] (wronskian0 P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun f ↦ MvPolynomial.eval f (wronskian0 P)) (funext fun i ↦ by fin_cases i <;> simp [xLine])
  have h1ne : MvPolynomial.eval ![z 0, z 1, z 2] (allDegAlpha P * wronskian0 P) ≠ 0 := by
    have := hz.1; simp only [G1, eval_rename] at this
    have heq : (z ∘ (Fin.castSucc : Fin 3 → Fin 4)) = ![z 0, z 1, z 2] := by funext i; fin_cases i <;> rfl
    rwa [heq] at this
  rw [map_mul, mul_ne_zero_iff] at h1ne
  have hαPoly_ne : αPoly ≠ 0 := fun h0 ↦ h1ne.1 (by rw [← hα_eval (z 0), h0, Polynomial.eval_zero])
  have hw0Poly_ne : w0Poly ≠ 0 := fun h0 ↦ h1ne.2 (by rw [← hw0_eval (z 0), h0, Polynomial.eval_zero])
  -- Now suppose `clearedW0Shift P = 0`!
  intro hcl0
  -- For EVERY `x₁ ∈ K` with `αPoly.eval x₁ ≠ 0`, `qPoly.eval (-βPoly.eval x₁ / αPoly.eval x₁) = 0`!
  -- Therefore `αPoly.eval x₁ = 0` OR `∃ r ∈ qPoly.roots, βPoly.eval x₁ + r * αPoly.eval x₁ = 0`!
  -- Hence the single univariate polynomial `αPoly * ∏ r ∈ qPoly.roots.toFinset, (βPoly + C r * αPoly)`
  -- vanishes at EVERY `x₁ ∈ K`, so it is `0`!
  let Rprod : Polynomial K := αPoly * ∏ r ∈ qPoly.roots.toFinset, (βPoly + Polynomial.C r * αPoly)
  have hR_zero : Rprod = 0 := by
    by_contra hRne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Rprod.roots.toFinset
    have hRt : Rprod.eval t ≠ 0 := fun h0 ↦
      ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr h0))
    have hαt : αPoly.eval t ≠ 0 := by
      intro h0; apply hRt; simp [Rprod, h0]
    let x : Fin 4 → K := ![0, t, z 1, z 2]
    have hmidx : midTriple x = ![t, z 1, z 2] := by funext i; fin_cases i <;> rfl
    have hαx : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0 := by
      rw [hmidx, ← hα_eval]; exact hαt
    have h0 := congrArg (MvPolynomial.eval x) hcl0
    rw [eval_clearedW0Shift P x hαx, map_zero] at h0
    have hW0_sh : MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    have hms : midTriple (shift4Val P x) = ![z 1, z 2, x4Val P x] := by funext i; fin_cases i <;> rfl
    rw [hms, ← hq_eval] at hW0_sh
    have hmem : x4Val P x ∈ qPoly.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hW0_sh)
    have hfac0 : (βPoly + Polynomial.C (x4Val P x) * αPoly).eval t = 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hβ_eval, hα_eval]
      have hx4 : x4Val P x = -MvPolynomial.eval ![t, z 1, z 2] (allDegBeta P) /
          MvPolynomial.eval ![t, z 1, z 2] (allDegAlpha P) := by
        unfold x4Val; rw [hmidx]
      rw [hx4]
      have hα_ne' : MvPolynomial.eval ![t, z 1, z 2] (allDegAlpha P) ≠ 0 := by
        rw [← hα_eval]; exact hαt
      field_simp [hα_ne']; ring
    apply hRt
    simp only [Rprod, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero hmem hfac0, mul_zero]
  have hprod0 : ∏ r ∈ qPoly.roots.toFinset, (βPoly + Polynomial.C r * αPoly) = 0 :=
    (mul_eq_zero.mp hR_zero).resolve_left hαPoly_ne
  obtain ⟨r, _, hr0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  -- `βPoly = -C r * αPoly` implies `w0Poly = αPoly * βPoly' - βPoly * αPoly' = 0`, contradicting `hw0Poly_ne`!
  have hderiv_eq (G : MvPolynomial (Fin 3) K) :
      (aeval xLine G).derivative = aeval xLine (pderiv 0 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X,
        smul_eq_mul, map_add, ih, Pi.single_apply]
      fin_cases i <;> simp [xLine, Polynomial.derivative_X, Polynomial.derivative_C] <;> ring
  have hw0_eq : w0Poly = αPoly * βPoly.derivative - βPoly * αPoly.derivative := by
    simp only [w0Poly, wronskian0, map_sub, map_mul, hderiv_eq, αPoly, βPoly]
  have hβ_eq : βPoly = -(Polynomial.C r * αPoly) := eq_neg_of_add_eq_zero_left hr0
  apply hw0Poly_ne
  rw [hw0_eq, hβ_eq, Polynomial.derivative_neg, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add]
  ring

theorem x4Val_revDirPoly (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    x4Val (revDirPoly P) x = x4Val P x := by
  unfold x4Val; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]

theorem splitProfX_revDirPoly (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    splitProfX (revDirPoly P) x = splitProfX P x := by
  rw [splitProfX_eq_weightFin5, splitProfX_eq_weightFin5, x4Val_revDirPoly]

theorem oneStepProfY_revDirPoly (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (c : K) :
    oneStepProfY (revDirPoly P) x c = oneStepProfY P x c := by
  funext v; simp [oneStepProfY, x4Val_revDirPoly]

end WorldIS1Identity

/-! ## 2. The 8-Line `S₁(0) = 0` Annihilation & Case 1 (`W₂ ≠ 0`) Closure -/

section Case1Annihilation

variable {K : Type*} [Field K]

abbrev vtxKey (v : Vertex 4) : Fin 16 := Fintype.equivFin (Vertex 4) v

def pairInitW1 (a b : Fin 5) : Cube.InitialVertex 4 :=
  ⟨update (update (fun _ ↦ false) a true) b true, by revert a b; decide⟩

/-- Evaluate `hessFormK P y g i` at any vector `u : Cube.InitialData 4 K` directly as a double sum. -/
theorem eval_hessFormK_eq (P : MvPolynomial (Vertex 4) K) (y g : Vertex 4 → K)
    (i : Fin 5) (u : Cube.InitialData 4 K) :
    MvPolynomial.eval u (hessFormK P y g i) =
      ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ vtxKey v < vtxKey w),
          MvPolynomial.eval y (pderiv v (pderiv w P)) *
            MvPolynomial.eval u (UFormK g i v) * MvPolynomial.eval u (UFormK g i w) := by
  unfold hessFormK hessPoly
  rw [eval_eval₂]
  have hid : (MvPolynomial.eval u).comp C = RingHom.id K := by ext a; simp
  rw [hid]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.id_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ rfl

/-- Symmetric polar bilinear identity for `hessFormK P y g i = LFormK g h1 i * F`:
for ANY `u₁ u₂ : Cube.InitialData 4 K`,
`B_hess(i; u₁, u₂) = L_i(u₁) * F(u₂) + L_i(u₂) * F(u₁)`! -/
theorem polar_hessFormK_eq_of_factor {P : MvPolynomial (Vertex 4) K} {y g h1 : Vertex 4 → K}
    {F : MvPolynomial (Cube.InitialVertex 4) K} (hF : IsLinearInitForm F)
    {i : Fin 5} (hfac : hessFormK P y g i = LFormK g h1 i * F)
    (u₁ u₂ : Cube.InitialData 4 K) :
    (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
      ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ vtxKey v < vtxKey w),
        MvPolynomial.eval y (pderiv v (pderiv w P)) *
          (MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w) +
           MvPolynomial.eval u₂ (UFormK g i v) * MvPolynomial.eval u₁ (UFormK g i w))) =
      MvPolynomial.eval u₁ (LFormK g h1 i) * MvPolynomial.eval u₂ F +
      MvPolynomial.eval u₂ (LFormK g h1 i) * MvPolynomial.eval u₁ F := by
  have hev_lin {Q : MvPolynomial (Cube.InitialVertex 4) K} (hQ : IsLinearInitForm Q) :
      MvPolynomial.eval (fun M ↦ u₁ M + u₂ M) Q = MvPolynomial.eval u₁ Q + MvPolynomial.eval u₂ Q := by
    obtain ⟨c, rfl⟩ := hQ
    simp only [map_sum, map_mul, eval_C, eval_X, mul_add, Finset.sum_add_distrib]
  have hu12 := congrArg (MvPolynomial.eval (fun M ↦ u₁ M + u₂ M)) hfac
  have hu1 := congrArg (MvPolynomial.eval u₁) hfac
  have hu2 := congrArg (MvPolynomial.eval u₂) hfac
  rw [map_mul, hev_lin (LFormK_isLinear g h1 i), hev_lin hF] at hu12
  rw [map_mul] at hu1 hu2
  have hdiff : MvPolynomial.eval (fun M ↦ u₁ M + u₂ M) (hessFormK P y g i) -
      MvPolynomial.eval u₁ (hessFormK P y g i) - MvPolynomial.eval u₂ (hessFormK P y g i) =
      MvPolynomial.eval u₁ (LFormK g h1 i) * MvPolynomial.eval u₂ F +
      MvPolynomial.eval u₂ (LFormK g h1 i) * MvPolynomial.eval u₁ F := by
    linear_combination hu12 - hu1 - hu2
  rw [← hdiff, eval_hessFormK_eq, eval_hessFormK_eq, eval_hessFormK_eq,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hev_lin (UFormK_isLinear g i v), hev_lin (UFormK_isLinear g i w)]
  ring

private theorem eval_UFormK_single (g : Vertex 4 → K) (i : Fin 5) (v : Vertex 4)
    (M : Cube.InitialVertex 4) :
    MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i v) =
      if hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 then
        if (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = M then 1 else 0
      else if v = top4V then 0
      else
        let j : Fin 5 := missCoord (Fin.insertNth i true v)
        if M.val j = false then -g (Fin.removeNth j M.val) else 0 := by
  unfold UFormK
  by_cases hlt : weight (Fin.insertNth i true v : Vertex 5) < 4
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    simp [eval_X, Pi.single_apply, eq_comm]
  · rw [dite_eq_right hlt, dite_eq_right hlt]
    by_cases htop : v = top4V
    · subst htop
      have hw5 : weight (Fin.insertNth i true (top4V : Vertex 4) : Vertex 5) ≠ 4 := by
        revert i; decide
      simp [hw5]
    · have hw4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by
        revert i v hlt htop; decide
      rw [ite_eq_left hw4, ite_eq_right htop, eval_ZFormK]
      set j : Fin 5 := missCoord (Fin.insertNth i true v)
      by_cases hMj : M.val j = false
      · rw [ite_eq_left hMj]
        have hne : (Fin.removeNth j M.val : Vertex 4) ≠ top4V := by
          intro he
          have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
            rw [← hMj, Fin.insertNth_self_removeNth]
          have hw := Cube.CountingCompletion.weight_insertNth j false (Fin.removeNth j M.val)
          rw [hins, he] at hw
          have htop4 : weight (top4V : Vertex 4) = 4 := by decide
          have := M.property; omega
        rw [Finset.sum_eq_single (Fin.removeNth j M.val)]
        · rw [dite_eq_left hne]
          have hM_eq : (⟨Fin.insertNth j false (Fin.removeNth j M.val), by
              have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top (Fin.removeNth j M.val) hne
              rw [Cube.CountingCompletion.weight_insertNth]; simpa using hlt'⟩ : Cube.InitialVertex 4) = M := by
            apply Subtype.ext
            show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
            rw [← hMj, Fin.insertNth_self_removeNth]
          rw [hM_eq, Pi.single_eq_same, mul_one]
        · intro w _ hww0
          split_ifs with hwt
          · have hneM : (⟨Fin.insertNth j false w, by
                have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top w hwt
                rw [Cube.CountingCompletion.weight_insertNth]; simpa using hlt'⟩ : Cube.InitialVertex 4) ≠ M := fun he ↦ by
              apply hww0
              have := congrArg (Fin.removeNth j) (congrArg Subtype.val he)
              simpa using this
            simp [hneM]
          · rfl
        · intro hw; exact absurd (Finset.mem_univ _) hw
      · rw [ite_eq_right hMj, neg_eq_zero]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        split_ifs with hwt
        · have hneM : (⟨Fin.insertNth j false w, by
              have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top w hwt
              rw [Cube.CountingCompletion.weight_insertNth]; simpa using hlt'⟩ : Cube.InitialVertex 4) ≠ M := fun he ↦ by
            have := congrArg (fun f : Vertex 5 ↦ f j) (congrArg Subtype.val he)
            simp at this; exact hMj this
          simp [hneM]
        · rfl

/-- **The 8-Line `S₁(0) = 0` Annihilation Theorem (ALL degrees `d ≤ 16`):**
for ANY `P, y, g, h1, F` with `g bot4V = 0`, `∀ v, v 0 = false → g v = 0`, `g (pairV 0 3) = 0`,
`h1 bot4V ≠ 0`, `IsLinearInitForm F`, and `∀ i, hessFormK P y g i = LFormK g h1 i * F`:
`eval y (pderiv (singV k) (pderiv bot4V P)) = 0` for ALL `k : Fin 4`! -/
theorem pderiv_singV_bot4V_eq_zero_of_facet0_g
    {P : MvPolynomial (Vertex 4) K} {y g h1 : Vertex 4 → K}
    {F : MvPolynomial (Cube.InitialVertex 4) K} (hF : IsLinearInitForm F)
    (hfac0 : ∀ v : Vertex 4, v 0 = false → g v = 0)
    (hq03 : g (pairV 0 3) = 0)
    (hh1_bot : h1 bot4V ≠ 0)
    (hfac : ∀ i : Fin 5, hessFormK P y g i = LFormK g h1 i * F) :
    ∀ k : Fin 4, MvPolynomial.eval y (pderiv (singV k) (pderiv bot4V P)) = 0 := by
  -- Helper: evaluate `UFormK g i v` at `e_i = singInit i` for `i ∈ {2, 3, 4}`!
  have hU_ei (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) (v : Vertex 4) (hvt : v ≠ top4V) :
      MvPolynomial.eval (Pi.single (singInit i) (1 : K)) (UFormK g i v) =
        if v = bot4V then 1 else 0 := by
    rw [eval_UFormK_single]
    by_cases h1' : weight (Fin.insertNth i true v : Vertex 5) < 4
    · rw [dite_eq_left h1']
      have hiff : (⟨Fin.insertNth i true v, h1'⟩ : Cube.InitialVertex 4) = singInit i ↔ v = bot4V := by
        constructor
        · intro h
          exact (by decide : ∀ (a : Fin 5) (w : Vertex 4), (Fin.insertNth a true w : Vertex 5) = (singInit a).val → w = bot4V)
            i v (congrArg Subtype.val h)
        · intro h; subst h; apply Subtype.ext
          exact (by decide : ∀ (a : Fin 5), (Fin.insertNth a true bot4V : Vertex 5) = (singInit a).val) i
      by_cases hb : v = bot4V
      · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb]
      · rw [ite_eq_right (fun h ↦ hb (hiff.mp h)), ite_eq_right hb]
    · rw [dite_eq_right h1', ite_eq_right hvt]
      have hv0 : v ≠ bot4V := fun hb ↦ h1' (hb ▸ (by decide : ∀ a : Fin 5, weight (Fin.insertNth a true bot4V : Vertex 5) < 4) i)
      rw [ite_eq_right hv0]
      by_cases h4' : (singInit i).val (missCoord (Fin.insertNth i true v)) = false
      · rw [ite_eq_left h4', neg_eq_zero]
        have h0f : (Fin.removeNth (missCoord (Fin.insertNth i true v)) (singInit i).val : Vertex 4) 0 = false := by
          rcases hi with rfl | rfl | rfl
          · exact (by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 2 true w : Vertex 5) < 4 → w ≠ top4V →
              (singInit 2).val (missCoord (Fin.insertNth 2 true w)) = false →
              (Fin.removeNth (missCoord (Fin.insertNth 2 true w)) (singInit 2).val : Vertex 4) 0 = false) v h1' hvt h4'
          · exact (by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 3 true w : Vertex 5) < 4 → w ≠ top4V →
              (singInit 3).val (missCoord (Fin.insertNth 3 true w)) = false →
              (Fin.removeNth (missCoord (Fin.insertNth 3 true w)) (singInit 3).val : Vertex 4) 0 = false) v h1' hvt h4'
          · exact (by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 4 true w : Vertex 5) < 4 → w ≠ top4V →
              (singInit 4).val (missCoord (Fin.insertNth 4 true w)) = false →
              (Fin.removeNth (missCoord (Fin.insertNth 4 true w)) (singInit 4).val : Vertex 4) 0 = false) v h1' hvt h4'
        exact hfac0 _ h0f
      · rw [ite_eq_right h4']
  -- Consequently `L_i(e_i) = h1 bot4V ≠ 0` and `hessFormK i (e_i) = 0` → `F(e_i) = 0` for `i ∈ {2, 3, 4}`!
  have hL_ei (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
      MvPolynomial.eval (Pi.single (singInit i) (1 : K)) (LFormK g h1 i) = h1 bot4V := by
    rw [LFormK_eq_sum_UFormK, map_sum, Finset.sum_eq_single bot4V]
    · rw [map_mul, eval_C, hU_ei i hi bot4V (by decide)]; simp
    · intro v hv hvb
      rw [map_mul, eval_C, hU_ei i hi v (Finset.ne_of_mem_erase hv), ite_eq_right hvb, mul_zero]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h
  have hF_ei (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
      MvPolynomial.eval (Pi.single (singInit i) (1 : K)) F = 0 := by
    have hev := congrArg (MvPolynomial.eval (Pi.single (singInit i) (1 : K))) (hfac i)
    rw [map_mul, hL_ei i hi, eval_hessFormK_eq] at hev
    have h0 : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ vtxKey v < vtxKey w),
          MvPolynomial.eval y (pderiv v (pderiv w P)) *
            MvPolynomial.eval (Pi.single (singInit i) (1 : K)) (UFormK g i v) *
            MvPolynomial.eval (Pi.single (singInit i) (1 : K)) (UFormK g i w)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun w hw ↦ ?_
      have hvt := Finset.ne_of_mem_erase hv
      have hwt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
      have hvw : v ≠ w := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2
      rw [hU_ei i hi v hvt, hU_ei i hi w hwt]
      by_cases hvb : v = bot4V
      · subst hvb; simp [hvw.symm]
      · simp [hvb]
    rw [h0] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hh1_bot
  -- Helper: evaluate `UFormK g i v` at `M = pairInitW1 a b` for each of our 4 pairs!
  have hkill_step (i_kill i_read : Fin 5) (hk_hi : i_kill = 2 ∨ i_kill = 3 ∨ i_kill = 4)
      (hr_hi : i_read = 2 ∨ i_read = 3 ∨ i_read = 4)
      (M : Cube.InitialVertex 4) (s : Fin 4)
      (hU_kill : ∀ v : Vertex 4, v ≠ top4V → MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i_kill v) = 0)
      (hU_read : ∀ v : Vertex 4, v ≠ top4V →
        MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i_read v) = if v = singV s then 1 else 0) :
      MvPolynomial.eval y (pderiv (singV s) (pderiv bot4V P)) = 0 := by
    have hp_kill := polar_hessFormK_eq_of_factor hF (hfac i_kill) (Pi.single (singInit i_kill) 1) (Pi.single M 1)
    rw [hL_ei i_kill hk_hi, hF_ei i_kill hk_hi, mul_zero, add_zero] at hp_kill
    have hkill0 : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ vtxKey v < vtxKey w),
          MvPolynomial.eval y (pderiv v (pderiv w P)) *
            (MvPolynomial.eval (Pi.single (singInit i_kill) 1) (UFormK g i_kill v) *
             MvPolynomial.eval (Pi.single M 1) (UFormK g i_kill w) +
             MvPolynomial.eval (Pi.single M 1) (UFormK g i_kill v) *
             MvPolynomial.eval (Pi.single (singInit i_kill) 1) (UFormK g i_kill w))) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun w hw ↦ ?_
      rw [hU_kill v (Finset.ne_of_mem_erase hv), hU_kill w (Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1)]
      ring
    rw [hkill0] at hp_kill
    have hFM : MvPolynomial.eval (Pi.single M 1) F = 0 := (mul_eq_zero.mp hp_kill.symm).resolve_left hh1_bot
    have hp_read := polar_hessFormK_eq_of_factor hF (hfac i_read) (Pi.single (singInit i_read) 1) (Pi.single M 1)
    rw [hL_ei i_read hr_hi, hF_ei i_read hr_hi, hFM, mul_zero, mul_zero, add_zero] at hp_read
    have hne_bs : (bot4V : Vertex 4) ≠ singV s := (by decide : ∀ k : Fin 4, (bot4V : Vertex 4) ≠ singV k) s
    have hst : singV s ≠ top4V := (by decide : ∀ k : Fin 4, singV k ≠ top4V) s
    have hread_eq : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ vtxKey v < vtxKey w),
          MvPolynomial.eval y (pderiv v (pderiv w P)) *
            (MvPolynomial.eval (Pi.single (singInit i_read) 1) (UFormK g i_read v) *
             MvPolynomial.eval (Pi.single M 1) (UFormK g i_read w) +
             MvPolynomial.eval (Pi.single M 1) (UFormK g i_read v) *
             MvPolynomial.eval (Pi.single (singInit i_read) 1) (UFormK g i_read w))) =
        MvPolynomial.eval y (pderiv bot4V (pderiv (singV s) P)) := by
      have hlt_or : vtxKey (bot4V : Vertex 4) < vtxKey (singV s) ∨ vtxKey (singV s) < vtxKey (bot4V : Vertex 4) :=
        lt_or_gt_of_ne (fun he ↦ hne_bs ((Fintype.equivFin (Vertex 4)).injective he))
      rcases hlt_or with hlt | hgt
      · rw [Finset.sum_eq_single bot4V]
        · rw [Finset.sum_eq_single (singV s)]
          · rw [hU_ei i_read hr_hi bot4V (by decide), hU_ei i_read hr_hi (singV s) hst,
              hU_read bot4V (by decide), hU_read (singV s) hst]
            simp [hne_bs, hne_bs.symm]
          · intro w hw hws
            have hwt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
            have hwb : w ≠ bot4V := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2
            rw [hU_ei i_read hr_hi bot4V (by decide), hU_ei i_read hr_hi w hwt,
              hU_read bot4V (by decide), hU_read w hwt]
            simp [hws, hwb, hne_bs]
          · intro hmem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩, hlt⟩) hmem
        · intro v hv hvb
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hvt := Finset.ne_of_mem_erase hv
          have hwt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
          have hvw_lt := (Finset.mem_filter.mp hw).2
          rw [hU_ei i_read hr_hi v hvt, hU_ei i_read hr_hi w hwt,
            hU_read v hvt, hU_read w hwt, ite_eq_right hvb]
          by_cases hvs : v = singV s
          · subst hvs
            have hwb : w ≠ bot4V := fun h ↦ by subst h; exact lt_asymm hlt hvw_lt
            simp [hwb]
          · simp [hvs]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) hmem
      · rw [Finset.sum_eq_single (singV s)]
        · rw [Finset.sum_eq_single bot4V]
          · rw [hU_ei i_read hr_hi bot4V (by decide), hU_ei i_read hr_hi (singV s) hst,
              hU_read bot4V (by decide), hU_read (singV s) hst, pderiv_comm_w1]
            simp [hne_bs, hne_bs.symm]
          · intro w hw hwb
            have hwt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
            have hws : w ≠ singV s := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2
            rw [hU_ei i_read hr_hi (singV s) hst, hU_ei i_read hr_hi w hwt,
              hU_read (singV s) hst, hU_read w hwt]
            simp [hwb, hws, hne_bs.symm]
          · intro hmem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(by decide : (bot4V : Vertex 4) ≠ top4V), Finset.mem_univ _⟩, hgt⟩) hmem
        · intro v hv hvs
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hvt := Finset.ne_of_mem_erase hv
          have hwt := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
          have hvw_lt := (Finset.mem_filter.mp hw).2
          rw [hU_ei i_read hr_hi v hvt, hU_ei i_read hr_hi w hwt,
            hU_read v hvt, hU_read w hwt, ite_eq_right hvs]
          by_cases hvb : v = bot4V
          · subst hvb
            have hws : w ≠ singV s := fun h ↦ by subst h; exact lt_asymm hgt hvw_lt
            simp [hws]
          · simp [hvb]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩) hmem
    rw [hread_eq, pderiv_comm_w1] at hp_read
    exact hp_read
  -- Check the 4 exact pairs `(3,4,p04)`, `(3,4,p14)`, `(4,2,p23)`, `(3,2,p24)`!
  intro k
  fin_cases k
  · -- `singV 0`: kill at `i = 3`, read at `i = 4`, `M = pairInitW1 0 4`
    refine hkill_step 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (pairInitW1 0 4) 0 ?_ ?_
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 3 true v : Vertex 5) < 4
      · rw [dite_eq_left h1', ite_eq_right (fun h ↦ (by decide : ∀ w : Vertex 4, (Fin.insertNth 3 true w : Vertex 5) ≠ (pairInitW1 0 4).val) v (congrArg Subtype.val h))]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        by_cases h4' : (pairInitW1 0 4).val (missCoord (Fin.insertNth 3 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          have hcases : (Fin.removeNth (missCoord (Fin.insertNth 3 true v)) (pairInitW1 0 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 3 true v)) (pairInitW1 0 4).val : Vertex 4) = pairV 0 3 :=
            (by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 3 true w : Vertex 5) < 4 → w ≠ top4V →
              (pairInitW1 0 4).val (missCoord (Fin.insertNth 3 true w)) = false →
              (Fin.removeNth (missCoord (Fin.insertNth 3 true w)) (pairInitW1 0 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 3 true w)) (pairInitW1 0 4).val : Vertex 4) = pairV 0 3) v h1' hvt h4'
          rcases hcases with h0f | heq
          · exact hfac0 _ h0f
          · rw [heq]; exact hq03
        · rw [ite_eq_right h4']
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 4 true v : Vertex 5) < 4
      · rw [dite_eq_left h1']
        have hiff : (⟨Fin.insertNth 4 true v, h1'⟩ : Cube.InitialVertex 4) = pairInitW1 0 4 ↔ v = singV 0 := by
          constructor
          · intro h; exact (by decide : ∀ w : Vertex 4, (Fin.insertNth 4 true w : Vertex 5) = (pairInitW1 0 4).val → w = singV 0) v (congrArg Subtype.val h)
          · intro h; subst h; apply Subtype.ext
            exact (by decide : (Fin.insertNth 4 true (singV 0) : Vertex 5) = (pairInitW1 0 4).val)
        by_cases hs : v = singV 0
        · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
        · rw [ite_eq_right (fun h ↦ hs (hiff.mp h)), ite_eq_right hs]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        have hne : v ≠ singV 0 := fun h ↦ h1' (h ▸ (by decide : weight (Fin.insertNth 4 true (singV 0) : Vertex 5) < 4))
        rw [ite_eq_right hne]
        by_cases h4' : (pairInitW1 0 4).val (missCoord (Fin.insertNth 4 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          have hcases : (Fin.removeNth (missCoord (Fin.insertNth 4 true v)) (pairInitW1 0 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 4 true v)) (pairInitW1 0 4).val : Vertex 4) = pairV 0 3 :=
            (by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 4 true w : Vertex 5) < 4 → w ≠ top4V →
              (pairInitW1 0 4).val (missCoord (Fin.insertNth 4 true w)) = false →
              (Fin.removeNth (missCoord (Fin.insertNth 4 true w)) (pairInitW1 0 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 4 true w)) (pairInitW1 0 4).val : Vertex 4) = pairV 0 3) v h1' hvt h4'
          rcases hcases with h0f | heq
          · exact hfac0 _ h0f
          · rw [heq]; exact hq03
        · rw [ite_eq_right h4']
  · -- `singV 1`: kill at `i = 3`, read at `i = 4`, `M = pairInitW1 1 4`
    refine hkill_step 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (pairInitW1 1 4) 1 ?_ ?_
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 3 true v : Vertex 5) < 4
      · rw [dite_eq_left h1', ite_eq_right (fun h ↦ (by decide : ∀ w : Vertex 4, (Fin.insertNth 3 true w : Vertex 5) ≠ (pairInitW1 1 4).val) v (congrArg Subtype.val h))]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        by_cases h4' : (pairInitW1 1 4).val (missCoord (Fin.insertNth 3 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          have hcases : (Fin.removeNth (missCoord (Fin.insertNth 3 true v)) (pairInitW1 1 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 3 true v)) (pairInitW1 1 4).val : Vertex 4) = pairV 0 3 :=
            (by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 3 true w : Vertex 5) < 4 → w ≠ top4V →
              (pairInitW1 1 4).val (missCoord (Fin.insertNth 3 true w)) = false →
              (Fin.removeNth (missCoord (Fin.insertNth 3 true w)) (pairInitW1 1 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 3 true w)) (pairInitW1 1 4).val : Vertex 4) = pairV 0 3) v h1' hvt h4'
          rcases hcases with h0f | heq
          · exact hfac0 _ h0f
          · rw [heq]; exact hq03
        · rw [ite_eq_right h4']
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 4 true v : Vertex 5) < 4
      · rw [dite_eq_left h1']
        have hiff : (⟨Fin.insertNth 4 true v, h1'⟩ : Cube.InitialVertex 4) = pairInitW1 1 4 ↔ v = singV 1 := by
          constructor
          · intro h; exact (by decide : ∀ w : Vertex 4, (Fin.insertNth 4 true w : Vertex 5) = (pairInitW1 1 4).val → w = singV 1) v (congrArg Subtype.val h)
          · intro h; subst h; apply Subtype.ext
            exact (by decide : (Fin.insertNth 4 true (singV 1) : Vertex 5) = (pairInitW1 1 4).val)
        by_cases hs : v = singV 1
        · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
        · rw [ite_eq_right (fun h ↦ hs (hiff.mp h)), ite_eq_right hs]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        have hne : v ≠ singV 1 := fun h ↦ h1' (h ▸ (by decide : weight (Fin.insertNth 4 true (singV 1) : Vertex 5) < 4))
        rw [ite_eq_right hne]
        by_cases h4' : (pairInitW1 1 4).val (missCoord (Fin.insertNth 4 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          have hcases : (Fin.removeNth (missCoord (Fin.insertNth 4 true v)) (pairInitW1 1 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 4 true v)) (pairInitW1 1 4).val : Vertex 4) = pairV 0 3 :=
            (by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 4 true w : Vertex 5) < 4 → w ≠ top4V →
              (pairInitW1 1 4).val (missCoord (Fin.insertNth 4 true w)) = false →
              (Fin.removeNth (missCoord (Fin.insertNth 4 true w)) (pairInitW1 1 4).val : Vertex 4) 0 = false ∨
              (Fin.removeNth (missCoord (Fin.insertNth 4 true w)) (pairInitW1 1 4).val : Vertex 4) = pairV 0 3) v h1' hvt h4'
          rcases hcases with h0f | heq
          · exact hfac0 _ h0f
          · rw [heq]; exact hq03
        · rw [ite_eq_right h4']
  · -- `singV 2`: kill at `i = 4`, read at `i = 2`, `M = pairInitW1 2 3`
    refine hkill_step 4 2 (Or.inr (Or.inr rfl)) (Or.inl rfl) (pairInitW1 2 3) 2 ?_ ?_
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 4 true v : Vertex 5) < 4
      · rw [dite_eq_left h1', ite_eq_right (fun h ↦ (by decide : ∀ w : Vertex 4, (Fin.insertNth 4 true w : Vertex 5) ≠ (pairInitW1 2 3).val) v (congrArg Subtype.val h))]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        by_cases h4' : (pairInitW1 2 3).val (missCoord (Fin.insertNth 4 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          exact hfac0 _ ((by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 4 true w : Vertex 5) < 4 → w ≠ top4V →
            (pairInitW1 2 3).val (missCoord (Fin.insertNth 4 true w)) = false →
            (Fin.removeNth (missCoord (Fin.insertNth 4 true w)) (pairInitW1 2 3).val : Vertex 4) 0 = false) v h1' hvt h4')
        · rw [ite_eq_right h4']
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 2 true v : Vertex 5) < 4
      · rw [dite_eq_left h1']
        have hiff : (⟨Fin.insertNth 2 true v, h1'⟩ : Cube.InitialVertex 4) = pairInitW1 2 3 ↔ v = singV 2 := by
          constructor
          · intro h; exact (by decide : ∀ w : Vertex 4, (Fin.insertNth 2 true w : Vertex 5) = (pairInitW1 2 3).val → w = singV 2) v (congrArg Subtype.val h)
          · intro h; subst h; apply Subtype.ext
            exact (by decide : (Fin.insertNth 2 true (singV 2) : Vertex 5) = (pairInitW1 2 3).val)
        by_cases hs : v = singV 2
        · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
        · rw [ite_eq_right (fun h ↦ hs (hiff.mp h)), ite_eq_right hs]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        have hne : v ≠ singV 2 := fun h ↦ h1' (h ▸ (by decide : weight (Fin.insertNth 2 true (singV 2) : Vertex 5) < 4))
        rw [ite_eq_right hne]
        by_cases h4' : (pairInitW1 2 3).val (missCoord (Fin.insertNth 2 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          exact hfac0 _ ((by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 2 true w : Vertex 5) < 4 → w ≠ top4V →
            (pairInitW1 2 3).val (missCoord (Fin.insertNth 2 true w)) = false →
            (Fin.removeNth (missCoord (Fin.insertNth 2 true w)) (pairInitW1 2 3).val : Vertex 4) 0 = false) v h1' hvt h4')
        · rw [ite_eq_right h4']
  · -- `singV 3`: kill at `i = 3`, read at `i = 2`, `M = pairInitW1 2 4`
    refine hkill_step 3 2 (Or.inr (Or.inl rfl)) (Or.inl rfl) (pairInitW1 2 4) 3 ?_ ?_
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 3 true v : Vertex 5) < 4
      · rw [dite_eq_left h1', ite_eq_right (fun h ↦ (by decide : ∀ w : Vertex 4, (Fin.insertNth 3 true w : Vertex 5) ≠ (pairInitW1 2 4).val) v (congrArg Subtype.val h))]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        by_cases h4' : (pairInitW1 2 4).val (missCoord (Fin.insertNth 3 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          exact hfac0 _ ((by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 3 true w : Vertex 5) < 4 → w ≠ top4V →
            (pairInitW1 2 4).val (missCoord (Fin.insertNth 3 true w)) = false →
            (Fin.removeNth (missCoord (Fin.insertNth 3 true w)) (pairInitW1 2 4).val : Vertex 4) 0 = false) v h1' hvt h4')
        · rw [ite_eq_right h4']
    · intro v hvt; rw [eval_UFormK_single]
      by_cases h1' : weight (Fin.insertNth 2 true v : Vertex 5) < 4
      · rw [dite_eq_left h1']
        have hiff : (⟨Fin.insertNth 2 true v, h1'⟩ : Cube.InitialVertex 4) = pairInitW1 2 4 ↔ v = singV 3 := by
          constructor
          · intro h; exact (by decide : ∀ w : Vertex 4, (Fin.insertNth 2 true w : Vertex 5) = (pairInitW1 2 4).val → w = singV 3) v (congrArg Subtype.val h)
          · intro h; subst h; apply Subtype.ext
            exact (by decide : (Fin.insertNth 2 true (singV 3) : Vertex 5) = (pairInitW1 2 4).val)
        by_cases hs : v = singV 3
        · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
        · rw [ite_eq_right (fun h ↦ hs (hiff.mp h)), ite_eq_right hs]
      · rw [dite_eq_right h1', ite_eq_right hvt]
        have hne : v ≠ singV 3 := fun h ↦ h1' (h ▸ (by decide : weight (Fin.insertNth 2 true (singV 3) : Vertex 5) < 4))
        rw [ite_eq_right hne]
        by_cases h4' : (pairInitW1 2 4).val (missCoord (Fin.insertNth 2 true v)) = false
        · rw [ite_eq_left h4', neg_eq_zero]
          exact hfac0 _ ((by decide : ∀ w : Vertex 4, ¬ weight (Fin.insertNth 2 true w : Vertex 5) < 4 → w ≠ top4V →
            (pairInitW1 2 4).val (missCoord (Fin.insertNth 2 true w)) = false →
            (Fin.removeNth (missCoord (Fin.insertNth 2 true w)) (pairInitW1 2 4).val : Vertex 4) 0 = false) v h1' hvt h4')
        · rw [ite_eq_right h4']

/-- Cleared `K[Fin 4]` polynomial for the `M`-th coefficient of `LFormK g(x) h1(x) i`:
we clear `(allDegA P) * (rename mid (allDegAlpha P))^N` so its `2 × 2` minors give an exact
Zariski-closed locus for `rank(LFormK g h1) ≤ 1`! -/
def clearedL1Coeff (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (M : Cube.InitialVertex 4) :
    MvPolynomial (Fin 4) K :=
  let dH := 16
  let dG := 16
  let α4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P)
  let h1Pol (v : Vertex 4) : MvPolynomial (Fin 4) K :=
    α4 ^ (dH - (eval₂Hom C (fun w ↦
      match weightFin5 w with
      | 0 => (X 1 : MvPolynomial (Fin 5) K) | 1 => X 2 | 2 => X 3 | 3 => X 4 | 4 => 0)
      (pderiv v (pderiv top4V P))).totalDegree) *
    clearX4 (allDegAlpha P) (allDegBeta P)
      (eval₂Hom C (fun w ↦
        match weightFin5 w with
        | 0 => (X 1 : MvPolynomial (Fin 5) K) | 1 => X 2 | 2 => X 3 | 3 => X 4 | 4 => 0)
        (pderiv v (pderiv top4V P)))
  let gPol (v : Vertex 4) : MvPolynomial (Fin 4) K :=
    α4 ^ (dG - (allDegLayerGrad P v).totalDegree) *
    clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v)
  ∑ v : {v : Vertex 4 // v ≠ top4V},
    h1Pol v.val *
      (if hlt : weight (Fin.insertNth i true v.val : Vertex 5) < 4 then
        if (⟨Fin.insertNth i true v.val, hlt⟩ : Cube.InitialVertex 4) = M then allDegA P * α4 ^ dG else 0
      else
        let j : Fin 5 := missCoord (Fin.insertNth i true v.val)
        if M.val j = false then -gPol (Fin.removeNth j M.val) else 0)

private theorem eval_clearedL1Coeff {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (i : Fin 5) (M : Cube.InitialVertex 4) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0) :
    MvPolynomial.eval x (clearedL1Coeff P i M) =
      MvPolynomial.eval x (allDegA P) * (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 32 *
        MvPolynomial.eval (Pi.single M (1 : K))
          (LFormK (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
            (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i) := by
  have hmidx : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext j; fin_cases j <;> rfl
  have hdeg_le_16 : ∀ (Q : MvPolynomial (Vertex 4) K), IsMultiAffine Q →
      ∀ (f : Vertex 4 → MvPolynomial (Fin 5) K), (∀ w, (f w).totalDegree ≤ 1) →
        (eval₂Hom C f Q).totalDegree ≤ 16 := by
    intro Q hQ f hf
    rw [eq_sum_sqExp_of_multiaffine hQ, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    rw [map_mul, eval₂Hom_C, map_prod]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ w ∈ S, (eval₂Hom C f (X w)).totalDegree
        ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum fun w _ ↦ by simpa using hf w
      _ = S.card := by simp
      _ ≤ Fintype.card (Vertex 4) := Finset.card_le_univ S
      _ = 16 := by decide
  have hp_MA (v : Vertex 4) : IsMultiAffine (pderiv v P) := fun w ↦ by
    have : (pderiv v P).degreeOf w ≤ P.degreeOf w := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hne' : P.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hle : ((m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w) ≤ Finset.sup P.support (fun s ↦ s w) :=
        Finset.le_sup (f := fun s : Vertex 4 →₀ ℕ ↦ s w) (mem_support_iff.mpr hne')
      have : m w ≤ (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w := by simp
      exact this.trans hle
    exact this.trans (hMA w)
  have hpp_MA (v : Vertex 4) : IsMultiAffine (pderiv v (pderiv top4V P)) := fun w ↦ by
    have h1 := hp_MA top4V
    have : (pderiv v (pderiv top4V P)).degreeOf w ≤ (pderiv top4V P).degreeOf w := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hne' : (pderiv top4V P).coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hle : ((m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w) ≤ Finset.sup (pderiv top4V P).support (fun s ↦ s w) :=
        Finset.le_sup (f := fun s : Vertex 4 →₀ ℕ ↦ s w) (mem_support_iff.mpr hne')
      have : m w ≤ (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) w := by simp
      exact this.trans hle
    exact this.trans (h1 w)
  have hdegH (v : Vertex 4) :
      (eval₂Hom C (fun w : Vertex 4 ↦
        match weightFin5 w with
        | 0 => (X 1 : MvPolynomial (Fin 5) K) | 1 => X 2 | 2 => X 3 | 3 => X 4 | 4 => 0)
        (pderiv v (pderiv top4V P))).totalDegree ≤ 16 := by
    refine hdeg_le_16 _ (hpp_MA v) _ fun w ↦ ?_
    have : weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 ∨ weightFin5 w = 4 := by
      generalize hk : weightFin5 w = k; fin_cases k <;> simp
    rcases this with hw | hw | hw | hw | hw <;> simp [hw]
  have hdegG (v : Vertex 4) : (allDegLayerGrad P v).totalDegree ≤ 16 := by
    unfold allDegLayerGrad layerPoly
    have hren : (rename weightFin5 (pderiv v P) : MvPolynomial (Fin 5) K) =
        eval₂Hom C (fun w ↦ X (weightFin5 w)) (pderiv v P) := by
      rw [rename_eq]; rfl
    rw [hren]
    exact hdeg_le_16 _ (hp_MA v) _ fun w ↦ by simp
  have hevH (v : Vertex 4) :
      MvPolynomial.eval x
        ((rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P)) ^
          (16 - (eval₂Hom C (fun w : Vertex 4 ↦
            match weightFin5 w with
            | 0 => (X 1 : MvPolynomial (Fin 5) K) | 1 => X 2 | 2 => X 3 | 3 => X 4 | 4 => 0)
            (pderiv v (pderiv top4V P))).totalDegree) *
          clearX4 (allDegAlpha P) (allDegBeta P)
            (eval₂Hom C (fun w : Vertex 4 ↦
              match weightFin5 w with
              | 0 => (X 1 : MvPolynomial (Fin 5) K) | 1 => X 2 | 2 => X 3 | 3 => X 4 | 4 => 0)
              (pderiv v (pderiv top4V P)))) =
      (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 16 *
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P)) := by
    rw [map_mul, map_pow, eval_rename, hmidx, eval_clearX4 _ _ _ x hα, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hdegH v)]
    congr 1
    show MvPolynomial.eval ![x 0, x 1, x 2, x 3, x4Val P x]
      (eval₂ C _ (pderiv v (pderiv top4V P))) = _
    rw [eval_eval₂]
    have hid : (MvPolynomial.eval ![x 0, x 1, x 2, x 3, x4Val P x]).comp C = RingHom.id K := by ext a; simp
    rw [hid]
    have hfun : (fun w : Vertex 4 ↦ MvPolynomial.eval ![x 0, x 1, x 2, x 3, x4Val P x]
        (match weightFin5 w with
        | 0 => (X 1 : MvPolynomial (Fin 5) K) | 1 => X 2 | 2 => X 3 | 3 => X 4 | 4 => 0)) =
        oneStepProfY P x 0 := by
      funext w
      have : weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 ∨ weightFin5 w = 4 := by
        generalize hk : weightFin5 w = k; fin_cases k <;> simp
      rcases this with hw | hw | hw | hw | hw <;> simp [oneStepProfY, hw]
    exact congrArg (fun f ↦ MvPolynomial.eval f (pderiv v (pderiv top4V P))) hfun
  have hevG (v : Vertex 4) :
      MvPolynomial.eval x
        ((rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P)) ^
          (16 - (allDegLayerGrad P v).totalDegree) *
          clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v)) =
      (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 16 *
        MvPolynomial.eval (splitProfX P x) (pderiv v P) := by
    rw [map_mul, map_pow, eval_rename, hmidx, eval_clearX4 _ _ _ x hα, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hdegG v), eval_allDegLayerGrad]
    congr 1; exact congrArg (fun u ↦ MvPolynomial.eval u (pderiv v P)) (splitProfX_eq_weightFin5 P x).symm
  unfold clearedL1Coeff
  rw [map_sum, LFormK_eq_sum_UFormK, map_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun (v : {v : Vertex 4 // v ≠ top4V}) _ ↦ v.val)
    (fun v _ ↦ Finset.mem_erase.mpr ⟨v.prop, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩)
    (fun v _ ↦ ?_)
  conv_lhs => rw [map_mul, hevH v.val]
  conv_rhs => rw [map_mul, eval_C, eval_UFormK_single]
  by_cases h1' : weight (Fin.insertNth i true v.val : Vertex 5) < 4
  · rw [dite_eq_left h1', dite_eq_left h1']
    by_cases h2' : (⟨Fin.insertNth i true v.val, h1'⟩ : Cube.InitialVertex 4) = M
    · rw [ite_eq_left h2', ite_eq_left h2', map_mul, map_pow, eval_rename, hmidx]; ring
    · rw [ite_eq_right h2', ite_eq_right h2']; simp
  · rw [dite_eq_right h1', dite_eq_right h1', ite_eq_right v.prop]
    by_cases h3' : M.val (missCoord (Fin.insertNth i true v.val)) = false
    · rw [ite_eq_left h3', ite_eq_left h3', map_neg, hevG]; field_simp [hA]
    · rw [ite_eq_right h3', ite_eq_right h3']; simp

/-- Exact polynomial rank-1 equivalence: `LFormK g h1` has rank ≤ 1 at `x` iff all `2 × 2`
minors of `clearedL1Coeff P` vanish at `x`! -/
theorem rank_le_one_iff_minors_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0) :
    (∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK
        (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀) ↔
    ∀ (i j : Fin 5) (M₁ M₂ : Cube.InitialVertex 4),
      MvPolynomial.eval x (clearedL1Coeff P i M₁ * clearedL1Coeff P j M₂ -
        clearedL1Coeff P i M₂ * clearedL1Coeff P j M₁) = 0 := by
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  let D : K := MvPolynomial.eval x (allDegA P) * (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 32
  have hD_ne : D ≠ 0 := mul_ne_zero hA (pow_ne_zero 32 hα)
  constructor
  · rintro ⟨L₀, s, hs⟩ i j M₁ M₂
    rw [map_sub, map_mul, map_mul,
      eval_clearedL1Coeff hMA i M₁ hα hA, eval_clearedL1Coeff hMA j M₂ hα hA,
      eval_clearedL1Coeff hMA i M₂ hα hA, eval_clearedL1Coeff hMA j M₁ hα hA,
      hs i, hs j]
    simp only [map_mul, eval_C]; ring
  · intro hmin
    by_cases hall : ∀ i : Fin 5, LFormK g h1 i = 0
    · exact ⟨0, fun _ ↦ 0, fun i ↦ by rw [hall i]; simp⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      obtain ⟨c₀, hc₀⟩ := LFormK_isLinear g h1 i₀
      have hex_M : ∃ M₀ : Cube.InitialVertex 4,
          MvPolynomial.eval (Pi.single M₀ (1 : K)) (LFormK g h1 i₀) ≠ 0 := by
        by_contra h0; push Not at h0; apply hi₀; rw [hc₀]
        refine Finset.sum_eq_zero fun M _ ↦ ?_
        have hM := h0 M
        rw [hc₀, map_sum, Finset.sum_eq_single M] at hM
        · simp at hM; rw [hM, map_zero, zero_mul]
        · intro N _ hNM; simp [hNM]
        · intro hm; exact absurd (Finset.mem_univ M) hm
      obtain ⟨M₀, hM₀⟩ := hex_M
      refine ⟨LFormK g h1 i₀,
        fun i ↦ MvPolynomial.eval (Pi.single M₀ 1) (LFormK g h1 i) /
          MvPolynomial.eval (Pi.single M₀ 1) (LFormK g h1 i₀), fun i ↦ ?_⟩
      obtain ⟨ci, hci⟩ := LFormK_isLinear g h1 i
      rw [hci, hc₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← mul_assoc, ← map_mul]; congr 1; congr 1
      have hmi := hmin i i₀ M M₀
      rw [map_sub, map_mul, map_mul,
        eval_clearedL1Coeff hMA i M hα hA, eval_clearedL1Coeff hMA i₀ M₀ hα hA,
        eval_clearedL1Coeff hMA i M₀ hα hA, eval_clearedL1Coeff hMA i₀ M hα hA] at hmi
      have hfac : D ^ 2 * (MvPolynomial.eval (Pi.single M 1) (LFormK g h1 i) *
          MvPolynomial.eval (Pi.single M₀ 1) (LFormK g h1 i₀) -
          MvPolynomial.eval (Pi.single M₀ 1) (LFormK g h1 i) *
          MvPolynomial.eval (Pi.single M 1) (LFormK g h1 i₀)) = 0 := by
        dsimp only [D, g, h1]; linear_combination hmi
      have hrel := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hD_ne))
      have hev_eq (c : Cube.InitialVertex 4 → K) (Q : MvPolynomial (Cube.InitialVertex 4) K)
          (hQ : Q = ∑ N, C (c N) * X N) (N : Cube.InitialVertex 4) :
          MvPolynomial.eval (Pi.single N 1) Q = c N := by
        rw [hQ, map_sum, Finset.sum_eq_single N]
        · simp
        · intro N' _ hN'; simp [hN']
        · intro h; exact absurd (Finset.mem_univ N) h
      have hev_c0 : MvPolynomial.eval (Pi.single M₀ 1) (∑ N, C (c₀ N) * X N) = c₀ M₀ := by
        have h1 := hev_eq c₀ _ hc₀ M₀; rwa [hc₀] at h1
      rw [hev_eq ci _ hci M, hev_eq c₀ _ hc₀ M, hev_eq ci _ hci M₀, hev_eq c₀ _ hc₀ M₀] at hrel
      dsimp only
      rw [hev_eq ci _ hci M₀, hev_c0]
      have hc₀M₀ : c₀ M₀ ≠ 0 := by rwa [hev_eq c₀ _ hc₀ M₀] at hM₀
      field_simp [hc₀M₀]; linear_combination hrel

private theorem double_upper_tri_sum {K : Type*} [Field K]
    (term : Vertex 4 → Vertex 4 → K) (hsym : ∀ v w, term v w = term w v) :
    let S := (Finset.univ : Finset (Vertex 4)).erase top4V
    (2 : K) * (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ vtxKey v < vtxKey w), term v w) =
      ∑ v ∈ S, ∑ w ∈ S.erase v, term v w := by
  intro S
  have hsplit (v : Vertex 4) :
      ∑ w ∈ S.erase v, term v w =
        (∑ w ∈ S.filter (fun w ↦ vtxKey v < vtxKey w), term v w) +
        (∑ w ∈ S.filter (fun w ↦ vtxKey w < vtxKey v), term v w) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun w _ h1 h2 ↦ lt_asymm h1 h2)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hwv, hwS⟩
      rcases lt_trichotomy (vtxKey v) (vtxKey w) with hlt | heq | hgt
      · exact Or.inl ⟨hwS, hlt⟩
      · exfalso; exact hwv ((Fintype.equivFin (Vertex 4)).injective heq).symm
      · exact Or.inr ⟨hwS, hgt⟩
    · rintro (⟨hwS, hlt⟩ | ⟨hwS, hgt⟩)
      · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hlt), hwS⟩
      · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hgt), hwS⟩
  rw [Finset.sum_congr rfl fun v _ ↦ hsplit v, Finset.sum_add_distrib]
  have hswap : (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ vtxKey w < vtxKey v), term v w) =
      ∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ vtxKey v < vtxKey w), term v w := by
    have h1 : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ vtxKey w < vtxKey v), term v w =
        ∑ w ∈ S, if vtxKey w < vtxKey v then term v w else 0 := fun v _ ↦ Finset.sum_filter _ _
    have h2 : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ vtxKey v < vtxKey w), term v w =
        ∑ w ∈ S, if vtxKey v < vtxKey w then term v w else 0 := fun v _ ↦ Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hlt : vtxKey v < vtxKey w
    · simp only [hlt, ite_true, hsym w v]
    · simp only [hlt, ite_false]
  rw [hswap]; ring

/-- **World I Case 1 Closure (`wronskian2 P ≠ 0`, ALL degrees `d ≤ 16`, `CharZero K`):**
every World I `AllDegCandidate` with `wronskian2 P ≠ 0` MUST have `rank(LFormK g h1) ≤ 1`
at EVERY good `x`! -/
theorem rank_le_one_of_worldI_wronskian2_ne_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0 : wronskian0 P ≠ 0) (hW2 : wronskian2 P ≠ 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0) :
    ∀ x : Fin 4 → K,
      MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval x (allDegA P) ≠ 0 →
      ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
        ∀ i : Fin 5, LFormK
          (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
          (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀ := by
  intro x hαx hAx
  rw [rank_le_one_iff_minors_zero h.multiAffine hαx hAx]
  intro i₀ j₀ M₁ M₂
  let MPoly : MvPolynomial (Fin 4) K :=
    clearedL1Coeff P i₀ M₁ * clearedL1Coeff P j₀ M₂ - clearedL1Coeff P i₀ M₂ * clearedL1Coeff P j₀ M₁
  by_contra hMne_val
  have hMPoly_ne : MPoly ≠ 0 := fun h0 ↦ hMne_val (by simpa [MPoly] using congrArg (MvPolynomial.eval x) h0)
  -- Pick a Zariski-generic `z : Fin 4 → K` where ALL 7 polynomials are nonzero!
  let α4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P)
  let W0_4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (wronskian0 P)
  let W2_4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (wronskian2 P)
  have hα4_ne : α4 ≠ 0 := fun h0 ↦ hα ((MvPolynomial.rename_injective _ (Fin.succ_injective 3)) (by simpa [α4] using h0))
  have hW0_4_ne : W0_4 ≠ 0 := fun h0 ↦ hW0 ((MvPolynomial.rename_injective _ (Fin.succ_injective 3)) (by simpa [W0_4] using h0))
  have hW2_4_ne : W2_4 ≠ 0 := fun h0 ↦ hW2 ((MvPolynomial.rename_injective _ (Fin.succ_injective 3)) (by simpa [W2_4] using h0))
  have hA_ne : allDegA P ≠ 0 := fun h0 ↦ hAx (by rw [h0, map_zero])
  have hW0sh_ne : clearedW0Shift P ≠ 0 := clearedW0Shift_ne_zero hα hW0
  let Prod : MvPolynomial (Fin 4) K := α4 * allDegA P * W0_4 * W2_4 * clearedAlpha1 P * clearedW0Shift P * MPoly
  have hProd_ne : Prod ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hW0_4_ne) hW2_4_ne) hα1) hW0sh_ne) hMPoly_ne
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProd_ne
  simp only [Prod, map_mul, mul_ne_zero_iff] at hz
  have hmidz : (z ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple z := by funext k; fin_cases k <;> rfl
  have hαz : MvPolynomial.eval (midTriple z) (allDegAlpha P) ≠ 0 := by simpa [α4, eval_rename, hmidz] using hz.1.1.1.1.1.1
  have hAz : MvPolynomial.eval z (allDegA P) ≠ 0 := hz.1.1.1.1.1.2
  have hW0z : MvPolynomial.eval (midTriple z) (wronskian0 P) ≠ 0 := by simpa [W0_4, eval_rename, hmidz] using hz.1.1.1.1.2
  have hW2z : MvPolynomial.eval (midTriple z) (wronskian2 P) ≠ 0 := by simpa [W2_4, eval_rename, hmidz] using hz.1.1.1.2
  have hα1z : MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P) ≠ 0 := by
    have h1 := hz.1.1.2; rw [eval_clearedAlpha1 P z hαz] at h1; exact right_ne_zero_of_mul h1
  have hW0shz : MvPolynomial.eval (midTriple (shift4Val P z)) (wronskian0 P) ≠ 0 := by
    have h1 := hz.1.2; rw [eval_clearedW0Shift P z hαz] at h1; exact right_ne_zero_of_mul h1
  have hrk2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK
        (fun v ↦ MvPolynomial.eval (splitProfX P z) (pderiv v P) / MvPolynomial.eval z (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀ := by
    rw [rank_le_one_iff_minors_zero h.multiAffine hαz hAz]
    intro hall; exact hz.2 (hall i₀ j₀ M₁ M₂)
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P z) (pderiv v P) / MvPolynomial.eval z (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P))
  -- 1. `∃ q, g (lagW3 q) ≠ 0` from `hW2z ≠ 0`!
  have hw3_ne : ∃ q : Fin 4, g (lagW3 q) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum3 : ∑ q : Fin 4, MvPolynomial.eval (splitProfX P z) (pderiv (lagW3 q) P) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ (div_eq_zero_iff.mp (hall q)).resolve_right hAz
    have h0 := sum_w3_pderiv_splitProfX_eq_wronskian2 h.multiAffine hΔ hαz
    rw [hsum3, mul_zero] at h0
    exact mul_ne_zero hAz hW2z h0.symm
  -- 2. Full singular point + order-3 factorization `hessFormK = L_i * F`!
  obtain ⟨c, hcase⟩ := allDeg_oneStep_rank2_fullSingular_and_factor h.multiAffine h.consistent hΔ hA1 hB1 hαz hAz hrk2
  rcases hcase with hall_w3 | ⟨hsing, F, hF_lin, hfac⟩
  · obtain ⟨q, hq⟩ := hw3_ne; exact hq (hall_w3 q)
  -- 3. `∀ i, HasLeftKernelK g i`!
  have hker : ∀ i : Fin 5, HasLeftKernelK g i :=
    hasLeftKernelK_of_allDeg_rank2_fullSingular h hΔ hαz hAz hrk2 hsing
  -- 4. `g bot4V = 0` and `∑ g(singV) ≠ 0`!
  have hgbot : g bot4V = 0 := by
    dsimp only [g]; rw [eval_pderiv_bot4V_splitProfX_eq_zero h.multiAffine hαz, zero_div]
  let a : K := g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3)
  have ha_ne : a ≠ 0 := by
    have := sum_w1_g_ne_zero_of_wronskian0_ne_zero h.multiAffine hΔ hαz hAz hW0z
    rwa [Fin.sum_univ_four] at this
  have hS1_ne : ∑ k : Fin 4, MvPolynomial.eval (oneStepProfY P z (-c)) (pderiv (singV k) (pderiv bot4V P)) ≠ 0 := by
    intro h0
    have h1' := sum_w1_pderiv_bot4V_oneStepProfY_eq_wronskian0 h.multiAffine z (-c) (hsing bot4V)
    rw [h0, mul_zero] at h1'
    exact hW0shz h1'.symm
  have hh1_bot : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY h.multiAffine]; exact hα1z
  -- 5. Apply `facet0_or_rev_of_lagW3_ne_zero` + 8-line annihilation (directly or via `revDirPoly P`)!
  rcases facet0_or_rev_of_lagW3_ne_zero ha_ne hgbot rfl hker hw3_ne with ⟨hf0, hq03⟩ | ⟨hf0_rev, hq03_rev⟩
  · have hzero := pderiv_singV_bot4V_eq_zero_of_facet0_g hF_lin hf0 hq03 hh1_bot hfac
    exact hS1_ne (Finset.sum_eq_zero fun k _ ↦ hzero k)
  · -- Apply 8-line annihilation to `Q := revDirPoly P`!
    let Q := revDirPoly P
    let y : Vertex 4 → K := oneStepProfY P z (-c)
    let g' : Vertex 4 → K := g ∘ revVertex
    let h1' : Vertex 4 → K := h1 ∘ revVertex
    let F' : MvPolynomial (Cube.InitialVertex 4) K := rename revInitVertex F
    have hrev_init_inv : ∀ N : Cube.InitialVertex 4, revInitVertex (revInitVertex N) = N := fun N ↦ by
      apply Subtype.ext; ext k; simp [revInitVertex]
    have hF'_lin : IsLinearInitForm F' := by
      obtain ⟨cF, hcF⟩ := hF_lin
      refine ⟨fun M ↦ cF (revInitVertex M), ?_⟩
      dsimp only [F']; rw [hcF, map_sum]
      refine Finset.sum_bij (fun M _ ↦ revInitVertex M) (fun _ _ ↦ Finset.mem_univ _)
        (fun M₁ _ M₂ _ he ↦ by simpa [hrev_init_inv] using congrArg revInitVertex he)
        (fun M _ ↦ ⟨revInitVertex M, Finset.mem_univ _, hrev_init_inv M⟩)
        (fun M _ ↦ by rw [map_mul, rename_C, rename_X, hrev_init_inv])
    have hrev_U (i : Fin 5) (v : Vertex 4) :
        rename revInitVertex (UFormK g i.rev (revVertex v)) = UFormK g' i v := by
      refine MvPolynomial.funext fun u ↦ ?_
      have hU_lin1 : IsLinearInitForm (rename revInitVertex (UFormK g i.rev (revVertex v))) := by
        obtain ⟨cU, hcU⟩ := UFormK_isLinear g i.rev (revVertex v)
        refine ⟨fun M ↦ cU (revInitVertex M), ?_⟩
        rw [hcU, map_sum]
        refine Finset.sum_bij (fun M _ ↦ revInitVertex M) (fun _ _ ↦ Finset.mem_univ _)
          (fun M₁ _ M₂ _ he ↦ by simpa [hrev_init_inv] using congrArg revInitVertex he)
          (fun M _ ↦ ⟨revInitVertex M, Finset.mem_univ _, hrev_init_inv M⟩)
          (fun M _ ↦ by dsimp only; rw [map_mul, rename_C, rename_X, hrev_init_inv])
      have hU_lin2 := UFormK_isLinear g' i v
      obtain ⟨c1, hc1⟩ := hU_lin1; obtain ⟨c2, hc2⟩ := hU_lin2
      suffices hpt : ∀ M : Cube.InitialVertex 4,
          MvPolynomial.eval (Pi.single M (1 : K)) (rename revInitVertex (UFormK g i.rev (revVertex v))) =
          MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g' i v) by
        rw [hc1, hc2, map_sum, map_sum]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        have hM := hpt M
        rw [hc1, hc2, map_sum, map_sum, Finset.sum_eq_single M, Finset.sum_eq_single M] at hM
        · simp at hM; simp [hM]
        · intro N _ hNM; simp [hNM]
        · intro h; exact absurd (Finset.mem_univ M) h
        · intro N _ hNM; simp [hNM]
        · intro h; exact absurd (Finset.mem_univ M) h
      intro M
      rw [eval_rename]
      have hsing_comp : ((Pi.single M (1 : K)) ∘ revInitVertex) = Pi.single (revInitVertex M) (1 : K) := by
        ext N
        have hiff : revInitVertex N = M ↔ N = revInitVertex M :=
          ⟨fun he ↦ by rw [← he, hrev_init_inv], fun he ↦ by rw [he, hrev_init_inv]⟩
        simp [Pi.single_apply, hiff]
      rw [hsing_comp, eval_UFormK_single, eval_UFormK_single]
      have hw_eq : weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) =
          weight (Fin.insertNth i true v : Vertex 5) :=
        (by decide : ∀ (a : Fin 5) (w : Vertex 4),
          weight (Fin.insertNth a.rev true (revVertex w) : Vertex 5) = weight (Fin.insertNth a true w : Vertex 5)) i v
      have htop_iff : revVertex v = top4V ↔ v = top4V :=
        (by decide : ∀ w : Vertex 4, revVertex w = top4V ↔ w = top4V) v
      by_cases hlt : weight (Fin.insertNth i true v : Vertex 5) < 4
      · have hlt' : weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) < 4 := by
          rw [hw_eq]; exact hlt
        rw [dite_eq_left hlt', dite_eq_left hlt]
        have heq_iff : (⟨Fin.insertNth i.rev true (revVertex v), hlt'⟩ : Cube.InitialVertex 4) =
            revInitVertex M ↔
            (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = M := by
          constructor <;> intro he <;> apply Subtype.ext
          · exact (by decide : ∀ (a : Fin 5) (w : Vertex 4) (N : Vertex 5),
              (Fin.insertNth a.rev true (revVertex w) : Vertex 5) = (fun k ↦ N k.rev) →
              (Fin.insertNth a true w : Vertex 5) = N) i v M.val (congrArg Subtype.val he)
          · exact (by decide : ∀ (a : Fin 5) (w : Vertex 4) (N : Vertex 5),
              (Fin.insertNth a true w : Vertex 5) = N →
              (Fin.insertNth a.rev true (revVertex w) : Vertex 5) = (fun k ↦ N k.rev)) i v M.val (congrArg Subtype.val he)
        by_cases hm : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = M
        · rw [ite_eq_left (heq_iff.mpr hm), ite_eq_left hm]
        · rw [ite_eq_right (fun h ↦ hm (heq_iff.mp h)), ite_eq_right hm]
      · have hlt' : ¬ weight (Fin.insertNth i.rev true (revVertex v) : Vertex 5) < 4 := by
          rw [hw_eq]; exact hlt
        rw [dite_eq_right hlt', dite_eq_right hlt]
        by_cases htop : v = top4V
        · rw [ite_eq_left (htop_iff.mpr htop), ite_eq_left htop]
        · rw [ite_eq_right (fun h ↦ htop (htop_iff.mp h)), ite_eq_right htop]
          have hmiss_eq : (revInitVertex M).val (missCoord (Fin.insertNth i.rev true (revVertex v))) =
              M.val (missCoord (Fin.insertNth i true v)) :=
            (by decide : ∀ (a : Fin 5) (w : Vertex 4) (N : Vertex 5),
              ¬ weight (Fin.insertNth a true w : Vertex 5) < 4 → w ≠ top4V →
              N (missCoord (Fin.insertNth a.rev true (revVertex w))).rev = N (missCoord (Fin.insertNth a true w)))
              i v M.val hlt htop
          by_cases hMj : M.val (missCoord (Fin.insertNth i true v)) = false
          · rw [ite_eq_left (hmiss_eq.trans hMj), ite_eq_left hMj]
            have hrem : (Fin.removeNth (missCoord (Fin.insertNth i.rev true (revVertex v))) (revInitVertex M).val : Vertex 4) =
                revVertex (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val) :=
              (by decide : ∀ (a : Fin 5) (w : Vertex 4) (N : Vertex 5),
                ¬ weight (Fin.insertNth a true w : Vertex 5) < 4 → w ≠ top4V →
                N (missCoord (Fin.insertNth a true w)) = false →
                (Fin.removeNth (missCoord (Fin.insertNth a.rev true (revVertex w))) (fun k ↦ N k.rev) : Vertex 4) =
                  revVertex (Fin.removeNth (missCoord (Fin.insertNth a true w)) N))
                i v M.val hlt htop hMj
            rw [hrem]; rfl
          · rw [ite_eq_right (fun h ↦ hMj (hmiss_eq.symm.trans h)), ite_eq_right hMj]
    have hrev_inj : Function.Injective (revVertex : Vertex 4 → Vertex 4) := fun a b he ↦ by
      have := congrArg revVertex he; simpa [revVertex_involutive] using this
    have hrev_L (i : Fin 5) : rename revInitVertex (LFormK g h1 i.rev) = LFormK g' h1' i := by
      rw [LFormK_eq_sum_UFormK, LFormK_eq_sum_UFormK, map_sum]
      refine Finset.sum_bij (fun v _ ↦ revVertex v)
        (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hv (by
          have := congrArg revVertex h0; simpa [show revVertex top4V = top4V by decide] using this), Finset.mem_univ _⟩)
        (fun _ _ _ _ he ↦ hrev_inj he)
        (fun v hv ↦ ⟨revVertex v, Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hv (by
          have := congrArg revVertex h0; simpa [show revVertex top4V = top4V by decide] using this), Finset.mem_univ _⟩,
          revVertex_involutive v⟩)
        (fun v _ ↦ ?_)
      have hh1'_eq : h1' (revVertex v) = h1 v := by simp [h1', Function.comp_def, revVertex_involutive]
      rw [map_mul, rename_C, ← hrev_U i (revVertex v), revVertex_involutive, hh1'_eq]
    have hrev_y : (fun v ↦ y (revVertex v)) = y := by
      funext v
      have hwf : weightFin5 (revVertex v) = weightFin5 v := Fin.ext (weight_revVertex v)
      simp [y, oneStepProfY_eq_weightFin5, hwf]
    have hrev_H (i : Fin 5) : rename revInitVertex (hessFormK P y g i.rev) = hessFormK Q y g' i := by
      refine MvPolynomial.funext fun u ↦ ?_
      rw [eval_rename, eval_hessFormK_eq, eval_hessFormK_eq]
      have hU_eq (v : Vertex 4) : MvPolynomial.eval (u ∘ revInitVertex) (UFormK g i.rev (revVertex v)) =
          MvPolynomial.eval u (UFormK g' i v) := by
        rw [← eval_rename, hrev_U]
      -- Both sides equal `(1/2) * ∑_{v ≠ top4V} ∑_{w ≠ top4V, w ≠ v} H_{v,w} U(v) U(w)` — use `2 * LHS = 2 * RHS`!
      have hdouble (R : MvPolynomial (Vertex 4) K) (g₀ : Vertex 4 → K) (j : Fin 5) (u₀ : Cube.InitialData 4 K) :
          (2 : K) * (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ vtxKey v < vtxKey w),
              MvPolynomial.eval y (pderiv v (pderiv w R)) *
                MvPolynomial.eval u₀ (UFormK g₀ j v) * MvPolynomial.eval u₀ (UFormK g₀ j w)) =
          ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v,
              MvPolynomial.eval y (pderiv v (pderiv w R)) *
                MvPolynomial.eval u₀ (UFormK g₀ j v) * MvPolynomial.eval u₀ (UFormK g₀ j w) :=
        double_upper_tri_sum
          (fun v w ↦ MvPolynomial.eval y (pderiv v (pderiv w R)) *
            MvPolynomial.eval u₀ (UFormK g₀ j v) * MvPolynomial.eval u₀ (UFormK g₀ j w))
          (fun v w ↦ by rw [pderiv_comm_w1]; ring)
      have h2ne : (2 : K) ≠ 0 := two_ne_zero
      apply mul_left_cancel₀ h2ne
      rw [hdouble P g i.rev (u ∘ revInitVertex), hdouble Q g' i u]
      refine Finset.sum_bij (fun v _ ↦ revVertex v)
        (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hv (by
          have := congrArg revVertex h0; simpa [show revVertex top4V = top4V by decide] using this), Finset.mem_univ _⟩)
        (fun _ _ _ _ he ↦ hrev_inj he)
        (fun v hv ↦ ⟨revVertex v, Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hv (by
          have := congrArg revVertex h0; simpa [show revVertex top4V = top4V by decide] using this), Finset.mem_univ _⟩,
          revVertex_involutive v⟩)
        (fun v _ ↦ ?_)
      refine Finset.sum_bij (fun w _ ↦ revVertex w)
        (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hw (hrev_inj h0),
          Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) (by
            have := congrArg revVertex h0; simpa [show revVertex top4V = top4V by decide] using this), Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ he ↦ hrev_inj he)
        (fun w hw ↦ ⟨revVertex w, Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hw (by
            have := congrArg revVertex h0; simpa [revVertex_involutive] using this),
          Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) (by
            have := congrArg revVertex h0; simpa [show revVertex top4V = top4V by decide] using this), Finset.mem_univ _⟩⟩,
          revVertex_involutive w⟩)
        (fun w _ ↦ ?_)
      have hpdQ : MvPolynomial.eval y (pderiv (revVertex v) (pderiv (revVertex w) Q)) =
          MvPolynomial.eval y (pderiv v (pderiv w P)) := by
        dsimp only [Q]
        rw [pderiv_revDirPoly, pderiv_revDirPoly, revVertex_involutive, revVertex_involutive,
          eval_revDirPoly, hrev_y]
      rw [hpdQ, ← hU_eq (revVertex v), ← hU_eq (revVertex w), revVertex_involutive, revVertex_involutive]
    have hfac' : ∀ i : Fin 5, hessFormK Q y g' i = LFormK g' h1' i * F' := fun i ↦ by
      have := congrArg (rename revInitVertex) (hfac i.rev)
      rwa [map_mul, hrev_H, hrev_L] at this
    have hh1'_bot : h1' bot4V ≠ 0 := by
      have : revVertex bot4V = bot4V := by decide
      simpa [h1', Function.comp_def, this] using hh1_bot
    have hzero := pderiv_singV_bot4V_eq_zero_of_facet0_g hF'_lin hf0_rev hq03_rev hh1'_bot hfac'
    apply hS1_ne
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := hzero k.rev
    dsimp only [Q] at hk
    rw [pderiv_revDirPoly, pderiv_revDirPoly, show revVertex bot4V = bot4V by decide,
      revVertex_singV, Fin.rev_rev, eval_revDirPoly, hrev_y] at hk
    exact hk

end Case1Annihilation

/-! ## 3. `REV` Reduction of `W₁ ≠ 0` & Subcase 2b (`W₁ = W₂ = 0`) Closure -/

section Case2Closure

variable {K : Type*} [Field K]

private theorem x4Val_indep_x3_of_wronskian2_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hW2 : wronskian2 P = 0)
    (a b c₁ c₂ : K) :
    MvPolynomial.eval ![a, b, c₁] (allDegAlpha P) * MvPolynomial.eval ![a, b, c₂] (allDegBeta P) =
    MvPolynomial.eval ![a, b, c₁] (allDegBeta P) * MvPolynomial.eval ![a, b, c₂] (allDegAlpha P) := by
  classical
  let line : Fin 3 → Polynomial K := ![Polynomial.C a, Polynomial.C b, Polynomial.X]
  let f : Polynomial K := aeval line (allDegAlpha P)
  let g : Polynomial K := aeval line (allDegBeta P)
  have hf (t : K) : f.eval t = MvPolynomial.eval ![a, b, t] (allDegAlpha P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (allDegAlpha P)) (funext fun i ↦ by fin_cases i <;> simp [line])
  have hg (t : K) : g.eval t = MvPolynomial.eval ![a, b, t] (allDegBeta P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (allDegBeta P)) (funext fun i ↦ by fin_cases i <;> simp [line])
  have hderiv (G : MvPolynomial (Fin 3) K) :
      (aeval line G).derivative = aeval line (pderiv 2 G) := by
    induction G using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X,
        smul_eq_mul, map_add, ih, Pi.single_apply]
      fin_cases i <;> simp [line, Polynomial.derivative_X, Polynomial.derivative_C] <;> ring
  have hW : f * g.derivative - g * f.derivative = 0 := by
    have h0 := congrArg (aeval line) hW2
    rw [map_zero, wronskian2, map_sub, map_mul, map_mul, ← hderiv, ← hderiv] at h0
    exact h0
  by_cases hf0 : f = 0
  · simp [← hf, hf0]
  · let H : Polynomial K := Polynomial.C (f.eval c₁) * g - Polynomial.C (g.eval c₁) * f
    have hW_H : f * H.derivative = f.derivative * H := by
      dsimp only [H]
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_C, zero_mul, zero_mul, zero_add, zero_add]
      linear_combination Polynomial.C (f.eval c₁) * hW
    have hH_zero : H = 0 := by
      by_contra hHne
      -- Write `f = (X - C c₁)^m * f₁` and `H = (X - C c₁)^k * H₁` with `f₁(c₁) ≠ 0`, `H₁(c₁) ≠ 0`, `k ≥ 1`!
      -- Wait: even simpler! Take the smallest `n` with `H.eval = 0`? No, `k := rootMultiplicity c₁ H ≥ 1`, `m := rootMultiplicity c₁ f`!
      -- Look at `coeff_X_sub_C` / `rootMultiplicity`:
      -- `f * H' = f' * H` → `(k - m) * f₁(c₁) * H₁(c₁) = 0` → `k = m`... wait: `k` can equal `m` if `f(c₁) = 0`!
      -- Wait: if `f(c₁) = 0`, we want `0 * g(c₂) = g(c₁) * f(c₂)`, i.e. `g(c₁) = 0`!
      -- Even simpler: pick ANY `c₀` with `f(c₀) ≠ 0` (exists since `f ≠ 0` and `Infinite K`)!
      -- Show `∀ t, f(c₀) * g(t) = g(c₀) * f(t)` (since `m = 0` at `c₀`, so `k ≥ 1 > m = 0` forces `H_c0 = 0`!!)!
      -- Then `f(c₀) * (f(c₁) * g(c₂) - g(c₁) * f(c₂)) = 0`, cancel `f(c₀) ≠ 0`!!
      obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset f.roots.toFinset
      have hfc₀ : f.eval c₀ ≠ 0 := fun h0 ↦
        hc₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr h0))
      let H₀ : Polynomial K := Polynomial.C (f.eval c₀) * g - Polynomial.C (g.eval c₀) * f
      have hW_H₀ : f * H₀.derivative = f.derivative * H₀ := by
        dsimp only [H₀]
        rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_C, Polynomial.derivative_C, zero_mul, zero_mul, zero_add, zero_add]
        linear_combination Polynomial.C (f.eval c₀) * hW
      have hH₀_zero : H₀ = 0 := by
        by_contra hH₀ne
        have hdvd : ∀ n : ℕ, (Polynomial.X - Polynomial.C c₀) ^ n ∣ H₀ := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            obtain ⟨q, hq⟩ := ih
            have hq0 : q.eval c₀ = 0 := by
              cases n with
              | zero =>
                rw [pow_zero, one_mul] at hq
                rw [← hq]; simp [H₀]; ring
              | succ n' =>
                have hd := congrArg Polynomial.derivative hq
                rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at hd
                have hdx : Polynomial.derivative (Polynomial.X - Polynomial.C c₀) = 1 := by
                  rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
                rw [hdx, mul_one, show n' + 1 - 1 = n' by omega] at hd
                have hrel := hW_H₀
                rw [hd, hq] at hrel
                have hfac : (Polynomial.X - Polynomial.C c₀) ^ n' *
                    (f * (Polynomial.C ((n' + 1 : ℕ) : K) * q + (Polynomial.X - Polynomial.C c₀) * q.derivative) -
                     f.derivative * ((Polynomial.X - Polynomial.C c₀) * q)) = 0 := by
                  have hpow : (Polynomial.X - Polynomial.C c₀) ^ (n' + 1) =
                      (Polynomial.X - Polynomial.C c₀) ^ n' * (Polynomial.X - Polynomial.C c₀) := pow_succ _ _
                  linear_combination hrel + (f.derivative * q - f * q.derivative) * hpow
                have hinner : f * (Polynomial.C ((n' + 1 : ℕ) : K) * q + (Polynomial.X - Polynomial.C c₀) * q.derivative) -
                    f.derivative * ((Polynomial.X - Polynomial.C c₀) * q) = 0 :=
                  (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c₀))
                have hev := congrArg (Polynomial.eval c₀) hinner
                simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
                  Polynomial.eval_X, Polynomial.eval_C, sub_self,
                  zero_mul, mul_zero, add_zero, sub_zero, Polynomial.eval_zero] at hev
                have hn_ne : ((n' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
                exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left hfc₀)).resolve_left hn_ne
            obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
            refine ⟨q', ?_⟩
            rw [hq, hq', pow_succ]; ring
        obtain ⟨q, hq⟩ := hdvd (H₀.natDegree + 1)
        have hqne : q ≠ 0 := fun h0 ↦ hH₀ne (by rw [hq, h0, mul_zero])
        have hdeg := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c₀)) hqne,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
        omega
      have hrel1 : f.eval c₀ * g.eval c₁ = g.eval c₀ * f.eval c₁ := by
        have := congrArg (Polynomial.eval c₁) hH₀_zero
        simp only [H₀, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at this
        exact sub_eq_zero.mp this
      have hrel2 : Polynomial.C (f.eval c₀) * H = 0 := by
        have hCrel : Polynomial.C (f.eval c₀) * Polynomial.C (g.eval c₁) =
            Polynomial.C (g.eval c₀) * Polynomial.C (f.eval c₁) := by
          rw [← map_mul, ← map_mul, hrel1]
        dsimp only [H]
        linear_combination Polynomial.C (f.eval c₁) * hH₀_zero - f * hCrel
      exact hHne ((mul_eq_zero.mp hrel2).resolve_left (Polynomial.C_ne_zero.mpr hfc₀))
    have hev := congrArg (Polynomial.eval c₂) hH_zero
    simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
      hf, hg] at hev
    exact sub_eq_zero.mp hev

/-- **Exact `REV` Transfer `W₁(P) ≠ 0 → W₂(REV P) ≠ 0` (World I, ALL degrees `d ≤ 16`, `CharZero K`):**
if `P` is in World I and `wronskian1 P ≠ 0`, then `wronskian2 (complementPoly P) ≠ 0`! -/
theorem wronskian2_complementPoly_ne_zero_of_wronskian1_ne_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hW1 : wronskian1 P ≠ 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) :
    wronskian2 (complementPoly P) ≠ 0 := by
  classical
  let R := complementPoly P
  have hαR : allDegAlpha R ≠ 0 := fun h0 ↦ by
    rw [allDegAlpha_complementPoly] at h0
    exact hα ((MvPolynomial.rename_injective Fin.rev Fin.rev_injective) (by simpa using h0))
  intro hW2R
  -- Build nonzero polynomials on `Fin 6` with coordinates `(x₀, x₁, x₂, x₃, c₀, t)`:
  let emb3 (a b c : Fin 6) : Fin 3 → Fin 6 := ![a, b, c]
  have hemb3_inj (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Function.Injective (emb3 a b c) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [emb3] at h ⊢ <;>
      first | exact absurd h hab | exact absurd h hac | exact absurd h hbc |
              exact absurd h.symm hab | exact absurd h.symm hac | exact absurd h.symm hbc
  let emb4 : Fin 4 → Fin 6 := ![0, 1, 2, 3]
  have hemb4_inj : Function.Injective emb4 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [emb4] at h ⊢
  let F1 : MvPolynomial (Fin 6) K := rename (emb3 1 2 3) (allDegAlpha P)
  let F2 : MvPolynomial (Fin 6) K := rename (emb3 1 2 3) (wronskian1 P)
  let F3 : MvPolynomial (Fin 6) K := rename emb4 (clearedAlpha1 P)
  let F4 : MvPolynomial (Fin 6) K :=
    rename (emb3 5 3 4) (allDegAlpha R) * X 1 + rename (emb3 5 3 4) (allDegBeta R)
  have hF1 : F1 ≠ 0 := fun h0 ↦ hα ((MvPolynomial.rename_injective _ (hemb3_inj 1 2 3 (by decide) (by decide) (by decide))) (by simpa [F1] using h0))
  have hF2 : F2 ≠ 0 := fun h0 ↦ hW1 ((MvPolynomial.rename_injective _ (hemb3_inj 1 2 3 (by decide) (by decide) (by decide))) (by simpa [F2] using h0))
  have hF3 : F3 ≠ 0 := fun h0 ↦ hα1 ((MvPolynomial.rename_injective _ hemb4_inj) (by simpa [F3] using h0))
  have hF4 : F4 ≠ 0 := by
    intro h0
    have hd := congrArg (pderiv (1 : Fin 6)) h0
    have hpd_zero (G : MvPolynomial (Fin 3) K) : pderiv (1 : Fin 6) (rename (emb3 5 3 4) G) = 0 := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p j ih =>
        have hne : emb3 5 3 4 j ≠ 1 := by fin_cases j <;> decide
        simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hne, ih]
    simp only [F4, map_zero, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
      hpd_zero, Pi.single_eq_same, mul_one, add_zero] at hd
    exact hαR ((MvPolynomial.rename_injective _ (hemb3_inj 5 3 4 (by decide) (by decide) (by decide))) (by simpa using hd))
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hF1 hF2) hF3) hF4)
  simp only [map_mul, mul_ne_zero_iff] at hz
  -- Univariate polynomials in `t` (`qPoly`) and in `x₂` (`αPoly, βPoly, w1Poly, cl1Poly`):
  let qLine : Fin 3 → Polynomial K := ![Polynomial.X, Polynomial.C (z 3), Polynomial.C (z 4)]
  let qPoly : Polynomial K := aeval qLine (allDegAlpha R) * Polynomial.C (z 1) + aeval qLine (allDegBeta R)
  have hq_eval (t : K) : qPoly.eval t =
      MvPolynomial.eval ![t, z 3, z 4] (allDegAlpha R) * z 1 +
      MvPolynomial.eval ![t, z 3, z 4] (allDegBeta R) := by
    have hqline : (fun i : Fin 3 ↦ (qLine i).eval t) = ![t, z 3, z 4] := by
      funext i; fin_cases i <;> simp [qLine]
    simp only [qPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_aeval_poly_w1, hqline]
  have hq_ne : qPoly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (z 5)) h0
    rw [hq_eval, Polynomial.eval_zero] at hev
    have h4 : MvPolynomial.eval z F4 ≠ 0 := hz.2
    simp only [F4, map_add, map_mul, eval_rename, eval_X] at h4
    have h4eq : (z ∘ emb3 5 3 4) = ![z 5, z 3, z 4] := by
      funext i; fin_cases i <;> rfl
    rw [h4eq] at h4
    exact h4 hev
  let xLine3 : Fin 3 → Polynomial K := ![Polynomial.C (z 1), Polynomial.X, Polynomial.C (z 3)]
  let xLine4 : Fin 4 → Polynomial K := ![Polynomial.C (z 0), Polynomial.C (z 1), Polynomial.X, Polynomial.C (z 3)]
  let αPoly : Polynomial K := aeval xLine3 (allDegAlpha P)
  let βPoly : Polynomial K := aeval xLine3 (allDegBeta P)
  let w1Poly : Polynomial K := aeval xLine3 (wronskian1 P)
  let cl1Poly : Polynomial K := aeval xLine4 (clearedAlpha1 P)
  have hα_eval (t : K) : αPoly.eval t = MvPolynomial.eval ![z 1, t, z 3] (allDegAlpha P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (allDegAlpha P)) (funext fun i ↦ by fin_cases i <;> simp [xLine3])
  have hβ_eval (t : K) : βPoly.eval t = MvPolynomial.eval ![z 1, t, z 3] (allDegBeta P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (allDegBeta P)) (funext fun i ↦ by fin_cases i <;> simp [xLine3])
  have hw1_eval (t : K) : w1Poly.eval t = MvPolynomial.eval ![z 1, t, z 3] (wronskian1 P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (wronskian1 P)) (funext fun i ↦ by fin_cases i <;> simp [xLine3])
  have hcl1_eval (t : K) : cl1Poly.eval t = MvPolynomial.eval ![z 0, z 1, t, z 3] (clearedAlpha1 P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (clearedAlpha1 P)) (funext fun i ↦ by fin_cases i <;> simp [xLine4])
  have hαPoly_ne : αPoly ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval (z 2)) h0
    rw [hα_eval, Polynomial.eval_zero] at hev
    have h1 := hz.1.1.1; simp only [F1, eval_rename] at h1
    have heq : (z ∘ emb3 1 2 3) = ![z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
    rw [heq] at h1; exact h1 hev
  have hw1Poly_ne : w1Poly ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval (z 2)) h0
    rw [hw1_eval, Polynomial.eval_zero] at hev
    have h2 := hz.1.1.2; simp only [F2, eval_rename] at h2
    have heq : (z ∘ emb3 1 2 3) = ![z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
    rw [heq] at h2; exact h2 hev
  have hcl1Poly_ne : cl1Poly ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval (z 2)) h0
    rw [hcl1_eval, Polynomial.eval_zero] at hev
    have h3 := hz.1.2; simp only [F3, eval_rename] at h3
    have heq : (z ∘ emb4) = ![z 0, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
    rw [heq] at h3; exact h3 hev
  -- Every `t` with `αPoly.eval t ≠ 0` and `cl1Poly.eval t ≠ 0` satisfies `qPoly.eval φ_P(z 1, t, z 3) = 0`!
  let Rprod : Polynomial K := αPoly * cl1Poly * ∏ r ∈ qPoly.roots.toFinset, (βPoly + Polynomial.C r * αPoly)
  have hR_zero : Rprod = 0 := by
    by_contra hRne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Rprod.roots.toFinset
    have hRt : Rprod.eval t ≠ 0 := fun h0 ↦
      ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr h0))
    have hαt : αPoly.eval t ≠ 0 := fun h0 ↦ hRt (by simp [Rprod, h0])
    have hcl1t : cl1Poly.eval t ≠ 0 := fun h0 ↦ hRt (by simp [Rprod, h0])
    let x : Fin 4 → K := ![z 0, z 1, t, z 3]
    have hmidx : midTriple x = ![z 1, t, z 3] := by funext i; fin_cases i <;> rfl
    have hαx : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0 := by
      rw [hmidx, ← hα_eval]; exact hαt
    have hα1x : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 := by
      have h1 : MvPolynomial.eval x (clearedAlpha1 P) ≠ 0 := by rw [← hcl1_eval]; exact hcl1t
      rw [eval_clearedAlpha1 P x hαx] at h1
      exact right_ne_zero_of_mul h1
    have hA1x : MvPolynomial.eval (shift4Val P x) (allDegA P) = 0 := by
      have h0 := congrArg (MvPolynomial.eval x) hA1
      rw [eval_clearedA1 P x hαx, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    -- Rewrite `α_P(t, z 3, φ)` and `A_P(z 1, t, z 3, φ)` in terms of `R = complementPoly P`!
    set φ : K := x4Val P x
    have hrev1 : ((![φ, z 3, t] : Fin 3 → K) ∘ Fin.rev) = midTriple (shift4Val P x) := by
      funext i; fin_cases i <;> rfl
    have hαR_ne : MvPolynomial.eval ![φ, z 3, t] (allDegAlpha R) ≠ 0 := by
      dsimp only [R]; rw [allDegAlpha_complementPoly, eval_rename, hrev1]; exact hα1x
    have hA_R_zero : MvPolynomial.eval ![φ, z 3, t] (allDegAlpha R) * z 1 +
        MvPolynomial.eval ![φ, z 3, t] (allDegBeta R) = 0 := by
      dsimp only [R]
      rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, eval_rename, eval_rename, hrev1]
      have hms : (shift4Val P x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val P x) := by
        funext i; fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hms] at hA1x
      exact hA1x
    have hind := x4Val_indep_x3_of_wronskian2_zero hW2R φ (z 3) t (z 4)
    have hq0 : qPoly.eval φ = 0 := by
      rw [hq_eval]
      have hmul : MvPolynomial.eval ![φ, z 3, t] (allDegAlpha R) *
          (MvPolynomial.eval ![φ, z 3, z 4] (allDegAlpha R) * z 1 +
           MvPolynomial.eval ![φ, z 3, z 4] (allDegBeta R)) = 0 := by
        linear_combination MvPolynomial.eval ![φ, z 3, z 4] (allDegAlpha R) * hA_R_zero + hind
      exact (mul_eq_zero.mp hmul).resolve_left hαR_ne
    have hmem : φ ∈ qPoly.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hq0)
    have hfac0 : (βPoly + Polynomial.C φ * αPoly).eval t = 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hβ_eval, hα_eval]
      have hφ_def : φ = -MvPolynomial.eval ![z 1, t, z 3] (allDegBeta P) /
          MvPolynomial.eval ![z 1, t, z 3] (allDegAlpha P) := by
        dsimp only [φ, x4Val]; rw [hmidx]
      rw [hφ_def]
      have hα_ne' : MvPolynomial.eval ![z 1, t, z 3] (allDegAlpha P) ≠ 0 := by
        rw [← hα_eval]; exact hαt
      field_simp [hα_ne']; ring
    apply hRt
    simp only [Rprod, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero hmem hfac0, mul_zero]
  have hprod0 : ∏ r ∈ qPoly.roots.toFinset, (βPoly + Polynomial.C r * αPoly) = 0 :=
    (mul_eq_zero.mp hR_zero).resolve_left (mul_ne_zero hαPoly_ne hcl1Poly_ne)
  obtain ⟨r, _, hr0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hderiv_eq (G : MvPolynomial (Fin 3) K) :
      (aeval xLine3 G).derivative = aeval xLine3 (pderiv 1 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X,
        smul_eq_mul, map_add, ih, Pi.single_apply]
      fin_cases i <;> simp [xLine3, Polynomial.derivative_X, Polynomial.derivative_C] <;> ring
  have hw1_eq : w1Poly = αPoly * βPoly.derivative - βPoly * αPoly.derivative := by
    simp only [w1Poly, wronskian1, map_sub, map_mul, hderiv_eq, αPoly, βPoly]
  have hβ_eq : βPoly = -(Polynomial.C r * αPoly) := eq_neg_of_add_eq_zero_left hr0
  apply hw1Poly_ne
  rw [hw1_eq, hβ_eq, Polynomial.derivative_neg, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add]
  ring

private theorem not_zero_rows_012 [CharZero K]
    {p r : Fin 4 → K} {a : K} (ha : a ≠ 0)
    (hsum_p : p 0 + p 1 + p 2 + p 3 = a)
    (hsum_r : r 0 + r 1 + r 2 + r 3 = a⁻¹)
    (hclass : (∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧ p 0 = a ∧ p 1 = a * ζ ∧ p 2 = a * ζ ^ 2 ∧ p 3 = a) ∨
      (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ p k₁ = 0 ∧ p k₂ = 0))
    (hrk2 : ¬ ∃ (v : Fin 5 → K) (s : Fin 5 → K), ∀ i k : Fin 5, singletonBlock r p i k = s i * v k)
    (h0 : ∀ k, singletonBlock r p 0 k = 0) (h1 : ∀ k, singletonBlock r p 1 k = 0)
    (h2 : ∀ k, singletonBlock r p 2 k = 0) : False := by
  have hstep_pr (n : Fin 4) (ha1 : ∀ k, singletonBlock r p n.castSucc k = 0)
      (ha2 : ∀ k, singletonBlock r p n.succ k = 0) : r n * p n = 1 := by
    have hs := singletonBlock_row_sub r p n n.castSucc
    rw [ha1, ha2, sub_self] at hs
    have hne : n.castSucc ≠ n.succ := Quadric.OneStep.castSucc_ne_succ n
    simp [hne] at hs
    exact (sub_eq_zero.mp hs.symm).symm
  have hr0p0 : r 0 * p 0 = 1 := hstep_pr 0 h0 h1
  have hr1p1 : r 1 * p 1 = 1 := hstep_pr 1 h1 h2
  have h00 := h0 0
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, ite_true, Matrix.mul_apply,
    Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_false, mul_zero, zero_add,
    show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide,
    show ell 0 4 = 3 by decide, show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide,
    show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide] at h00
  have hp0_eq : p 0 = a := by
    have h : 1 - a⁻¹ * p 0 = 0 := by linear_combination h00 + p 0 * hsum_r
    have h' : a⁻¹ * p 0 = 1 := (sub_eq_zero.mp h).symm
    calc p 0 = a * (a⁻¹ * p 0) := by field_simp [ha]
      _ = a * 1 := by rw [h']
      _ = a := mul_one a
  have hp1_ne : p 1 ≠ 0 := right_ne_zero_of_mul (hr1p1 ▸ one_ne_zero)
  rcases hclass with ⟨ζ, hζ, _, hp1, hp2, hp3⟩ | ⟨k₁, k₂, hne, hk₁, hk₂⟩
  · have hr0_eq : r 0 = a⁻¹ := by
      rw [hp0_eq] at hr0p0; exact mul_right_cancel₀ ha (hr0p0.trans (inv_mul_cancel₀ ha).symm)
    have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    have hr1_eq : r 1 = ζ ^ 2 * a⁻¹ := by
      rw [hp1] at hr1p1
      have hmul : (r 1 - ζ ^ 2 * a⁻¹) * (a * ζ) = 0 := by
        have : (ζ ^ 2 * a⁻¹) * (a * ζ) = 1 := by field_simp [ha]; exact hζ3
        linear_combination hr1p1 - this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by
        intro h0'; exact ha (by
          rcases mul_eq_zero.mp h0' with h | h
          · exact h
          · rw [h] at hζ; norm_num at hζ)))
    have h03 := h0 3
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Fin.reduceEq, ite_false,
      zero_sub, neg_eq_zero, Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, ite_true,
      zero_mul, mul_zero, zero_add, add_zero,
      show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 4 = 3 by decide,
      show ell 1 3 = 2 by decide, show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp2, hp3, hr0_eq, hr1_eq] at h03
    have hr3_eq : r 3 = a⁻¹ := by
      have h : a * (r 3 - a⁻¹) = 0 := by
        have h1' : a⁻¹ * (a * ζ ^ 2) + ζ ^ 2 * a⁻¹ * (a * ζ ^ 2) = -1 := by
          field_simp [ha]; linear_combination (ζ ^ 2 - ζ + 1) * hζ
        linear_combination h03 - h1' - mul_inv_cancel₀ ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)
    have hr2_eq : r 2 = ζ * a⁻¹ := by
      have h : r 2 - ζ * a⁻¹ = 0 := by
        have h1' : a⁻¹ + ζ ^ 2 * a⁻¹ + ζ * a⁻¹ + a⁻¹ = a⁻¹ := by
          field_simp [ha]; linear_combination hζ
        linear_combination hsum_r - hr0_eq - hr1_eq - hr3_eq - h1'
      exact sub_eq_zero.mp h
    have hrp : ∀ n : Fin 4, r n * p n = 1 := fun n ↦ by
      fin_cases n
      · exact hr0p0
      · exact hr1p1
      · change r 2 * p 2 = 1; rw [hr2_eq, hp2]; field_simp [ha]; exact hζ3
      · change r 3 * p 3 = 1; rw [hr3_eq, hp3]; field_simp [ha]
    apply hrk2; refine ⟨0, fun _ ↦ 0, fun i k ↦ ?_⟩
    simp only [zero_mul]
    have hrow_eq (n : Fin 4) : singletonBlock r p n.castSucc k = singletonBlock r p n.succ k := by
      have hs := singletonBlock_row_sub r p n k
      rw [hrp n, sub_self, zero_mul] at hs; exact sub_eq_zero.mp hs
    fin_cases i
    · exact h0 k
    · exact h1 k
    · exact h2 k
    · exact (hrow_eq 2).symm.trans (h2 k)
    · exact (hrow_eq 3).symm.trans ((hrow_eq 2).symm.trans (h2 k))
  · have hk1_ne0 : k₁ ≠ 0 := fun h ↦ ha (by rw [← hp0_eq, ← h, hk₁])
    have hk1_ne1 : k₁ ≠ 1 := fun h ↦ hp1_ne (h ▸ hk₁)
    have hk2_ne0 : k₂ ≠ 0 := fun h ↦ ha (by rw [← hp0_eq, ← h, hk₂])
    have hk2_ne1 : k₂ ≠ 1 := fun h ↦ hp1_ne (h ▸ hk₂)
    have h23 : p 2 = 0 ∧ p 3 = 0 := by
      have hcases : (k₁ = 2 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 2) :=
        (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
          (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) k₁ k₂ hne hk1_ne0 hk1_ne1 hk2_ne0 hk2_ne1
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hk₁, hk₂⟩
      · exact ⟨hk₂, hk₁⟩
    exact hp1_ne (by linear_combination hsum_p - hp0_eq - h23.1 - h23.2)

private theorem not_zero_rows_123 [CharZero K]
    {p r : Fin 4 → K} {a : K} (ha : a ≠ 0)
    (hsum_r : r 0 + r 1 + r 2 + r 3 = a⁻¹)
    (hclass : (∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧ p 0 = a ∧ p 1 = a * ζ ∧ p 2 = a * ζ ^ 2 ∧ p 3 = a) ∨
      (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ p k₁ = 0 ∧ p k₂ = 0))
    (hrk2 : ¬ ∃ (v : Fin 5 → K) (s : Fin 5 → K), ∀ i k : Fin 5, singletonBlock r p i k = s i * v k)
    (h1 : ∀ k, singletonBlock r p 1 k = 0) (h2 : ∀ k, singletonBlock r p 2 k = 0)
    (h3 : ∀ k, singletonBlock r p 3 k = 0) : False := by
  have hstep_pr (n : Fin 4) (ha1 : ∀ k, singletonBlock r p n.castSucc k = 0)
      (ha2 : ∀ k, singletonBlock r p n.succ k = 0) : r n * p n = 1 := by
    have hs := singletonBlock_row_sub r p n n.castSucc
    rw [ha1, ha2, sub_self] at hs
    have hne : n.castSucc ≠ n.succ := Quadric.OneStep.castSucc_ne_succ n
    simp [hne] at hs
    exact (sub_eq_zero.mp hs.symm).symm
  have hr1p1 : r 1 * p 1 = 1 := hstep_pr 1 h1 h2
  have hr2p2 : r 2 * p 2 = 1 := hstep_pr 2 h2 h3
  have hp1_ne : p 1 ≠ 0 := right_ne_zero_of_mul (hr1p1 ▸ one_ne_zero)
  have hp2_ne : p 2 ≠ 0 := right_ne_zero_of_mul (hr2p2 ▸ one_ne_zero)
  have h10 := h1 0; have h14 := h1 4; have h21 := h2 1; have h23 := h2 3
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Fin.reduceEq, ite_false,
    zero_sub, neg_eq_zero, Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, ite_true,
    zero_mul, mul_zero, zero_add, add_zero,
    show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
    show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
    show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
    show ell 0 4 = 3 by decide, show ell 3 4 = 3 by decide,
    show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
    show ell 0 3 = 2 by decide, show ell 4 3 = 3 by decide] at h10 h14 h21 h23
  rcases hclass with ⟨ζ, _, hp0, _, _, hp3⟩ | ⟨k₁, k₂, hne, hk₁, hk₂⟩
  · have hr123 : r 1 + r 2 + r 3 = 0 :=
      (mul_eq_zero.mp (by rw [hp0] at h10; linear_combination h10)).resolve_right ha
    have hr012 : r 0 + r 1 + r 2 = 0 :=
      (mul_eq_zero.mp (by rw [hp3] at h14; linear_combination h14)).resolve_right ha
    have hr0_eq : r 0 = a⁻¹ := by linear_combination hsum_r - hr123
    have hr3_eq : r 3 = a⁻¹ := by linear_combination hsum_r - hr012
    have hrp : ∀ n : Fin 4, r n * p n = 1 := fun n ↦ by
      fin_cases n
      · change r 0 * p 0 = 1; rw [hr0_eq, hp0]; field_simp [ha]
      · exact hr1p1
      · exact hr2p2
      · change r 3 * p 3 = 1; rw [hr3_eq, hp3]; field_simp [ha]
    apply hrk2; refine ⟨0, fun _ ↦ 0, fun i k ↦ ?_⟩
    simp only [zero_mul]
    have hrow_eq (n : Fin 4) : singletonBlock r p n.castSucc k = singletonBlock r p n.succ k := by
      have hs := singletonBlock_row_sub r p n k
      rw [hrp n, sub_self, zero_mul] at hs; exact sub_eq_zero.mp hs
    fin_cases i
    · exact (hrow_eq 0).trans (h1 k)
    · exact h1 k
    · exact h2 k
    · exact h3 k
    · exact (hrow_eq 3).symm.trans (h3 k)
  · have hk1_ne1 : k₁ ≠ 1 := fun h ↦ hp1_ne (h ▸ hk₁)
    have hk1_ne2 : k₁ ≠ 2 := fun h ↦ hp2_ne (h ▸ hk₁)
    have hk2_ne1 : k₂ ≠ 1 := fun h ↦ hp1_ne (h ▸ hk₂)
    have hk2_ne2 : k₂ ≠ 2 := fun h ↦ hp2_ne (h ▸ hk₂)
    have h03 : p 0 = 0 ∧ p 3 = 0 := by
      have hcases : (k₁ = 0 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 0) :=
        (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ 1 → a ≠ 2 → b ≠ 1 → b ≠ 2 →
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) k₁ k₂ hne hk1_ne1 hk1_ne2 hk2_ne1 hk2_ne2
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hk₁, hk₂⟩
      · exact ⟨hk₂, hk₁⟩
    rw [h03.1, mul_zero, zero_add] at h21
    rw [h03.2, mul_zero, add_zero] at h23
    have hr23 : r 2 + r 3 = 0 := (mul_eq_zero.mp (by linear_combination h21)).resolve_right hp1_ne
    have hr01 : r 0 + r 1 = 0 := (mul_eq_zero.mp (by linear_combination h23)).resolve_right hp2_ne
    exact inv_ne_zero ha (by linear_combination -hsum_r + hr01 + hr23)

private theorem not_zero_rows_234 [CharZero K]
    {p r : Fin 4 → K} {a : K} (ha : a ≠ 0)
    (hsum_p : p 0 + p 1 + p 2 + p 3 = a)
    (hsum_r : r 0 + r 1 + r 2 + r 3 = a⁻¹)
    (hclass : (∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧ p 0 = a ∧ p 1 = a * ζ ∧ p 2 = a * ζ ^ 2 ∧ p 3 = a) ∨
      (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ p k₁ = 0 ∧ p k₂ = 0))
    (hrk2 : ¬ ∃ (v : Fin 5 → K) (s : Fin 5 → K), ∀ i k : Fin 5, singletonBlock r p i k = s i * v k)
    (h2 : ∀ k, singletonBlock r p 2 k = 0) (h3 : ∀ k, singletonBlock r p 3 k = 0)
    (h4 : ∀ k, singletonBlock r p 4 k = 0) : False := by
  have hstep_pr (n : Fin 4) (ha1 : ∀ k, singletonBlock r p n.castSucc k = 0)
      (ha2 : ∀ k, singletonBlock r p n.succ k = 0) : r n * p n = 1 := by
    have hs := singletonBlock_row_sub r p n n.castSucc
    rw [ha1, ha2, sub_self] at hs
    have hne : n.castSucc ≠ n.succ := Quadric.OneStep.castSucc_ne_succ n
    simp [hne] at hs
    exact (sub_eq_zero.mp hs.symm).symm
  have hr2p2 : r 2 * p 2 = 1 := hstep_pr 2 h2 h3
  have hr3p3 : r 3 * p 3 = 1 := hstep_pr 3 h3 h4
  have h44 := h4 4
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, ite_true, Matrix.mul_apply,
    Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_false, mul_zero, add_zero,
    show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide,
    show ell 4 3 = 3 by decide, show ell 0 4 = 3 by decide, show ell 1 4 = 3 by decide,
    show ell 2 4 = 3 by decide, show ell 3 4 = 3 by decide] at h44
  have hp3_eq : p 3 = a := by
    have h : 1 - a⁻¹ * p 3 = 0 := by linear_combination h44 + p 3 * hsum_r
    have h' : a⁻¹ * p 3 = 1 := (sub_eq_zero.mp h).symm
    calc p 3 = a * (a⁻¹ * p 3) := by field_simp [ha]
      _ = a * 1 := by rw [h']
      _ = a := mul_one a
  have hp2_ne : p 2 ≠ 0 := right_ne_zero_of_mul (hr2p2 ▸ one_ne_zero)
  rcases hclass with ⟨ζ, hζ, hp0, hp1, hp2, _⟩ | ⟨k₁, k₂, hne, hk₁, hk₂⟩
  · have hr3_eq : r 3 = a⁻¹ := by
      rw [hp3_eq] at hr3p3; exact mul_right_cancel₀ ha (hr3p3.trans (inv_mul_cancel₀ ha).symm)
    have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    have hr2_eq : r 2 = ζ * a⁻¹ := by
      rw [hp2] at hr2p2
      have hmul : (r 2 - ζ * a⁻¹) * (a * ζ ^ 2) = 0 := by
        have : (ζ * a⁻¹) * (a * ζ ^ 2) = 1 := by field_simp [ha]; exact hζ3
        linear_combination hr2p2 - this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by
        intro h0'; exact ha (by
          rcases mul_eq_zero.mp h0' with h | h
          · exact h
          · have : ζ = 0 := eq_zero_of_pow_eq_zero h
            rw [this] at hζ; norm_num at hζ)))
    have h41 := h4 1
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Fin.reduceEq, ite_false, zero_sub,
      neg_eq_zero, Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, ite_true, zero_mul, mul_zero,
      add_zero, show ell 4 0 = 0 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide, hp0, hp1,
      hr2_eq, hr3_eq] at h41
    have hr0_eq : r 0 = a⁻¹ := by
      have h : a * (r 0 - a⁻¹) = 0 := by
        have h1' : ζ * a⁻¹ * (a * ζ) + a⁻¹ * (a * ζ) = -1 := by
          field_simp [ha]; linear_combination hζ
        linear_combination h41 - h1' - mul_inv_cancel₀ ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)
    have hr1_eq : r 1 = ζ ^ 2 * a⁻¹ := by
      have h : r 1 - ζ ^ 2 * a⁻¹ = 0 := by
        have h1' : a⁻¹ + ζ ^ 2 * a⁻¹ + ζ * a⁻¹ + a⁻¹ = a⁻¹ := by
          field_simp [ha]; linear_combination hζ
        linear_combination hsum_r - hr0_eq - hr2_eq - hr3_eq - h1'
      exact sub_eq_zero.mp h
    have hrp : ∀ n : Fin 4, r n * p n = 1 := fun n ↦ by
      fin_cases n
      · change r 0 * p 0 = 1; rw [hr0_eq, hp0]; field_simp [ha]
      · change r 1 * p 1 = 1; rw [hr1_eq, hp1]; field_simp [ha]; exact hζ3
      · exact hr2p2
      · exact hr3p3
    apply hrk2; refine ⟨0, fun _ ↦ 0, fun i k ↦ ?_⟩
    simp only [zero_mul]
    have hrow_eq (n : Fin 4) : singletonBlock r p n.castSucc k = singletonBlock r p n.succ k := by
      have hs := singletonBlock_row_sub r p n k
      rw [hrp n, sub_self, zero_mul] at hs; exact sub_eq_zero.mp hs
    fin_cases i
    · exact (hrow_eq 0).trans ((hrow_eq 1).trans (h2 k))
    · exact (hrow_eq 1).trans (h2 k)
    · exact h2 k
    · exact h3 k
    · exact h4 k
  · have hk1_ne3 : k₁ ≠ 3 := fun h ↦ ha (by rw [← hp3_eq, ← h, hk₁])
    have hk1_ne2 : k₁ ≠ 2 := fun h ↦ hp2_ne (h ▸ hk₁)
    have hk2_ne3 : k₂ ≠ 3 := fun h ↦ ha (by rw [← hp3_eq, ← h, hk₂])
    have hk2_ne2 : k₂ ≠ 2 := fun h ↦ hp2_ne (h ▸ hk₂)
    have h01 : p 0 = 0 ∧ p 1 = 0 := by
      have hcases : (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 0) :=
        (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ 3 → a ≠ 2 → b ≠ 3 → b ≠ 2 →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) k₁ k₂ hne hk1_ne3 hk1_ne2 hk2_ne3 hk2_ne2
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hk₁, hk₂⟩
      · exact ⟨hk₂, hk₁⟩
    exact hp2_ne (by linear_combination hsum_p - hp3_eq - h01.1 - h01.2)

/-- **At Most Two Zero Rows of `singletonBlock r p` (`CharZero K`):**
if `∑ p = a ≠ 0`, `∑ r = a⁻¹`, `p` is either `g_zeta` or has at least two zero entries,
and `singletonBlock r p` has rank ≥ 2, then for EVERY pair of distinct faces `a' ≠ b' : Fin 5`
there exists a third face `i ∉ {a', b'}` whose row in `singletonBlock r p` is nonzero! -/
private theorem exists_nonzero_row_M1_avoiding_pair [CharZero K]
    {p r : Fin 4 → K} {a : K} (ha : a ≠ 0)
    (hsum_p : p 0 + p 1 + p 2 + p 3 = a)
    (hsum_r : r 0 + r 1 + r 2 + r 3 = a⁻¹)
    (hclass : (∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧ p 0 = a ∧ p 1 = a * ζ ∧ p 2 = a * ζ ^ 2 ∧ p 3 = a) ∨
      (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ p k₁ = 0 ∧ p k₂ = 0))
    (hrk2 : ¬ ∃ (v : Fin 5 → K) (s : Fin 5 → K), ∀ i k : Fin 5, singletonBlock r p i k = s i * v k)
    (a' b' : Fin 5) :
    ∃ i : Fin 5, i ≠ a' ∧ i ≠ b' ∧ ∃ k : Fin 5, singletonBlock r p i k ≠ 0 := by
  by_contra hall; push Not at hall
  have hM0_row : ∀ i : Fin 5, i ≠ a' → i ≠ b' → ∀ k : Fin 5, singletonBlock r p i k = 0 := hall
  have hrow_const_lt (u : Fin 5) (a0 b0 : Fin 5) (hua : u < a0) (hab : a0 ≤ b0) :
      singletonBlock r p a0 u = singletonBlock r p b0 u := by
    have hstep (n : Fin 4) (hun : u < n.castSucc) :
        singletonBlock r p n.castSucc u = singletonBlock r p n.succ u := by
      have hs := singletonBlock_row_sub r p n u
      have hne1 : u ≠ n.castSucc := ne_of_lt hun
      have hne2 : u ≠ n.succ := ne_of_lt (hun.trans Fin.castSucc_lt_succ)
      simp only [hne1, hne2, ite_false, sub_self, mul_zero] at hs
      exact sub_eq_zero.mp hs
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    induction d generalizing a0 with
    | zero =>
      have : a0 = b0 := Fin.ext (by omega)
      subst this; rfl
    | succ d ih =>
      have ha4 : a0.val < 4 := by have := b0.isLt; omega
      let n : Fin 4 := ⟨a0.val, ha4⟩
      have hna : n.castSucc = a0 := Fin.ext rfl
      have hns_val : n.succ.val = a0.val + 1 := rfl
      have hns_le : n.succ ≤ b0 := Fin.le_def.mpr (by rw [hns_val]; omega)
      have hu_ns : u < n.succ := hua.trans (by rw [← hna]; exact Fin.castSucc_lt_succ)
      rw [← hna, hstep n (hna.symm ▸ hua)]
      exact ih n.succ hu_ns hns_le (by rw [hns_val]; omega)
  have hstep_succ (u v : Fin 5) (huv : u < v)
      (hu : ∀ k, singletonBlock r p u k = 0) (hv : ∀ k, singletonBlock r p v k = 0) :
      ∀ (n : Fin 4), n.castSucc = u → ∀ k, singletonBlock r p n.succ k = 0 := by
    intro n hnu k
    have hns_val : n.succ.val = n.val + 1 := rfl
    have hns_le : n.succ ≤ v := Fin.le_def.mpr (by
      have := Fin.lt_def.mp huv; have : n.val = u.val := congrArg Fin.val hnu; rw [hns_val]; omega)
    have hu_lt : u < n.succ := by rw [← hnu]; exact Fin.castSucc_lt_succ
    have hns_u : singletonBlock r p n.succ u = 0 := by
      rw [hrow_const_lt u n.succ v hu_lt hns_le]; exact hv u
    have hs_u := singletonBlock_row_sub r p n u
    rw [hnu, hu u, hns_u, sub_self] at hs_u
    have hne : u ≠ n.succ := ne_of_lt hu_lt
    simp only [ite_true, hne, ite_false, sub_zero, mul_one] at hs_u
    have hs_k := singletonBlock_row_sub r p n k
    rw [hnu, hu k, ← hs_u, zero_mul, zero_sub, neg_eq_zero] at hs_k
    exact hs_k
  have hbetween (u v : Fin 5) (huv : u < v)
      (hu : ∀ k, singletonBlock r p u k = 0) (hv : ∀ k, singletonBlock r p v k = 0)
      (m : Fin 5) (hum : u ≤ m) (hmv : m ≤ v) : ∀ k, singletonBlock r p m k = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hum)
    induction d generalizing u with
    | zero =>
      have : u = m := Fin.ext (by omega)
      subst this; exact hu
    | succ d ih =>
      have hu4 : u.val < 4 := by have := m.isLt; omega
      let n : Fin 4 := ⟨u.val, hu4⟩
      have hnu : n.castSucc = u := Fin.ext rfl
      have hns_val : n.succ.val = u.val + 1 := rfl
      have hns : ∀ k, singletonBlock r p n.succ k = 0 := hstep_succ u v huv hu hv n hnu
      by_cases hmv' : n.succ = v
      · have : m = v := Fin.ext (by
          have := Fin.le_def.mp hmv; have h1 : n.succ.val = v.val := congrArg Fin.val hmv'
          rw [hns_val] at h1; omega)
        subst this; exact hv
      · have hns_lt : n.succ < v := lt_of_le_of_ne
          (Fin.le_def.mpr (by have := Fin.lt_def.mp huv; rw [hns_val]; omega)) hmv'
        exact ih n.succ hns_lt hns (Fin.le_def.mpr (by rw [hns_val]; omega)) (by rw [hns_val]; omega)
  -- Pick `u < v` with `u + 2 ≤ v` and both `u, v ∉ {a', b'}` (exists among 5 elements avoiding 2!).
  have hex_span : ∃ u v : Fin 5, u ≠ a' ∧ u ≠ b' ∧ v ≠ a' ∧ v ≠ b' ∧ u.val + 2 ≤ v.val :=
    (by decide : ∀ x y : Fin 5, ∃ u v : Fin 5, u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ u.val + 2 ≤ v.val) a' b'
  obtain ⟨u, v, hua, hub, hva, hvb, huv2⟩ := hex_span
  have huv : u < v := Fin.lt_def.mpr (by omega)
  have hu0 := hM0_row u hua hub
  have hv0 := hM0_row v hva hvb
  have hmid (m : Fin 5) (h1 : u.val ≤ m.val) (h2 : m.val ≤ v.val) : ∀ k, singletonBlock r p m k = 0 :=
    hbetween u v huv hu0 hv0 m (Fin.le_def.mpr h1) (Fin.le_def.mpr h2)
  have hu_le2 : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by have := v.isLt; omega
  rcases hu_le2 with hu0 | hu1 | hu2
  · exact not_zero_rows_012 ha hsum_p hsum_r hclass hrk2
      (hmid 0 (by omega) (by omega)) (hmid 1 (by omega) (by omega)) (hmid 2 (by omega) (by omega))
  · exact not_zero_rows_123 ha hsum_r hclass hrk2
      (hmid 1 (by omega) (by omega)) (hmid 2 (by omega) (by omega)) (hmid 3 (by omega) (by omega))
  · exact not_zero_rows_234 ha hsum_p hsum_r hclass hrk2
      (hmid 2 (by omega) (by omega)) (hmid 3 (by omega) (by omega)) (hmid 4 (by omega) (by omega))

/-- **Core Algebraic Contradiction for Sing-Only `g` with `S₁(v) = c₂ * h₁(v)` (`CharZero K`):**
if `g` is supported strictly on weight-1 singletons (`g_zeta` or `≤ 2` nonzero singletons),
`∑_{wt=1} g = a ≠ 0`, `∑_{wt=3} h1 = h1 bot4V / a`, `∑_{wt=1} h1 = 0`, `h1 bot4V ≠ 0`,
`rank(LFormK g h1) ≥ 2`, `∀ i, hessFormK P y g i = LFormK g h1 i * F`, and
`∀ v ≠ top4V, ∑ k : Fin 4, eval y (pderiv (singV k) (pderiv v P)) = c₂ * h1 v` with `c₂ ≠ 0`,
then **`False`**! (5-line `5 c₂ = 2 c₂` when all 5 `L_i ≠ 0`; 3-line `F[pair] = 0` when some `L_{i₀} = 0`!) -/
private theorem false_of_sing_only_S1_eq_c2_h1 [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) {y g h1 : Vertex 4 → K}
    {a c₂ : K} (ha : a ≠ 0) (hc₂ : c₂ ≠ 0)
    (hgbot : g bot4V = 0)
    (hg2 : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (hg3 : ∀ q : Fin 4, g (lagW3 q) = 0)
    (hsum1_g : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hclass : (∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧
        g (singV 0) = a ∧ g (singV 1) = a * ζ ∧ g (singV 2) = a * ζ ^ 2 ∧ g (singV 3) = a) ∨
      (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ g (singV k₁) = 0 ∧ g (singV k₂) = 0))
    (hh1_bot : h1 bot4V ≠ 0)
    (hsum1_h1 : ∑ k : Fin 4, h1 (singV k) = 0)
    (hsum3_h1 : ∑ q : Fin 4, h1 (lagW3 q) = h1 bot4V / a)
    (hrk2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀)
    {F : MvPolynomial (Cube.InitialVertex 4) K} (hF : IsLinearInitForm F)
    (hfac : ∀ i : Fin 5, hessFormK P y g i = LFormK g h1 i * F)
    (hS1 : ∀ v : Vertex 4, v ≠ top4V →
      ∑ k : Fin 4, MvPolynomial.eval y (pderiv (singV k) (pderiv v P)) = c₂ * h1 v) :
    False := by
  classical
  -- Step 1: For sing-only `g`, `eval (Pi.single M 1) (UFormK g i v)` vanishes on EVERY `wt(M) = 2`
  -- unless `v` has weight 1 and `insertNth i true v = M`!
  have hZ_wt2 (j : Fin 5) (M : Cube.InitialVertex 4) (hMw : weight M.val = 2) :
      MvPolynomial.eval (Pi.single M (1 : K)) (ZFormK g j) = 0 := by
    rw [eval_ZFormK, neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hwt
    · by_cases hMeq : (⟨Fin.insertNth j false w, by
          have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top w hwt
          rw [Cube.CountingCompletion.weight_insertNth]; simpa using hlt'⟩ : Cube.InitialVertex 4) = M
      · have hw2 : weight w = 2 := by
          have := congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) hMeq
          rw [Cube.CountingCompletion.weight_insertNth] at this; simpa [hMw] using this
        rw [hg2 w hw2, zero_mul]
      · simp [hMeq]
    · rfl
  have hZ_wt3 (j : Fin 5) (M : Cube.InitialVertex 4) (hMw : weight M.val = 3) :
      MvPolynomial.eval (Pi.single M (1 : K)) (ZFormK g j) = 0 := by
    rw [eval_ZFormK, neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hwt
    · by_cases hMeq : (⟨Fin.insertNth j false w, by
          have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top w hwt
          rw [Cube.CountingCompletion.weight_insertNth]; simpa using hlt'⟩ : Cube.InitialVertex 4) = M
      · have hw3 : weight w = 3 := by
          have := congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) hMeq
          rw [Cube.CountingCompletion.weight_insertNth] at this; simpa [hMw] using this
        obtain ⟨q, hq⟩ : ∃ q : Fin 4, w = lagW3 q :=
          (by decide : ∀ v : Vertex 4, weight v = 3 → ∃ q : Fin 4, v = lagW3 q) w hw3
        have hgw : g w = 0 := by rw [hq]; exact hg3 q
        rw [hgw, zero_mul]
      · simp [hMeq]
    · rfl
  have hZ_wt0 (j : Fin 5) (M : Cube.InitialVertex 4) (hMw : weight M.val = 0) :
      MvPolynomial.eval (Pi.single M (1 : K)) (ZFormK g j) = 0 := by
    rw [eval_ZFormK, neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hwt
    · by_cases hMeq : (⟨Fin.insertNth j false w, by
          have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top w hwt
          rw [Cube.CountingCompletion.weight_insertNth]; simpa using hlt'⟩ : Cube.InitialVertex 4) = M
      · have hw0 : weight w = 0 := by
          have := congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) hMeq
          rw [Cube.CountingCompletion.weight_insertNth] at this; simpa [hMw] using this
        have hwb : w = bot4V := (by decide : ∀ v : Vertex 4, weight v = 0 → v = bot4V) w hw0
        have hgw : g w = 0 := by rw [hwb]; exact hgbot
        rw [hgw, zero_mul]
      · simp [hMeq]
    · rfl
  -- Define `u2` (1 on all 10 wt-2 initial vertices) and `u2i i` (1 on the 4 wt-2 initial vertices with bit `i = true`)!
  let u2 : Cube.InitialData 4 K := fun M ↦ if weight M.val = 2 then 1 else 0
  let u2i (i : Fin 5) : Cube.InitialData 4 K := fun M ↦ if weight M.val = 2 ∧ M.val i = true then 1 else 0
  have hU_u2_or_u2i (i : Fin 5) (v : Vertex 4) (hvt : v ≠ top4V) :
      MvPolynomial.eval u2 (UFormK g i v) = (if weight v = 1 then 1 else 0) ∧
      MvPolynomial.eval (u2i i) (UFormK g i v) = (if weight v = 1 then 1 else 0) := by
    have hZ_eval (j : Fin 5) (u : Cube.InitialData 4 K) (hu : ∀ M : Cube.InitialVertex 4, weight M.val ≠ 2 → u M = 0) :
        MvPolynomial.eval u (ZFormK g j) = 0 := by
      rw [eval_ZFormK, neg_eq_zero]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with hwt
      · by_cases hw2 : weight w = 2
        · rw [hg2 w hw2, zero_mul]
        · have hne2 : weight (Fin.insertNth j false w : Vertex 5) ≠ 2 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simpa using hw2
          rw [hu _ hne2, mul_zero]
      · rfl
    unfold UFormK
    by_cases hlt : weight (Fin.insertNth i true v : Vertex 5) < 4
    · rw [dite_eq_left hlt]
      simp only [eval_X]
      have hw : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 :=
        (by decide : ∀ (a : Fin 5) (w : Vertex 4), weight (Fin.insertNth a true w : Vertex 5) = weight w + 1) i v
      have hbi : (Fin.insertNth i true v : Vertex 5) i = true :=
        (by decide : ∀ (a : Fin 5) (w : Vertex 4), (Fin.insertNth a true w : Vertex 5) a = true) i v
      constructor <;> (simp only [u2, u2i, hw, hbi, and_true]; by_cases hw1 : weight v = 1 <;> simp [hw1, show weight v + 1 = 2 ↔ weight v = 1 by omega])
    · rw [dite_eq_right hlt]
      have hw4 : weight (Fin.insertNth i true v : Vertex 5) = 4 :=
        (by decide : ∀ (a : Fin 5) (w : Vertex 4), ¬ weight (Fin.insertNth a true w : Vertex 5) < 4 → w ≠ top4V →
          weight (Fin.insertNth a true w : Vertex 5) = 4) i v hlt hvt
      rw [ite_eq_left hw4]
      have hnw1 : weight v ≠ 1 := by
        intro h1; apply hlt; rw [Cube.CountingCompletion.weight_insertNth]; simp [h1]
      rw [ite_eq_right hnw1]
      exact ⟨hZ_eval _ u2 (fun M hM ↦ by simp [u2, hM]),
             hZ_eval _ (u2i i) (fun M hM ↦ by simp [u2i, hM])⟩
  -- Consequently `L_i(u2) = L_i(u2i i) = 0` for ALL `i : Fin 5`!
  have hL_u2_u2i (i : Fin 5) :
      MvPolynomial.eval u2 (LFormK g h1 i) = 0 ∧ MvPolynomial.eval (u2i i) (LFormK g h1 i) = 0 := by
    have hsum_sing : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        h1 v * (if weight v = 1 then (1 : K) else 0)) = 0 := by
      have hsub : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
          h1 v * (if weight v = 1 then (1 : K) else 0)) = ∑ k : Fin 4, h1 (singV k) := by
        rw [Fin.sum_univ_four]
        have hf : ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 1) =
            {singV 0, singV 1, singV 2, singV 3} := by ext v; revert v; decide
        trans (∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 1), h1 v)
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
        · rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]; ring
      rw [hsub, hsum1_h1]
    constructor <;> (
      rw [LFormK_eq_sum_UFormK, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun v hv ↦ ?_) hsum_sing
      rw [map_mul, eval_C]
      first | rw [(hU_u2_or_u2i i v (Finset.ne_of_mem_erase hv)).1]
            | rw [(hU_u2_or_u2i i v (Finset.ne_of_mem_erase hv)).2])
  -- Key polar identity: for EVERY `i : Fin 5` with `LFormK g h1 i ≠ 0`, `F(u2) = c₂` AND `F(u2i i) = c₂`!
  have hF_u2_eq (i : Fin 5) (hLi : LFormK g h1 i ≠ 0)
      (u_t : Cube.InitialData 4 K)
      (hu_U : ∀ v : Vertex 4, v ≠ top4V → MvPolynomial.eval u_t (UFormK g i v) = if weight v = 1 then 1 else 0)
      (hu_L : MvPolynomial.eval u_t (LFormK g h1 i) = 0) :
      MvPolynomial.eval u_t F = c₂ := by
    obtain ⟨w, hw⟩ : ∃ w : Cube.InitialData 4 K, MvPolynomial.eval w (LFormK g h1 i) ≠ 0 := by
      by_contra h0; push Not at h0; exact hLi (MvPolynomial.funext fun u ↦ by simp [h0 u])
    have hp := polar_hessFormK_eq_of_factor hF (hfac i) w u_t
    rw [hu_L, zero_mul, add_zero] at hp
    -- Show LHS of `hp` equals `c₂ * eval w (LFormK g h1 i)`!
    have hlhs : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w' ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w' ↦ vtxKey v < vtxKey w'),
          MvPolynomial.eval y (pderiv v (pderiv w' P)) *
            (MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval u_t (UFormK g i w') +
             MvPolynomial.eval u_t (UFormK g i v) * MvPolynomial.eval w (UFormK g i w'))) =
        c₂ * MvPolynomial.eval w (LFormK g h1 i) := by
      -- Rewrite as `∑_{v ≠ top4V} U_i(v)(w) * (∑_{k : Fin 4} eval y (pderiv (singV k) (pderiv v P)))`!
      set S := (Finset.univ : Finset (Vertex 4)).erase top4V
      have hterm_eq : (∑ v ∈ S, ∑ w' ∈ S.filter (fun w' ↦ vtxKey v < vtxKey w'),
            MvPolynomial.eval y (pderiv v (pderiv w' P)) *
              (MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval u_t (UFormK g i w') +
               MvPolynomial.eval u_t (UFormK g i v) * MvPolynomial.eval w (UFormK g i w'))) =
          ∑ v ∈ S, ∑ w' ∈ S.erase v,
            MvPolynomial.eval y (pderiv v (pderiv w' P)) *
              MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval u_t (UFormK g i w') := by
        let A (v w' : Vertex 4) : K :=
          MvPolynomial.eval y (pderiv v (pderiv w' P)) *
            MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval u_t (UFormK g i w')
        have hsplit (v : Vertex 4) :
            ∑ w' ∈ S.erase v, A v w' =
              (∑ w' ∈ S.filter (fun w' ↦ vtxKey v < vtxKey w'), A v w') +
              (∑ w' ∈ S.filter (fun w' ↦ vtxKey w' < vtxKey v), A v w') := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun w' _ h1 h2 ↦ lt_asymm h1 h2)]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext w'; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hwv, hwS⟩
            rcases lt_trichotomy (vtxKey v) (vtxKey w') with hlt | heq | hgt
            · exact Or.inl ⟨hwS, hlt⟩
            · exfalso; exact hwv ((Fintype.equivFin (Vertex 4)).injective heq).symm
            · exact Or.inr ⟨hwS, hgt⟩
          · rintro (⟨hwS, hlt⟩ | ⟨hwS, hgt⟩)
            · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hlt), hwS⟩
            · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hgt), hwS⟩
        change _ = ∑ v ∈ S, ∑ w' ∈ S.erase v, A v w'
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hswap : (∑ v ∈ S, ∑ w' ∈ S.filter (fun w' ↦ vtxKey w' < vtxKey v), A v w') =
            ∑ v ∈ S, ∑ w' ∈ S.filter (fun w' ↦ vtxKey v < vtxKey w'),
              MvPolynomial.eval y (pderiv v (pderiv w' P)) *
                MvPolynomial.eval u_t (UFormK g i v) * MvPolynomial.eval w (UFormK g i w') := by
          have h1 : ∀ v ∈ S, ∑ w' ∈ S.filter (fun w' ↦ vtxKey w' < vtxKey v), A v w' =
              ∑ w' ∈ S, if vtxKey w' < vtxKey v then A v w' else 0 := fun v _ ↦ Finset.sum_filter _ _
          have h2 : ∀ v ∈ S, ∑ w' ∈ S.filter (fun w' ↦ vtxKey v < vtxKey w'),
              MvPolynomial.eval y (pderiv v (pderiv w' P)) *
                MvPolynomial.eval u_t (UFormK g i v) * MvPolynomial.eval w (UFormK g i w') =
              ∑ w' ∈ S, if vtxKey v < vtxKey w' then
                MvPolynomial.eval y (pderiv v (pderiv w' P)) *
                  MvPolynomial.eval u_t (UFormK g i v) * MvPolynomial.eval w (UFormK g i w') else 0 :=
            fun v _ ↦ Finset.sum_filter _ _
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
          split_ifs
          · dsimp only [A]; rw [pderiv_comm_w1]; ring
          · rfl
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w' _ ↦ by dsimp only [A]; ring
      rw [hterm_eq, LFormK_eq_sum_UFormK, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
      have hdiag0 : MvPolynomial.eval y (pderiv v (pderiv v P)) = 0 := by
        have hpd0 : pderiv v (pderiv v P) = 0 := by
          ext m; rw [coeff_pderiv]
          have hdeg0 : (pderiv v P).degreeOf v = 0 := by
            rw [degreeOf_eq_sup]
            refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
            have hne := mem_support_iff.mp hs; rw [coeff_pderiv] at hne
            have hne' : P.coeff (s + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
            have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne')).trans (hMA v)
            simp at hle; omega
          have hm0 : (pderiv v P).coeff (m + Finsupp.single v 1) = 0 := by
            by_contra hne
            have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq hdeg0
            simp at hle
          simp [hm0]
        rw [hpd0, map_zero]
      have hsum_in : (∑ w' ∈ S.erase v,
          MvPolynomial.eval y (pderiv v (pderiv w' P)) *
            MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval u_t (UFormK g i w')) =
          MvPolynomial.eval w (UFormK g i v) *
            ∑ k : Fin 4, MvPolynomial.eval y (pderiv (singV k) (pderiv v P)) := by
        have hadd : (∑ w' ∈ S.erase v,
            MvPolynomial.eval y (pderiv v (pderiv w' P)) *
              MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval u_t (UFormK g i w')) =
            ∑ w' ∈ S,
              MvPolynomial.eval y (pderiv v (pderiv w' P)) *
                MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval u_t (UFormK g i w') := by
          rw [← Finset.add_sum_erase _ _ hv, hdiag0, zero_mul, zero_mul, zero_add]
        rw [hadd]
        have hf : S.filter (fun w' ↦ weight w' = 1) = {singV 0, singV 1, singV 2, singV 3} := by
          ext w'; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; revert w'; decide
        trans (∑ w' ∈ S.filter (fun w' ↦ weight w' = 1),
            MvPolynomial.eval w (UFormK g i v) * MvPolynomial.eval y (pderiv w' (pderiv v P)))
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w' hw' ↦ ?_
          rw [hu_U w' (Finset.ne_of_mem_erase hw'), pderiv_comm_w1]
          split_ifs <;> ring
        · rw [← Finset.mul_sum, hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_four]
          congr 1; ring
      rw [hsum_in, hS1 v hvt, map_mul, eval_C]; ring
    rw [hlhs] at hp
    have hmul : MvPolynomial.eval w (LFormK g h1 i) * (MvPolynomial.eval u_t F - c₂) = 0 := by
      linear_combination -hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hw)
  -- Now split on `∀ i : Fin 5, LFormK g h1 i ≠ 0` vs `∃ i₀, LFormK g h1 i₀ = 0`!
  by_cases hall : ∀ i : Fin 5, LFormK g h1 i ≠ 0
  · have hFu2 : MvPolynomial.eval u2 F = c₂ :=
      hF_u2_eq 0 (hall 0) u2 (fun v hv ↦ (hU_u2_or_u2i 0 v hv).1) (hL_u2_u2i 0).1
    have hFu2i (i : Fin 5) : MvPolynomial.eval (u2i i) F = c₂ :=
      hF_u2_eq i (hall i) (u2i i) (fun v hv ↦ (hU_u2_or_u2i i v hv).2) (hL_u2_u2i i).2
    -- Since `∑ i : Fin 5, u2i i = 2 • u2`, `5 * c₂ = 2 * c₂`, contradicting `hc₂` in `CharZero K`!
    obtain ⟨cF, hcF⟩ := hF
    have hsum_u : ∀ M : Cube.InitialVertex 4, ∑ i : Fin 5, u2i i M = 2 * u2 M := by
      intro M
      by_cases hw2 : weight M.val = 2
      · simp only [u2i, u2, hw2, true_and, ite_true]
        have hcard : (Finset.univ.filter (fun i : Fin 5 ↦ M.val i = true)).card = 2 := by
          rcases M with ⟨M, hM⟩; revert M hw2; decide
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
      · simp [u2i, u2, hw2]
    have h52 : (5 : K) * c₂ = 2 * c₂ := by
      calc (5 : K) * c₂ = ∑ i : Fin 5, MvPolynomial.eval (u2i i) F := by simp [hFu2i]
        _ = ∑ M : Cube.InitialVertex 4, cF M * ∑ i : Fin 5, u2i i M := by
            simp only [hcF, map_sum, map_mul, eval_C, eval_X]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun M _ ↦ by rw [Finset.mul_sum]
        _ = 2 * MvPolynomial.eval u2 F := by
            simp_rw [hsum_u, hcF, map_sum, map_mul, eval_C, eval_X, Finset.mul_sum]
            refine Finset.sum_congr rfl fun M _ ↦ by ring
        _ = 2 * c₂ := by rw [hFu2]
    have h3 : (3 : K) * c₂ = 0 := by linear_combination h52
    exact mul_ne_zero (by norm_num : (3 : K) ≠ 0) hc₂ h3
  · -- Some `LFormK g h1 i₀ = 0`!
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    -- Step A: `h1 (singV k) = 0` for all `k : Fin 4` AND `h1 (pairV r s) = 0` for all `wt = 2`!
    have hh1_sing (k : Fin 4) : h1 (singV k) = 0 := by
      let M : Cube.InitialVertex 4 := ⟨Fin.insertNth i₀ true (singV k),
        (by decide : ∀ (a : Fin 5) (k : Fin 4), weight (Fin.insertNth a true (singV k) : Vertex 5) < 4) i₀ k⟩
      have hMw : weight M.val = 2 :=
        (by decide : ∀ (a : Fin 5) (k : Fin 4), weight (Fin.insertNth a true (singV k) : Vertex 5) = 2) i₀ k
      have hev := congrArg (MvPolynomial.eval (Pi.single M (1 : K))) hi₀
      rw [map_zero, LFormK_eq_sum_UFormK, map_sum, Finset.sum_eq_single (singV k)] at hev
      · rw [map_mul, eval_C, eval_UFormK_single] at hev
        have hlt : weight (Fin.insertNth i₀ true (singV k) : Vertex 5) < 4 :=
          (by decide : ∀ (a : Fin 5) (k : Fin 4), weight (Fin.insertNth a true (singV k) : Vertex 5) < 4) i₀ k
        simpa [hlt, M] using hev
      · intro v hv hvk
        have hvt := Finset.ne_of_mem_erase hv
        rw [map_mul, eval_C]
        have hU0 : MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i₀ v) = 0 := by
          unfold UFormK
          split_ifs with hlt hw4
          · simp only [eval_X, Pi.single_apply]
            have hne : M ≠ ⟨Fin.insertNth i₀ true v, hlt⟩ := fun h ↦ by
              apply hvk
              have := congrArg (Fin.removeNth i₀) (congrArg Subtype.val h)
              simpa [M] using this.symm
            simp [hne.symm]
          · exact hZ_wt2 _ M hMw
          · simp
        rw [hU0, mul_zero]
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨(by decide : ∀ k : Fin 4, singV k ≠ top4V) k, Finset.mem_univ _⟩) hm
    have hh1_pair (v : Vertex 4) (hv2 : weight v = 2) : h1 v = 0 := by
      let M : Cube.InitialVertex 4 := ⟨Fin.insertNth i₀ true v, by
        rw [Cube.CountingCompletion.weight_insertNth]; simp [hv2]⟩
      have hMw : weight M.val = 3 := by rw [Cube.CountingCompletion.weight_insertNth]; simp [hv2]
      have hev := congrArg (MvPolynomial.eval (Pi.single M (1 : K))) hi₀
      rw [map_zero, LFormK_eq_sum_UFormK, map_sum, Finset.sum_eq_single v] at hev
      · rw [map_mul, eval_C, eval_UFormK_single] at hev
        have hlt : weight (Fin.insertNth i₀ true v : Vertex 5) < 4 := by
          rw [Cube.CountingCompletion.weight_insertNth]; simp [hv2]
        simpa [hlt, M] using hev
      · intro w hw hwv
        rw [map_mul, eval_C]
        have hU0 : MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i₀ w) = 0 := by
          unfold UFormK
          split_ifs with hlt hw4
          · simp only [eval_X, Pi.single_apply]
            have hne : M ≠ ⟨Fin.insertNth i₀ true w, hlt⟩ := fun h ↦ by
              apply hwv
              have := congrArg (Fin.removeNth i₀) (congrArg Subtype.val h)
              simpa [M] using this.symm
            simp [hne.symm]
          · exact hZ_wt3 _ M hMw
          · simp
        rw [hU0, mul_zero]
      · intro hm
        have hvt : v ≠ top4V := fun h ↦ (by decide : weight (top4V : Vertex 4) ≠ 2) (h ▸ hv2)
        exact absurd (Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ _⟩) hm
    -- Step B: Consequently, `LFormK g h1 i` is supported ONLY on `singInit m`, where it equals `h1 bot4V * M₁ i m`!
    let p_fn : Fin 4 → K := fun k ↦ g (singV k)
    let r_fn : Fin 4 → K := fun q ↦ h1 (lagW3 q) / h1 bot4V
    have hL_M1 (i : Fin 5) (M : Cube.InitialVertex 4) :
        MvPolynomial.eval (Pi.single M (1 : K)) (LFormK g h1 i) =
          if weight M.val = 1 then
            h1 bot4V * singletonBlock r_fn p_fn i (if M.val 0 = true then 0 else if M.val 1 = true then 1 else if M.val 2 = true then 2 else if M.val 3 = true then 3 else 4)
          else 0 := by
      let mIdx : Cube.InitialVertex 4 → Fin 5 := fun N ↦
        if N.val 0 = true then 0 else if N.val 1 = true then 1 else if N.val 2 = true then 2 else if N.val 3 = true then 3 else 4
      have hsing_mIdx (N : Cube.InitialVertex 4) (hw1 : weight N.val = 1) : N = singInit (mIdx N) := by
        rcases N with ⟨N, hN⟩; apply Subtype.ext; revert N hw1; decide
      have hsum_red : MvPolynomial.eval (Pi.single M (1 : K)) (LFormK g h1 i) =
          h1 bot4V * MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i bot4V) +
          ∑ q : Fin 4, h1 (lagW3 q) * MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i (lagW3 q)) := by
        rw [LFormK_eq_sum_UFormK, map_sum]
        have hfilt : (Finset.univ : Finset (Vertex 4)).erase top4V =
            {bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} ∪
              ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 1 ∨ weight v = 2) := by
          ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]; revert v; decide
        have hdisj : Disjoint ({bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4))
            (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 1 ∨ weight v = 2)) := by
          rw [Finset.disjoint_left]; intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_univ, and_true] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hfilt, Finset.sum_union hdisj]
        have hrest0 : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v = 1 ∨ weight v = 2),
            MvPolynomial.eval (Pi.single M (1 : K)) (C (h1 v) * UFormK g i v) = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rw [map_mul, eval_C]
          rcases (Finset.mem_filter.mp hv).2 with hw1 | hw2
          · obtain ⟨k, rfl⟩ : ∃ k : Fin 4, v = singV k := by revert v hw1; decide
            rw [hh1_sing k, zero_mul]
          · rw [hh1_pair v hw2, zero_mul]
        rw [hrest0, add_zero, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          Fin.sum_univ_four]
        simp only [map_mul, eval_C]; ring
      rw [hsum_red]
      by_cases hw1 : weight M.val = 1
      · rw [ite_eq_left hw1]
        have hMeq : M = singInit (mIdx M) := hsing_mIdx M hw1
        set m := mIdx M
        rw [hMeq]
        have hUbot : MvPolynomial.eval (Pi.single (singInit m) (1 : K)) (UFormK g i bot4V) =
            if i = m then 1 else 0 := by
          rw [eval_UFormK_single]
          have hlt : weight (Fin.insertNth i true bot4V : Vertex 5) < 4 :=
            (by decide : ∀ i : Fin 5, weight (Fin.insertNth i true bot4V : Vertex 5) < 4) i
          rw [dite_eq_left hlt]
          have hiff : (⟨Fin.insertNth i true bot4V, hlt⟩ : Cube.InitialVertex 4) = singInit m ↔ i = m := by
            constructor
            · intro h
              exact (by decide : ∀ (a b : Fin 5), (Fin.insertNth a true bot4V : Vertex 5) = (singInit b).val → a = b)
                i m (congrArg Subtype.val h)
            · intro h; subst h; apply Subtype.ext
              exact (by decide : ∀ (a : Fin 5), (Fin.insertNth a true bot4V : Vertex 5) = (singInit a).val) m
          simp [hiff]
        have hUlag (q : Fin 4) :
            MvPolynomial.eval (Pi.single (singInit m) (1 : K)) (UFormK g i (lagW3 q)) =
              -zeroDiagMat p_fn (i.succAbove q) m := by
          rw [eval_UFormK_single]
          have hge : ¬ weight (Fin.insertNth i true (lagW3 q) : Vertex 5) < 4 :=
            (by decide : ∀ (a : Fin 5) (q : Fin 4), ¬ weight (Fin.insertNth a true (lagW3 q) : Vertex 5) < 4) i q
          have hnt : lagW3 q ≠ top4V := (by decide : ∀ q : Fin 4, lagW3 q ≠ top4V) q
          rw [dite_eq_right hge, ite_eq_right hnt]
          have hmiss : missCoord (Fin.insertNth i true (lagW3 q)) = i.succAbove q :=
            (by decide : ∀ (a : Fin 5) (q : Fin 4), missCoord (Fin.insertNth a true (lagW3 q)) = a.succAbove q) i q
          rw [hmiss]
          by_cases hjm : i.succAbove q = m
          · have ht : (singInit m).val (i.succAbove q) = true := by
              rw [hjm]; exact (by decide : ∀ a : Fin 5, (singInit a).val a = true) m
            rw [ite_eq_right (by rw [ht]; decide)]
            simp [zeroDiagMat, hjm]
          · have hf : (singInit m).val (i.succAbove q) = false :=
              (by decide : ∀ a b : Fin 5, a ≠ b → (singInit b).val a = false) (i.succAbove q) m hjm
            have hrem : (Fin.removeNth (i.succAbove q) (singInit m).val : Vertex 4) =
                singV (ell (i.succAbove q) m) :=
              (by decide : ∀ (a b : Fin 5), a ≠ b → (Fin.removeNth a (singInit b).val : Vertex 4) = singV (ell a b))
                (i.succAbove q) m hjm
            simp [hf, hrem, zeroDiagMat, hjm, p_fn]
        have hmIdx_sing : (if (singInit m).val 0 = true then (0 : Fin 5) else if (singInit m).val 1 = true then 1 else if (singInit m).val 2 = true then 2 else if (singInit m).val 3 = true then 3 else 4) = m :=
          (by decide : ∀ a : Fin 5, (if (singInit a).val 0 = true then (0 : Fin 5) else if (singInit a).val 1 = true then 1 else if (singInit a).val 2 = true then 2 else if (singInit a).val 3 = true then 3 else 4) = a) m
        rw [hUbot, hmIdx_sing]
        simp_rw [hUlag]
        -- Compare with `h1 bot4V * singletonBlock r_fn p_fn i m`!
        simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, mul_sub]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [zeroDiagMat, ite_true, zero_mul, zero_add]
        have hbij : (∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
              (if i = j then 0 else r_fn (ell i j)) * zeroDiagMat p_fn j m) =
            ∑ q : Fin 4, r_fn q * zeroDiagMat p_fn (i.succAbove q) m := by
          refine Finset.sum_bij (fun j hj ↦ ell i j) (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ he ↦ by
              have h1 := Quadric.OneStep.succAbove_ell i j₁ (Finset.ne_of_mem_erase hj₁)
              have h2 := Quadric.OneStep.succAbove_ell i j₂ (Finset.ne_of_mem_erase hj₂)
              rw [← h1, ← h2, he])
            (fun q _ ↦ ⟨i.succAbove q, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i q, Finset.mem_univ _⟩,
              (by decide : ∀ (a : Fin 5) (q : Fin 4), ell a (a.succAbove q) = q) i q⟩)
            (fun j hj ↦ by
              have hne := Finset.ne_of_mem_erase hj
              rw [ite_eq_right hne.symm, Quadric.OneStep.succAbove_ell i j hne])
        change (h1 bot4V * if i = m then 1 else 0) + ∑ q : Fin 4, h1 (lagW3 q) * -zeroDiagMat p_fn (i.succAbove q) m =
          h1 bot4V * (if i = m then 1 else 0) -
          h1 bot4V * ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
            (if i = j then 0 else r_fn (ell i j)) * zeroDiagMat p_fn j m
        rw [hbij, Finset.mul_sum]
        have hsum_neg : (∑ q : Fin 4, h1 (lagW3 q) * -zeroDiagMat p_fn (i.succAbove q) m) =
            -(∑ q : Fin 4, h1 bot4V * (r_fn q * zeroDiagMat p_fn (i.succAbove q) m)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [r_fn]; field_simp [hh1_bot]
        rw [hsum_neg]; ring
      · rw [ite_eq_right hw1]
        have hUbot0 : MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i bot4V) = 0 := by
          rw [eval_UFormK_single]
          have hlt : weight (Fin.insertNth i true bot4V : Vertex 5) < 4 :=
            (by decide : ∀ a : Fin 5, weight (Fin.insertNth a true bot4V : Vertex 5) < 4) i
          rw [dite_eq_left hlt]
          have hne : (⟨Fin.insertNth i true bot4V, hlt⟩ : Cube.InitialVertex 4) ≠ M := fun h ↦ by
            apply hw1; rw [← h]
            exact (by decide : ∀ a : Fin 5, weight (Fin.insertNth a true bot4V : Vertex 5) = 1) i
          simp [hne]
        have hUlag0 (q : Fin 4) : MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i (lagW3 q)) = 0 := by
          unfold UFormK
          have hge : ¬ weight (Fin.insertNth i true (lagW3 q) : Vertex 5) < 4 :=
            (by decide : ∀ (a : Fin 5) (q : Fin 4), ¬ weight (Fin.insertNth a true (lagW3 q) : Vertex 5) < 4) i q
          have hw4 : weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 :=
            (by decide : ∀ (a : Fin 5) (q : Fin 4), weight (Fin.insertNth a true (lagW3 q) : Vertex 5) = 4) i q
          rw [dite_eq_right hge, ite_eq_left hw4]
          have hlt4 := M.property
          have hcases : weight M.val = 0 ∨ weight M.val = 2 ∨ weight M.val = 3 := by omega
          rcases hcases with h0 | h2 | h3
          · exact hZ_wt0 _ M h0
          · exact hZ_wt2 _ M h2
          · exact hZ_wt3 _ M h3
        rw [hUbot0, mul_zero, zero_add]
        exact Finset.sum_eq_zero fun q _ ↦ by rw [hUlag0 q, mul_zero]
    -- Step C: Apply `exists_nonzero_row_M1_avoiding_pair` to kill `F[M] = 0` for EVERY wt-2 `M`!
    have hF_wt2_zero (M : Cube.InitialVertex 4) (hMw : weight M.val = 2) :
        MvPolynomial.eval (Pi.single M (1 : K)) F = 0 := by
      have hex_ab : ∃ a' b' : Fin 5, ∀ i : Fin 5, i ≠ a' → i ≠ b' → M.val i = false := by
        rcases M with ⟨M, hM⟩; revert M hMw; decide
      obtain ⟨a', b', hab⟩ := hex_ab
      have hrk2_M1 : ¬ ∃ (v : Fin 5 → K) (s : Fin 5 → K), ∀ i k : Fin 5, singletonBlock r_fn p_fn i k = s i * v k := by
        rintro ⟨v, s, hvs⟩; apply hrk2
        refine ⟨∑ m : Fin 5, C (h1 bot4V * v m) * X (singInit m), s, fun i ↦ ?_⟩
        obtain ⟨cL, hcL⟩ := LFormK_isLinear g h1 i
        have hcoeff (N : Cube.InitialVertex 4) :
            cL N = MvPolynomial.eval (Pi.single N (1 : K))
              (C (s i) * ∑ m : Fin 5, C (h1 bot4V * v m) * X (singInit m)) := by
          have h1' := hL_M1 i N
          have h1L : MvPolynomial.eval (Pi.single N (1 : K)) (LFormK g h1 i) = cL N := by
            rw [hcL, map_sum, Finset.sum_eq_single N]
            · simp
            · intro N' _ hN'; simp [hN']
            · intro h; exact absurd (Finset.mem_univ N) h
          rw [h1L] at h1'; rw [h1']
          rw [map_mul, eval_C, map_sum]
          by_cases hw1 : weight N.val = 1
          · rw [ite_eq_left hw1]
            let m := if N.val 0 = true then (0 : Fin 5) else if N.val 1 = true then 1 else if N.val 2 = true then 2 else if N.val 3 = true then 3 else 4
            have hNm : N = singInit m := Subtype.ext
              ((by decide : ∀ (v : Vertex 5), weight v = 1 →
                v = (singInit (if v 0 = true then (0 : Fin 5) else if v 1 = true then 1 else if v 2 = true then 2 else if v 3 = true then 3 else 4)).val)
                N.val hw1)
            rw [Finset.sum_eq_single m]
            · change h1 bot4V * singletonBlock r_fn p_fn i m = s i * MvPolynomial.eval (Pi.single N (1 : K)) (C (h1 bot4V * v m) * X (singInit m))
              rw [map_mul, eval_C, eval_X, hNm, Pi.single_eq_same, mul_one, hvs i m]; ring
            · intro m' _ hm'
              have hne : singInit m' ≠ N := fun h ↦ hm'
                ((by decide : ∀ (a b : Fin 5), (singInit a).val = (singInit b).val → a = b) m' m
                  (congrArg Subtype.val (h.trans hNm)))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ m) h
          · rw [ite_eq_right hw1]
            have h0 : (∑ m : Fin 5, MvPolynomial.eval (Pi.single N (1 : K)) (C (h1 bot4V * v m) * X (singInit m))) = 0 := by
              refine Finset.sum_eq_zero fun m _ ↦ ?_
              have hne : singInit m ≠ N := fun h ↦ hw1 (by
                rw [← h]; exact (by decide : ∀ m : Fin 5, weight (singInit m).val = 1) m)
              simp [hne]
            rw [h0, mul_zero]
        refine MvPolynomial.funext fun u ↦ ?_
        rw [hcL, map_sum, map_mul, eval_C, map_sum]
        have hu_exp : ∀ Q : MvPolynomial (Cube.InitialVertex 4) K, IsLinearInitForm Q →
            MvPolynomial.eval u Q = ∑ N : Cube.InitialVertex 4, MvPolynomial.eval (Pi.single N (1 : K)) Q * u N := by
          rintro Q ⟨cQ, rfl⟩
          rw [map_sum]
          refine Finset.sum_congr rfl fun N _ ↦ ?_
          rw [map_mul, eval_C, eval_X, map_sum, Finset.sum_eq_single N]
          · simp
          · intro N' _ hN'; simp [hN']
          · intro h; exact absurd (Finset.mem_univ N) h
        have hlinR : IsLinearInitForm (C (s i) * ∑ m : Fin 5, C (h1 bot4V * v m) * X (singInit m)) := by
          obtain ⟨cR, hcR⟩ := isLinearInitForm_sum Finset.univ (fun m : Fin 5 ↦ C (h1 bot4V * v m) * X (singInit m))
            (fun m _ ↦ isLinearInitForm_C_mul_X _ _)
          refine ⟨fun N ↦ s i * cR N, ?_⟩
          rw [hcR, Finset.mul_sum]
          refine Finset.sum_congr rfl fun N _ ↦ by rw [← mul_assoc, ← map_mul]
        have hR := hu_exp _ hlinR
        rw [map_mul, eval_C, map_sum] at hR
        rw [hR]
        refine Finset.sum_congr rfl fun N _ ↦ by rw [map_mul, eval_C, eval_X, hcoeff N]
      have hsum_r : r_fn 0 + r_fn 1 + r_fn 2 + r_fn 3 = a⁻¹ := by
        dsimp only [r_fn]
        rw [Fin.sum_univ_four] at hsum3_h1
        field_simp [hh1_bot, ha] at hsum3_h1 ⊢; linear_combination hsum3_h1
      obtain ⟨i, hia, hib, k, hk_ne⟩ := exists_nonzero_row_M1_avoiding_pair ha hsum1_g hsum_r hclass hrk2_M1 a' b'
      have hMi : M.val i = false := hab i hia hib
      have hLi_k : MvPolynomial.eval (Pi.single (singInit k) (1 : K)) (LFormK g h1 i) ≠ 0 := by
        rw [hL_M1 i (singInit k), ite_eq_left ((by decide : ∀ k : Fin 5, weight (singInit k).val = 1) k)]
        have hidx : (if (singInit k).val 0 = true then (0 : Fin 5) else if (singInit k).val 1 = true then 1 else if (singInit k).val 2 = true then 2 else if (singInit k).val 3 = true then 3 else 4) = k :=
          (by decide : ∀ k : Fin 5, (if (singInit k).val 0 = true then (0 : Fin 5) else if (singInit k).val 1 = true then 1 else if (singInit k).val 2 = true then 2 else if (singInit k).val 3 = true then 3 else 4) = k) k
        rw [hidx]; exact mul_ne_zero hh1_bot hk_ne
      have hLi_M : MvPolynomial.eval (Pi.single M (1 : K)) (LFormK g h1 i) = 0 := by
        rw [hL_M1 i M, ite_eq_right (by omega)]
      have hU_M_zero (v : Vertex 4) (hvt : v ≠ top4V) :
          MvPolynomial.eval (Pi.single M (1 : K)) (UFormK g i v) = 0 := by
        unfold UFormK
        split_ifs with hlt hw4
        · simp only [eval_X, Pi.single_apply]
          have hne : M ≠ ⟨Fin.insertNth i true v, hlt⟩ := fun h ↦ by
            have := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val i) h
            simp [hMi] at this
          simp [hne.symm]
        · exact hZ_wt2 _ M hMw
        · simp
      have hp := polar_hessFormK_eq_of_factor hF (hfac i) (Pi.single (singInit k) 1) (Pi.single M 1)
      rw [hLi_M, zero_mul, add_zero] at hp
      have hlhs0 : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
          ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ vtxKey v < vtxKey w),
            MvPolynomial.eval y (pderiv v (pderiv w P)) *
              (MvPolynomial.eval (Pi.single (singInit k) 1) (UFormK g i v) *
               MvPolynomial.eval (Pi.single M 1) (UFormK g i w) +
               MvPolynomial.eval (Pi.single M 1) (UFormK g i v) *
               MvPolynomial.eval (Pi.single (singInit k) 1) (UFormK g i w))) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun w hw ↦ ?_
        rw [hU_M_zero v (Finset.ne_of_mem_erase hv), hU_M_zero w (Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1)]
        ring
      rw [hlhs0] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left hLi_k
    -- Contradiction: `F(u2) = 0`, yet `∃ i` with `LFormK g h1 i ≠ 0` gives `F(u2) = c₂ ≠ 0`!
    have hex_i : ∃ i : Fin 5, LFormK g h1 i ≠ 0 := by
      by_contra h0; push Not at h0
      exact hrk2 ⟨0, fun _ ↦ 0, fun i ↦ by rw [h0 i]; simp⟩
    obtain ⟨i, hLi⟩ := hex_i
    have hFu2 : MvPolynomial.eval u2 F = c₂ :=
      hF_u2_eq i hLi u2 (fun v hv ↦ (hU_u2_or_u2i i v hv).1) (hL_u2_u2i i).1
    have hFu2_0 : MvPolynomial.eval u2 F = 0 := by
      obtain ⟨cF, hcF⟩ := hF
      rw [hcF, map_sum]
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      rw [map_mul, eval_C, eval_X]
      by_cases hMw : weight M.val = 2
      · have h0 := hF_wt2_zero M hMw
        rw [hcF, map_sum, Finset.sum_eq_single M] at h0
        · simp at h0; rw [h0, zero_mul]
        · intro N _ hNM; simp [hNM]
        · intro h; exact absurd (Finset.mem_univ M) h
      · simp [u2, hMw]
    exact hc₂ (hFu2.symm.trans hFu2_0)

private theorem x4Val_indep_x2_of_wronskian1_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hW1 : wronskian1 P = 0)
    (a b₁ b₂ c : K) :
    MvPolynomial.eval ![a, b₁, c] (allDegAlpha P) * MvPolynomial.eval ![a, b₂, c] (allDegBeta P) =
    MvPolynomial.eval ![a, b₁, c] (allDegBeta P) * MvPolynomial.eval ![a, b₂, c] (allDegAlpha P) := by
  classical
  -- Identical proof to `x4Val_indep_x3_of_wronskian2_zero` on coordinate `1`!
  let line : Fin 3 → Polynomial K := ![Polynomial.C a, Polynomial.X, Polynomial.C c]
  let f : Polynomial K := aeval line (allDegAlpha P)
  let g : Polynomial K := aeval line (allDegBeta P)
  have hf (t : K) : f.eval t = MvPolynomial.eval ![a, t, c] (allDegAlpha P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (allDegAlpha P)) (funext fun i ↦ by fin_cases i <;> simp [line])
  have hg (t : K) : g.eval t = MvPolynomial.eval ![a, t, c] (allDegBeta P) := by
    rw [eval_aeval_poly_w1]
    exact congrArg (fun u ↦ MvPolynomial.eval u (allDegBeta P)) (funext fun i ↦ by fin_cases i <;> simp [line])
  have hderiv (G : MvPolynomial (Fin 3) K) :
      (aeval line G).derivative = aeval line (pderiv 1 G) := by
    induction G using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X,
        smul_eq_mul, map_add, ih, Pi.single_apply]
      fin_cases i <;> simp [line, Polynomial.derivative_X, Polynomial.derivative_C] <;> ring
  have hW : f * g.derivative - g * f.derivative = 0 := by
    have h0 := congrArg (aeval line) hW1
    rw [map_zero, wronskian1, map_sub, map_mul, map_mul, ← hderiv, ← hderiv] at h0
    exact h0
  by_cases hf0 : f = 0
  · simp [← hf, hf0]
  · obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset f.roots.toFinset
    have hfc₀ : f.eval c₀ ≠ 0 := fun h0 ↦
      hc₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr h0))
    let H₀ : Polynomial K := Polynomial.C (f.eval c₀) * g - Polynomial.C (g.eval c₀) * f
    have hW_H₀ : f * H₀.derivative = f.derivative * H₀ := by
      dsimp only [H₀]
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_C, zero_mul, zero_mul, zero_add, zero_add]
      linear_combination Polynomial.C (f.eval c₀) * hW
    have hH₀_zero : H₀ = 0 := by
      by_contra hH₀ne
      have hdvd : ∀ n : ℕ, (Polynomial.X - Polynomial.C c₀) ^ n ∣ H₀ := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          obtain ⟨q, hq⟩ := ih
          have hq0 : q.eval c₀ = 0 := by
            cases n with
            | zero => rw [pow_zero, one_mul] at hq; rw [← hq]; simp [H₀]; ring
            | succ n' =>
              have hd := congrArg Polynomial.derivative hq
              rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at hd
              have hdx : Polynomial.derivative (Polynomial.X - Polynomial.C c₀) = 1 := by
                rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
              rw [hdx, mul_one, show n' + 1 - 1 = n' by omega] at hd
              have hrel := hW_H₀; rw [hd, hq] at hrel
              have hfac : (Polynomial.X - Polynomial.C c₀) ^ n' *
                  (f * (Polynomial.C ((n' + 1 : ℕ) : K) * q + (Polynomial.X - Polynomial.C c₀) * q.derivative) -
                   f.derivative * ((Polynomial.X - Polynomial.C c₀) * q)) = 0 := by
                have hpow : (Polynomial.X - Polynomial.C c₀) ^ (n' + 1) =
                    (Polynomial.X - Polynomial.C c₀) ^ n' * (Polynomial.X - Polynomial.C c₀) := pow_succ _ _
                linear_combination hrel + (f.derivative * q - f * q.derivative) * hpow
              have hinner : f * (Polynomial.C ((n' + 1 : ℕ) : K) * q + (Polynomial.X - Polynomial.C c₀) * q.derivative) -
                  f.derivative * ((Polynomial.X - Polynomial.C c₀) * q) = 0 :=
                (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c₀))
              have hev := congrArg (Polynomial.eval c₀) hinner
              simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
                Polynomial.eval_X, Polynomial.eval_C, sub_self,
                zero_mul, mul_zero, add_zero, sub_zero, Polynomial.eval_zero] at hev
              have hn_ne : ((n' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
              exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left hfc₀)).resolve_left hn_ne
          obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
          exact ⟨q', by rw [hq, hq', pow_succ]; ring⟩
      obtain ⟨q, hq⟩ := hdvd (H₀.natDegree + 1)
      have hqne : q ≠ 0 := fun h0 ↦ hH₀ne (by rw [hq, h0, mul_zero])
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c₀)) hqne,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
      omega
    have h1 := congrArg (Polynomial.eval b₁) hH₀_zero
    have h2 := congrArg (Polynomial.eval b₂) hH₀_zero
    simp only [H₀, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero, hf, hg] at h1 h2
    have hmul : f.eval c₀ * (MvPolynomial.eval ![a, b₁, c] (allDegAlpha P) * MvPolynomial.eval ![a, b₂, c] (allDegBeta P) -
        MvPolynomial.eval ![a, b₁, c] (allDegBeta P) * MvPolynomial.eval ![a, b₂, c] (allDegAlpha P)) = 0 := by
      rw [hf c₀]
      linear_combination MvPolynomial.eval ![a, b₁, c] (allDegAlpha P) * h2 - MvPolynomial.eval ![a, b₂, c] (allDegAlpha P) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfc₀)

private theorem eval₂_PS_eq_zero_of_poly_eq_zero {σ : Type*} [Fintype σ]
    {Q : MvPolynomial σ K} (hQ : Q = 0) (f : σ → PowerSeries K) :
    eval₂ PowerSeries.C f Q = 0 := by
  rw [hQ, eval₂_zero]

private theorem coeff_one_neg_beta_div_alpha
    (P : MvPolynomial (Vertex 4) K) (f : Fin 3 → PowerSeries K)
    (hα : MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegAlpha P) ≠ 0) :
    let αS := eval₂ PowerSeries.C f (allDegAlpha P)
    let βS := eval₂ PowerSeries.C f (allDegBeta P)
    let φS : PowerSeries K := -βS * αS⁻¹
    PowerSeries.coeff 0 φS =
      -MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegBeta P) /
        MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegAlpha P) ∧
    PowerSeries.coeff 1 φS =
      -(∑ k : Fin 3,
          MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i))
            (allDegAlpha P * pderiv k (allDegBeta P) - allDegBeta P * pderiv k (allDegAlpha P)) *
          PowerSeries.coeff 1 (f k)) /
        (MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegAlpha P)) ^ 2 := by
  intro αS βS φS
  have hunit : αS * αS⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_eval₂_PS_w1]; exact hα)
  have hrel : αS * φS + βS = 0 := by
    dsimp only [φS]
    calc αS * (-βS * αS⁻¹) + βS = -βS * (αS * αS⁻¹) + βS := by ring
      _ = 0 := by rw [hunit, mul_one, neg_add_cancel]
  have hc0 : PowerSeries.coeff 0 φS =
      -MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegBeta P) /
        MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegAlpha P) := by
    have h0 := congrArg (PowerSeries.coeff 0) hrel
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_zero] at h0
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff] at h0
    dsimp only [αS, βS] at h0
    rw [coeff_zero_eval₂_PS_w1, coeff_zero_eval₂_PS_w1] at h0
    field_simp [hα]; linear_combination h0
  refine ⟨hc0, ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) hrel
  rw [map_add, map_zero, PowerSeries.coeff_mul,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))] at h1
  dsimp only [αS, βS] at h1
  rw [coeff_zero_eval₂_PS_w1, coeff_one_eval₂_PS_w1, coeff_one_eval₂_PS_w1, hc0] at h1
  set a0 := MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegAlpha P)
  set b0 := MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (allDegBeta P)
  have hsum : (∑ k : Fin 3, MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i))
        (allDegAlpha P * pderiv k (allDegBeta P) - allDegBeta P * pderiv k (allDegAlpha P)) *
        PowerSeries.coeff 1 (f k)) =
      a0 * (∑ k : Fin 3, MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (pderiv k (allDegBeta P)) * PowerSeries.coeff 1 (f k)) -
      b0 * (∑ k : Fin 3, MvPolynomial.eval (fun i ↦ PowerSeries.coeff 0 (f i)) (pderiv k (allDegAlpha P)) * PowerSeries.coeff 1 (f k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [map_sub, map_mul]; dsimp only [a0, b0]; ring
  rw [hsum]
  have ha0_ne : a0 ≠ 0 := hα
  field_simp [ha0_ne] at h1 ⊢
  linear_combination h1

/-- Exact `PowerSeries K` evaluation of `clearX4 (allDegAlpha P) (allDegBeta P) Q`. -/
private theorem eval₂_PS_clearX4 (P : MvPolynomial (Vertex 4) K) (f_in : Fin 4 → PowerSeries K)
    (hα_in : MvPolynomial.eval (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f_in i.succ)) (allDegAlpha P) ≠ 0)
    (Q : MvPolynomial (Fin 5) K) :
    let α_in := eval₂ PowerSeries.C (f_in ∘ (Fin.succ : Fin 3 → Fin 4)) (allDegAlpha P)
    let β_in := eval₂ PowerSeries.C (f_in ∘ (Fin.succ : Fin 3 → Fin 4)) (allDegBeta P)
    let φ_in := -β_in * α_in⁻¹
    eval₂ PowerSeries.C f_in (clearX4 (allDegAlpha P) (allDegBeta P) Q) =
      α_in ^ Q.totalDegree * eval₂ PowerSeries.C ![f_in 0, f_in 1, f_in 2, f_in 3, φ_in] Q := by
  intro α_in β_in φ_in
  have hu : α_in * α_in⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_eval₂_PS_w1]; exact hα_in)
  unfold clearX4
  conv_rhs => rw [Q.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [eval₂_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_neg, eval₂_rename, eval₂_X]
  have hs4 : s 4 ≤ Q.totalDegree := by
    have hle := Finset.le_sup (f := fun m : Fin 5 →₀ ℕ ↦ m.sum fun _ e ↦ e) hs
    have h1' : s 4 ≤ s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      by_cases h4' : (4 : Fin 5) ∈ s.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h4'
      · have : s 4 = 0 := Finsupp.notMem_support_iff.mp h4'; omega
    exact h1'.trans hle
  have hpr2 : (Finsupp.prod s fun i e ↦ (![f_in 0, f_in 1, f_in 2, f_in 3, φ_in] : Fin 5 → PowerSeries K) i ^ e) =
      (f_in 0 ^ s 0 * f_in 1 ^ s 1 * f_in 2 ^ s 2 * f_in 3 ^ s 3) * φ_in ^ s 4 := by
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpow_φ : α_in ^ Q.totalDegree * φ_in ^ s 4 = α_in ^ (Q.totalDegree - s 4) * (-β_in) ^ s 4 := by
    have hmul_φ : α_in * φ_in = -β_in := by
      dsimp only [φ_in]; linear_combination -β_in * hu
    conv_lhs => rw [show Q.totalDegree = (Q.totalDegree - s 4) + s 4 from (Nat.sub_add_cancel hs4).symm]
    rw [pow_add, mul_assoc, ← mul_pow, hmul_φ]
  rw [hpr2]
  have hα_eq : eval₂ PowerSeries.C (f_in ∘ Fin.succ) (allDegAlpha P) = α_in := rfl
  have hβ_eq : eval₂ PowerSeries.C (f_in ∘ Fin.succ) (allDegBeta P) = β_in := rfl
  rw [hα_eq, hβ_eq]
  calc _ = PowerSeries.C (Q.coeff s) * (f_in 0 ^ s 0 * f_in 1 ^ s 1 * f_in 2 ^ s 2 * f_in 3 ^ s 3) *
        (α_in ^ (Q.totalDegree - s 4) * (-β_in) ^ s 4) := by ring
    _ = PowerSeries.C (Q.coeff s) * (f_in 0 ^ s 0 * f_in 1 ^ s 1 * f_in 2 ^ s 2 * f_in 3 ^ s 3) *
        (α_in ^ Q.totalDegree * φ_in ^ s 4) := by rw [← hpow_φ]
    _ = _ := by rw [← Q.as_sum]; ring

private theorem eval₂_PS_rename_succ (G : MvPolynomial (Fin 4) K) (a b c d e : PowerSeries K) :
    eval₂ PowerSeries.C ![a, b, c, d, e] (rename (Fin.succ : Fin 4 → Fin 5) G) =
      eval₂ PowerSeries.C ![b, c, d, e] G := by
  rw [eval₂_rename]
  have hcomp : ((![a, b, c, d, e] : Fin 5 → PowerSeries K) ∘ (Fin.succ : Fin 4 → Fin 5)) = ![b, c, d, e] := by
    funext i; fin_cases i <;> simp
  rw [hcomp]

private theorem eval_clearX4_allDegLayerGrad (P : MvPolynomial (Vertex 4) K) (v : Vertex 4)
    {x : Fin 4 → K} (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0) :
    MvPolynomial.eval x (clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v)) =
      (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ (allDegLayerGrad P v).totalDegree *
        MvPolynomial.eval (splitProfX P x) (pderiv v P) := by
  rw [eval_clearX4 _ _ _ x hα, eval_allDegLayerGrad]
  congr 1
  exact congrArg (fun u ↦ MvPolynomial.eval u (pderiv v P)) (splitProfX_eq_weightFin5 P x).symm

/-- Exact `h₁` layer sums in World I with `W₁(P) = 0` (`clearedA1 P = 0`):
differentiating `A_P(x₁, x₂, x₃, φ(x₁, x₂, x₃)) = 0` w.r.t. `x₁` and `x₂` yields
`∑ k : Fin 4, h1 (singV k) = 0` and `∑ q : Fin 4, h1 (lagW3 q) = h1 bot4V / a`! -/
private theorem sum_h1_singV_and_lagW3_of_wronskian1_zero
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) (hW1 : wronskian1 P = 0) (hA1 : clearedA1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hW0 : MvPolynomial.eval (midTriple x) (wronskian0 P) ≠ 0) :
    let a : K := ∑ k : Fin 4, MvPolynomial.eval (splitProfX P x) (pderiv (singV k) P) / MvPolynomial.eval x (allDegA P)
    (∑ k : Fin 4, MvPolynomial.eval (oneStepProfY P x 0) (pderiv (singV k) (pderiv top4V P)) = 0) ∧
    (∑ q : Fin 4, MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 q) (pderiv top4V P)) =
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) / a) := by
  intro a
  have ha_eq : a = MvPolynomial.eval (midTriple x) (wronskian0 P) /
      (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2 := by
    have hs := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hα
    dsimp only [a]; rw [← Finset.sum_div]; field_simp [hA, hα]
    linear_combination hs
  have ha_ne : a ≠ 0 := by rw [ha_eq]; exact div_ne_zero hW0 (pow_ne_zero 2 hα)
  -- Helper: differentiate `A_P(x₁, x₂, x₃, φ(x₁, x₂, x₃)) = 0` along any direction `d : Fin 4 → K`!
  have hdiff_A (d : Fin 4 → K) :
      let f3 : Fin 3 → PowerSeries K := fun j ↦ PowerSeries.C (midTriple x j) + PowerSeries.C (d j.succ) * PowerSeries.X
      let φ1 : K := -(∑ k : Fin 3,
          MvPolynomial.eval (midTriple x)
            (allDegAlpha P * pderiv k (allDegBeta P) - allDegBeta P * pderiv k (allDegAlpha P)) *
          d k.succ) / (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) * d 1 +
      (∑ k : Fin 4, MvPolynomial.eval (oneStepProfY P x 0) (pderiv (singV k) (pderiv top4V P))) * d 2 +
      (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2),
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) * d 3 +
      (∑ q : Fin 4, MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 q) (pderiv top4V P))) * φ1 = 0 := by
    intro f3 φ1
    let f4 : Fin 4 → PowerSeries K := fun j ↦ PowerSeries.C (x j) + PowerSeries.C (d j) * PowerSeries.X
    have hf3_eq : (f4 ∘ (Fin.succ : Fin 3 → Fin 4)) = f3 := by
      funext i; fin_cases i <;> rfl
    have hf3_0 : (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f3 i)) = midTriple x := by
      funext i; simp [f3]
    have hf3_1 : ∀ i : Fin 3, PowerSeries.coeff 1 (f3 i) = d i.succ := fun i ↦ by simp [f3]
    let αS := eval₂ PowerSeries.C f3 (allDegAlpha P)
    let βS := eval₂ PowerSeries.C f3 (allDegBeta P)
    let φS : PowerSeries K := -βS * αS⁻¹
    have hφ := coeff_one_neg_beta_div_alpha P f3 (by rw [hf3_0]; exact hα)
    rw [hf3_0] at hφ
    have hφ0 : PowerSeries.coeff 0 φS = x4Val P x := hφ.1
    have hφ1 : PowerSeries.coeff 1 φS = φ1 := by
      dsimp only [φ1]; rw [hφ.2]; congr 2; refine Finset.sum_congr rfl fun k _ ↦ by rw [hf3_1]
    -- Show `eval₂ C ![f4 1, f4 2, f4 3, φS] (allDegA P) = 0` from `clearedA1 P = 0`!
    have hA_PS_0 : eval₂ PowerSeries.C ![f4 1, f4 2, f4 3, φS] (allDegA P) = 0 := by
      have h0 := eval₂_PS_eq_zero_of_poly_eq_zero hA1 f4
      unfold clearedA1 at h0
      have hα_f4 : MvPolynomial.eval (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f4 i.succ)) (allDegAlpha P) ≠ 0 := by
        have hcomp : (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f4 i.succ)) = midTriple x := by
          funext i; fin_cases i <;> simp [f4, midTriple]
        rw [hcomp]; exact hα
      rw [eval₂_PS_clearX4 P f4 hα_f4] at h0
      rw [hf3_eq] at h0
      rw [eval₂_PS_rename_succ] at h0
      have hαS_ne : αS ≠ 0 := fun h ↦ hα (by
        have := congrArg (PowerSeries.coeff 0) h
        rwa [map_zero, coeff_zero_eval₂_PS_w1, hf3_0] at this)
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαS_ne)
    -- Rewrite `eval₂ C ![f4 1, f4 2, f4 3, φS] (allDegA P)` as `eval₂ C fV (pderiv top4V P)`!
    let fV : Vertex 4 → PowerSeries K := fun v ↦
      match weightFin5 v with
      | 0 => f4 1 | 1 => f4 2 | 2 => f4 3 | 3 => φS | 4 => 0
    have hA_eq_V : eval₂ PowerSeries.C fV (pderiv top4V P) =
        eval₂ PowerSeries.C ![f4 1, f4 2, f4 3, φS] (allDegA P) := by
      have hlayer : eval₂ PowerSeries.C fV (pderiv top4V P) =
          eval₂ PowerSeries.C ![f4 1, f4 2, f4 3, φS, 0] (layerPoly (pderiv top4V P)) := by
        unfold layerPoly
        rw [eval₂_rename]
        have hfV_eq : ((![f4 1, f4 2, f4 3, φS, 0] : Fin 5 → PowerSeries K) ∘ weightFin5) = fV := by
          funext v; dsimp only [fV, Function.comp_def]
          generalize hk : weightFin5 v = k; fin_cases k <;> simp
        rw [hfV_eq]
      rw [hlayer, layerPoly_pderiv_top4V_eq hMA, allDegA, eval₂_add, eval₂_add, eval₂_mul, eval₂_mul,
        eval₂_X, eval₂_X, eval₂_rename, eval₂_rename, eval₂_rename, eval₂_rename]
      have hmid_eq : ((![f4 1, f4 2, f4 3, φS, 0] : Fin 5 → PowerSeries K) ∘ midToFin5) =
          ((![f4 1, f4 2, f4 3, φS] : Fin 4 → PowerSeries K) ∘ Fin.succ) := by
        funext i; fin_cases i <;> simp [midToFin5]
      rw [hmid_eq]
      simp only [Matrix.cons_val_zero]
    rw [← hA_eq_V] at hA_PS_0
    have hc1 := congrArg (PowerSeries.coeff 1) hA_PS_0
    rw [map_zero, coeff_one_eval₂_PS_w1] at hc1
    have hfV0 : (fun w ↦ PowerSeries.coeff 0 (fV w)) = oneStepProfY P x 0 := by
      funext w
      have : weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 ∨ weightFin5 w = 4 := by
        generalize hk : weightFin5 w = k; fin_cases k <;> simp
      rcases this with hw | hw | hw | hw | hw <;> simp [fV, hw, f4, oneStepProfY, hφ0]
    rw [hfV0] at hc1
    -- Split `∑ v : Vertex 4` by `weightFin5 v ∈ {0, 1, 2, 3, 4}`!
    have hpart : (Finset.univ : Finset (Vertex 4)) =
        Finset.biUnion (Finset.univ : Finset (Fin 5))
          (fun k ↦ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k)) := by
      ext v; simp
    have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ k₂ ∈ (Finset.univ : Finset (Fin 5)),
        k₁ ≠ k₂ → Disjoint (Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k₁))
          (Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k₂)) := fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hpart, Finset.sum_biUnion hdisj, Fin.sum_univ_five] at hc1
    have hf0 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by ext v; revert v; decide
    have hf1 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) = {singV 0, singV 1, singV 2, singV 3} := by ext v; revert v; decide
    have hf3 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) = {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by ext v; revert v; decide
    have hf4 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by ext v; revert v; decide
    have h0v : PowerSeries.coeff 1 (fV bot4V) = d 1 := by simp [fV, show weightFin5 bot4V = 0 by decide, f4]
    have h1v (k : Fin 4) : PowerSeries.coeff 1 (fV (singV k)) = d 2 := by
      simp [fV, show weightFin5 (singV k) = 1 by revert k; decide, f4]
    have h2v (v : Vertex 4) (hv : weightFin5 v = 2) : PowerSeries.coeff 1 (fV v) = d 3 := by
      simp [fV, hv, f4]
    have h3v (q : Fin 4) : PowerSeries.coeff 1 (fV (lagW3 q)) = φ1 := by
      simp [fV, show weightFin5 (lagW3 q) = 3 by revert q; decide, hφ1]
    have h4v : PowerSeries.coeff 1 (fV top4V) = 0 := by simp [fV, show weightFin5 top4V = 4 by decide]
    rw [hf0, hf1, hf3, hf4, Finset.sum_singleton, Finset.sum_singleton, h0v, h4v, mul_zero, add_zero,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hc1
    simp only [h1v, h3v] at hc1
    have h2sum : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2),
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P)) * PowerSeries.coeff 1 (fV v)) =
        (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2),
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) * d 3 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv ↦ by rw [h2v v (Finset.mem_filter.mp hv).2]
    rw [h2sum] at hc1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    linear_combination hc1
  have hfs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  constructor
  · -- Take `d = ![0, 0, 1, 0]` (`∂/∂x₂` — uses `hW1 = 0` so `φ1 = 0`!)
    have h2 := hdiff_A ![0, 0, 1, 0]
    simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hfs2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, mul_one, zero_add, add_zero] at h2
    have hW1_0 : MvPolynomial.eval (midTriple x)
        (allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P)) = 0 := by
      have := congrArg (MvPolynomial.eval (midTriple x)) hW1
      simpa [wronskian1] using this
    rw [hW1_0, neg_zero, zero_div, mul_zero, add_zero] at h2
    exact h2
  · -- Take `d = ![0, 1, 0, 0]` (`∂/∂x₁` — gives `h1 bot4V + (∑ h1(lagW3)) * (-a) = 0`!)
    have h1 := hdiff_A ![0, 1, 0, 0]
    simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hfs2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, add_zero] at h1
    change MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) +
      (∑ q : Fin 4, MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 q) (pderiv top4V P))) *
        (-MvPolynomial.eval (midTriple x) (wronskian0 P) /
          (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2) = 0 at h1
    rw [ha_eq]; field_simp [hα, hW0] at h1 ⊢
    linear_combination -h1

/-- Cleared numerator of `∂_v P(splitProfX P (shift4Val P x))` in `K[Fin 4]`. -/
private def clearedShiftGradX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P)
    (rename (Fin.succ : Fin 4 → Fin 5) (clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v)))

private theorem eval_clearedShiftGradX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0) :
    MvPolynomial.eval x (clearedShiftGradX P v) =
      (MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^
          (rename (Fin.succ : Fin 4 → Fin 5)
            (clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v))).totalDegree *
      ((MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P)) ^
          (allDegLayerGrad P v).totalDegree *
        MvPolynomial.eval (splitProfX P (shift4Val P x)) (pderiv v P)) := by
  unfold clearedShiftGradX
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  have hcomp : ((![x 0, x 1, x 2, x 3, -MvPolynomial.eval (midTriple x) (allDegBeta P) /
      MvPolynomial.eval (midTriple x) (allDegAlpha P)] : Fin 5 → K) ∘ (Fin.succ : Fin 4 → Fin 5)) = shift4Val P x := by
    funext i; fin_cases i <;> rfl
  rw [hcomp, eval_clearX4_allDegLayerGrad P v hα1]

/-- Helper for Step 4 of Subcase 2b: differentiate `clearedShiftGradX P v = 0` w.r.t. `x₂` to get `S₁(v) = c₂ * h₁(v)`. -/
private theorem sum_w1_pderiv_eq_c2_h1_of_shiftGrad_zero
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hW1 : wronskian1 P = 0)
    (hall_shift_grad_zero : ∀ v : Vertex 4, clearedShiftGradX P v = 0)
    {z : Fin 4 → K}
    (hαz : MvPolynomial.eval (midTriple z) (allDegAlpha P) ≠ 0)
    (hα1z : MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P) ≠ 0) :
    let y : Vertex 4 → K := splitProfX P (shift4Val P z)
    let c₂ : K := MvPolynomial.eval (midTriple (shift4Val P z)) (wronskian0 P) /
      (MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P)) ^ 2
    ∀ v : Vertex 4, v ≠ top4V →
      ∑ k : Fin 4, MvPolynomial.eval y (pderiv (singV k) (pderiv v P)) =
        c₂ * MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P)) := by
  intro y c₂ v hvt
  let f4 : Fin 4 → PowerSeries K := fun j ↦ PowerSeries.C (z j) + (if j = 2 then PowerSeries.X else 0)
  let f3 : Fin 3 → PowerSeries K := f4 ∘ (Fin.succ : Fin 3 → Fin 4)
  have hf3_0 : (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f3 i)) = midTriple z := by
    funext i; fin_cases i <;> simp [f3, f4, midTriple]
  let αS := eval₂ PowerSeries.C f3 (allDegAlpha P)
  let βS := eval₂ PowerSeries.C f3 (allDegBeta P)
  let φ1S : PowerSeries K := -βS * αS⁻¹
  have hφ1 := coeff_one_neg_beta_div_alpha P f3 (by rw [hf3_0]; exact hαz)
  rw [hf3_0] at hφ1
  have hφ1_0 : PowerSeries.coeff 0 φ1S = x4Val P z := hφ1.1
  have hφ1_1 : PowerSeries.coeff 1 φ1S = 0 := by
    rw [hφ1.2, Fin.sum_univ_three]
    have h10 : PowerSeries.coeff 1 (f3 0) = 0 := by simp [f3, f4]
    have h11 : PowerSeries.coeff 1 (f3 1) = 1 := by simp [f3, f4]
    have h12 : PowerSeries.coeff 1 (f3 2) = 0 := by simp [f3, f4]
    have hW1_0 : MvPolynomial.eval (midTriple z)
        (allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P)) = 0 := by
      have := congrArg (MvPolynomial.eval (midTriple z)) hW1; simpa [wronskian1] using this
    simp [h10, h11, h12, hW1_0]
  let f3' : Fin 3 → PowerSeries K := ![f4 2, f4 3, φ1S]
  have hf3'_0 : (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f3' i)) = midTriple (shift4Val P z) := by
    funext i; fin_cases i <;> simp [f3', f4, midTriple, shift4Val, hφ1_0]
  let αS' := eval₂ PowerSeries.C f3' (allDegAlpha P)
  let βS' := eval₂ PowerSeries.C f3' (allDegBeta P)
  let φ2S : PowerSeries K := -βS' * αS'⁻¹
  have hφ2 := coeff_one_neg_beta_div_alpha P f3' (by rw [hf3'_0]; exact hα1z)
  rw [hf3'_0] at hφ2
  have hφ2_0 : PowerSeries.coeff 0 φ2S = x4Val P (shift4Val P z) := hφ2.1
  have hφ2_1 : PowerSeries.coeff 1 φ2S = -c₂ := by
    rw [hφ2.2, Fin.sum_univ_three]
    have h20 : PowerSeries.coeff 1 (f3' 0) = 1 := by simp [f3', f4]
    have h21 : PowerSeries.coeff 1 (f3' 1) = 0 := by simp [f3', f4]
    have h22 : PowerSeries.coeff 1 (f3' 2) = 0 := by simp [f3', hφ1_1]
    simp only [h20, h21, h22, mul_one, mul_zero, add_zero]
    dsimp only [c₂, wronskian0]; ring
  have h0_PS := eval₂_PS_eq_zero_of_poly_eq_zero (hall_shift_grad_zero v) f4
  unfold clearedShiftGradX at h0_PS
  rw [eval₂_PS_clearX4 P f4 (by exact (show (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f4 i.succ)) = midTriple z from hf3_0) ▸ hαz)] at h0_PS
  have hαS_ne : αS ≠ 0 := fun h ↦ hαz (by
    have := congrArg (PowerSeries.coeff 0) h; rwa [map_zero, coeff_zero_eval₂_PS_w1, hf3_0] at this)
  have h1_PS : eval₂ PowerSeries.C ![f4 0, f4 1, f4 2, f4 3, φ1S]
      (rename (Fin.succ : Fin 4 → Fin 5) (clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v))) = 0 :=
    (mul_eq_zero.mp h0_PS).resolve_left (pow_ne_zero _ hαS_ne)
  rw [eval₂_PS_rename_succ] at h1_PS
  have hsh_mid : ((![f4 1, f4 2, f4 3, φ1S] : Fin 4 → PowerSeries K) ∘ (Fin.succ : Fin 3 → Fin 4)) = f3' := by
    funext i; fin_cases i <;> rfl
  have h2_PS := eval₂_PS_clearX4 P ![f4 1, f4 2, f4 3, φ1S] (by
    have : (fun i : Fin 3 ↦ PowerSeries.coeff 0 ((![f4 1, f4 2, f4 3, φ1S] : Fin 4 → PowerSeries K) i.succ)) =
        midTriple (shift4Val P z) := by
      funext i; fin_cases i <;> simp [f4, midTriple, shift4Val, hφ1_0]
    rw [this]; exact hα1z) (allDegLayerGrad P v)
  rw [h1_PS, hsh_mid] at h2_PS
  have hαS'_ne : αS' ≠ 0 := fun h ↦ hα1z (by
    have := congrArg (PowerSeries.coeff 0) h; rwa [map_zero, coeff_zero_eval₂_PS_w1, hf3'_0] at this)
  have h3_PS : eval₂ PowerSeries.C ![f4 1, f4 2, f4 3, φ1S, φ2S] (allDegLayerGrad P v) = 0 :=
    (mul_eq_zero.mp h2_PS.symm).resolve_left (pow_ne_zero _ hαS'_ne)
  let fV : Vertex 4 → PowerSeries K := fun w ↦ (![f4 1, f4 2, f4 3, φ1S, φ2S] : Fin 5 → PowerSeries K) (weightFin5 w)
  have hV_PS : eval₂ PowerSeries.C fV (pderiv v P) = 0 := by
    rw [← h3_PS]; unfold allDegLayerGrad layerPoly
    rw [eval₂_rename]; rfl
  have hc1 := congrArg (PowerSeries.coeff 1) hV_PS
  rw [map_zero, coeff_one_eval₂_PS_w1] at hc1
  have hfV0 : (fun w ↦ PowerSeries.coeff 0 (fV w)) = y := by
    dsimp only [y]; rw [splitProfX_eq_weightFin5]
    funext w
    have : weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 ∨ weightFin5 w = 4 := by
      generalize hk : weightFin5 w = k; fin_cases k <;> simp
    rcases this with hw | hw | hw | hw | hw <;> simp [fV, hw, f4, shift4Val, hφ1_0, hφ2_0]
  rw [hfV0] at hc1
  have hpart : (Finset.univ : Finset (Vertex 4)) =
      Finset.biUnion (Finset.univ : Finset (Fin 5))
        (fun m ↦ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = m)) := by ext w; simp
  have hdisj : ∀ m₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ m₂ ∈ (Finset.univ : Finset (Fin 5)),
      m₁ ≠ m₂ → Disjoint (Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = m₁))
        (Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = m₂)) := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpart, Finset.sum_biUnion hdisj, Fin.sum_univ_five] at hc1
  have hf0 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 0) = {bot4V} := by ext w; revert w; decide
  have hf1 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1) = {singV 0, singV 1, singV 2, singV 3} := by ext w; revert w; decide
  have hf3 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3) = {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by ext w; revert w; decide
  have hf4 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 4) = {top4V} := by ext w; revert w; decide
  have h0v : PowerSeries.coeff 1 (fV bot4V) = 0 := by simp [fV, show weightFin5 bot4V = 0 by decide, f4]
  have h1v (k : Fin 4) : PowerSeries.coeff 1 (fV (singV k)) = 1 := by
    simp [fV, show weightFin5 (singV k) = 1 by revert k; decide, f4]
  have h2v (w : Vertex 4) (hw : weightFin5 w = 2) : PowerSeries.coeff 1 (fV w) = 0 := by simp [fV, hw, f4]
  have h3v (q : Fin 4) : PowerSeries.coeff 1 (fV (lagW3 q)) = 0 := by
    simp [fV, show weightFin5 (lagW3 q) = 3 by revert q; decide, hφ1_1]
  have h4v : PowerSeries.coeff 1 (fV top4V) = -c₂ := by
    simp [fV, show weightFin5 top4V = 4 by decide, hφ2_1]
  have h2sum0 : (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2),
      MvPolynomial.eval y (pderiv w (pderiv v P)) * PowerSeries.coeff 1 (fV w)) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by rw [h2v w (Finset.mem_filter.mp hw).2, mul_zero]
  rw [hf0, hf1, hf3, hf4, h2sum0, Finset.sum_singleton, Finset.sum_singleton, h0v, h4v, mul_zero, zero_add, add_zero,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hc1
  simp only [h1v, h3v, mul_one, mul_zero, add_zero] at hc1
  have htop_eq : MvPolynomial.eval y (pderiv top4V (pderiv v P)) =
      MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P)) := by
    rw [pderiv_comm_w1]
    have hdeg0 : (pderiv v (pderiv top4V P)).degreeOf top4V = 0 := by
      rw [degreeOf_eq_sup]
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
      have hne' : (pderiv top4V P).coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
      rw [coeff_pderiv] at hne'
      have hne'' : P.coeff (m + Finsupp.single v 1 + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ hne' (by simp [h0])
      have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne'')).trans (hMA top4V)
      simp at hle; omega
    have hy_eq : y = oneStepProfY P z (x4Val P (shift4Val P z)) := by
      dsimp only [y]; rw [splitProfX_eq_weightFin5, oneStepProfY_eq_weightFin5]
      funext w
      have : weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 ∨ weightFin5 w = 4 := by
        generalize hk : weightFin5 w = k; fin_cases k <;> simp
      rcases this with hw | hw | hw | hw | hw <;> simp [shift4Val, hw]
    rw [hy_eq, (pderiv v (pderiv top4V P)).as_sum, eval_sum, eval_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwt : w ≠ top4V := fun h0 ↦ by
      have hne := Finsupp.mem_support_iff.mp hw
      have hle := (monomial_le_degreeOf top4V hs).trans_eq hdeg0
      rw [h0] at hne; omega
    have hyw : oneStepProfY P z (x4Val P (shift4Val P z)) w = oneStepProfY P z 0 w := by
      have h1' := congrFun (oneStepProfY_update_top P z (x4Val P (shift4Val P z)) 0) w
      rw [update_of_ne hwt] at h1'; exact h1'
    rw [hyw]
  rw [htop_eq] at hc1
  rw [Fin.sum_univ_four]
  linear_combination hc1

/-- Helper for Step 5 of Subcase 2b: order-3 factorization `hessFormK P y g i = LFormK g h1 i * F` at a full singular point `y = oneStepProfY P z (-c)`. -/
private theorem exists_linear_factor_hessFormK_of_fullSingular [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {z : Fin 4 → K}
    (hαz : MvPolynomial.eval (midTriple z) (allDegAlpha P) ≠ 0)
    (hAz : MvPolynomial.eval z (allDegA P) ≠ 0)
    (c : K)
    (hsing_y : ∀ v : Vertex 4, MvPolynomial.eval (oneStepProfY P z (-c)) (pderiv v P) = 0)
    (hrk2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK
        (fun v ↦ MvPolynomial.eval (splitProfX P z) (pderiv v P) / MvPolynomial.eval z (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀) :
    let g := fun v ↦ MvPolynomial.eval (splitProfX P z) (pderiv v P) / MvPolynomial.eval z (allDegA P)
    let h1 := fun v ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P))
    ∃ F : MvPolynomial (Cube.InitialVertex 4) K, IsLinearInitForm F ∧
      ∀ i : Fin 5, hessFormK P (oneStepProfY P z (-c)) g i = LFormK g h1 i * F := by
  intro g h1
  let y := oneStepProfY P z (-c)
  have hcrossQ (i l : Fin 5) : hessFormK P y g i * LFormK g h1 l = hessFormK P y g l * LFormK g h1 i := by
    refine MvPolynomial.funext fun u ↦ ?_
    rw [map_mul, map_mul]
    have hser := allDeg_oneStep_series_cross_eq h.multiAffine h.consistent hAz u i l (-c)
    have hc3 := congrArg (PowerSeries.coeff 3) hser
    have hA_c0 (j : Fin 5) : PowerSeries.coeff 0 (oneStepUpASer P z u j) = 0 := by
      unfold oneStepUpASer
      rw [coeff_zero_eval₂_PS_w1, coeff_zero_oneStepUpSer h.multiAffine hΔ hαz hAz u j 0,
        eval_pderiv_top4V_oneStepProfY h.multiAffine]
      have h0 := congrArg (MvPolynomial.eval z) hA1
      rw [eval_clearedA1 P z hαz, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαz)
    have hA_c1 (j : Fin 5) : PowerSeries.coeff 1 (oneStepUpASer P z u j) = MvPolynomial.eval u (LFormK g h1 j) := by
      unfold oneStepUpASer
      rw [coeff_one_eval₂_PS_w1, coeff_zero_oneStepUpSer h.multiAffine hΔ hαz hAz u j 0,
        LFormK_eq_sum_UFormK, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
      have htop1 : PowerSeries.coeff 1 (oneStepUpSer P z u j 0 top4V) = 0 := by
        unfold oneStepUpSer
        have hw5 : ¬ weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) < 4 :=
          (by decide : ∀ j : Fin 5, ¬ weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) < 4) j
        have hnw4 : weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) ≠ 4 :=
          (by decide : ∀ j : Fin 5, weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) ≠ 4) j
        simp [hw5, hnw4]
      rw [htop1, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [map_mul, eval_C]
      congr 1
      unfold oneStepUpSer UFormK
      by_cases h1' : weight (Fin.insertNth j true v : Vertex 5) < 4
      · rw [dite_eq_left h1', dite_eq_left h1']; simp [oneStepCur]
      · rw [dite_eq_right h1', dite_eq_right h1']
        have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
        have hw4 : weight (Fin.insertNth j true v : Vertex 5) = 4 :=
          (by decide : ∀ (j : Fin 5) (v : Vertex 4), ¬ weight (Fin.insertNth j true v : Vertex 5) < 4 → v ≠ top4V →
            weight (Fin.insertNth j true v : Vertex 5) = 4) j v h1' hvt
        rw [ite_eq_left hw4, ite_eq_left hw4]
        exact coeff_one_oneStepLowerZ h.multiAffine hΔ hαz hAz u _
    have hB_c0 (j : Fin 5) : PowerSeries.coeff 0 (oneStepUpBSer P z u j (-c)) = 0 := by
      unfold oneStepUpBSer
      rw [coeff_zero_eval₂_PS_w1, coeff_zero_oneStepUpSer h.multiAffine hΔ hαz hAz u j (-c),
        eval_oneStepProfY_eq h.multiAffine]
      have hAx1 : MvPolynomial.eval (shift4Val P z) (allDegA P) = 0 := by
        have h0 := congrArg (MvPolynomial.eval z) hA1
        rw [eval_clearedA1 P z hαz, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαz)
      have hBx1 : MvPolynomial.eval (shift4Val P z) (allDegB P) = 0 := by
        have h0 := congrArg (MvPolynomial.eval z) hB1
        rw [eval_clearedB1 P z hαz, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαz)
      rw [hAx1, hBx1]; ring
    have hB_c1 (j : Fin 5) : PowerSeries.coeff 1 (oneStepUpBSer P z u j (-c)) = 0 := by
      unfold oneStepUpBSer
      rw [coeff_one_eval₂_PS_w1, coeff_zero_oneStepUpSer h.multiAffine hΔ hαz hAz u j (-c)]
      exact Finset.sum_eq_zero fun v _ ↦ by rw [hsing_y v, zero_mul]
    have hB_c2 (j : Fin 5) : PowerSeries.coeff 2 (oneStepUpBSer P z u j (-c)) = MvPolynomial.eval u (hessFormK P y g j) := by
      unfold oneStepUpBSer
      have hf0 := coeff_zero_oneStepUpSer h.multiAffine hΔ hαz hAz u j (-c)
      have htop1 : PowerSeries.coeff 1 (oneStepUpSer P z u j (-c) top4V) = 0 := by
        unfold oneStepUpSer
        have hw5 : ¬ weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) < 4 :=
          (by decide : ∀ j : Fin 5, ¬ weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) < 4) j
        have hnw4 : weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) ≠ 4 :=
          (by decide : ∀ j : Fin 5, weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) ≠ 4) j
        simp [hw5, hnw4]
      rw [coeff_two_eval₂_PS_of_isMultiAffine_singular h.multiAffine _ (by rw [hf0]; exact hsing_y) htop1, hf0]
      unfold hessFormK
      rw [eval_eval₂]
      have hid : (MvPolynomial.eval u).comp C = RingHom.id K := by ext a; simp
      rw [hid]
      have hf1 : (fun v : Vertex 4 ↦ PowerSeries.coeff 1 (oneStepUpSer P z u j (-c) v)) =
          fun v ↦ MvPolynomial.eval u (UFormK g j v) := by
        funext v; unfold oneStepUpSer UFormK
        by_cases h1' : weight (Fin.insertNth j true v : Vertex 5) < 4
        · rw [dite_eq_left h1', dite_eq_left h1']; simp [oneStepCur]
        · rw [dite_eq_right h1', dite_eq_right h1']
          by_cases hvt : v = top4V
          · subst hvt
            have hnw4 : weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) ≠ 4 :=
              (by decide : ∀ j : Fin 5, weight (Fin.insertNth j true (top4V : Vertex 4) : Vertex 5) ≠ 4) j
            simp [hnw4]
          · have hw4 : weight (Fin.insertNth j true v : Vertex 5) = 4 :=
              (by decide : ∀ (j : Fin 5) (v : Vertex 4), ¬ weight (Fin.insertNth j true v : Vertex 5) < 4 → v ≠ top4V →
                weight (Fin.insertNth j true v : Vertex 5) = 4) j v h1' hvt
            rw [ite_eq_left hw4, ite_eq_left hw4]
            exact coeff_one_oneStepLowerZ h.multiAffine hΔ hαz hAz u _
      rw [hf1]; rfl
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hc3
    simp only [hA_c0, hA_c1, hB_c0, hB_c1, hB_c2, mul_zero, zero_mul, zero_add, add_zero] at hc3
    exact hc3
  have hex1 : ∃ i₁ : Fin 5, LFormK g h1 i₁ ≠ 0 := by
    by_contra h0; push Not at h0; exact hrk2 ⟨0, fun _ ↦ 0, fun i ↦ by rw [h0 i]; simp⟩
  obtain ⟨i₁, hi₁⟩ := hex1
  have hex2 : ∃ i₂ : Fin 5, ∀ s : K, LFormK g h1 i₂ ≠ C s * LFormK g h1 i₁ := by
    by_contra h0; push Not at h0; choose s hs using h0; exact hrk2 ⟨LFormK g h1 i₁, s, hs⟩
  obtain ⟨i₂, hi₂⟩ := hex2
  obtain ⟨q₁, hq₁⟩ := hessFormK_isHomogQuad P y g i₁
  obtain ⟨F, hF_lin, hFi1⟩ := linearInit_dvd_quadInit_of_cross
    (LFormK_isLinear g h1 i₁) (LFormK_isLinear g h1 i₂) hq₁ hi₁ hi₂
    (show LFormK g h1 i₁ * hessFormK P y g i₂ = LFormK g h1 i₂ * hessFormK P y g i₁ by
      linear_combination hcrossQ i₂ i₁)
  refine ⟨F, hF_lin, fun i ↦ ?_⟩
  have hmul : LFormK g h1 i₁ * (hessFormK P y g i - LFormK g h1 i * F) = 0 := by
    linear_combination -(hcrossQ i₁ i) + LFormK g h1 i * hFi1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hi₁)

/-- **World I Subcase 2b Closure (`wronskian1 P = 0 ∧ wronskian2 P = 0`, ALL degrees `d ≤ 16`, `CharZero K`):**
every World I `AllDegCandidate` with `W₁(P) = 0` and `W₂(P) = 0` MUST have `rank(LFormK g h1) ≤ 1`
at EVERY good `x`! -/
theorem rank_le_one_of_worldI_wronskian1_2_eq_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0 : wronskian0 P ≠ 0) (hW1 : wronskian1 P = 0) (hW2 : wronskian2 P = 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0) :
    ∀ x : Fin 4 → K,
      MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval x (allDegA P) ≠ 0 →
      ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
        ∀ i : Fin 5, LFormK
          (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
          (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀ := by
  classical
  intro x₀ hαx₀ hAx₀
  rw [rank_le_one_iff_minors_zero h.multiAffine hαx₀ hAx₀]
  intro i₀ j₀ M₁ M₂
  let MPoly : MvPolynomial (Fin 4) K :=
    clearedL1Coeff P i₀ M₁ * clearedL1Coeff P j₀ M₂ - clearedL1Coeff P i₀ M₂ * clearedL1Coeff P j₀ M₁
  by_contra hMne_val
  have hMPoly_ne : MPoly ≠ 0 := fun h0 ↦ hMne_val (by simpa [MPoly] using congrArg (MvPolynomial.eval x₀) h0)
  let α4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P)
  let W0_4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (wronskian0 P)
  have hα4_ne : α4 ≠ 0 := fun h0 ↦ hα ((MvPolynomial.rename_injective _ (Fin.succ_injective 3)) (by simpa [α4] using h0))
  have hW0_4_ne : W0_4 ≠ 0 := fun h0 ↦ hW0 ((MvPolynomial.rename_injective _ (Fin.succ_injective 3)) (by simpa [W0_4] using h0))
  have hA_ne : allDegA P ≠ 0 := fun h0 ↦ hAx₀ (by rw [h0, map_zero])
  have hW0sh_ne : clearedW0Shift P ≠ 0 := clearedW0Shift_ne_zero hα hW0
  -- Helper: at ANY `z : Fin 4 → K` with `α(z) ≠ 0, A(z) ≠ 0, W₀(z) ≠ 0, MPoly(z) ≠ 0`,
  -- `g(z)` satisfies `sing_only_of_c_d_zero`!
  have hsing_only_at (z : Fin 4 → K)
      (hαz : MvPolynomial.eval (midTriple z) (allDegAlpha P) ≠ 0)
      (hAz : MvPolynomial.eval z (allDegA P) ≠ 0)
      (hW0z : MvPolynomial.eval (midTriple z) (wronskian0 P) ≠ 0)
      (hMz : MvPolynomial.eval z MPoly ≠ 0) :
      let g := fun v ↦ MvPolynomial.eval (splitProfX P z) (pderiv v P) / MvPolynomial.eval z (allDegA P)
      let a := g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3)
      a ≠ 0 ∧ g bot4V = 0 ∧
      (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
      (∀ q : Fin 4, g (lagW3 q) = 0) ∧
      ((∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧
          g (singV 0) = a ∧ g (singV 1) = a * ζ ∧ g (singV 2) = a * ζ ^ 2 ∧ g (singV 3) = a) ∨
       (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ g (singV k₁) = 0 ∧ g (singV k₂) = 0)) := by
    intro g a
    have hrk2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
        ∀ i : Fin 5, LFormK g
          (fun v ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀ := by
      rw [rank_le_one_iff_minors_zero h.multiAffine hαz hAz]
      intro hall; exact hMz (hall i₀ j₀ M₁ M₂)
    have hker : ∀ i : Fin 5, HasLeftKernelK g i :=
      hasLeftKernelK_of_allDeg_rank2 h hΔ hA1 hB1 hαz hAz hrk2
    have ha_ne : a ≠ 0 := by
      have := sum_w1_g_ne_zero_of_wronskian0_ne_zero h.multiAffine hΔ hαz hAz hW0z
      rwa [Fin.sum_univ_four] at this
    have hgbot : g bot4V = 0 := by
      dsimp only [g]; rw [eval_pderiv_bot4V_splitProfX_eq_zero h.multiAffine hαz, zero_div]
    have hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
        g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = 0 := by
      have hs := sum_layer_pderiv_splitProfX_eq_wronskian h.multiAffine hΔ 1 hαz
      have h0 : MvPolynomial.eval (midTriple z)
          (allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P)) = 0 := by
        have := congrArg (MvPolynomial.eval (midTriple z)) hW1; simpa [wronskian1] using this
      rw [h0, mul_zero] at hs
      have hsum_raw : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 1),
          MvPolynomial.eval (splitProfX P z) (pderiv v P) = 0 :=
        (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 hαz)
      have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 1) =
          {pairV 0 1, pairV 0 2, pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} := by ext v; revert v; decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_raw
      dsimp only [g]; field_simp [hAz]; linear_combination hsum_raw
    have hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = 0 := by
      have hs := sum_w3_pderiv_splitProfX_eq_wronskian2 h.multiAffine hΔ hαz
      have h0 : MvPolynomial.eval (midTriple z) (wronskian2 P) = 0 := by
        rw [hW2, map_zero]
      rw [h0, mul_zero] at hs
      have hsum_raw : ∑ q : Fin 4, MvPolynomial.eval (splitProfX P z) (pderiv (lagW3 q) P) = 0 :=
        (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 hαz)
      rw [Fin.sum_univ_four] at hsum_raw
      dsimp only [g]; field_simp [hAz]; linear_combination hsum_raw
    obtain ⟨h2, h3, hcl⟩ := sing_only_of_c_d_zero ha_ne rfl hsum2 hsum3 hker
    exact ⟨ha_ne, hgbot, h2, h3, hcl⟩
  -- Step 1: Show `clearX4 α β (allDegLayerGrad P v) = 0` for ALL `weight v ∈ {2, 3}`!
  have hcl_gradX_zero (v : Vertex 4) (hw : weight v = 2 ∨ weight v = 3) :
      clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v) = 0 := by
    let Q := clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v)
    have hprod : α4 * allDegA P * W0_4 * MPoly * Q = 0 := by
      refine MvPolynomial.funext fun z ↦ ?_
      rw [map_zero, map_mul, map_mul, map_mul, map_mul]
      by_cases h1 : MvPolynomial.eval z α4 = 0
      · simp [h1]
      by_cases h2 : MvPolynomial.eval z (allDegA P) = 0
      · simp [h2]
      by_cases h3 : MvPolynomial.eval z W0_4 = 0
      · simp [h3]
      by_cases h4 : MvPolynomial.eval z MPoly = 0
      · simp [h4]
      have hmidz : (z ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple z := by funext k; fin_cases k <;> rfl
      have hαz : MvPolynomial.eval (midTriple z) (allDegAlpha P) ≠ 0 := by simpa [α4, eval_rename, hmidz] using h1
      have hW0z : MvPolynomial.eval (midTriple z) (wronskian0 P) ≠ 0 := by simpa [W0_4, eval_rename, hmidz] using h3
      obtain ⟨_, _, hg2, hg3, _⟩ := hsing_only_at z hαz h2 hW0z h4
      have hgv : MvPolynomial.eval (splitProfX P z) (pderiv v P) = 0 := by
        rcases hw with hw2 | hw3
        · exact (div_eq_zero_iff.mp (hg2 v hw2)).resolve_right h2
        · obtain ⟨q, rfl⟩ : ∃ q : Fin 4, v = lagW3 q := by revert v hw3; decide
          exact (div_eq_zero_iff.mp (hg3 q)).resolve_right h2
      have hQz : MvPolynomial.eval z Q = 0 := by
        dsimp only [Q]
        rw [eval_clearX4_allDegLayerGrad P v hαz, hgv, mul_zero]
      simp [hQz]
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hW0_4_ne) hMPoly_ne)
  -- Step 2: Show `clearedShiftGradX P v = 0` for ALL `v : Vertex 4`!
  -- First, check whether `T := ∏_{k < 3} clearX4 α β (allDegLayerGrad P (singV k))` is nonzero (`g_zeta` branch) or zero (`≤ 2` singletons branch)!
  let T_zeta : MvPolynomial (Fin 4) K :=
    clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P (singV 0)) *
    clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P (singV 1)) *
    clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P (singV 2))
  have hall_shift_grad_zero : ∀ v : Vertex 4, clearedShiftGradX P v = 0 := by
    intro v
    have hprod : α4 * allDegA P * W0_4 * clearedAlpha1 P * clearedW0Shift P * MPoly * clearedShiftGradX P v = 0 := by
      refine MvPolynomial.funext fun z ↦ ?_
      rw [map_zero, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      by_cases h1 : MvPolynomial.eval z α4 = 0; · simp [h1]
      by_cases h2 : MvPolynomial.eval z (allDegA P) = 0; · simp [h2]
      by_cases h3 : MvPolynomial.eval z W0_4 = 0; · simp [h3]
      by_cases h4 : MvPolynomial.eval z (clearedAlpha1 P) = 0; · simp [h4]
      by_cases h5 : MvPolynomial.eval z (clearedW0Shift P) = 0; · simp [h5]
      by_cases h6 : MvPolynomial.eval z MPoly = 0; · simp [h6]
      have hmidz : (z ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple z := by funext k; fin_cases k <;> rfl
      have hαz : MvPolynomial.eval (midTriple z) (allDegAlpha P) ≠ 0 := by simpa [α4, eval_rename, hmidz] using h1
      have hW0z : MvPolynomial.eval (midTriple z) (wronskian0 P) ≠ 0 := by simpa [W0_4, eval_rename, hmidz] using h3
      have hα1z : MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P) ≠ 0 := by
        rw [eval_clearedAlpha1 P z hαz] at h4; exact right_ne_zero_of_mul h4
      suffices hpd0 : MvPolynomial.eval (splitProfX P (shift4Val P z)) (pderiv v P) = 0 by
        rw [eval_clearedShiftGradX P v hαz hα1z, hpd0, mul_zero, mul_zero, mul_zero]
      -- Note `splitProfX P (shift4Val P z) = oneStepProfY P z (x4Val P (shift4Val P z))`!
      have hprof_eq : splitProfX P (shift4Val P z) = oneStepProfY P z (x4Val P (shift4Val P z)) := by
        rw [splitProfX_eq_weightFin5, oneStepProfY_eq_weightFin5]
        funext w
        have : weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 ∨ weightFin5 w = 4 := by
          generalize hk : weightFin5 w = k; fin_cases k <;> simp
        rcases this with hw | hw | hw | hw | hw <;> simp [shift4Val, hw]
      have hA_sh : MvPolynomial.eval (shift4Val P z) (allDegA P) = 0 := by
        have h0 := congrArg (MvPolynomial.eval z) hA1
        rw [eval_clearedA1 P z hαz, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαz)
      have hbot_sh : MvPolynomial.eval (splitProfX P (shift4Val P z)) (pderiv bot4V P) = 0 :=
        eval_pderiv_bot4V_splitProfX_eq_zero h.multiAffine hα1z
      have htop_sh : MvPolynomial.eval (splitProfX P (shift4Val P z)) (pderiv top4V P) = 0 := by
        rw [hprof_eq, eval_pderiv_top4V_oneStepProfY h.multiAffine, hA_sh]
      have hw23_sh (w : Vertex 4) (hw : weight w = 2 ∨ weight w = 3) :
          MvPolynomial.eval (splitProfX P (shift4Val P z)) (pderiv w P) = 0 := by
        have h0 := congrArg (MvPolynomial.eval (shift4Val P z)) (hcl_gradX_zero w hw)
        rw [eval_clearX4_allDegLayerGrad P w hα1z, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα1z)
      -- Split by weight of `v`!
      have hv_cases : v = bot4V ∨ v = top4V ∨ weight v = 2 ∨ weight v = 3 ∨ (∃ k : Fin 4, v = singV k) := by
        revert v; decide
      rcases hv_cases with rfl | rfl | hw2 | hw3 | ⟨k, rfl⟩
      · exact hbot_sh
      · exact htop_sh
      · exact hw23_sh v (Or.inl hw2)
      · exact hw23_sh v (Or.inr hw3)
      · -- `v = singV k`: check `T_zeta ≠ 0` (`g_zeta` polynomial identity!) vs `T_zeta = 0` (`≤ 2` singletons → `M₁ ≠ 0` → `t = 0`!)
        by_cases hTz : T_zeta ≠ 0
        · -- `g_zeta` holds on the nonempty Zariski-open locus `{α4 * A * W0_4 * MPoly * T_zeta ≠ 0}`!
          -- Hence `∀ u`, `(α(u)² * ∂_{singV k} P(splitProfX P u))` satisfies `X = A * W₀` (k=0,3) or `X² + X*(A*W₀) + (A*W₀)² = 0` (k=1,2)!
          let S_k : MvPolynomial (Fin 4) K := clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P (singV k))
          let d_k : ℕ := (allDegLayerGrad P (singV k)).totalDegree
          let AW_k : MvPolynomial (Fin 4) K := allDegA P * W0_4 * α4 ^ d_k
          let Poly_k : MvPolynomial (Fin 4) K :=
            (α4 ^ 2 * S_k - AW_k) * ((α4 ^ 2 * S_k) ^ 2 + (α4 ^ 2 * S_k) * AW_k + AW_k ^ 2)
          have hPoly_k_zero : Poly_k = 0 := by
            have hpr : α4 * allDegA P * W0_4 * MPoly * T_zeta * Poly_k = 0 := by
              refine MvPolynomial.funext fun u ↦ ?_
              rw [map_zero, map_mul, map_mul, map_mul, map_mul, map_mul]
              by_cases hu1 : MvPolynomial.eval u α4 = 0; · simp [hu1]
              by_cases hu2 : MvPolynomial.eval u (allDegA P) = 0; · simp [hu2]
              by_cases hu3 : MvPolynomial.eval u W0_4 = 0; · simp [hu3]
              by_cases hu4 : MvPolynomial.eval u MPoly = 0; · simp [hu4]
              by_cases hu5 : MvPolynomial.eval u T_zeta = 0; · simp [hu5]
              have hmidu : (u ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple u := by funext m; fin_cases m <;> rfl
              have hαu : MvPolynomial.eval (midTriple u) (allDegAlpha P) ≠ 0 := by simpa [α4, eval_rename, hmidu] using hu1
              have hW0u : MvPolynomial.eval (midTriple u) (wronskian0 P) ≠ 0 := by simpa [W0_4, eval_rename, hmidu] using hu3
              obtain ⟨_, _, _, _, hcl⟩ := hsing_only_at u hαu hu2 hW0u hu4
              rcases hcl with ⟨ζ, hζ, hp0, hp1, hp2, hp3⟩ | ⟨k₁, k₂, hne, hk₁, hk₂⟩
              · have ha_u : (MvPolynomial.eval (splitProfX P u) (pderiv (singV 0) P) / MvPolynomial.eval u (allDegA P) +
                    MvPolynomial.eval (splitProfX P u) (pderiv (singV 1) P) / MvPolynomial.eval u (allDegA P) +
                    MvPolynomial.eval (splitProfX P u) (pderiv (singV 2) P) / MvPolynomial.eval u (allDegA P) +
                    MvPolynomial.eval (splitProfX P u) (pderiv (singV 3) P) / MvPolynomial.eval u (allDegA P)) =
                    MvPolynomial.eval (midTriple u) (wronskian0 P) / (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 := by
                  have hs := sum_w1_pderiv_splitProfX_eq_wronskian0 h.multiAffine hΔ hαu
                  rw [Fin.sum_univ_four] at hs; field_simp [hu2, hαu]; linear_combination hs
                have hSk_ev : MvPolynomial.eval u (α4 ^ 2 * S_k) =
                    (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                    (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                    MvPolynomial.eval (splitProfX P u) (pderiv (singV k) P) := by
                  simp only [S_k, α4, map_mul, map_pow, eval_rename, hmidu,
                    eval_clearX4_allDegLayerGrad P (singV k) hαu, d_k]; ring
                have hAW_ev : MvPolynomial.eval u AW_k =
                    (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                    (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P)) := by
                  simp only [AW_k, W0_4, α4, map_mul, map_pow, eval_rename, hmidu]; ring
                have hPk0 : MvPolynomial.eval u Poly_k = 0 := by
                  dsimp only [Poly_k]
                  simp only [map_mul, map_sub, map_add, map_pow, hSk_ev, hAW_ev]
                  fin_cases k
                  · rw [ha_u] at hp0
                    have h0' : (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 0) P) =
                        MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P) := by
                      field_simp [hu2, hαu] at hp0; linear_combination hp0
                    have hf1 : (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 0) P) -
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P)) = 0 := by
                      linear_combination (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k * h0'
                    exact mul_eq_zero_of_left hf1 _
                  · rw [ha_u] at hp1
                    have h1' : (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 1) P) =
                        MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P) * ζ := by
                      field_simp [hu2, hαu] at hp1; linear_combination hp1
                    have hf2 : ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 1) P)) ^ 2 +
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 1) P) *
                        ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P))) +
                        ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P))) ^ 2 = 0 := by
                      have : (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                          ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                          MvPolynomial.eval (splitProfX P u) (pderiv (singV 1) P)) =
                          (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                          (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P)) * ζ := by
                        rw [h1']; ring
                      set X1 := (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 1) P)
                      set Y1 := (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P))
                      have hXY : X1 = Y1 * ζ := by dsimp only [X1, Y1]; linear_combination this
                      rw [hXY]; linear_combination Y1 ^ 2 * hζ
                    exact mul_eq_zero_of_right _ hf2
                  · rw [ha_u] at hp2
                    have h2' : (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 2) P) =
                        MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P) * ζ ^ 2 := by
                      field_simp [hu2, hαu] at hp2; linear_combination hp2
                    have hf2 : ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 2) P)) ^ 2 +
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 2) P) *
                        ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P))) +
                        ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P))) ^ 2 = 0 := by
                      set X2 := (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 2) P)
                      set Y2 := (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P))
                      have hXY : X2 = Y2 * ζ ^ 2 := by
                        dsimp only [X2, Y2]
                        calc (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                              (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                              MvPolynomial.eval (splitProfX P u) (pderiv (singV 2) P)
                            = (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                              ((MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                              MvPolynomial.eval (splitProfX P u) (pderiv (singV 2) P)) := by ring
                          _ = _ := by rw [h2']; ring
                      rw [hXY]; linear_combination Y2 ^ 2 * (ζ ^ 2 - ζ + 1) * hζ
                    exact mul_eq_zero_of_right _ hf2
                  · rw [ha_u] at hp3
                    have h3' : (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 3) P) =
                        MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P) := by
                      field_simp [hu2, hαu] at hp3; linear_combination hp3
                    have hf1 : (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ 2 *
                        MvPolynomial.eval (splitProfX P u) (pderiv (singV 3) P) -
                        (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k *
                        (MvPolynomial.eval u (allDegA P) * MvPolynomial.eval (midTriple u) (wronskian0 P)) = 0 := by
                      linear_combination (MvPolynomial.eval (midTriple u) (allDegAlpha P)) ^ d_k * h3'
                    exact mul_eq_zero_of_left hf1 _
                simp [hPk0]
              · -- Contradicts `hu5 : eval u T_zeta ≠ 0` since at least one of `{0, 1, 2}` is `k₁` or `k₂`!
                exfalso; apply hu5
                have hmem : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 ∨ k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 :=
                  (by decide : ∀ a b : Fin 4, a ≠ b → a = 0 ∨ a = 1 ∨ a = 2 ∨ b = 0 ∨ b = 1 ∨ b = 2) k₁ k₂ hne
                have hzero_at (m : Fin 4) (hm : MvPolynomial.eval (splitProfX P u) (pderiv (singV m) P) / MvPolynomial.eval u (allDegA P) = 0) :
                    MvPolynomial.eval u (clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P (singV m))) = 0 := by
                  rw [eval_clearX4_allDegLayerGrad P (singV m) hαu,
                    (div_eq_zero_iff.mp hm).resolve_right hu2, mul_zero]
                dsimp only [T_zeta]; simp only [map_mul]
                rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
                · rw [hzero_at 0 hk₁, zero_mul, zero_mul]
                · rw [hzero_at 1 hk₁, mul_zero, zero_mul]
                · rw [hzero_at 2 hk₁, mul_zero]
                · rw [hzero_at 0 hk₂, zero_mul, zero_mul]
                · rw [hzero_at 1 hk₂, mul_zero, zero_mul]
                · rw [hzero_at 2 hk₂, mul_zero]
            exact (mul_eq_zero.mp hpr).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hW0_4_ne) hMPoly_ne) hTz)
          -- Evaluate `Poly_k = 0` at `u = shift4Val P z` (where `A(u) = 0` and `α(u) ≠ 0`!) → `(α^(d_k+2) * ∂_{singV k} P)^3 = 0`!
          have hev := congrArg (MvPolynomial.eval (shift4Val P z)) hPoly_k_zero
          have hmid_sh : (shift4Val P z ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val P z) := by
            funext m; fin_cases m <;> rfl
          have hAW_0 : MvPolynomial.eval (shift4Val P z) AW_k = 0 := by
            simp only [AW_k, map_mul, hA_sh, zero_mul]
          have hSk_sh : MvPolynomial.eval (shift4Val P z) (α4 ^ 2 * S_k) =
              (MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P)) ^ (d_k + 2) *
              MvPolynomial.eval (splitProfX P (shift4Val P z)) (pderiv (singV k) P) := by
            simp only [S_k, α4, map_mul, map_pow, eval_rename, hmid_sh,
              eval_clearX4_allDegLayerGrad P (singV k) hα1z, d_k]
            ring
          simp only [Poly_k, map_zero, map_mul, map_sub, map_add, map_pow, hAW_0, hSk_sh,
            sub_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at hev
          have hcube : ((MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P)) ^ (d_k + 2) *
              MvPolynomial.eval (splitProfX P (shift4Val P z)) (pderiv (singV k) P)) ^ 3 = 0 := by
            linear_combination hev
          exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hcube)).resolve_left (pow_ne_zero _ hα1z)
        · -- `T_zeta = 0`: at `z`, `g(z)` has `≤ 2` nonzero singletons (since `g_zeta` has `singV 0,1,2 ≠ 0` so `T_zeta(z) ≠ 0`!)
          push Not at hTz
          obtain ⟨ha_ne, hgbot, hg2, hg3, hcl⟩ := hsing_only_at z hαz h2 hW0z h6
          let g := fun w ↦ MvPolynomial.eval (splitProfX P z) (pderiv w P) / MvPolynomial.eval z (allDegA P)
          let h1 := fun w ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv w (pderiv top4V P))
          let c' : K := -x4Val P (shift4Val P z)
          let hc' := fun w ↦ MvPolynomial.eval (oneStepProfY P z (-c')) (pderiv w P)
          have hprof_c' : oneStepProfY P z (-c') = splitProfX P (shift4Val P z) := by
            dsimp only [c']; rw [neg_neg, hprof_eq]
          have h2sing : ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ g (singV k₁) = 0 ∧ g (singV k₂) = 0 := by
            rcases hcl with ⟨ζ, hζ, hp0, hp1, hp2, _⟩ | h2s
            · exfalso
              have h0 := congrArg (MvPolynomial.eval z) hTz
              simp only [T_zeta, map_zero, map_mul,
                eval_clearX4_allDegLayerGrad P (singV 0) hαz,
                eval_clearX4_allDegLayerGrad P (singV 1) hαz,
                eval_clearX4_allDegLayerGrad P (singV 2) hαz] at h0
              have hζ_ne : ζ ≠ 0 := fun h ↦ by rw [h] at hζ; norm_num at hζ
              have hs0 : MvPolynomial.eval (splitProfX P z) (pderiv (singV 0) P) ≠ 0 := by
                intro hz0; apply ha_ne; rw [← hp0]; dsimp only [g]; rw [hz0, zero_div]
              have hs1 : MvPolynomial.eval (splitProfX P z) (pderiv (singV 1) P) ≠ 0 := by
                intro hz1; apply mul_ne_zero ha_ne hζ_ne; rw [← hp1]; dsimp only [g]; rw [hz1, zero_div]
              have hs2 : MvPolynomial.eval (splitProfX P z) (pderiv (singV 2) P) ≠ 0 := by
                intro hz2; apply mul_ne_zero ha_ne (pow_ne_zero 2 hζ_ne); rw [← hp2]; dsimp only [g]; rw [hz2, zero_div]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hαz) hs0)
                (mul_ne_zero (pow_ne_zero _ hαz) hs1)) (mul_ne_zero (pow_ne_zero _ hαz) hs2) h0
            · exact h2s
          -- Apply `allDeg_oneStep_order2_cross_eq`: `LFormK g hc' i = LFormK g h0 i + C (-c') * LFormK g h1 i`!
          have hrk2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
              ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀ := by
            rw [rank_le_one_iff_minors_zero h.multiAffine hαz h2]
            intro hall; exact h6 (hall i₀ j₀ M₁ M₂)
          let h0_fn := fun w ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv w P)
          have hhc'_decomp (w : Vertex 4) : hc' w = h0_fn w + (-c') * h1 w := by
            dsimp only [hc', h0_fn, h1]
            have hup := oneStepProfY_update_top P z 0 (-c')
            have hdeg_le : (pderiv w P).degreeOf top4V ≤ 1 := by
              have : (pderiv w P).degreeOf top4V ≤ P.degreeOf top4V := by
                rw [degreeOf_eq_sup, degreeOf_eq_sup]
                refine Finset.sup_le fun m hm ↦ ?_
                have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
                have hne' : P.coeff (m + Finsupp.single w 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
                have hle : ((m + Finsupp.single w 1 : Vertex 4 →₀ ℕ) top4V) ≤ Finset.sup P.support (fun s ↦ s top4V) :=
                  Finset.le_sup (f := fun s : Vertex 4 →₀ ℕ ↦ s top4V) (mem_support_iff.mpr hne')
                have : m top4V ≤ (m + Finsupp.single w 1 : Vertex 4 →₀ ℕ) top4V := by simp
                exact this.trans hle
              exact this.trans (h.multiAffine top4V)
            rw [← hup, pderiv_comm_w1]
            have hev_lin : ∀ Q : MvPolynomial (Vertex 4) K, Q.degreeOf top4V ≤ 1 →
                ∀ (x0 : Vertex 4 → K) (t : K), x0 top4V = 0 →
                  MvPolynomial.eval (update x0 top4V t) Q = MvPolynomial.eval x0 Q + t * MvPolynomial.eval x0 (pderiv top4V Q) := by
              intro Q hQ x0 t hx0
              rw [Q.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hs_le : s top4V ≤ 1 := (monomial_le_degreeOf top4V hs).trans hQ
              rw [eval_monomial, eval_monomial, pderiv_monomial, eval_monomial]
              rcases (by omega : s top4V = 0 ∨ s top4V = 1) with hs0 | hs1
              · rw [hs0, Nat.cast_zero, mul_zero, zero_mul, mul_zero, add_zero]
                congr 1; rw [Finsupp.prod, Finsupp.prod]
                refine Finset.prod_congr rfl fun u hu ↦ ?_
                have hne : u ≠ top4V := fun he ↦ by
                  rw [he] at hu; exact (Finsupp.mem_support_iff.mp hu) hs0
                rw [update_of_ne hne]
              · have h0lhs : (Finsupp.prod s fun u e ↦ x0 u ^ e) = 0 := by
                  rw [Finsupp.prod]
                  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by rw [hs1]; exact one_ne_zero))
                    (by rw [hs1, pow_one, hx0])
                rw [h0lhs, mul_zero, zero_add, hs1, Nat.cast_one, mul_one]
                have hprod : (Finsupp.prod s fun u e ↦ update x0 top4V t u ^ e) =
                    t * Finsupp.prod (s - Finsupp.single top4V 1) fun u e ↦ x0 u ^ e := by
                  rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
                    Finsupp.prod_of_support_subset (s - Finsupp.single top4V 1) (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
                    ← Finset.mul_prod_erase _ _ (Finset.mem_univ top4V),
                    ← Finset.mul_prod_erase _ _ (Finset.mem_univ top4V)]
                  simp only [update_self, hs1, pow_one, Finsupp.tsub_apply, Finsupp.single_eq_same,
                    Nat.sub_self, pow_zero, one_mul]
                  congr 1
                  refine Finset.prod_congr rfl fun u hu ↦ ?_
                  have hne : u ≠ top4V := Finset.ne_of_mem_erase hu
                  simp [update_of_ne hne, Finsupp.single_eq_of_ne hne]
                rw [hprod]; ring
            exact hev_lin (pderiv w P) hdeg_le (oneStepProfY P z 0) (-c')
              (by simp [oneStepProfY, show weightFin5 top4V = 4 by decide])
          have hLhc'_decomp (i : Fin 5) : LFormK g hc' i = LFormK g h0_fn i + C (-c') * LFormK g h1 i := by
            rw [LFormK_eq_sum_UFormK, LFormK_eq_sum_UFormK, LFormK_eq_sum_UFormK,
              Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [hhc'_decomp w, map_add, map_mul]; ring
          have hord2 (i l : Fin 5) : LFormK g hc' i * LFormK g h1 l = LFormK g hc' l * LFormK g h1 i := by
            have hraw := allDeg_oneStep_order2_cross_eq h.multiAffine h.consistent hΔ hA1 hB1 hαz h2 i l
            rw [hLhc'_decomp i, hLhc'_decomp l]
            dsimp only [g, h0_fn, h1] at hraw ⊢
            linear_combination hraw
          have hex_t : ∃ t : K, ∀ i : Fin 5, LFormK g hc' i = C t * LFormK g h1 i := by
            have hex1 : ∃ i₁ : Fin 5, LFormK g h1 i₁ ≠ 0 := by
              by_contra h0; push Not at h0; exact hrk2 ⟨0, fun _ ↦ 0, fun i ↦ by rw [h0 i]; simp⟩
            obtain ⟨i₁, hi₁⟩ := hex1
            have hex2 : ∃ i₂ : Fin 5, ∀ s : K, LFormK g h1 i₂ ≠ C s * LFormK g h1 i₁ := by
              by_contra h0; push Not at h0; choose s hs using h0; exact hrk2 ⟨LFormK g h1 i₁, s, hs⟩
            obtain ⟨i₂, hi₂⟩ := hex2
            rcases linearInit_cross_eq_cases (LFormK_isLinear g h1 i₁) (LFormK_isLinear g h1 i₂)
                (LFormK_isLinear g hc' i₁) (LFormK_isLinear g hc' i₂) hi₁
                (by linear_combination -(hord2 i₁ i₂)) with ⟨t, ht1, _⟩ | ⟨s, hs, _⟩
            · refine ⟨t, fun i ↦ ?_⟩
              have hmul : LFormK g h1 i₁ * (LFormK g hc' i - C t * LFormK g h1 i) = 0 := by
                linear_combination -(hord2 i₁ i) + LFormK g h1 i * ht1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hi₁)
            · exact absurd hs (hi₂ s)
          obtain ⟨t, ht⟩ := hex_t
          -- Show `t = 0`: `hc'` vanishes on `bot4V` and `lagW3`, so `LFormK g hc' i` vanishes at `singInit 0` and `singInit 4`,
          -- while `LFormK g h1 0 [singInit 0] = h1 bot4V * (1 - g(singV 0)/a)` and `LFormK g h1 4 [singInit 4] = h1 bot4V * (1 - g(singV 3)/a)`
          -- CANNOT BOTH vanish when `g` has `≤ 2` nonzero singletons!
          have ht0 : t = 0 := by
            by_contra ht_ne
            have hLhc'_sing (i m : Fin 5) :
                MvPolynomial.eval (Pi.single (singInit m) (1 : K)) (LFormK g hc' i) = 0 := by
              rw [LFormK_eq_sum_UFormK, map_sum]
              refine Finset.sum_eq_zero fun w hw ↦ ?_
              rw [map_mul, eval_C]
              have hw_cases : w = bot4V ∨ weight w = 2 ∨ weight w = 3 ∨ (∃ s : Fin 4, w = singV s) :=
                (by decide : ∀ w : Vertex 4, w ≠ top4V → w = bot4V ∨ weight w = 2 ∨ weight w = 3 ∨ (∃ s : Fin 4, w = singV s))
                  w (Finset.ne_of_mem_erase hw)
              rcases hw_cases with rfl | hw2 | hw3 | ⟨s, rfl⟩
              · rw [show hc' bot4V = 0 by dsimp only [hc']; rw [hprof_c']; exact hbot_sh, zero_mul]
              · rw [show hc' w = 0 by dsimp only [hc']; rw [hprof_c']; exact hw23_sh w (Or.inl hw2), zero_mul]
              · rw [show hc' w = 0 by dsimp only [hc']; rw [hprof_c']; exact hw23_sh w (Or.inr hw3), zero_mul]
              · rw [eval_UFormK_single]
                have hlt : weight (Fin.insertNth i true (singV s) : Vertex 5) < 4 :=
                  (by decide : ∀ (i : Fin 5) (s : Fin 4), weight (Fin.insertNth i true (singV s) : Vertex 5) < 4) i s
                rw [dite_eq_left hlt]
                have hne : (⟨Fin.insertNth i true (singV s), hlt⟩ : Cube.InitialVertex 4) ≠ singInit m := fun he ↦
                  (by decide : ∀ (i : Fin 5) (s : Fin 4) (m : Fin 5),
                    weight (Fin.insertNth i true (singV s) : Vertex 5) ≠ weight (singInit m).val)
                    i s m (congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) he)
                simp [hne]
            have h00 : MvPolynomial.eval (Pi.single (singInit 0) (1 : K)) (LFormK g h1 0) = 0 := by
              have h := congrArg (MvPolynomial.eval (Pi.single (singInit 0) (1 : K))) (ht 0)
              rw [hLhc'_sing 0 0, map_mul, eval_C] at h
              exact (mul_eq_zero.mp h.symm).resolve_left ht_ne
            have h44 : MvPolynomial.eval (Pi.single (singInit 4) (1 : K)) (LFormK g h1 4) = 0 := by
              have h := congrArg (MvPolynomial.eval (Pi.single (singInit 4) (1 : K))) (ht 4)
              rw [hLhc'_sing 4 4, map_mul, eval_C] at h
              exact (mul_eq_zero.mp h.symm).resolve_left ht_ne
            obtain ⟨_, hsum3_h1⟩ := sum_h1_singV_and_lagW3_of_wronskian1_zero h.multiAffine hΔ hW1 hA1 hαz h2 hW0z
            have hh1_bot : h1 bot4V ≠ 0 := by
              dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY h.multiAffine]; exact hα1z
            have h00_val : MvPolynomial.eval (Pi.single (singInit 0) (1 : K)) (LFormK g h1 0) =
                h1 bot4V - (∑ q : Fin 4, h1 (lagW3 q)) * g (singV 0) := by
              rw [LFormK_eq_sum_UFormK, map_sum]
              have hfilt : (Finset.univ : Finset (Vertex 4)).erase top4V =
                  {bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} ∪
                    ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w = 1 ∨ weight w = 2) := by
                ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]; revert w; decide
              have hdisj : Disjoint ({bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4))
                  (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w = 1 ∨ weight w = 2)) := by
                rw [Finset.disjoint_left]; intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_erase,
                  Finset.mem_univ, and_true] at hw ⊢
                rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
              rw [hfilt, Finset.sum_union hdisj]
              have hr0 : ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w = 1 ∨ weight w = 2),
                  MvPolynomial.eval (Pi.single (singInit 0) (1 : K)) (C (h1 w) * UFormK g 0 w) = 0 := by
                refine Finset.sum_eq_zero fun w hw ↦ ?_
                rw [map_mul, eval_C, eval_UFormK_single]
                have hlt : weight (Fin.insertNth 0 true w : Vertex 5) < 4 :=
                  (by decide : ∀ w : Vertex 4, weight w = 1 ∨ weight w = 2 → weight (Fin.insertNth (0 : Fin 5) true w : Vertex 5) < 4)
                    w (Finset.mem_filter.mp hw).2
                have hne : (⟨Fin.insertNth 0 true w, hlt⟩ : Cube.InitialVertex 4) ≠ singInit 0 := fun he ↦
                  (by decide : ∀ w : Vertex 4, weight w = 1 ∨ weight w = 2 →
                    weight (Fin.insertNth (0 : Fin 5) true w : Vertex 5) ≠ weight (singInit 0).val)
                    w (Finset.mem_filter.mp hw).2 (congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) he)
                rw [dite_eq_left hlt, ite_eq_right hne, mul_zero]
              rw [hr0, add_zero, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
                Fin.sum_univ_four]
              simp only [map_mul, eval_C, eval_UFormK_single,
                show weight (Fin.insertNth (0 : Fin 5) true bot4V : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 0) : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 1) : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 2) : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 3) : Vertex 5) < 4 by decide,
                show lagW3 0 ≠ top4V by decide, show lagW3 1 ≠ top4V by decide,
                show lagW3 2 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
                show (⟨Fin.insertNth (0 : Fin 5) true bot4V, by decide⟩ : Cube.InitialVertex 4) = singInit 0 by decide,
                show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 0)) = 1 by decide,
                show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 1)) = 2 by decide,
                show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 2)) = 3 by decide,
                show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 3)) = 4 by decide,
                show (singInit 0).val 1 = false by decide, show (singInit 0).val 2 = false by decide,
                show (singInit 0).val 3 = false by decide, show (singInit 0).val 4 = false by decide,
                show (Fin.removeNth 1 (singInit 0).val : Vertex 4) = singV 0 by decide,
                show (Fin.removeNth 2 (singInit 0).val : Vertex 4) = singV 0 by decide,
                show (Fin.removeNth 3 (singInit 0).val : Vertex 4) = singV 0 by decide,
                show (Fin.removeNth 4 (singInit 0).val : Vertex 4) = singV 0 by decide,
                ↓reduceDIte, ite_true, ite_false]
              ring
            have h44_val : MvPolynomial.eval (Pi.single (singInit 4) (1 : K)) (LFormK g h1 4) =
                h1 bot4V - (∑ q : Fin 4, h1 (lagW3 q)) * g (singV 3) := by
              rw [LFormK_eq_sum_UFormK, map_sum]
              have hfilt : (Finset.univ : Finset (Vertex 4)).erase top4V =
                  {bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} ∪
                    ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w = 1 ∨ weight w = 2) := by
                ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]; revert w; decide
              have hdisj : Disjoint ({bot4V, lagW3 0, lagW3 1, lagW3 2, lagW3 3} : Finset (Vertex 4))
                  (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w = 1 ∨ weight w = 2)) := by
                rw [Finset.disjoint_left]; intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_erase,
                  Finset.mem_univ, and_true] at hw ⊢
                rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
              rw [hfilt, Finset.sum_union hdisj]
              have hr0 : ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ weight w = 1 ∨ weight w = 2),
                  MvPolynomial.eval (Pi.single (singInit 4) (1 : K)) (C (h1 w) * UFormK g 4 w) = 0 := by
                refine Finset.sum_eq_zero fun w hw ↦ ?_
                rw [map_mul, eval_C, eval_UFormK_single]
                have hlt : weight (Fin.insertNth 4 true w : Vertex 5) < 4 :=
                  (by decide : ∀ w : Vertex 4, weight w = 1 ∨ weight w = 2 → weight (Fin.insertNth (4 : Fin 5) true w : Vertex 5) < 4)
                    w (Finset.mem_filter.mp hw).2
                have hne : (⟨Fin.insertNth 4 true w, hlt⟩ : Cube.InitialVertex 4) ≠ singInit 4 := fun he ↦
                  (by decide : ∀ w : Vertex 4, weight w = 1 ∨ weight w = 2 →
                    weight (Fin.insertNth (4 : Fin 5) true w : Vertex 5) ≠ weight (singInit 4).val)
                    w (Finset.mem_filter.mp hw).2 (congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) he)
                rw [dite_eq_left hlt, ite_eq_right hne, mul_zero]
              rw [hr0, add_zero, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
                Fin.sum_univ_four]
              simp only [map_mul, eval_C, eval_UFormK_single,
                show weight (Fin.insertNth (4 : Fin 5) true bot4V : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (4 : Fin 5) true (lagW3 0) : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (4 : Fin 5) true (lagW3 1) : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (4 : Fin 5) true (lagW3 2) : Vertex 5) < 4 by decide,
                show ¬ weight (Fin.insertNth (4 : Fin 5) true (lagW3 3) : Vertex 5) < 4 by decide,
                show lagW3 0 ≠ top4V by decide, show lagW3 1 ≠ top4V by decide,
                show lagW3 2 ≠ top4V by decide, show lagW3 3 ≠ top4V by decide,
                show (⟨Fin.insertNth (4 : Fin 5) true bot4V, by decide⟩ : Cube.InitialVertex 4) = singInit 4 by decide,
                show missCoord (Fin.insertNth (4 : Fin 5) true (lagW3 0)) = 0 by decide,
                show missCoord (Fin.insertNth (4 : Fin 5) true (lagW3 1)) = 1 by decide,
                show missCoord (Fin.insertNth (4 : Fin 5) true (lagW3 2)) = 2 by decide,
                show missCoord (Fin.insertNth (4 : Fin 5) true (lagW3 3)) = 3 by decide,
                show (singInit 4).val 0 = false by decide, show (singInit 4).val 1 = false by decide,
                show (singInit 4).val 2 = false by decide, show (singInit 4).val 3 = false by decide,
                show (Fin.removeNth 0 (singInit 4).val : Vertex 4) = singV 3 by decide,
                show (Fin.removeNth 1 (singInit 4).val : Vertex 4) = singV 3 by decide,
                show (Fin.removeNth 2 (singInit 4).val : Vertex 4) = singV 3 by decide,
                show (Fin.removeNth 3 (singInit 4).val : Vertex 4) = singV 3 by decide,
                ↓reduceDIte, ite_true, ite_false]
              ring
            set a := g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3)
            have ha_def : a = g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) := rfl
            have hsum3' : ∑ q : Fin 4, h1 (lagW3 q) = h1 bot4V / a := by
              simpa only [Fin.sum_univ_four, a, g, h1] using hsum3_h1
            rw [h00_val, hsum3'] at h00
            rw [h44_val, hsum3'] at h44
            have hp0 : g (singV 0) = a := by
              have : h1 bot4V * (a - g (singV 0)) = 0 := by field_simp [ha_ne] at h00; linear_combination h00
              exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hh1_bot)).symm
            have hp3 : g (singV 3) = a := by
              have : h1 bot4V * (a - g (singV 3)) = 0 := by field_simp [ha_ne] at h44; linear_combination h44
              exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hh1_bot)).symm
            obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := h2sing
            have h1_0 : k₁ ≠ 0 := fun h ↦ ha_ne (by rw [← hp0, ← h, hk₁])
            have h1_3 : k₁ ≠ 3 := fun h ↦ ha_ne (by rw [← hp3, ← h, hk₁])
            have h2_0 : k₂ ≠ 0 := fun h ↦ ha_ne (by rw [← hp0, ← h, hk₂])
            have h2_3 : k₂ ≠ 3 := fun h ↦ ha_ne (by rw [← hp3, ← h, hk₂])
            have h12 : g (singV 1) = 0 ∧ g (singV 2) = 0 := by
              have hc : (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 1) :=
                (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ 0 → a ≠ 3 → b ≠ 0 → b ≠ 3 →
                  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) k₁ k₂ hne h1_0 h1_3 h2_0 h2_3
              rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hk₁, hk₂⟩
              · exact ⟨hk₂, hk₁⟩
            exact ha_ne (by linear_combination -ha_def - hp0 - hp3 - h12.1 - h12.2 : a = 0)
          -- From `t = 0`: `LFormK g hc' 0 = 0`, evaluate at `insertNth 0 true (singV k)` to get `hc' (singV k) = 0`!
          have hL0 : LFormK g hc' 0 = 0 := by rw [ht 0, ht0, map_zero, zero_mul]
          let M : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 true (singV k),
            (by decide : ∀ k : Fin 4, weight (Fin.insertNth (0 : Fin 5) true (singV k) : Vertex 5) < 4) k⟩
          have hev := congrArg (MvPolynomial.eval (Pi.single M (1 : K))) hL0
          rw [map_zero, LFormK_eq_sum_UFormK, map_sum, Finset.sum_eq_single (singV k)] at hev
          · rw [map_mul, eval_C, eval_UFormK_single] at hev
            have hlt : weight (Fin.insertNth (0 : Fin 5) true (singV k) : Vertex 5) < 4 :=
              (by decide : ∀ k : Fin 4, weight (Fin.insertNth (0 : Fin 5) true (singV k) : Vertex 5) < 4) k
            rw [dite_eq_left hlt, ite_eq_left rfl, mul_one] at hev
            dsimp only [hc'] at hev; rwa [hprof_c'] at hev
          · intro w hw hwk
            rw [map_mul, eval_C]
            have hw_cases : w = bot4V ∨ weight w = 2 ∨ weight w = 3 ∨ (∃ s : Fin 4, w = singV s) :=
              (by decide : ∀ w : Vertex 4, w ≠ top4V → w = bot4V ∨ weight w = 2 ∨ weight w = 3 ∨ (∃ s : Fin 4, w = singV s))
                w (Finset.ne_of_mem_erase hw)
            rcases hw_cases with rfl | hw2 | hw3 | ⟨s, rfl⟩
            · rw [show hc' bot4V = 0 by dsimp only [hc']; rw [hprof_c']; exact hbot_sh, zero_mul]
            · rw [show hc' w = 0 by dsimp only [hc']; rw [hprof_c']; exact hw23_sh w (Or.inl hw2), zero_mul]
            · rw [show hc' w = 0 by dsimp only [hc']; rw [hprof_c']; exact hw23_sh w (Or.inr hw3), zero_mul]
            · rw [eval_UFormK_single]
              have hlt : weight (Fin.insertNth (0 : Fin 5) true (singV s) : Vertex 5) < 4 :=
                (by decide : ∀ s : Fin 4, weight (Fin.insertNth (0 : Fin 5) true (singV s) : Vertex 5) < 4) s
              have hne : (⟨Fin.insertNth (0 : Fin 5) true (singV s), hlt⟩ : Cube.InitialVertex 4) ≠ M := fun he ↦
                hwk (by have := congrArg (Fin.removeNth 0) (congrArg Subtype.val he); simpa [M] using this)
              rw [dite_eq_left hlt, ite_eq_right hne, mul_zero]
          · intro hm; exact absurd (Finset.mem_erase.mpr ⟨(by decide : ∀ k : Fin 4, singV k ≠ top4V) k, Finset.mem_univ _⟩) hm
    exact (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hW0_4_ne) hα1) hW0sh_ne) hMPoly_ne)
  -- Step 3: Pick ONE generic `z : Fin 4 → K` where all 6 denominators/nonvanishers hold!
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hW0_4_ne) hα1) hW0sh_ne) hMPoly_ne)
  simp only [map_mul, mul_ne_zero_iff] at hz
  have hmidz : (z ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple z := by funext k; fin_cases k <;> rfl
  have hαz : MvPolynomial.eval (midTriple z) (allDegAlpha P) ≠ 0 := by simpa [α4, eval_rename, hmidz] using hz.1.1.1.1.1
  have hAz : MvPolynomial.eval z (allDegA P) ≠ 0 := hz.1.1.1.1.2
  have hW0z : MvPolynomial.eval (midTriple z) (wronskian0 P) ≠ 0 := by simpa [W0_4, eval_rename, hmidz] using hz.1.1.1.2
  have hα1z : MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P) ≠ 0 := by
    have h1 := hz.1.1.2; rw [eval_clearedAlpha1 P z hαz] at h1; exact right_ne_zero_of_mul h1
  have hW0shz : MvPolynomial.eval (midTriple (shift4Val P z)) (wronskian0 P) ≠ 0 := by
    have h1 := hz.1.2; rw [eval_clearedW0Shift P z hαz] at h1; exact right_ne_zero_of_mul h1
  have hMz : MvPolynomial.eval z MPoly ≠ 0 := hz.2
  obtain ⟨ha_ne, hgbot, hg2, hg3, hcl⟩ := hsing_only_at z hαz hAz hW0z hMz
  let g := fun v ↦ MvPolynomial.eval (splitProfX P z) (pderiv v P) / MvPolynomial.eval z (allDegA P)
  let h1 := fun v ↦ MvPolynomial.eval (oneStepProfY P z 0) (pderiv v (pderiv top4V P))
  let c : K := -x4Val P (shift4Val P z)
  let y : Vertex 4 → K := oneStepProfY P z (-c)
  have hy_eq : y = splitProfX P (shift4Val P z) := by
    dsimp only [y, c]; rw [neg_neg, splitProfX_eq_weightFin5, oneStepProfY_eq_weightFin5]
    funext w
    have : weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 3 ∨ weightFin5 w = 4 := by
      generalize hk : weightFin5 w = k; fin_cases k <;> simp
    rcases this with hw | hw | hw | hw | hw <;> simp [shift4Val, hw]
  have hsing_y : ∀ v : Vertex 4, MvPolynomial.eval y (pderiv v P) = 0 := fun v ↦ by
    have h0 := congrArg (MvPolynomial.eval z) (hall_shift_grad_zero v)
    rw [eval_clearedShiftGradX P v hαz hα1z, map_zero] at h0
    rw [hy_eq]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαz))).resolve_left (pow_ne_zero _ hα1z)
  -- Step 4: Differentiate `clearedShiftGradX P v = 0` w.r.t. `x₂` to get `S₁(v) = c₂ * h₁(v)`!
  let c₂ : K := MvPolynomial.eval (midTriple (shift4Val P z)) (wronskian0 P) /
    (MvPolynomial.eval (midTriple (shift4Val P z)) (allDegAlpha P)) ^ 2
  have hc₂_ne : c₂ ≠ 0 := div_ne_zero hW0shz (pow_ne_zero 2 hα1z)
  have hS1 : ∀ v : Vertex 4, v ≠ top4V →
      ∑ k : Fin 4, MvPolynomial.eval y (pderiv (singV k) (pderiv v P)) = c₂ * h1 v := by
    rw [hy_eq]
    exact sum_w1_pderiv_eq_c2_h1_of_shiftGrad_zero h.multiAffine hW1 hall_shift_grad_zero hαz hα1z
  -- Step 5: Obtain `F` linear with `∀ i, hessFormK P y g i = LFormK g h1 i * F`!
  have hrk2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀ := by
    rw [rank_le_one_iff_minors_zero h.multiAffine hαz hAz]
    intro hall; exact hMz (hall i₀ j₀ M₁ M₂)
  obtain ⟨F, hF_lin, hfac⟩ :=
    exists_linear_factor_hessFormK_of_fullSingular h hΔ hA1 hB1 hαz hAz c hsing_y hrk2
  obtain ⟨hsum1_h1, hsum3_h1⟩ := sum_h1_singV_and_lagW3_of_wronskian1_zero h.multiAffine hΔ hW1 hA1 hαz hAz hW0z
  have hh1_bot : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY h.multiAffine]; exact hα1z
  have hsum3_h1' : ∑ q : Fin 4, h1 (lagW3 q) = h1 bot4V / (g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3)) := by
    simpa only [Fin.sum_univ_four, g, h1] using hsum3_h1
  exact false_of_sing_only_S1_eq_c2_h1 h.multiAffine ha_ne hc₂_ne hgbot hg2 hg3 rfl hcl
    hh1_bot hsum1_h1 hsum3_h1' hrk2 hF_lin hfac hS1

/-- **MAIN WORLD I RANK-≥ 2 CLOSURE THEOREM (`AllDegCandidate`, ALL degrees `d ≤ 16`, `CharZero K`):**
every World I `AllDegCandidate P` (or its `REV` `complementPoly P`) is forced to have
`rank(LFormK g h1) ≤ 1` at EVERY good `x : Fin 4 → K`! -/
theorem exists_worldI_rank_le_one_of_worldI [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hW0 : wronskian0 P ≠ 0) (hW0R : wronskian0 (complementPoly P) ≠ 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0) :
    ∃ Q : MvPolynomial (Vertex 4) K,
      AllDegCandidate Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      wronskian0 Q ≠ 0 ∧ clearedAlpha1 Q ≠ 0 ∧ clearedA1 Q = 0 ∧ clearedB1 Q = 0 ∧
      ∀ x : Fin 4 → K,
        MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0 →
        MvPolynomial.eval x (allDegA Q) ≠ 0 →
        ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
          ∀ i : Fin 5, LFormK
            (fun v ↦ MvPolynomial.eval (splitProfX Q x) (pderiv v Q) / MvPolynomial.eval x (allDegA Q))
            (fun v ↦ MvPolynomial.eval (oneStepProfY Q x 0) (pderiv v (pderiv top4V Q))) i = C (s i) * L₀ := by
  by_cases hW2 : wronskian2 P ≠ 0
  · exact ⟨P, h, hα, hΔ, hW0, hα1, hA1, hB1,
      rank_le_one_of_worldI_wronskian2_ne_zero h hα hΔ hW0 hW2 hα1 hA1 hB1⟩
  · push Not at hW2
    by_cases hW1 : wronskian1 P ≠ 0
    · -- Pass to `R := complementPoly P`, which is World I with `wronskian2 R ≠ 0`!
      let R := complementPoly P
      have hR : AllDegCandidate R := allDegCandidate_complementPoly h
      have hαR : allDegAlpha R ≠ 0 := fun h0 ↦ by
        rw [allDegAlpha_complementPoly] at h0
        exact hα ((MvPolynomial.rename_injective Fin.rev Fin.rev_injective) (by simpa using h0))
      have hΔR : allDegDisc R = 0 := by
        unfold allDegDisc at hΔ ⊢
        rw [allDegAlpha_complementPoly, allDegBeta_complementPoly,
          allDegGamma_complementPoly, allDegDelta_complementPoly,
          ← map_mul, ← map_mul, ← map_sub]
        have hc : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by linear_combination hΔ
        rw [hc, map_zero]
      have hW2R : wronskian2 R ≠ 0 :=
        wronskian2_complementPoly_ne_zero_of_wronskian1_ne_zero hα hW1 hα1 hA1
      rcases allDeg_splitLayer_trichotomy hR hαR hΔR with hα1R | ⟨hα1R_ne, hA1R⟩ | ⟨hregR, _⟩
      · exact absurd (wronskian0_eq_zero_of_clearedAlpha1_eq_zero hαR hα1R) hW0R
      · have hB1R : clearedB1 R = 0 := clearedB1_eq_zero_of_clearedA1_eq_zero hαR hΔR hα1R_ne hA1R
        exact ⟨R, hR, hαR, hΔR, hW0R, hα1R_ne, hA1R, hB1R,
          rank_le_one_of_worldI_wronskian2_ne_zero hR hαR hΔR hW0R hW2R hα1R_ne hA1R hB1R⟩
      · obtain ⟨m₀, m₁, hne, hm₀, hm₁⟩ := exists_two_facet_collapse_of_splitReg hR hΔR hregR
        exact absurd (wronskian0_eq_zero_of_two_facet_collapse hR.multiAffine hΔR hregR hne hm₀ hm₁) hW0R
    · push Not at hW1
      exact ⟨P, h, hα, hΔ, hW0, hα1, hA1, hB1,
        rank_le_one_of_worldI_wronskian1_2_eq_zero h hα hΔ hW0 hW1 hW2 hα1 hA1 hB1⟩

end Case2Closure

end IntegrableSystems.BHCC.GlobalO1Branch2
