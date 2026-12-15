module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroRevS2Top
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcPeel

/-!
# World II, Subcase S2, `FlatPropBotW2Zero`: Unconditional Closure of `topA Q ≠ 0` via the 15D `B_i` Subspace (`World2S2FlatBotW2ZeroRevS2Grad`)

Unconditionally eliminates the `topA Q ≠ 0` branch of `HypWorldIIS2FifthFlatPropBotW2Zero K`
(`World2S2FlatBotDichotomy`) using a single 15-free-variable affine slice `B_i(r₁, r₂, r₃)` and a
pure-algebraic `11 × 11` multiaffine Jacobian chain-rule theorem:

1. **Multiaffine Cleared Rational Composition & Jacobian Chain Rule (`clearEval`,
   `eq_zero_of_clearEval_eq_zero_of_det_ne_zero`):**
   For any multiaffine `P : MvPolynomial (Fin n) K` and polynomials `N, D : Fin n → MvPolynomial σ K`
   with `∀ m, D m ≠ 0`, if `clearEval N D P = 0` and the `n × n` Wronskian-Jacobian matrix
   `J k m := D m * pderiv (v k) (N m) - N m * pderiv (v k) (D m)` has `J.det ≠ 0`, then `P = 0`.
2. **Exact `s = 0, 1, -1` First-Order Derivative Extraction (`coeff_one_wronsk_t_eq`):**
   Recovers the `ε¹`-coefficient of `A_m * ∂_k B_m - B_m * ∂_k A_m` along the `(1, 1, 1)` weight-1
   curve directly from `genLowerZ_pertCurve_coeffs` at `s ∈ {0, 1, -1}` without differentiating
   rational functions or power series.
3. **Explicit `3 × 3` Determinant Nonvanishing (`det3_q5_ne_zero`):**
   For every `i ∈ {0, 1, 3, 4}` and every `(pA, qA) ≠ (0, 0)`, an explicit partner `l = chooseL i pA ≠ i`
   gives `det(J₃) = ±16 * pA³` (if `pA ≠ 0`) or `±16 * qA³` (if `pA = 0, qA ≠ 0`).
4. **Independence of `φ_R(r₃)` from `(r₁, r₂)` (`topB_add_C_mul_topA_eq_zero_of_w0_w2_topPropAt`):**
   From `wronskian0 R = 0`, `wronskian2 R = 0`, `allDegDisc R = 0`, and `∀ a b c, TopPropAt R a b c`,
   for any generic `r₃` there is a single constant `c₀ = φ_R(r₃)` such that
   `topB R r₁ r₂ r₃ + C c₀ * topA R r₁ r₂ r₃ = 0` for all `r₁, r₂ : K`.
5. **Single-Pair `(i, l)` `B_i` Collapse & 5-Point Pigeonhole (`false_of_w2Zero_of_topA_ne_zero`,
   `topAB_eq_zero_of_flatPropBotW2Zero`):**
   On `B_i(r₁, r₂, r₃)`, `upperA4 (polyFn R) i` is nonzero (by `eq_zero_of_four_faces_zero` with
   `j₀ = 2` + `pertCurve` at `v i = 0`), so `crossPoly4 = 0` forces `clearEval N₁₁ D₁₁ P₁₁ = 0` on
   upper face `l = chooseL i pA`. The `11 × 11` Jacobian factors as
   `det J₁₁ = ± mobiusDisc R (lagW3 i'') * det J₃ ≠ 0`, forcing `P₁₁ = 0`. Applying Pigeonhole over
   5 valid values of `r₂` kills the single remaining fixed weight-1 coordinate `y i' = r₂`, forcing
   `topA Q c₀ t r₃ = 0` for all `t : K` — contradicting `htopA_ne`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function (update update_self update_of_ne update_eq_self update_apply)
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc (mobiusDisc mobiusDisc_ne_zero_of_allDegCandidate)

variable {K : Type*} [Field K]

/-! ### 0. Shared Algebraic & Combinatorial Helpers -/

private theorem eval₂_eval₂_C_g {σ τ R : Type*} [CommSemiring R]
    (h : K →+* R) (k : τ → R) (g : σ → MvPolynomial τ K) (P : MvPolynomial σ K) :
    eval₂ h k (eval₂ C g P) = eval₂ h (fun v ↦ eval₂ h k (g v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, ih]

private theorem poly_coeff_mul_0 (p q : Polynomial K) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton]

private theorem poly_coeff_mul_1 (p q : Polynomial K) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]

private theorem poly_coeff_mul_2 (p q : Polynomial K) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton]; ring

private theorem poly_coeff_mul_3 (p q : Polynomial K) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 + p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton]; ring

private theorem ps_coeff_mul_0 (p q : PowerSeries K) :
    PowerSeries.coeff 0 (p * q) = PowerSeries.coeff 0 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton]

private theorem ps_coeff_mul_1 (p q : PowerSeries K) :
    PowerSeries.coeff 1 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 1 q + PowerSeries.coeff 1 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]

private theorem ps_coeff_mul_2 (p q : PowerSeries K) :
    PowerSeries.coeff 2 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 2 q + PowerSeries.coeff 1 p * PowerSeries.coeff 1 q +
        PowerSeries.coeff 2 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton]; ring

private theorem wt_ins_true_g (i : Fin 5) (u : Vertex 4) :
    Cube.weight (Fin.insertNth i true u : Vertex 5) = Cube.weight u + 1 := by
  revert i u; decide

private theorem missCoord_ins_true_wt3_g (i : Fin 5) (u : Vertex 4) (h : Cube.weight u = 3) :
    missCoord (Fin.insertNth i true u : Vertex 5) = i.succAbove (lagW3Idx u) := by
  revert i u h; decide

private theorem wt_lagW3_g (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide
private theorem lagW3Idx_lagW3_g (q : Fin 4) : lagW3Idx (lagW3 q) = q := by revert q; decide

private theorem wt3_eq_of_lagW3Idx_eq_g (v₁ v₂ : Vertex 4) (h1 : Cube.weight v₁ = 3)
    (h2 : Cube.weight v₂ = 3) (heq : lagW3Idx v₁ = lagW3Idx v₂) : v₁ = v₂ := by
  revert v₁ v₂ h1 h2 heq; decide

private theorem singV5Idx_of_true_wt1_g (i : Fin 5) (w : Vertex 5) (hM : w i = true)
    (hw1 : Cube.weight w = 1) : singV5Idx w = i := by
  revert i w hM hw1; decide

private def sing5Vert (k : Fin 5) : Vertex 5 := fun j ↦ decide (j = k)

private theorem wt_sing5Vert_g (k : Fin 5) : Cube.weight (sing5Vert k) = 1 := by
  revert k; decide

private theorem sing5Vert_singV5Idx_g (w : Vertex 5) (hw1 : Cube.weight w = 1) :
    w = sing5Vert (singV5Idx w) := by
  revert w hw1; decide

private theorem singV5Idx_sing5Vert_g (k : Fin 5) : singV5Idx (sing5Vert k) = k := by
  revert k; decide

private theorem wt_t_i_vert_g (i l : Fin 5) (hli : l ≠ i) :
    Cube.weight (fun j : Fin 5 ↦ decide (j ≠ i ∧ j ≠ l)) = 3 := by
  revert i l hli; decide

private theorem wt_ins_true_lagW3_g (l : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth l true (lagW3 q) : Vertex 5) = 4 := by
  revert l q; decide

private theorem missCoord_ins_true_lagW3_g (l : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth l true (lagW3 q) : Vertex 5) = l.succAbove q := by
  revert l q; decide

private theorem wt_ins_true_top4V_g (l : Fin 5) :
    Cube.weight (Fin.insertNth l true top4V : Vertex 5) = 5 := by
  revert l; decide

private theorem wt_vertexComplement_g (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem eq_bot4V_of_wt0_g (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_g (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem vc_ne_top4V_of_wt_ne0_g (v : Vertex 4) (h : Cube.weight v ≠ 0) :
    vertexComplement v ≠ top4V := by
  revert v h; decide

private theorem singVIdx_vc_g (v : Vertex 4) (h : Cube.weight v = 3) :
    singVIdx (vertexComplement v) = lagW3Idx v := by
  revert v h; decide

private theorem singVIdx_of_true_wt1_g (i' : Fin 4) (w : Vertex 4) (hw : Cube.weight w = 1)
    (ht : w i' = true) : singVIdx w = i' := by
  revert i' w hw ht; decide

private theorem wt_ins_false_g (m : Fin 5) (u : Vertex 4) :
    Cube.weight (Fin.insertNth m false u : Vertex 5) = Cube.weight u := by
  revert m u; decide

private theorem eval_lowerA4_oneStepBg5_g {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (m : Fin 5) :
    eval (oneStepBg5 P x) (lowerA4 (polyFn P) m) = eval x (allDegA P) := by
  rw [eval_lowerA4 (multiAffine4_polyFn hMA)]
  have hslope : slope4 (polyFn P) (lower4 (oneStepBg5 P x) m) =
      eval (lower4 (oneStepBg5 P x) m) (pderiv top4V P) := by
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 (oneStepBg5 P x) m) 1
    linear_combination h1
  rw [hslope]
  have hprof : lower4 (oneStepBg5 P x) m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
    funext u
    have hle := Cube.CountingCompletion.weight_le u
    have hwt : Cube.weight (Fin.insertNth m false u : Vertex 5) = Cube.weight u := wt_ins_false_g m u
    have hc : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
        Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
    unfold lower4 ext0 oneStepBg5
    rcases hc with h | h | h | h | h
    · simp [topProfile, h, hwt]
    · simp [topProfile, h, hwt]
    · simp [topProfile, h, hwt]
    · simp [topProfile, h, hwt]
    · have hlt : ¬ Cube.weight (Fin.insertNth m false u : Vertex 5) < 4 := by omega
      simp [hlt, topProfile, h]
  rw [hprof, ← eval_topA]
  have hdiag := (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1
  have hx' : ![x 0, x 1, x 2, x 3] = x := by funext j; fin_cases j <;> rfl
  rwa [hx'] at hdiag

/-! ### 1. Multiaffine Cleared Rational Composition & Jacobian Chain Rule -/

/-- Cleared-denominator evaluation of a multiaffine polynomial `P : MvPolynomial (Fin n) K` at
rational functions `N m / D m` over `MvPolynomial σ K`. -/
def clearEval {σ : Type*} [DecidableEq σ] {n : ℕ}
    (N D : Fin n → MvPolynomial σ K) (P : MvPolynomial (Fin n) K) : MvPolynomial σ K :=
  ∑ s ∈ P.support, C (P.coeff s) * ∏ m : Fin n, if s m = 0 then D m else N m

/-- Pointwise evaluation of `clearEval N D P` whenever all denominators are nonzero. -/
theorem eval_clearEval {σ : Type*} [DecidableEq σ] {n : ℕ}
    {N D : Fin n → MvPolynomial σ K} {P : MvPolynomial (Fin n) K}
    (hMA : ∀ m, P.degreeOf m ≤ 1) (x : σ → K) (hx : ∀ m, eval x (D m) ≠ 0) :
    eval x (clearEval N D P) =
      (∏ m : Fin n, eval x (D m)) * eval (fun m ↦ eval x (N m) / eval x (D m)) P := by
  unfold clearEval
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_mul, eval_C, map_prod, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [← mul_assoc, mul_comm (∏ m : Fin n, eval x (D m)) (P.coeff s), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hle : s m ≤ 1 := (MvPolynomial.monomial_le_degreeOf m hs).trans (hMA m)
  by_cases hm0 : s m = 0
  · simp [hm0]
  · have hm1 : s m = 1 := by omega
    simp only [hm1, pow_one, Nat.one_ne_zero, ↓reduceIte]
    exact (mul_div_cancel₀ _ (hx m)).symm

/-- `PowerSeries` evaluation of `clearEval N D P` whenever each `D m` maps to a unit (nonzero
constant term) in `PowerSeries K`. -/
theorem eval₂_PS_clearEval {σ : Type*} [DecidableEq σ] {n : ℕ}
    {N D : Fin n → MvPolynomial σ K} {P : MvPolynomial (Fin n) K}
    (hMA : ∀ m, P.degreeOf m ≤ 1) (f : σ → PowerSeries K)
    (hD0 : ∀ m, PowerSeries.coeff 0 (eval₂ PowerSeries.C f (D m)) ≠ 0) :
    eval₂ PowerSeries.C f (clearEval N D P) =
      (∏ m : Fin n, eval₂ PowerSeries.C f (D m)) *
        eval₂ PowerSeries.C (fun m ↦ eval₂ PowerSeries.C f (N m) * (eval₂ PowerSeries.C f (D m))⁻¹) P := by
  unfold clearEval
  rw [eval₂_sum]
  conv_rhs => rw [P.as_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_prod, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [← mul_assoc, mul_comm (∏ m : Fin n, eval₂ PowerSeries.C f (D m)) (PowerSeries.C (P.coeff s)),
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hle : s m ≤ 1 := (MvPolynomial.monomial_le_degreeOf m hs).trans (hMA m)
  by_cases hm0 : s m = 0
  · simp [hm0]
  · have hm1 : s m = 1 := by omega
    simp only [hm1, pow_one, Nat.one_ne_zero, ↓reduceIte]
    have hinv : eval₂ PowerSeries.C f (D m) * (eval₂ PowerSeries.C f (D m))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hD0 m)
    calc eval₂ PowerSeries.C f (N m) = eval₂ PowerSeries.C f (N m) * 1 := (mul_one _).symm
      _ = eval₂ PowerSeries.C f (N m) * (eval₂ PowerSeries.C f (D m) * (eval₂ PowerSeries.C f (D m))⁻¹) := by
            rw [hinv]
      _ = eval₂ PowerSeries.C f (D m) * (eval₂ PowerSeries.C f (N m) * (eval₂ PowerSeries.C f (D m))⁻¹) := by
            ring

private theorem pderiv_finset_prod {σ : Type*} [DecidableEq σ] {ι : Type*} [DecidableEq ι]
    (v : σ) (S : Finset ι) (g : ι → MvPolynomial σ K) :
    pderiv v (∏ j ∈ S, g j) = ∑ m ∈ S, (∏ j ∈ S.erase m, g j) * pderiv v (g m) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (pderiv v (g a))]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne : a ≠ m := fun h ↦ ha (h ▸ hm)
    have her : (insert a s).erase m = insert a (s.erase m) := Finset.erase_insert_of_ne hne
    rw [her, Finset.prod_insert (by simp [ha])]
    ring

/-- **Exact multiaffine quotient-chain identity for `clearEval N D P`:**
for any multiaffine `P : MvPolynomial (Fin n) K`, any `N, D : Fin n → MvPolynomial σ K`, and any
variable `v : σ`, with `D_prod := ∏ j, D j`:
`D_prod * (D_prod * pderiv v (clearEval N D P) - pderiv v D_prod * clearEval N D P)` equals
`∑ m, (D m * pderiv v (N m) - N m * pderiv v (D m)) * ((∏ j ∈ univ.erase m, D j)^2 * clearEval N D (pderiv m P))`. -/
theorem clearEval_pderiv_chain {σ : Type*} [DecidableEq σ] {n : ℕ}
    (N D : Fin n → MvPolynomial σ K) {P : MvPolynomial (Fin n) K}
    (hMA : ∀ m, P.degreeOf m ≤ 1) (v : σ) :
    let Dp := ∏ j : Fin n, D j
    Dp * (Dp * pderiv v (clearEval N D P) - pderiv v Dp * clearEval N D P) =
      ∑ m : Fin n, (D m * pderiv v (N m) - N m * pderiv v (D m)) *
        ((∏ j ∈ Finset.univ.erase m, D j) ^ 2 * clearEval N D (pderiv m P)) := by
  intro Dp
  -- First express `clearEval N D (pderiv m P)` as a filtered sum over `P.support`!
  have hce_pd (m : Fin n) :
      clearEval N D (pderiv m P) =
        ∑ s ∈ P.support, if s m = 0 then 0 else
          C (P.coeff s) * (D m * ∏ j ∈ Finset.univ.erase m, if s j = 0 then D j else N j) := by
    unfold clearEval
    have hfilt : (∑ s ∈ P.support, if s m = 0 then (0 : MvPolynomial σ K) else
          C (P.coeff s) * (D m * ∏ j ∈ Finset.univ.erase m, if s j = 0 then D j else N j)) =
        ∑ s ∈ P.support.filter (fun s ↦ s m ≠ 0),
          C (P.coeff s) * (D m * ∏ j ∈ Finset.univ.erase m, if s j = 0 then D j else N j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ by by_cases h : s m = 0 <;> simp [h]
    rw [hfilt]
    refine Finset.sum_bij (fun s' _ ↦ s' + Finsupp.single m 1) ?_ ?_ ?_ ?_
    · intro s' hs'
      rw [Finset.mem_filter]
      have hne : (pderiv m P).coeff s' ≠ 0 := MvPolynomial.mem_support_iff.mp hs'
      rw [coeff_pderiv] at hne
      have hs : s' + Finsupp.single m 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      refine ⟨hs, ?_⟩
      simp
    · intro s₁ _ s₂ _ heq; exact add_right_cancel heq
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hle : s m ≤ 1 := (MvPolynomial.monomial_le_degreeOf m hs.1).trans (hMA m)
      have hm1 : s m = 1 := by omega
      refine ⟨s - Finsupp.single m 1, ?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff, coeff_pderiv]
        have hadd : s - Finsupp.single m 1 + Finsupp.single m 1 = s := by
          ext j; by_cases hj : j = m
          · subst hj; simp [hm1]
          · simp [hj]
        have hsm0 : ((s - Finsupp.single m 1 : Fin n →₀ ℕ) m) = 0 := by
          simp [Finsupp.tsub_apply, hm1]
        rw [hadd, hsm0]
        simpa using MvPolynomial.mem_support_iff.mp hs.1
      · ext j; by_cases hj : j = m
        · subst hj; simp [hm1]
        · simp [hj]
    · intro s' hs'
      have hne : (pderiv m P).coeff s' ≠ 0 := MvPolynomial.mem_support_iff.mp hs'
      rw [coeff_pderiv] at hne
      have hs : s' + Finsupp.single m 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hle : ((s' + Finsupp.single m 1 : Fin n →₀ ℕ) m) ≤ 1 :=
        (MvPolynomial.monomial_le_degreeOf m hs).trans (hMA m)
      have hs'm : s' m = 0 := by simp at hle; omega
      have hcoeff : (pderiv m P).coeff s' = P.coeff (s' + Finsupp.single m 1) := by
        rw [coeff_pderiv, hs'm]; simp
      rw [hcoeff]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [hs'm, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne' : j ≠ m := Finset.ne_of_mem_erase hj
      simp [Finsupp.single_eq_of_ne hne']
  -- Compute LHS directly by expanding `clearEval N D P`!
  have hLHS :
      Dp * (Dp * pderiv v (clearEval N D P) - pderiv v Dp * clearEval N D P) =
        ∑ s ∈ P.support, C (P.coeff s) *
          (∑ m : Fin n, (D m * pderiv v (N m) - N m * pderiv v (D m)) *
            ((∏ j ∈ Finset.univ.erase m, D j) ^ 2 *
              (if s m = 0 then 0 else D m * ∏ j ∈ Finset.univ.erase m, if s j = 0 then D j else N j))) := by
    unfold clearEval
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    set g : Fin n → MvPolynomial σ K := fun j ↦ if s j = 0 then D j else N j
    rw [pderiv_C_mul]
    have h1 : Dp * (Dp * (C (P.coeff s) * pderiv v (∏ j : Fin n, g j)) -
        pderiv v Dp * (C (P.coeff s) * ∏ j : Fin n, g j)) =
        C (P.coeff s) * (Dp * (Dp * pderiv v (∏ j : Fin n, g j) - pderiv v Dp * ∏ j : Fin n, g j)) := by
      ring
    rw [h1]
    congr 1
    rw [pderiv_finset_prod v Finset.univ g, pderiv_finset_prod v Finset.univ D,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hDp : Dp = D m * ∏ j ∈ Finset.univ.erase m, D j :=
      (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ m)).symm
    have hgp : (∏ j : Fin n, g j) = g m * ∏ j ∈ Finset.univ.erase m, g j :=
      (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ m)).symm
    have hle : s m ≤ 1 := (MvPolynomial.monomial_le_degreeOf m hs).trans (hMA m)
    by_cases hm0 : s m = 0
    · have hgm : g m = D m := by simp [g, hm0]
      simp only [hm0, ↓reduceIte, mul_zero]
      rw [hDp, hgp, hgm]
      ring
    · have hgm : g m = N m := by simp [g, hm0]
      simp only [hm0, ↓reduceIte]
      rw [hDp, hgp, hgm]
      ring
  rw [hLHS]
  simp_rw [hce_pd]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hm0 : s m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]; ring

/-- **Multiaffine Jacobian Algebraic-Independence Theorem:**
if `P : MvPolynomial (Fin n) K` is multiaffine, `clearEval N D P = 0`, all `D m ≠ 0`, and there
exist `v : Fin n → σ` such that `det (fun k m ↦ D m * pderiv (v k) (N m) - N m * pderiv (v k) (D m)) ≠ 0`,
then **`P = 0`**! -/
theorem eq_zero_of_clearEval_eq_zero_of_det_ne_zero {σ : Type*} [DecidableEq σ] {n : ℕ}
    {N D : Fin n → MvPolynomial σ K} (hD : ∀ m, D m ≠ 0)
    (v : Fin n → σ)
    (hdet : (Matrix.of fun k m : Fin n ↦ D m * pderiv (v k) (N m) - N m * pderiv (v k) (D m)).det ≠ 0) :
    ∀ (d : ℕ) (P : MvPolynomial (Fin n) K), P.totalDegree ≤ d →
      (∀ m, P.degreeOf m ≤ 1) → clearEval N D P = 0 → P = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hd hMA hce
    have hsupp : ∀ s ∈ P.support, s = 0 := by
      intro s hs
      have hle : s.sum (fun _ e ↦ e) ≤ 0 := (MvPolynomial.le_totalDegree hs).trans hd
      ext m
      have hm : s m ≤ s.sum (fun _ e ↦ e) := by
        by_cases hsm : s m = 0
        · simp [hsm]
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hsm)
      simp only [Finsupp.zero_apply]; omega
    have hP0 : P = C (P.coeff 0) := by
      ext s
      by_cases hs : s = 0
      · subst hs; simp
      · rw [coeff_C, ite_eq_right (Ne.symm hs)]
        by_contra hne
        exact hs (hsupp s (MvPolynomial.mem_support_iff.mpr hne))
    by_contra hPne
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hP0; exact hPne hP0
    have hce' : clearEval N D P = C (P.coeff 0) * ∏ m : Fin n, D m := by
      unfold clearEval
      have hsup : P.support = {0} := by
        ext s; simp only [MvPolynomial.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro h; exact hsupp s (MvPolynomial.mem_support_iff.mpr h)
        · rintro rfl; exact hc0
      rw [hsup, Finset.sum_singleton]
      simp
    rw [hce'] at hce
    exact mul_ne_zero (C_ne_zero.mpr hc0) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hD m) hce
  | succ d ih =>
    intro P hd hMA hce
    by_cases hP0 : P = 0
    · exact hP0
    -- First show `clearEval N D (pderiv m P) = 0` for all `m : Fin n` via the Jacobian adjugate!
    let J : Matrix (Fin n) (Fin n) (MvPolynomial σ K) :=
      Matrix.of fun k m ↦ D m * pderiv (v k) (N m) - N m * pderiv (v k) (D m)
    let w : Fin n → MvPolynomial σ K :=
      fun m ↦ (∏ j ∈ Finset.univ.erase m, D j) ^ 2 * clearEval N D (pderiv m P)
    have hJw : J.mulVec w = 0 := by
      funext k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, J, w, Matrix.of_apply]
      have hch := clearEval_pderiv_chain N D hMA (v k)
      dsimp only at hch
      rw [hce, map_zero, mul_zero, mul_zero, sub_self, mul_zero] at hch
      exact hch.symm
    have hdetw : J.det • w = 0 := by
      have h1 := congrArg (J.adjugate.mulVec) hJw
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h1
      exact h1
    have hce_pd : ∀ m : Fin n, clearEval N D (pderiv m P) = 0 := by
      intro m
      have hm := congrFun hdetw m
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w] at hm
      have hDm : (∏ j ∈ Finset.univ.erase m, D j) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hD j)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hdet)).resolve_left hDm
    -- Every `pderiv m P` has `totalDegree ≤ d`, so by IH `pderiv m P = 0` for all `m`!
    have hpd0 : ∀ m : Fin n, pderiv m P = 0 := by
      intro m
      refine ih (pderiv m P) ?_ (fun j ↦ (pderiv_degreeOf_le_bt m j P).trans (hMA j)) (hce_pd m)
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun s' hs' ↦ ?_
      have hne : (pderiv m P).coeff s' ≠ 0 := MvPolynomial.mem_support_iff.mp hs'
      rw [coeff_pderiv] at hne
      have hs : s' + Finsupp.single m 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hle : (s' + Finsupp.single m 1).sum (fun _ e ↦ e) ≤ d + 1 :=
        (MvPolynomial.le_totalDegree hs).trans hd
      have hsum : (s' + Finsupp.single m 1).sum (fun _ e ↦ e) = s'.sum (fun _ e ↦ e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega
    -- If `P ≠ 0` has `∀ m, pderiv m P = 0`, then `P.totalDegree = 0`, contradicting `ih`? No, check directly!
    have hdeg0 : P.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun s hs ↦ ?_
      suffices hs0 : s = 0 by simp [hs0]
      ext m
      by_contra hsm
      simp only [Finsupp.zero_apply] at hsm
      have hle : s m ≤ 1 := (MvPolynomial.monomial_le_degreeOf m hs).trans (hMA m)
      have hm1 : s m = 1 := by omega
      have h0 := congrArg (fun Q : MvPolynomial (Fin n) K ↦ Q.coeff (s - Finsupp.single m 1)) (hpd0 m)
      rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at h0
      have hadd : s - Finsupp.single m 1 + Finsupp.single m 1 = s := by
        ext j; by_cases hj : j = m
        · subst hj; simp [hm1]
        · simp [hj]
      have hsm0 : (s - Finsupp.single m (1 : ℕ)) m = 0 := by simp [hm1]
      rw [hadd, hsm0] at h0
      simp only [Nat.cast_zero, zero_add, mul_one] at h0
      exact (MvPolynomial.mem_support_iff.mp hs) h0
    exact ih P (hdeg0.trans (Nat.zero_le d)) hMA hce

/-- Determinant of a block upper-triangular `(k + m) × (k + m)` matrix whose top-left `k × k` block
is the identity and bottom-left `m × k` block is `0`. -/
theorem det_block_eye_upper {R : Type*} [CommRing R] {k m : ℕ}
    (M : Matrix (Fin (k + m)) (Fin (k + m)) R)
    (h11 : ∀ a b : Fin k, M (Fin.castAdd m a) (Fin.castAdd m b) = if a = b then 1 else 0)
    (h21 : ∀ a : Fin m, ∀ b : Fin k, M (Fin.natAdd k a) (Fin.castAdd m b) = 0) :
    M.det = (Matrix.of fun a b : Fin m ↦ M (Fin.natAdd k a) (Fin.natAdd k b)).det := by
  let e : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
  have hreindex : M.det = (M.submatrix e e).det := (Matrix.det_reindex_self e.symm M).symm
  rw [hreindex]
  let A : Matrix (Fin k) (Fin k) R := 1
  let B : Matrix (Fin k) (Fin m) R := Matrix.of fun a b ↦ M (Fin.castAdd m a) (Fin.natAdd k b)
  let D : Matrix (Fin m) (Fin m) R := Matrix.of fun a b ↦ M (Fin.natAdd k a) (Fin.natAdd k b)
  have hblk : M.submatrix e e = Matrix.fromBlocks A B 0 D := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, finSumFinEquiv_apply_left,
        h11, A, Matrix.one_apply]
    · simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e, B]
    · simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e, h21]
    · simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, D]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Determinant of a `4 × 4` matrix whose `i'`-th row has only the diagonal entry nonzero equals
`M i' i'` times the `3 × 3` minor deleting row and column `i'`. -/
theorem det_fin4_single_row {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (i' : Fin 4)
    (hrow : ∀ j : Fin 4, j ≠ i' → M i' j = 0) :
    M.det = M i' i' * (Matrix.of fun a b : Fin 3 ↦ M (i'.succAbove a) (i'.succAbove b)).det := by
  rw [Matrix.det_succ_row M i', Finset.sum_eq_single i']
  · simp only [Matrix.submatrix, Fin.succAbove]
    have hpow : ((-1 : R) ^ ((i' : ℕ) + (i' : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul]
  · intro j _ hj
    rw [hrow j hj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i') h

/-! ### 2. `G(ε, t)` `s = 0, 1, -1` First-Order Derivative Extraction -/

/-- Exact extraction of `coeff 0` and `coeff 1` of `(pderiv 1 G)(ε, 0)` from the diagonal slices
`G(ε, s * ε)` at `s ∈ {0, 1, -1}`! -/
theorem coeff_pderiv1_from_diag_slices (G : MvPolynomial (Fin 2) K) :
    let Gs (s : K) : Polynomial K :=
      eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] G
    let dG0 : Polynomial K := eval₂Hom Polynomial.C ![Polynomial.X, 0] (pderiv 1 G)
    dG0.coeff 0 = (Gs 1).coeff 1 - (Gs 0).coeff 1 ∧
    2 * dG0.coeff 1 = (Gs 1).coeff 2 - (Gs (-1)).coeff 2 := by
  intro Gs dG0
  -- Evaluate both sides on a single monomial `monomial e c`!
  have hmon (e : Fin 2 →₀ ℕ) (c : K) :
      (eval₂Hom Polynomial.C ![Polynomial.X, 0] (pderiv 1 (monomial e c))).coeff 0 =
        (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C 1 * Polynomial.X] (monomial e c)).coeff 1 -
          (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C 0 * Polynomial.X] (monomial e c)).coeff 1 ∧
      2 * (eval₂Hom Polynomial.C ![Polynomial.X, 0] (pderiv 1 (monomial e c))).coeff 1 =
        (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C 1 * Polynomial.X] (monomial e c)).coeff 2 -
          (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C (-1) * Polynomial.X] (monomial e c)).coeff 2 := by
    have hGs (s : K) :
        eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] (monomial e c) =
          Polynomial.C (c * s ^ (e 1)) * Polynomial.X ^ (e 0 + e 1) := by
      rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_pow, ← Polynomial.C_pow, Polynomial.C_mul, pow_add]
      ring
    have hGs_coeff (s : K) (k : ℕ) :
        (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] (monomial e c)).coeff k =
          if e 0 + e 1 = k then c * s ^ (e 1) else 0 := by
      rw [hGs, Polynomial.coeff_C_mul_X_pow]
      by_cases h : e 0 + e 1 = k
      · simp [h]
      · simp [h, Ne.symm h]
    have hdG :
        eval₂Hom Polynomial.C ![Polynomial.X, 0] (pderiv 1 (monomial e c)) =
          if e 1 = 1 then Polynomial.C c * Polynomial.X ^ (e 0) else 0 := by
      rw [pderiv_monomial]
      by_cases he1 : e 1 = 0
      · simp [he1]
      · by_cases he1' : e 1 = 1
        · simp only [he1', ↓reduceIte, Nat.cast_one, mul_one, coe_eval₂Hom, eval₂_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
            Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          simp
        · simp only [he1', ↓reduceIte, coe_eval₂Hom, eval₂_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
            Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          have hpos : e 1 - 1 ≠ 0 := by omega
          simp [zero_pow hpos]
    have hdG_coeff (k : ℕ) :
        (eval₂Hom Polynomial.C ![Polynomial.X, 0] (pderiv 1 (monomial e c))).coeff k =
          if e 1 = 1 ∧ e 0 = k then c else 0 := by
      rw [hdG]
      by_cases h1 : e 1 = 1
      · simp only [h1, ↓reduceIte, true_and, Polynomial.coeff_C_mul_X_pow]
        by_cases h2 : e 0 = k
        · simp [h2]
        · simp [h2, Ne.symm h2]
      · simp [h1]
    rw [hdG_coeff 0, hdG_coeff 1, hGs_coeff 1 1, hGs_coeff 0 1, hGs_coeff 1 2, hGs_coeff (-1) 2]
    constructor
    · by_cases hsum : e 0 + e 1 = 1
      · have hcases : (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
      · have hne : ¬ (e 1 = 1 ∧ e 0 = 0) := by omega
        simp [hsum, hne]
    · by_cases hsum : e 0 + e 1 = 2
      · have hcases : (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> (simp [h0, h1]; try ring)
      · have hne : ¬ (e 1 = 1 ∧ e 0 = 1) := by omega
        simp [hsum, hne]
  -- Sum over `G.support`!
  constructor
  · dsimp only [Gs, dG0]
    conv_lhs => rw [G.as_sum]
    conv_rhs => rw [G.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ (hmon e (G.coeff e)).1
  · dsimp only [Gs, dG0]
    conv_lhs => rw [G.as_sum]
    conv_rhs => rw [G.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ (hmon e (G.coeff e)).2

/-- **Wronskian `ε⁰` and `ε¹` extraction along `t = 0` from `s ∈ {0, 1, -1}`:**
if `A(ε, t)` has `A(0, 0) = α` and `H := B - C φ * A` satisfies `(H(ε, s*ε)).coeff 0 = 0`,
`(H(ε, s*ε)).coeff 1 = 0`, `(H(ε, s*ε)).coeff 2 = -q(s)` for `s ∈ {0, 1, -1}`, then
`W(ε) := A(ε, 0) * (∂_t B)(ε, 0) - B(ε, 0) * (∂_t A)(ε, 0)` has `W.coeff 0 = 0` and
`2 * W.coeff 1 = α * (q (-1) - q 1)`. -/
theorem coeff_wronsk_t_eq (A B : MvPolynomial (Fin 2) K) (α φ : K) (q : K → K)
    (hA0 : (eval₂Hom Polynomial.C ![Polynomial.X, 0] A).coeff 0 = α)
    (hH : ∀ s : K, s = 0 ∨ s = 1 ∨ s = -1 →
      let Hs := eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] (B - C φ * A)
      Hs.coeff 0 = 0 ∧ Hs.coeff 1 = 0 ∧ Hs.coeff 2 = -q s) :
    let e0 := eval₂Hom Polynomial.C ![Polynomial.X, 0]
    let W : Polynomial K := e0 A * e0 (pderiv 1 B) - e0 B * e0 (pderiv 1 A)
    W.coeff 0 = 0 ∧ 2 * W.coeff 1 = α * (q (-1) - q 1) := by
  intro e0 W
  set H := B - C φ * A
  have hW_eq : W = e0 A * e0 (pderiv 1 H) - e0 H * e0 (pderiv 1 A) := by
    have hpdH : pderiv 1 H = pderiv 1 B - C φ * pderiv 1 A := by simp [H]
    have heH : e0 H = e0 B - Polynomial.C φ * e0 A := by simp [H, e0]
    rw [hpdH, heH]
    dsimp only [W]
    rw [map_sub, map_mul, show e0 (C φ) = Polynomial.C φ by simp [e0]]
    ring
  have hH0_s := hH 0 (Or.inl rfl)
  have hH1_s := hH 1 (Or.inr (Or.inl rfl))
  have hHm1_s := hH (-1) (Or.inr (Or.inr rfl))
  have hH0_eq : e0 H = eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C 0 * Polynomial.X] H := by
    dsimp only [e0]; rw [coe_eval₂Hom, coe_eval₂Hom]
    exact congrArg (fun g ↦ eval₂ Polynomial.C g H) (funext fun i ↦ by fin_cases i <;> simp)
  have hH_c0 : (e0 H).coeff 0 = 0 := by rw [hH0_eq]; exact hH0_s.1
  have hH_c1 : (e0 H).coeff 1 = 0 := by rw [hH0_eq]; exact hH0_s.2.1
  have hslice := coeff_pderiv1_from_diag_slices H
  have hdH_c0 : (e0 (pderiv 1 H)).coeff 0 = 0 := by
    have := hslice.1; dsimp only at this
    rw [hH1_s.2.1, hH0_s.2.1, sub_self] at this; exact this
  have hdH_c1 : 2 * (e0 (pderiv 1 H)).coeff 1 = q (-1) - q 1 := by
    have := hslice.2; dsimp only at this
    rw [hH1_s.2.2, hHm1_s.2.2] at this
    linear_combination this
  rw [hW_eq]
  constructor
  · rw [Polynomial.coeff_sub, poly_coeff_mul_0, poly_coeff_mul_0,
      hdH_c0, hH_c0, mul_zero, zero_mul, sub_self]
  · rw [Polynomial.coeff_sub, poly_coeff_mul_1, poly_coeff_mul_1,
      hA0, hdH_c0, hH_c0, hH_c1]
    linear_combination α * hdH_c1

/-! ### 3. Explicit `3 × 3` `q5Val` Jacobian Determinant Nonvanishing for `i ∈ {0, 1, 3, 4}` -/

private theorem q5Val_0 (p q : K) (u : Fin 5 → K) :
    q5Val p q u 0 = p * ((u 1 - u 2) * (u 3 - u 4)) + q * ((u 1 - u 3) * (u 2 - u 4)) := rfl
private theorem q5Val_1 (p q : K) (u : Fin 5 → K) :
    q5Val p q u 1 = p * ((u 0 - u 2) * (u 3 - u 4)) + q * ((u 0 - u 3) * (u 2 - u 4)) := rfl
private theorem q5Val_2 (p q : K) (u : Fin 5 → K) :
    q5Val p q u 2 = p * ((u 0 - u 1) * (u 3 - u 4)) + q * ((u 0 - u 3) * (u 1 - u 4)) := rfl
private theorem q5Val_3 (p q : K) (u : Fin 5 → K) :
    q5Val p q u 3 = p * ((u 0 - u 1) * (u 2 - u 4)) + q * ((u 0 - u 2) * (u 1 - u 4)) := rfl
private theorem q5Val_4 (p q : K) (u : Fin 5 → K) :
    q5Val p q u 4 = p * ((u 0 - u 1) * (u 2 - u 3)) + q * ((u 0 - u 2) * (u 1 - u 3)) := rfl

open Classical in
/-- Explicit partner `l ≠ i` for each `i ∈ {0, 1, 3, 4}` guaranteeing a nonzero `3 × 3` Jacobian
of `q5Val` at `(1, 1, 1)` for ALL `(pA, qA) ≠ (0, 0)`. -/
def chooseL (i : Fin 5) (qA : K) : Fin 5 :=
  if qA ≠ 0 then
    if i = 0 then 1 else if i = 1 then 0 else if i = 3 then 4 else 3
  else
    if i = 0 then 4 else if i = 1 then 3 else 0

theorem chooseL_ne {i : Fin 5} (hi : i ≠ 2) (qA : K) : chooseL i qA ≠ i := by
  unfold chooseL
  split_ifs <;> fin_cases i <;> simp_all

/-- The unique `Fin 4` index `i'` with `l.succAbove i' = i` when `l ≠ i`. -/
def partnerIdx (i l : Fin 5) (_h : l ≠ i) : Fin 4 :=
  if hlt : i.val < l.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩

theorem succAbove_partnerIdx (i l : Fin 5) (h : l ≠ i) :
    l.succAbove (partnerIdx i l h) = i := by
  unfold partnerIdx
  by_cases hlt : i.val < l.val
  · simp only [hlt, ↓reduceDIte, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, ↓reduceIte]
    ext; simp
  · simp only [hlt, ↓reduceDIte, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    have hge : l.val < i.val := by
      have : l.val ≠ i.val := fun heq ↦ h (Fin.ext heq)
      omega
    have hnot : ¬ (i.val - 1 < l.val) := by omega
    simp only [hnot, ↓reduceIte]
    ext; simp; omega

/-- Ordered enumeration of the 3 indices `S := Fin 5 \ {i, l}` as `Fin 3 → Fin 5`. -/
def remain3 (i l : Fin 5) (h : l ≠ i) : Fin 3 → Fin 5 :=
  fun a ↦ l.succAbove ((partnerIdx i l h).succAbove a)

theorem remain3_ne_i (i l : Fin 5) (h : l ≠ i) (a : Fin 3) : remain3 i l h a ≠ i := by
  intro heq
  have h1 : l.succAbove ((partnerIdx i l h).succAbove a) = l.succAbove (partnerIdx i l h) :=
    heq.trans (succAbove_partnerIdx i l h).symm
  exact (partnerIdx i l h).succAbove_ne a (Fin.succAbove_right_injective h1)

theorem remain3_ne_l (i l : Fin 5) (h : l ≠ i) (a : Fin 3) : remain3 i l h a ≠ l :=
  Fin.succAbove_ne l _

/-- **Exact `3 × 3` determinant nonvanishing at `(1, 1, 1)` for all 8 pairs `(i, chooseL i qA)`:**
for every `i ≠ 2` and `(pA, qA) ≠ (0, 0)`, with `l := chooseL i qA` and `v k := if k = i ∨ k = l then 0 else 1`,
the `3 × 3` matrix `M a b := q5Val pA qA (update v (remain3 b) 0) (remain3 a) - q5Val pA qA (update v (remain3 b) 2) (remain3 a)`
has `M.det = -16 * qA³` (if `qA ≠ 0`) or `16 * pA³` (if `qA = 0`), hence `M.det ≠ 0`! -/
theorem det3_q5_ne_zero [CharZero K] {i : Fin 5} (hi : i ≠ 2) {pA qA : K} (hpq : pA ≠ 0 ∨ qA ≠ 0) :
    let l := chooseL i qA
    let hne : l ≠ i := chooseL_ne hi qA
    let S := remain3 i l hne
    let v : Fin 5 → K := fun k ↦ if k = i ∨ k = l then 0 else 1
    (Matrix.of fun a b : Fin 3 ↦
      q5Val pA qA (update v (S b) 0) (S a) - q5Val pA qA (update v (S b) 2) (S a)).det ≠ 0 := by
  intro l hne S v
  -- Helper: compute the 3x3 determinant for any concrete pair `(i, l)`!
  have hcore (i₀ l₀ : Fin 5) (hS0 hS1 hS2 : Fin 5)
      (hi0 : i = i₀) (hl0 : l = l₀) (h0 : S 0 = hS0) (h1 : S 1 = hS1) (h2 : S 2 = hS2) :
      (Matrix.of fun a b : Fin 3 ↦
        q5Val pA qA (update v (S b) 0) (S a) - q5Val pA qA (update v (S b) 2) (S a)).det =
        let v₀ : Fin 5 → K := fun k ↦ if k = i₀ ∨ k = l₀ then 0 else 1
        let f (a b : Fin 5) : K := q5Val pA qA (update v₀ b 0) a - q5Val pA qA (update v₀ b 2) a
        f hS0 hS0 * f hS1 hS1 * f hS2 hS2 - f hS0 hS0 * f hS1 hS2 * f hS2 hS1 -
          f hS0 hS1 * f hS1 hS0 * f hS2 hS2 + f hS0 hS1 * f hS1 hS2 * f hS2 hS0 +
          f hS0 hS2 * f hS1 hS0 * f hS2 hS1 - f hS0 hS2 * f hS1 hS1 * f hS2 hS0 := by
    have hv_eq : v = fun k ↦ if k = i₀ ∨ k = l₀ then 0 else 1 := by
      funext k; simp [v, hi0, hl0]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, h0, h1, h2, hv_eq]
  by_cases hq : qA ≠ 0
  · have hcases : (i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 0) ∨ (i = 3 ∧ l = 4) ∨ (i = 4 ∧ l = 3) := by
      dsimp only [l, chooseL]
      split_ifs <;> fin_cases i <;> first | exact absurd rfl hi | simp_all
    have h16 : -(16 : K) * qA ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hq)
    rcases hcases with ⟨hi0, hl0⟩ | ⟨hi0, hl0⟩ | ⟨hi0, hl0⟩ | ⟨hi0, hl0⟩
    · have hS0 : S 0 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 3 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 4 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 0 1 2 3 4 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [q5Val_2, q5Val_3, q5Val_4, update_apply]
      norm_num; ring
    · have hS0 : S 0 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 3 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 4 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 1 0 2 3 4 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [q5Val_2, q5Val_3, q5Val_4, update_apply]
      norm_num; ring
    · have hS0 : S 0 = 0 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 1 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 3 4 0 1 2 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [q5Val_0, q5Val_1, q5Val_2, update_apply]
      norm_num; ring
    · have hS0 : S 0 = 0 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 1 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 4 3 0 1 2 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [q5Val_0, q5Val_1, q5Val_2, update_apply]
      norm_num; ring
  · push Not at hq
    have hp : pA ≠ 0 := hpq.resolve_right (by simp [hq])
    have hcases : (i = 0 ∧ l = 4) ∨ (i = 1 ∧ l = 3) ∨ (i = 3 ∧ l = 0) ∨ (i = 4 ∧ l = 0) := by
      dsimp only [l, chooseL]
      split_ifs <;> fin_cases i <;> first | exact absurd rfl hi | simp_all
    have h16 : (16 : K) * pA ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)
    rcases hcases with ⟨hi0, hl0⟩ | ⟨hi0, hl0⟩ | ⟨hi0, hl0⟩ | ⟨hi0, hl0⟩
    · have hS0 : S 0 = 1 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 3 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 0 4 1 2 3 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [hq, q5Val_1, q5Val_2, q5Val_3, update_apply]
      norm_num; ring
    · have hS0 : S 0 = 0 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 4 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 1 3 0 2 4 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [hq, q5Val_0, q5Val_2, q5Val_4, update_apply]
      norm_num; ring
    · have hS0 : S 0 = 1 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 4 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 3 0 1 2 4 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [hq, q5Val_1, q5Val_2, q5Val_4, update_apply]
      norm_num; ring
    · have hS0 : S 0 = 1 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS1 : S 1 = 2 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      have hS2 : S 2 = 3 := by dsimp only [S, remain3, partnerIdx]; simp [hi0, hl0]; try decide
      rw [hcore 4 0 1 2 3 hi0 hl0 hS0 hS1 hS2]
      intro h0; apply h16; rw [← h0]
      simp only [hq, q5Val_1, q5Val_2, q5Val_3, update_apply]
      norm_num; ring

/-! ### 4. Constant `c₀ = φ_R(r₃)` from `wronskian0 R = 0`, `wronskian2 R = 0`, and `TopPropAt R` -/

private theorem poly_wronskian_zero_of_root [CharZero K] {qα r : Polynomial K} {z₀ : K}
    (hα0 : qα.eval z₀ ≠ 0) (hr0 : r.eval z₀ = 0)
    (hwr : qα * r.derivative = r * qα.derivative) : r = 0 := by
  by_contra hne
  obtain ⟨s, hrs, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hne z₀
  set m : ℕ := r.rootMultiplicity z₀
  have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hne).mpr hr0
  have hs_ne : s.eval z₀ ≠ 0 := fun hs0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr hs0)
  have hpow : (Polynomial.X - Polynomial.C z₀) ^ m =
      (Polynomial.X - Polynomial.C z₀) ^ (m - 1) * (Polynomial.X - Polynomial.C z₀) := by
    rw [← pow_succ, Nat.sub_add_cancel hm_pos]
  have hderiv : r.derivative = (Polynomial.X - Polynomial.C z₀) ^ (m - 1) *
      (Polynomial.C (m : K) * s + (Polynomial.X - Polynomial.C z₀) * s.derivative) := by
    rw [hrs, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one]
    rw [hpow]
    ring
  have hfac : (Polynomial.X - Polynomial.C z₀) ^ (m - 1) *
      (qα * (Polynomial.C (m : K) * s + (Polynomial.X - Polynomial.C z₀) * s.derivative)) =
      (Polynomial.X - Polynomial.C z₀) ^ (m - 1) *
      ((Polynomial.X - Polynomial.C z₀) * s * qα.derivative) := by
    have h1 := hwr
    rw [hderiv] at h1
    conv_rhs at h1 => rw [hrs, hpow]
    linear_combination h1
  have hpow_ne : (Polynomial.X - Polynomial.C z₀) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z₀)
  have hcancel := mul_left_cancel₀ hpow_ne hfac
  have hev := congrArg (Polynomial.eval z₀) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  exact mul_ne_zero hα0 (mul_ne_zero hm_ne hs_ne) hev

private theorem derivative_eval₂_coord0 (F : MvPolynomial (Fin 3) K) (b c : K) :
    (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C b, Polynomial.C c] F).derivative =
      eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C b, Polynomial.C c] (pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.derivative_mul, ih, pderiv_mul, pderiv_X, map_add]
    fin_cases i <;> simp

private theorem derivative_eval₂_coord2 (F : MvPolynomial (Fin 3) K) (a b : K) :
    (eval₂Hom Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.X] F).derivative =
      eval₂Hom Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.X] (pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.derivative_mul, ih, pderiv_mul, pderiv_X, map_add]
    fin_cases i <;> simp

private theorem eval_poly_coord0 (F : MvPolynomial (Fin 3) K) (a b c : K) :
    (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C b, Polynomial.C c] F).eval a =
      eval ![a, b, c] F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.eval_mul, ih, map_mul, eval_X, coe_eval₂Hom, eval₂_X]
    fin_cases i <;> simp

private theorem eval_poly_coord2 (F : MvPolynomial (Fin 3) K) (a b c : K) :
    (eval₂Hom Polynomial.C ![Polynomial.C a, Polynomial.C b, Polynomial.X] F).eval c =
      eval ![a, b, c] F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.eval_mul, ih, map_mul, eval_X, coe_eval₂Hom, eval₂_X]
    fin_cases i <;> simp

/-- From `wronskian0 R = 0` and `wronskian2 R = 0`, for any fixed `r₃` with
`eval ![a₀, r₃, t₀] (allDegAlpha R) ≠ 0`, the ratio `c₀ := -β_R(a₀, r₃, t₀) / α_R(a₀, r₃, t₀)`
depends ONLY on `r₃`: `β_R(a, r₃, t) + c₀ * α_R(a, r₃, t) = 0` for ALL `(a, t) : K × K`! -/
theorem beta_add_const_mul_alpha_eq_zero_of_w0_w2 [CharZero K] {R : MvPolynomial (Vertex 4) K}
    (hW0 : wronskian0 R = 0) (hW2 : wronskian2 R = 0) {a₀ r₃ t₀ : K}
    (hα₀ : eval ![a₀, r₃, t₀] (allDegAlpha R) ≠ 0) :
    let c₀ := -eval ![a₀, r₃, t₀] (allDegBeta R) / eval ![a₀, r₃, t₀] (allDegAlpha R)
    ∀ a t : K, eval ![a, r₃, t] (allDegBeta R) + c₀ * eval ![a, r₃, t] (allDegAlpha R) = 0 := by
  classical
  intro c₀
  -- Step 1: fix `a = a₀`, vary `t` via `wronskian2 R = 0`!
  have hstep1 : ∀ t : K, eval ![a₀, r₃, t] (allDegBeta R) + c₀ * eval ![a₀, r₃, t] (allDegAlpha R) = 0 := by
    let φ2 := eval₂Hom Polynomial.C ![Polynomial.C a₀, Polynomial.C r₃, Polynomial.X]
    set qα := φ2 (allDegAlpha R)
    set r := φ2 (allDegBeta R) + Polynomial.C c₀ * qα
    have hr0 : r.eval t₀ = 0 := by
      simp only [r, qα, φ2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        eval_poly_coord2, c₀]
      field_simp [hα₀]; ring
    have hα_t0 : qα.eval t₀ ≠ 0 := by rwa [eval_poly_coord2]
    have hwr : qα * r.derivative = r * qα.derivative := by
      have h0 := congrArg φ2 hW2
      unfold wronskian2 at h0
      simp only [map_sub, map_mul, map_zero] at h0
      rw [← derivative_eval₂_coord2 (allDegBeta R) a₀ r₃,
        ← derivative_eval₂_coord2 (allDegAlpha R) a₀ r₃] at h0
      have hdr : r.derivative = (φ2 (allDegBeta R)).derivative + Polynomial.C c₀ * qα.derivative := by
        simp [r]
      rw [hdr]; dsimp only [r, qα]
      linear_combination h0
    have hr_zero := poly_wronskian_zero_of_root hα_t0 hr0 hwr
    intro t
    have h := congrArg (Polynomial.eval t) hr_zero
    rw [Polynomial.eval_zero] at h
    dsimp only [r, qα, φ2] at h
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_poly_coord2, eval_poly_coord2] at h
    exact h
  -- Step 2: for every `t` with `eval ![a₀, r₃, t] (allDegAlpha R) ≠ 0`, vary `a` via `wronskian0 R = 0`!
  have hstep2 : ∀ t : K, eval ![a₀, r₃, t] (allDegAlpha R) ≠ 0 →
      ∀ a : K, eval ![a, r₃, t] (allDegBeta R) + c₀ * eval ![a, r₃, t] (allDegAlpha R) = 0 := by
    intro t hαt
    let φ0 := eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C r₃, Polynomial.C t]
    set qα := φ0 (allDegAlpha R)
    set r := φ0 (allDegBeta R) + Polynomial.C c₀ * qα
    have hr0 : r.eval a₀ = 0 := by
      simp only [r, qα, φ0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        eval_poly_coord0]
      exact hstep1 t
    have hα_a0 : qα.eval a₀ ≠ 0 := by rwa [eval_poly_coord0]
    have hwr : qα * r.derivative = r * qα.derivative := by
      have h0 := congrArg φ0 hW0
      unfold wronskian0 at h0
      simp only [map_sub, map_mul, map_zero] at h0
      rw [← derivative_eval₂_coord0 (allDegBeta R) r₃ t,
        ← derivative_eval₂_coord0 (allDegAlpha R) r₃ t] at h0
      have hdr : r.derivative = (φ0 (allDegBeta R)).derivative + Polynomial.C c₀ * qα.derivative := by
        simp [r]
      rw [hdr]; dsimp only [r, qα]
      linear_combination h0
    have hr_zero := poly_wronskian_zero_of_root hα_a0 hr0 hwr
    intro a
    have h := congrArg (Polynomial.eval a) hr_zero
    rw [Polynomial.eval_zero] at h
    dsimp only [r, qα, φ0] at h
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_poly_coord0, eval_poly_coord0] at h
    exact h
  -- Step 3: extend from cofinite `t` (`eval ![a₀, r₃, t] (allDegAlpha R) ≠ 0`) to ALL `t : K`!
  intro a t
  let qα0 : Polynomial K := eval₂Hom Polynomial.C ![Polynomial.C a₀, Polynomial.C r₃, Polynomial.X] (allDegAlpha R)
  have hqα0_ne : qα0 ≠ 0 := by
    intro h0; have h := congrArg (Polynomial.eval t₀) h0
    rw [Polynomial.eval_zero, eval_poly_coord2] at h; exact hα₀ h
  let pa : Polynomial K :=
    eval₂Hom Polynomial.C ![Polynomial.C a, Polynomial.C r₃, Polynomial.X] (allDegBeta R) +
      Polynomial.C c₀ * eval₂Hom Polynomial.C ![Polynomial.C a, Polynomial.C r₃, Polynomial.X] (allDegAlpha R)
  have hpa0 : pa = 0 := by
    by_contra hne
    have hsub : Set.univ \ (qα0.roots.toFinset : Set K) ⊆ (pa.roots.toFinset : Set K) := by
      rintro z ⟨_, hz⟩
      have hαz : eval ![a₀, r₃, z] (allDegAlpha R) ≠ 0 := by
        intro h0
        apply hz
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hqα0_ne).mpr (by rw [Polynomial.IsRoot, eval_poly_coord2]; exact h0)))
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hne).mpr (by
          rw [Polynomial.IsRoot]; dsimp only [pa]
          rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_poly_coord2, eval_poly_coord2]
          exact hstep2 z hαz a)))
    exact (Set.Infinite.sdiff Set.infinite_univ (Finset.finite_toSet _))
      ((Finset.finite_toSet _).subset hsub)
  have h := congrArg (Polynomial.eval t) hpa0
  rw [Polynomial.eval_zero] at h
  dsimp only [pa] at h
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_poly_coord2, eval_poly_coord2] at h
  exact h

/-- **Exact `topB R r₁ r₂ r₃ + C c₀ * topA R r₁ r₂ r₃ = 0` for ALL `(r₁, r₂) : K × K`:**
from `wronskian0 R = 0`, `wronskian2 R = 0`, `allDegDisc R = 0`, and `∀ a b c, TopPropAt R a b c`,
with `c₀ = φ_R(r₃)` depending ONLY on `r₃`! -/
theorem topB_add_C_mul_topA_eq_zero_of_w0_w2_topPropAt [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hΔR : allDegDisc R = 0) (hW0R : wronskian0 R = 0) (hW2R : wronskian2 R = 0)
    (hTopR : ∀ a b c : K, TopPropAt R a b c)
    {a₀ r₃ t₀ : K} (hα₀ : eval ![a₀, r₃, t₀] (allDegAlpha R) ≠ 0) :
    let c₀ := -eval ![a₀, r₃, t₀] (allDegBeta R) / eval ![a₀, r₃, t₀] (allDegAlpha R)
    ∀ r₁ r₂ : K, topB R r₁ r₂ r₃ + C c₀ * topA R r₁ r₂ r₃ = 0 := by
  intro c₀
  have hβα := beta_add_const_mul_alpha_eq_zero_of_w0_w2 hW0R hW2R hα₀
  have hdiag (r₁ r₂ t : K) :
      eval ![r₁, r₂, r₃, t] (allDegB R) + c₀ * eval ![r₁, r₂, r₃, t] (allDegA R) = 0 := by
    have hmid : midTriple ![r₁, r₂, r₃, t] = ![r₂, r₃, t] := by funext j; fin_cases j <;> rfl
    have hΔev := congrArg (eval ![r₂, r₃, t]) hΔR
    unfold allDegDisc at hΔev
    simp only [map_sub, map_mul, map_zero] at hΔev
    have hAev : eval ![r₁, r₂, r₃, t] (allDegA R) =
        r₁ * eval ![r₂, r₃, t] (allDegAlpha R) + eval ![r₂, r₃, t] (allDegGamma R) := by
      rw [eval_allDegA_eq R ![r₁, r₂, r₃, t], hmid]; simp [Matrix.cons_val_zero]; ring
    have hBev : eval ![r₁, r₂, r₃, t] (allDegB R) =
        r₁ * eval ![r₂, r₃, t] (allDegBeta R) + eval ![r₂, r₃, t] (allDegDelta R) := by
      have h1 : eval ![r₁, r₂, r₃, t] (allDegB R) =
          eval ![r₂, r₃, t] (allDegBeta R) * r₁ + eval ![r₂, r₃, t] (allDegDelta R) := by
        unfold allDegB
        simp only [map_add, map_mul, eval_X, eval_rename, Matrix.cons_val_zero]
        have hcomp : ((![r₁, r₂, r₃, t] : Fin 4 → K) ∘ Fin.succ) = ![r₂, r₃, t] := by
          funext j; fin_cases j <;> rfl
        rw [hcomp]
      linear_combination h1
    by_cases hα : eval ![r₂, r₃, t] (allDegAlpha R) ≠ 0
    · have h1 := hβα r₂ t
      have h2 : eval ![r₂, r₃, t] (allDegAlpha R) *
          (eval ![r₂, r₃, t] (allDegDelta R) + c₀ * eval ![r₂, r₃, t] (allDegGamma R)) = 0 := by
        linear_combination hΔev + eval ![r₂, r₃, t] (allDegGamma R) * h1
      have h3 : eval ![r₂, r₃, t] (allDegDelta R) + c₀ * eval ![r₂, r₃, t] (allDegGamma R) = 0 :=
        (mul_eq_zero.mp h2).resolve_left hα
      rw [hAev, hBev]
      linear_combination r₁ * h1 + h3
    · -- Extend by polynomial density in `(r₂, t)` since `α_R(a₀, r₃, t₀) ≠ 0`!
      push Not at hα
      -- Fix `r₁`, view `eval ![r₁, r₂, r₃, t] (allDegB R + C c₀ * allDegA R)` as a 2-var poly in `(r₂, t)`!
      let P2 : MvPolynomial (Fin 2) K :=
        eval₂Hom C ![C r₁, X 0, C r₃, X 1] (allDegB R + C c₀ * allDegA R)
      let A2 : MvPolynomial (Fin 2) K :=
        eval₂Hom C ![X 0, C r₃, X 1] (allDegAlpha R)
      have hA2_ne : A2 ≠ 0 := by
        intro h0
        have hev := congrArg (eval ![a₀, t₀]) h0
        dsimp only [A2] at hev
        rw [map_zero, coe_eval₂Hom, eval_eval₂] at hev
        have hc : (eval ![a₀, t₀]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
          ext x; simp
        rw [hc] at hev
        have hf : (fun i : Fin 3 ↦ eval ![a₀, t₀] (![X 0, C r₃, X 1] i)) = ![a₀, r₃, t₀] := by
          funext j; fin_cases j <;> simp
        rw [hf] at hev; exact hα₀ hev
      have hmul0 : A2 * P2 = 0 := by
        refine MvPolynomial.funext fun u ↦ ?_
        rw [map_zero, map_mul]
        by_cases hu : eval u A2 = 0
        · rw [hu, zero_mul]
        · have hαu : eval ![u 0, r₃, u 1] (allDegAlpha R) ≠ 0 := by
            intro h0; apply hu
            dsimp only [A2]
            rw [coe_eval₂Hom, eval_eval₂]
            have hc : (eval u).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
              ext x; simp
            rw [hc]
            have hf : (fun i : Fin 3 ↦ eval u (![X 0, C r₃, X 1] i)) = ![u 0, r₃, u 1] := by
              funext j; fin_cases j <;> simp
            rw [hf]; exact h0
          have h1 := hβα (u 0) (u 1)
          have hΔu := congrArg (eval ![u 0, r₃, u 1]) hΔR
          unfold allDegDisc at hΔu; simp only [map_sub, map_mul, map_zero] at hΔu
          have h2 : eval ![u 0, r₃, u 1] (allDegAlpha R) *
              (eval ![u 0, r₃, u 1] (allDegDelta R) + c₀ * eval ![u 0, r₃, u 1] (allDegGamma R)) = 0 := by
            linear_combination hΔu + eval ![u 0, r₃, u 1] (allDegGamma R) * h1
          have h3 : eval ![u 0, r₃, u 1] (allDegDelta R) + c₀ * eval ![u 0, r₃, u 1] (allDegGamma R) = 0 :=
            (mul_eq_zero.mp h2).resolve_left hαu
          have hPu : eval u P2 = 0 := by
            dsimp only [P2]
            rw [coe_eval₂Hom, eval_eval₂]
            have hc : (eval u).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
              ext x; simp
            rw [hc]
            have hf : (fun i : Fin 4 ↦ eval u (![C r₁, X 0, C r₃, X 1] i)) = ![r₁, u 0, r₃, u 1] := by
              funext j; fin_cases j <;> simp
            rw [hf]
            change eval ![r₁, u 0, r₃, u 1] (allDegB R + C c₀ * allDegA R) = 0
            rw [map_add, map_mul, eval_C]
            have hmid' : midTriple ![r₁, u 0, r₃, u 1] = ![u 0, r₃, u 1] := by
              funext j; fin_cases j <;> rfl
            have hAu : eval ![r₁, u 0, r₃, u 1] (allDegA R) =
                r₁ * eval ![u 0, r₃, u 1] (allDegAlpha R) + eval ![u 0, r₃, u 1] (allDegGamma R) := by
              rw [eval_allDegA_eq R ![r₁, u 0, r₃, u 1], hmid']; simp [Matrix.cons_val_zero]; ring
            have hBu : eval ![r₁, u 0, r₃, u 1] (allDegB R) =
                eval ![u 0, r₃, u 1] (allDegBeta R) * r₁ + eval ![u 0, r₃, u 1] (allDegDelta R) := by
              unfold allDegB
              simp only [map_add, map_mul, eval_X, eval_rename, Matrix.cons_val_zero]
              have hcomp : ((![r₁, u 0, r₃, u 1] : Fin 4 → K) ∘ Fin.succ) = ![u 0, r₃, u 1] := by
                funext j; fin_cases j <;> rfl
              rw [hcomp]
            rw [hAu, hBu]; linear_combination r₁ * h1 + h3
          rw [hPu, mul_zero]
      have hP2_0 : P2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hA2_ne
      have hev := congrArg (eval ![r₂, t]) hP2_0
      dsimp only [P2] at hev
      rw [map_zero, coe_eval₂Hom, eval_eval₂] at hev
      have hc : (eval ![r₂, t]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
        ext x; simp
      rw [hc] at hev
      have hf : (fun i : Fin 4 ↦ eval ![r₂, t] (![C r₁, X 0, C r₃, X 1] i)) = ![r₁, r₂, r₃, t] := by
        funext j; fin_cases j <;> simp
      rw [hf] at hev
      change eval ![r₁, r₂, r₃, t] (allDegB R + C c₀ * allDegA R) = 0 at hev
      simpa only [map_add, map_mul, eval_C] using hev
  -- Now use `hTopR` on `(r₁, r₂, r₃)` for generic `(r₁, r₂)` and extend to ALL `(r₁, r₂)`!
  have hev_topA_diag (r₁ r₂ t : K) :
      eval (fun _ ↦ t) (topA R r₁ r₂ r₃) = eval ![r₁, r₂, r₃, t] (allDegA R) :=
    (eval_diag_topA_topB_eq_allDeg hMAR r₁ r₂ r₃ t).1
  have hev_topB_diag (r₁ r₂ t : K) :
      eval (fun _ ↦ t) (topB R r₁ r₂ r₃) = eval ![r₁, r₂, r₃, t] (allDegB R) :=
    (eval_diag_topA_topB_eq_allDeg hMAR r₁ r₂ r₃ t).2
  intro r₁ r₂
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero, map_add, map_mul, eval_C]
  -- View `eval y (topB R r₁ r₂ r₃ + C c₀ * topA R r₁ r₂ r₃)` as a 2-var poly in `(r₁, r₂)`!
  let T2 : MvPolynomial (Fin 2) K :=
    eval₂Hom C (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then X 0
      else if Cube.weight v = 1 then X 1
      else if Cube.weight v = 2 then C r₃
      else if Cube.weight v = 3 then C (y (lagW3Idx v))
      else 0) (killVarBT top4V R + C c₀ * pderiv top4V R)
  have hT2_ev (a b : K) : eval ![a, b] T2 = eval y (topB R a b r₃) + c₀ * eval y (topA R a b r₃) := by
    dsimp only [T2]
    rw [coe_eval₂Hom, eval_eval₂]
    have hc : (eval ![a, b]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
      ext x; simp
    rw [hc]
    have hf : (fun v : Vertex 4 ↦ eval ![a, b] (
        if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 2) K)
        else if Cube.weight v = 1 then X 1
        else if Cube.weight v = 2 then C r₃
        else if Cube.weight v = 3 then C (y (lagW3Idx v))
        else 0)) = topProfile a b r₃ y 0 := by
      funext v
      have hle := Cube.CountingCompletion.weight_le v
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [topProfile, h]
    rw [hf]
    change eval (topProfile a b r₃ y 0) (killVarBT top4V R + C c₀ * pderiv top4V R) = _
    have htop0 : update (topProfile a b r₃ y 0) top4V 0 = topProfile a b r₃ y 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
      · rw [update_of_ne hv]
    rw [map_add, map_mul, eval_C, eval_killVarBT, htop0, ← eval_topA, ← eval_topB]
  let A_t0 : MvPolynomial (Fin 2) K := eval₂Hom C ![X 0, X 1, C r₃, C t₀] (allDegA R)
  have hAt0_ev (a b : K) : eval ![a, b] A_t0 = eval ![a, b, r₃, t₀] (allDegA R) := by
    dsimp only [A_t0]; rw [coe_eval₂Hom, eval_eval₂]
    have hc : (eval ![a, b]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
      ext x; simp
    rw [hc]
    have hf : (fun j : Fin 4 ↦ eval ![a, b] (![X 0, X 1, C r₃, C t₀] j)) = ![a, b, r₃, t₀] := by
      funext j; fin_cases j <;> simp
    rw [hf]; rfl
  have hAt0_ne : A_t0 ≠ 0 := by
    intro h0
    set g := eval ![a₀, r₃, t₀] (allDegGamma R)
    set a := eval ![a₀, r₃, t₀] (allDegAlpha R)
    have hev := congrArg (eval ![(-g / a) + 1, a₀]) h0
    rw [map_zero, hAt0_ev, eval_allDegA_eq R] at hev
    have hmid : midTriple ![(-g / a) + 1, a₀, r₃, t₀] = ![a₀, r₃, t₀] := by
      funext j; fin_cases j <;> rfl
    rw [hmid] at hev
    simp only [Matrix.cons_val_zero] at hev
    have hcalc : a * (-g / a + 1) + g = a := by
      rw [mul_add, mul_div_cancel₀ _ hα₀]; ring
    exact hα₀ (by linear_combination hev - hcalc)
  have hprod0 : A_t0 * T2 = 0 := by
    refine MvPolynomial.funext fun u ↦ ?_
    rw [map_zero, map_mul]
    have hu_eq : u = ![u 0, u 1] := by funext j; fin_cases j <;> rfl
    rw [hu_eq, hAt0_ev, hT2_ev]
    have hprop := hTopR (u 0) (u 1) r₃ y (fun _ ↦ t₀)
    rw [hev_topA_diag, hev_topB_diag] at hprop
    have hd := hdiag (u 0) (u 1) t₀
    linear_combination hprop + eval y (topA R (u 0) (u 1) r₃) * hd
  have hT2_0 : T2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hAt0_ne
  have := congrArg (eval ![r₁, r₂]) hT2_0
  rwa [map_zero, hT2_ev] at this

/-! ### 5. The 15-Free-Variable `B_i(r₁, r₂, r₃)` Collapse for a Single Pair `(i, l)` -/

/-- The 15 free initial vertices on `B_i`: those with coordinate `i` equal to `false`. -/
abbrev FreeVert (i : Fin 5) := {M : InitialVertex 4 // M.1 i = false}

/-- Layered values on the 11 fixed initial vertices of `B_i(r₁, r₂, r₃)` (which all have `M.1 i = true`,
hence weight `1`, `2`, or `3`). -/
def layBi (r₁ r₂ r₃ : K) (M : InitialVertex 4) : K :=
  if Cube.weight M.1 = 1 then r₁ else if Cube.weight M.1 = 2 then r₂ else r₃

/-- Restriction ring homomorphism `MvPolynomial (InitialVertex 4) K →+* MvPolynomial (FreeVert i) K`
fixing every initial vertex with `M.1 i = true` to `layBi r₁ r₂ r₃ M`. -/
def restBi (i : Fin 5) (r₁ r₂ r₃ : K) :
    MvPolynomial (InitialVertex 4) K →+* MvPolynomial (FreeVert i) K :=
  eval₂Hom C fun M : InitialVertex 4 ↦
    if h : M.1 i = false then X ⟨M, h⟩ else C (layBi r₁ r₂ r₃ M)

/-- Extend a point `b : FreeVert i → K` to an `InitialData 4 K` inside `B_i(r₁, r₂, r₃)`. -/
def extendBi (i : Fin 5) (r₁ r₂ r₃ : K) (b : FreeVert i → K) : InitialData 4 K :=
  fun M ↦ if h : M.1 i = false then b ⟨M, h⟩ else layBi r₁ r₂ r₃ M

theorem eval_restBi (i : Fin 5) (r₁ r₂ r₃ : K) (b : FreeVert i → K)
    (P : MvPolynomial (InitialVertex 4) K) :
    eval b (restBi i r₁ r₂ r₃ P) = eval (extendBi i r₁ r₂ r₃ b) P := by
  unfold restBi
  rw [coe_eval₂Hom, eval_eval₂]
  have hc : (eval b).comp (C : K →+* MvPolynomial (FreeVert i) K) = RingHom.id K := by
    ext x; simp
  rw [hc]
  refine congrArg (fun g ↦ eval₂ (RingHom.id K) g P) (funext fun M ↦ ?_)
  unfold extendBi
  by_cases h : M.1 i = false <;> simp [h]

/-- The multiaffine polynomial `topAt c P := killVarBT top4V P + C c * pderiv top4V P` (independent
of `top4V`), evaluating to `eval (update w top4V c) P`. -/
def topAtPoly (c : K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  killVarBT top4V P + C c * pderiv top4V P

theorem isMultiAffine_topAtPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (c : K) :
    IsMultiAffine (topAtPoly c P) := by
  intro v
  unfold topAtPoly
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v P).trans (hMA v)) ?_)
  exact (degreeOf_C_mul_le _ _ _).trans ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v))

theorem degreeOf_top4V_topAtPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (c : K) :
    (topAtPoly c P).degreeOf top4V = 0 := by
  unfold topAtPoly
  have h1 : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have h2 : (C c * pderiv top4V P).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans
      (le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le top4V _ _).trans (max_le (le_of_eq h1) (le_of_eq h2)))

theorem eval_topAtPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (c : K)
    (w : Vertex 4 → K) :
    eval w (topAtPoly c P) = eval (update w top4V c) P := by
  unfold topAtPoly
  rw [map_add, map_mul, eval_C, eval_killVarBT]
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) w c
  linear_combination -h1

/-- Explicit list of the 7 free weight `≤ 2` vertices of `Vertex 4` for a fixed index `i' : Fin 4`:
those with `wt u ≤ 2` AND `u ≠ singV i'` AND `¬ (wt u = 2 ∧ u i' = true)` (equivalently,
`wt u ≤ 2 ∧ u i' = false`!). -/
def freeWtLe2 (i' : Fin 4) : Fin 7 → Vertex 4 :=
  fun k ↦
    match k with
    | 0 => bot4V
    | 1 => singV (i'.succAbove 0)
    | 2 => singV (i'.succAbove 1)
    | 3 => singV (i'.succAbove 2)
    | 4 => fun j ↦ j = i'.succAbove 0 ∨ j = i'.succAbove 1
    | 5 => fun j ↦ j = i'.succAbove 0 ∨ j = i'.succAbove 2
    | 6 => fun j ↦ j = i'.succAbove 1 ∨ j = i'.succAbove 2

private theorem freeWtLe2_wt_le2 (i' : Fin 4) (k : Fin 7) :
    Cube.weight (freeWtLe2 i' k) ≤ 2 := by
  revert i' k; decide

private theorem freeWtLe2_coord_false (i' : Fin 4) (k : Fin 7) :
    freeWtLe2 i' k i' = false := by
  revert i' k; decide

private theorem freeWtLe2_injective (i' : Fin 4) : Function.Injective (freeWtLe2 i') := by
  revert i'; decide

private theorem freeWtLe2_surj (i' : Fin 4) (u : Vertex 4)
    (hw : Cube.weight u ≤ 2) (hf : u i' = false) :
    ∃ k : Fin 7, freeWtLe2 i' k = u := by
  revert i' u hw hf; decide

/-- The 11 free vertices of `Vertex 4` on upper face `l` inside `B_i`:
indices `0..6` are the 7 `wt ≤ 2` vertices with `u i' = false`;
indices `7..10` are the 4 weight-3 vertices `lagW3 0..3`. -/
def freeVert11 (i' : Fin 4) : Fin 11 → Vertex 4 :=
  fun k ↦
    if h : k.val < 7 then freeWtLe2 i' ⟨k.val, h⟩
    else lagW3 ⟨k.val - 7, by omega⟩

private theorem freeVert11_injective (i' : Fin 4) : Function.Injective (freeVert11 i') := by
  revert i'; decide

/-- Partial inverse of `freeVert11 i'` returning `some k` for the 11 free vertices and `none` for
`top4V` and the 4 fixed vertices (`wt ≤ 2 ∧ u i' = true`). -/
def freeVert11Idx (i' : Fin 4) (u : Vertex 4) : Option (Fin 11) :=
  (List.finRange 11).find? (fun k ↦ decide (freeVert11 i' k = u))

private theorem freeVert11Idx_freeVert11 (i' : Fin 4) (k : Fin 11) :
    freeVert11Idx i' (freeVert11 i' k) = some k := by
  revert i' k; decide

private theorem freeVert11_of_idx_some (i' : Fin 4) (u : Vertex 4) (k : Fin 11)
    (h : freeVert11Idx i' u = some k) : freeVert11 i' k = u := by
  revert i' u k h; decide

private theorem freeVert11Idx_none_iff (i' : Fin 4) (u : Vertex 4) :
    freeVert11Idx i' u = none ↔
      u = top4V ∨ (Cube.weight u = 1 ∧ u i' = true) ∨ (Cube.weight u = 2 ∧ u i' = true) := by
  revert i' u; decide

private theorem freeVert11Idx_vc_wt1_g (i' : Fin 4) (v : Vertex 4) (hw : Cube.weight v = 1) :
    ∃ k : Fin 11, freeVert11Idx i' (vertexComplement v) = some k ∧ ¬ k.val < 7 := by
  revert i' v hw; decide

private theorem freeVert11Idx_bot4V_g (i' : Fin 4) : freeVert11Idx i' bot4V = some 0 := by
  revert i'; decide

/-- Specialize `topAtPoly c₀ R` on the 4 fixed vertices (`singV i' ↦ r₂`, `{wt=2, u i'=true} ↦ r₃`),
leaving an 11-variable multiaffine polynomial `P₁₁ : MvPolynomial (Fin 11) K`. -/
def specTopAt11 (i' : Fin 4) (r₂ r₃ c₀ : K) (R : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Fin 11) K :=
  eval₂Hom C (fun u : Vertex 4 ↦
    match freeVert11Idx i' u with
    | some k => X k
    | none => if Cube.weight u = 1 then C r₂ else if Cube.weight u = 2 then C r₃ else 0)
    (topAtPoly c₀ R)

private theorem isMultiAffine_specTopAt11 {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (i' : Fin 4) (r₂ r₃ c₀ : K) :
    ∀ k : Fin 11, (specTopAt11 i' r₂ r₃ c₀ R).degreeOf k ≤ 1 := by
  intro k
  unfold specTopAt11
  set f : Vertex 4 → MvPolynomial (Fin 11) K := fun u ↦
    match freeVert11Idx i' u with
    | some j => X j
    | none => if Cube.weight u = 1 then C r₂ else if Cube.weight u = 2 then C r₃ else 0
  have hMA := isMultiAffine_topAtPoly hMAR c₀
  -- Only `u = freeVert11 i' k` maps to a term with nonzero `degreeOf k`!
  have hdeg_f (u : Vertex 4) : (f u).degreeOf k ≤ if u = freeVert11 i' k then 1 else 0 := by
    dsimp only [f]
    cases hidx : freeVert11Idx i' u with
    | none =>
      have hne : u ≠ freeVert11 i' k := by
        intro heq; subst heq; rw [freeVert11Idx_freeVert11] at hidx; cases hidx
      simp only [hne, ↓reduceIte]
      split_ifs <;> simp [degreeOf_C]
    | some j =>
      have hu : freeVert11 i' j = u := freeVert11_of_idx_some i' u j hidx
      by_cases hjk : j = k
      · subst hjk; simp [hu]
      · have hne : u ≠ freeVert11 i' k := fun heq ↦ hjk (freeVert11_injective i' (hu.trans heq))
        have hne' : k ≠ j := Ne.symm hjk
        simp [hne, degreeOf_X, hne']
  -- Bound `degreeOf k (eval₂ C f P)` via `P.as_sum`!
  rw [coe_eval₂Hom, (topAtPoly c₀ R).as_sum, eval₂_sum]
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le k _ _).trans ?_
  calc ∑ u : Vertex 4, (f u ^ s u).degreeOf k
      ≤ ∑ u : Vertex 4, s u * (f u).degreeOf k :=
        Finset.sum_le_sum fun u _ ↦ MvPolynomial.degreeOf_pow_le k (f u) (s u)
    _ ≤ ∑ u : Vertex 4, s u * (if u = freeVert11 i' k then 1 else 0) :=
        Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_left _ (hdeg_f u)
    _ = s (freeVert11 i' k) := by simp
    _ ≤ 1 := (MvPolynomial.monomial_le_degreeOf (freeVert11 i' k) hs).trans (hMA _)

private theorem eval_specTopAt11 {R : MvPolynomial (Vertex 4) K} (_hMAR : IsMultiAffine R)
    (i' : Fin 4) (r₂ r₃ c₀ : K) (z : Fin 11 → K) :
    eval z (specTopAt11 i' r₂ r₃ c₀ R) =
      eval (fun u : Vertex 4 ↦
        match freeVert11Idx i' u with
        | some k => z k
        | none => if Cube.weight u = 1 then r₂ else if Cube.weight u = 2 then r₃ else 0)
        (topAtPoly c₀ R) := by
  unfold specTopAt11
  rw [coe_eval₂Hom, eval_eval₂]
  have hc : (eval z).comp (C : K →+* MvPolynomial (Fin 11) K) = RingHom.id K := by
    ext x; simp
  rw [hc]
  refine congrArg (fun g ↦ eval₂ (RingHom.id K) g (topAtPoly c₀ R)) (funext fun u ↦ ?_)
  cases hidx : freeVert11Idx i' u with
  | some k => simp
  | none => split_ifs <;> simp

private theorem det_block_eye_upper_11 {S : Type*} [CommRing S]
    (M : Matrix (Fin 11) (Fin 11) S)
    (hTL : ∀ a b : Fin 7, M (Fin.castAdd 4 a) (Fin.castAdd 4 b) = if a = b then 1 else 0)
    (hBL : ∀ (a : Fin 4) (b : Fin 7), M (Fin.natAdd 7 a) (Fin.castAdd 4 b) = 0) :
    M.det = (Matrix.of fun a b : Fin 4 ↦ M (Fin.natAdd 7 a) (Fin.natAdd 7 b)).det :=
  det_block_eye_upper (k := 7) (m := 4) M hTL hBL

private lemma free_ins_lt_g (i l : Fin 5) (hli : l ≠ i) (k : Fin 7) :
    Cube.weight (Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) k) : Vertex 5) < 4 := by
  have hwt : Cube.weight (Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) k) : Vertex 5) =
      Cube.weight (freeWtLe2 (partnerIdx i l hli) k) + 1 := wt_ins_true_g l _
  have := freeWtLe2_wt_le2 (partnerIdx i l hli) k; omega

private lemma free_ins_false_g (i l : Fin 5) (hli : l ≠ i) (k : Fin 7) :
    (Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) k) : Vertex 5) i = false := by
  set i' := partnerIdx i l hli
  have hi' : l.succAbove i' = i := succAbove_partnerIdx i l hli
  rw [← hi', Fin.insertNth_apply_succAbove]
  exact freeWtLe2_coord_false i' k

private noncomputable def biN11 (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K)
    (i l : Fin 5) (hli : l ≠ i) (k : Fin 11) : MvPolynomial (FreeVert i) K :=
  if h : k.val < 7 then
    X ⟨⟨Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) ⟨k.val, h⟩),
        free_ins_lt_g i l hli ⟨k.val, h⟩⟩,
      free_ins_false_g i l hli ⟨k.val, h⟩⟩
  else -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (l.succAbove ⟨k.val - 7, by omega⟩))

private noncomputable def biD11 (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K)
    (i l : Fin 5) (k : Fin 11) : MvPolynomial (FreeVert i) K :=
  if h : k.val < 7 then 1
  else restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (l.succAbove ⟨k.val - 7, by omega⟩))

private lemma j4_diag_ne_zero_g [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R)
    (r₁ r₂ r₃ : K) (i l : Fin 5) (hli : l ≠ i) :
    let t_i_vert : Vertex 5 := fun j ↦ decide (j ≠ i ∧ j ≠ l)
    let t_i : FreeVert i := ⟨⟨t_i_vert, by dsimp [t_i_vert]; rw [wt_t_i_vert_g i l hli]; decide⟩, by simp [t_i_vert]⟩
    let A_m (m : Fin 5) : MvPolynomial (FreeVert i) K := restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)
    let B_m (m : Fin 5) : MvPolynomial (FreeVert i) K := -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) m)
    A_m i * pderiv t_i (B_m i) - B_m i * pderiv t_i (A_m i) ≠ 0 := by
  intro t_i_vert t_i A_m B_m
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hQMAR : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMAR
  have hslope_eq (w : Vertex 4 → K) : slope4 (polyFn R) w = eval w (pderiv top4V R) := by
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMAR top4V) w 1
    have h0 := eval_update_of_degreeOf_le_one (hMAR top4V) w 0
    simp only [one_mul, zero_mul] at h1 h0
    linear_combination h1 - h0
  let u_t : Vertex 4 := fun j ↦ decide (i.succAbove j ≠ l)
  have hu_t_ne : u_t ≠ top4V := by
    intro h0
    let hl' := partnerIdx l i hli.symm
    have hsucc : i.succAbove hl' = l := succAbove_partnerIdx l i hli.symm
    have := congrFun h0 hl'
    simp [u_t, hsucc, top4V] at this
  have hu_t_ins : (Fin.insertNth i false u_t : Vertex 5) = t_i_vert := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [t_i_vert]
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.insertNth_apply_succAbove, u_t, t_i_vert]
  let embI : MvPolynomial (Vertex 4) K →+* MvPolynomial (FreeVert i) K :=
    eval₂Hom C fun u : Vertex 4 ↦
      if hu : u = top4V then 0
      else X ⟨⟨Fin.insertNth i false u, lower4_of_ne_top i hu⟩,
        Fin.insertNth_apply_same (α := fun _ ↦ Bool) i false u⟩
  have hembI_ev (b : FreeVert i → K) (P : MvPolynomial (Vertex 4) K) :
      eval b (embI P) = eval (lower4 (extendBi i r₁ r₂ r₃ b) i) P := by
    dsimp only [embI]; rw [coe_eval₂Hom, eval_eval₂]
    have hc : (eval b).comp (C : K →+* MvPolynomial (FreeVert i) K) = RingHom.id K := by ext r; simp
    rw [hc]
    refine congrArg (fun g ↦ eval₂ (RingHom.id K) g P) (funext fun u ↦ ?_)
    by_cases hu : u = top4V
    · subst hu; simp [lower4, ext0, weight_insertNth_false_top]
    · have hlt := lower4_of_ne_top i hu
      simp only [hu, ↓reduceDIte, eval_X, lower4, ext0, hlt, extendBi, Fin.insertNth_apply_same]
  have hAi_eq : A_m i = embI (pderiv top4V R) := by
    refine MvPolynomial.funext fun b ↦ ?_
    rw [hembI_ev, ← hslope_eq, ← eval_lowerA4 hQMAR, ← eval_restBi]
  have hBi_eq : B_m i = -embI (killVarBT top4V R) := by
    refine MvPolynomial.funext fun b ↦ ?_
    dsimp only [B_m]
    rw [map_neg, map_neg, hembI_ev, eval_killVarBT, lower4_update_top]
    change -(eval b (restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) i))) = -(polyFn R (lower4 (extendBi i r₁ r₂ r₃ b) i))
    rw [← eval_lowerB4 hQMAR, ← eval_restBi]
  have hpderiv_embI (P : MvPolynomial (Vertex 4) K) :
      pderiv t_i (embI P) = embI (pderiv u_t P) := by
    dsimp only [embI]
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p u ih =>
      rw [map_mul, pderiv_mul, ih, pderiv_mul, pderiv_X, map_add, map_mul, map_mul,
        coe_eval₂Hom, eval₂_X]
      by_cases hu : u = top4V
      · subst hu
        have hne : top4V ≠ u_t := hu_t_ne.symm
        simp [Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) hne]
      · simp only [hu, ↓reduceDIte, pderiv_X, Pi.single_apply]
        by_cases hut : u = u_t
        · subst hut
          have hvt : (⟨⟨Fin.insertNth i false u_t, lower4_of_ne_top i hu⟩,
              Fin.insertNth_apply_same (α := fun _ ↦ Bool) i false u_t⟩ : FreeVert i) = t_i := by
            ext j; exact congrFun hu_t_ins j
          simp [hvt]
        · have hvt : (⟨⟨Fin.insertNth i false u, lower4_of_ne_top i hu⟩,
              Fin.insertNth_apply_same (α := fun _ ↦ Bool) i false u⟩ : FreeVert i) ≠ t_i := by
            intro heq; apply hut; funext q
            have hval := congrFun (congrArg (fun z : FreeVert i ↦ z.1.1) heq) (i.succAbove q)
            have hval' := congrFun hu_t_ins (i.succAbove q)
            simp only [Fin.insertNth_apply_succAbove] at hval hval'
            exact hval.trans hval'.symm
          simp [hut, hvt]
  rw [hAi_eq, hBi_eq, map_neg, hpderiv_embI, hpderiv_embI]
  have hmob : embI (pderiv top4V R) * -embI (pderiv u_t (killVarBT top4V R)) -
      -embI (killVarBT top4V R) * embI (pderiv u_t (pderiv top4V R)) =
      -embI (mobiusDisc R u_t) := by
    unfold mobiusDisc; simp only [map_sub, map_mul]; ring
  rw [hmob, neg_ne_zero]
  intro h0
  have hdeg_mob : (mobiusDisc R u_t).degreeOf top4V = 0 := by
    unfold mobiusDisc
    have h1 : (pderiv u_t (killVarBT top4V R)).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u_t top4V _).trans (le_of_eq (degreeOf_killVarBT_self top4V R)))
    have h2 : (pderiv top4V R).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)
    have h3 : (killVarBT top4V R).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V R
    have h4 : (pderiv u_t (pderiv top4V R)).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u_t top4V _).trans (le_of_eq h2))
    exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans
      (max_le ((MvPolynomial.degreeOf_mul_le top4V _ _).trans (by omega))
        ((MvPolynomial.degreeOf_mul_le top4V _ _).trans (by omega))))
  apply mobiusDisc_ne_zero_of_allDegCandidate hCR hu_t_ne
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  let b_w : FreeVert i → K := fun M ↦ w (fun j ↦ M.1.1 (i.succAbove j))
  have hlow_bw : lower4 (extendBi i r₁ r₂ r₃ b_w) i = update w top4V 0 := by
    funext u
    by_cases hu : u = top4V
    · subst hu; simp [lower4, ext0, weight_insertNth_false_top]
    · rw [update_of_ne hu]
      have hlt := lower4_of_ne_top i hu
      simp only [lower4, ext0, hlt, ↓reduceDIte, extendBi, Fin.insertNth_apply_same, b_w]
      congr 1; funext j; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) i false u j
  have hev := congrArg (eval b_w) h0
  rw [map_zero, hembI_ev, hlow_bw] at hev
  rw [← hev]
  symm
  rw [(mobiusDisc R u_t).as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  congr 1; refine Finset.prod_congr rfl fun u _ ↦ ?_
  by_cases hu : u = top4V
  · subst hu
    have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero
      ((MvPolynomial.monomial_le_degreeOf top4V hs).trans (le_of_eq hdeg_mob))
    simp [hs0]
  · rw [update_of_ne hu]

set_option maxHeartbeats 1200000 in
private lemma j3_det_ne_zero_g [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    {r₁ r₂ r₃ : K} (hαR : eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0)
    (hpq : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
              eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 ∨
           (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
              eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 1}) ≠ 0)
    {i : Fin 5} (hi_ne2 : i ≠ 2) :
    let R := complementPoly Q
    let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
    let qA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1})
    let l := chooseL i qA
    let hli := chooseL_ne hi_ne2 qA
    let S := remain3 i l hli
    let A_m (m : Fin 5) : MvPolynomial (FreeVert i) K := restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)
    let B_m (m : Fin 5) : MvPolynomial (FreeVert i) K := -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) m)
    (Matrix.of fun b a : Fin 3 ↦
      let wb : FreeVert i := ⟨⟨sing5Vert (S b), by have := wt_sing5Vert_g (S b); omega⟩,
        by simp only [sing5Vert, decide_eq_false_iff_not]; exact (remain3_ne_i i l hli b).symm⟩
      A_m (S a) * pderiv wb (B_m (S a)) - B_m (S a) * pderiv wb (A_m (S a))).det ≠ 0 := by
  intro R φ qA l hli S A_m B_m
  have hQR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hQR).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hMAR : IsMultiAffine R := hCR.multiAffine
  set α := eval ![r₁, r₂, r₃] (allDegAlpha R)
  set r₀ := -eval ![r₁, r₂, r₃] (allDegGamma R) / α
  set pA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 2})
  set x : Fin 4 → K := ![r₀ + 1, r₁, r₂, r₃]
  have hbg_eq (M : InitialVertex 4) (hM : M.1 i = true) :
      oneStepBg5 R x M = layBi r₁ r₂ r₃ M := by
    have hle : Cube.weight M.1 ≤ 3 := Nat.lt_succ_iff.mp M.2
    have hpos : 1 ≤ Cube.weight M.1 := by
      have : 1 ≤ Finset.card (Finset.univ.filter fun j : Fin 5 ↦ M.1 j = true) :=
        Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩
      simpa [Cube.weight] using this
    have hc : Cube.weight M.1 = 1 ∨ Cube.weight M.1 = 2 ∨ Cube.weight M.1 = 3 := by omega
    unfold oneStepBg5 layBi
    rcases hc with h | h | h <;> simp [h, x]
  let b0 : FreeVert i → K := fun M ↦ oneStepBg5 R x M.1
  have hext_b0 : extendBi i r₁ r₂ r₃ b0 = oneStepBg5 R x := by
    funext M; unfold extendBi
    by_cases h : M.1 i = false
    · simp [h, b0]
    · have htrue : M.1 i = true := by cases h' : M.1 i <;> simp_all
      simp [h, hbg_eq M htrue]
  let J₃ : Matrix (Fin 3) (Fin 3) (MvPolynomial (FreeVert i) K) :=
    Matrix.of fun b a ↦
      let wb : FreeVert i := ⟨⟨sing5Vert (S b), by have := wt_sing5Vert_g (S b); omega⟩,
        by simp only [sing5Vert, decide_eq_false_iff_not]; exact (remain3_ne_i i l hli b).symm⟩
      A_m (S a) * pderiv wb (B_m (S a)) - B_m (S a) * pderiv wb (A_m (S a))
  change J₃.det ≠ 0
  let v₁ : Fin 5 → K := fun k ↦ if k = i ∨ k = l then 0 else 1
  let σ : MvPolynomial (FreeVert i) K →+* Polynomial K :=
    eval₂Hom Polynomial.C fun M : FreeVert i ↦
      Polynomial.C (oneStepBg5 R x M.1) +
        if Cube.weight M.1.1 = 1 then Polynomial.C (v₁ (singV5Idx M.1.1)) * Polynomial.X else 0
  have hJ3_entry (a b : Fin 3) :
      (σ (J₃ b a)).coeff 0 = 0 ∧
      2 * (σ (J₃ b a)).coeff 1 =
        α * (q5Val pA qA (update v₁ (S b) 0) (S a) - q5Val pA qA (update v₁ (S b) 2) (S a)) := by
    have hSb_ne_i : S b ≠ i := remain3_ne_i i l hli b
    have hSb_ne_l : S b ≠ l := remain3_ne_l i l hli b
    let wb : FreeVert i := ⟨⟨sing5Vert (S b), by have := wt_sing5Vert_g (S b); omega⟩,
      by simp [sing5Vert, hSb_ne_i.symm]⟩
    have hJ3_eq : J₃ b a = A_m (S a) * pderiv wb (B_m (S a)) - B_m (S a) * pderiv wb (A_m (S a)) := rfl
    rw [hJ3_eq]
    let τ : MvPolynomial (FreeVert i) K →+* MvPolynomial (Fin 2) K :=
      eval₂Hom C fun M : FreeVert i ↦
        C (oneStepBg5 R x M.1) +
          (if Cube.weight M.1.1 = 1 then C (v₁ (singV5Idx M.1.1)) * X 0 else 0) +
          (if M = wb then X 1 else 0)
    have hσ_eq (P : MvPolynomial (FreeVert i) K) :
        σ P = eval₂Hom Polynomial.C ![Polynomial.X, 0] (τ P) := by
      dsimp only [σ, τ]; simp_rw [coe_eval₂Hom]; rw [eval₂_eval₂_C_g]
      refine congrArg (fun g ↦ eval₂ Polynomial.C g P) (funext fun M ↦ ?_)
      split_ifs <;> simp
    have hσ_pd (P : MvPolynomial (FreeVert i) K) :
        σ (pderiv wb P) = eval₂Hom Polynomial.C ![Polynomial.X, 0] (pderiv 1 (τ P)) := by
      have hpd_τ : pderiv 1 (τ P) = τ (pderiv wb P) := by
        dsimp only [τ]
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | mul_X p M ih =>
          rw [map_mul, pderiv_mul, ih, pderiv_mul, pderiv_X, map_add, map_mul, map_mul,
            coe_eval₂Hom, eval₂_X]
          have h1 : pderiv (1 : Fin 2)
              (C (oneStepBg5 R x M.1) +
                (if Cube.weight M.1.1 = 1 then C (v₁ (singV5Idx M.1.1)) * X 0 else 0) +
                (if M = wb then X 1 else 0)) = if M = wb then 1 else 0 := by
            rw [map_add, map_add, pderiv_C, zero_add]
            have h0a : pderiv (1 : Fin 2)
                (if Cube.weight M.1.1 = 1 then C (v₁ (singV5Idx M.1.1)) * X 0 else 0) = 0 := by
              split_ifs <;> simp [pderiv_X, Pi.single_eq_of_ne]
            rw [h0a, zero_add]
            split_ifs <;> simp [pderiv_X, Pi.single_eq_same]
          rw [h1]
          by_cases hMw : M = wb
          · subst hMw; simp [Pi.single_eq_same]
          · simp [hMw]
      rw [hpd_τ, ← hσ_eq]
    rw [map_sub, map_mul, map_mul, hσ_pd, hσ_pd, hσ_eq, hσ_eq]
    refine coeff_wronsk_t_eq (τ (A_m (S a))) (τ (B_m (S a))) α φ
      (fun s ↦ q5Val pA qA (update v₁ (S b) (1 + s)) (S a)) ?_ ?_ |>.imp id (fun h ↦ by
        simpa [show (1 : K) + (-1) = 0 by ring, show (1 : K) + 1 = 2 by ring] using h)
    · rw [← hσ_eq]
      have h0 (P : MvPolynomial (FreeVert i) K) : (σ P).coeff 0 = eval b0 P := by
        dsimp only [σ]
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, Polynomial.coeff_add, map_add, hp, hq]
        | mul_X p M ih =>
          rw [map_mul, poly_coeff_mul_0, ih, map_mul, coe_eval₂Hom, eval₂_X, eval_X]
          dsimp only [b0]; split_ifs <;> simp
      rw [h0, eval_restBi, hext_b0, eval_lowerA4_oneStepBg5_g hMAR]
      rw [eval_allDegA_eq R x]
      have hmid : midTriple x = ![r₁, r₂, r₃] := by funext j; fin_cases j <;> rfl
      rw [hmid]; dsimp only [x, r₀, α]
      rw [Matrix.cons_val_zero, mul_add, mul_div_cancel₀ _ hαR]; ring
    · intro s _
      set vs : Fin 5 → K := update v₁ (S b) (1 + s)
      have hvs_i : vs i = 0 := by simp [vs, update_of_ne hSb_ne_i.symm, v₁]
      have hvs_Sb : v₁ (S b) = 1 := by simp [v₁, hSb_ne_i, hSb_ne_l]
      let f_s : InitialVertex 4 → PowerSeries K :=
        fun M ↦ PowerSeries.C (oneStepBg5 R x M) + pertCurve vs 0 M
      have hτ_ps (P : MvPolynomial (InitialVertex 4) K) :
          ((eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] (τ (restBi i r₁ r₂ r₃ P)) :
              Polynomial K) : PowerSeries K) =
            eval₂ PowerSeries.C f_s P := by
        have hlhs : ∀ M : InitialVertex 4,
            ((eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X]
              (τ (restBi i r₁ r₂ r₃ (X M))) : Polynomial K) : PowerSeries K) = f_s M := by
          intro M
          dsimp only [f_s, pertCurve]
          have h0t : (if M.1 = w0Vert5 then PowerSeries.C (0 : K) * PowerSeries.X ^ 2 else 0) = 0 := by
            split_ifs <;> simp
          rw [h0t, add_zero]
          have hrestX : restBi i r₁ r₂ r₃ (X M) =
              if h : M.1 i = false then X ⟨M, h⟩ else C (layBi r₁ r₂ r₃ M) := by
            dsimp only [restBi]; rw [coe_eval₂Hom, eval₂_X]
          rw [hrestX]
          by_cases hMi : M.1 i = false
          · simp only [hMi, ↓reduceDIte]
            have hτX : τ (X ⟨M, hMi⟩) =
                C (oneStepBg5 R x M) +
                  (if Cube.weight M.1 = 1 then C (v₁ (singV5Idx M.1)) * X 0 else 0) +
                  (if (⟨M, hMi⟩ : FreeVert i) = wb then X 1 else 0) := by
              dsimp only [τ]; rw [coe_eval₂Hom, eval₂_X]
            rw [hτX, map_add, map_add, coe_eval₂Hom, eval₂_C]
            by_cases hw1 : Cube.weight M.1 = 1
            · have hM_sing : M.1 = sing5Vert (singV5Idx M.1) := sing5Vert_singV5Idx_g M.1 hw1
              by_cases hidx : singV5Idx M.1 = S b
              · have hM_wb : (⟨M, hMi⟩ : FreeVert i) = wb := by
                  ext j; rw [hM_sing, hidx]
                simp only [hw1, ↓reduceIte, hM_wb, eval₂_mul, eval₂_C, eval₂_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                  Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
                rw [hidx, hvs_Sb]
                simp only [vs, update_self, map_add, map_one, add_mul, one_mul, add_assoc]
              · have hM_wb : (⟨M, hMi⟩ : FreeVert i) ≠ wb := by
                  intro heq; apply hidx
                  have hval : M.1 = sing5Vert (S b) := congrArg (fun z : FreeVert i ↦ z.1.1) heq
                  rw [hval, singV5Idx_sing5Vert_g]
                simp only [hw1, ↓reduceIte, hM_wb, eval₂_zero, eval₂_mul, eval₂_C, eval₂_X,
                  Matrix.cons_val_zero, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
                  Polynomial.coe_X, add_zero, vs, update_of_ne hidx]
            · have hM_wb : (⟨M, hMi⟩ : FreeVert i) ≠ wb := by
                intro heq; apply hw1
                have hval : M.1 = sing5Vert (S b) := congrArg (fun z : FreeVert i ↦ z.1.1) heq
                rw [hval, wt_sing5Vert_g]
              simp [hw1, hM_wb]
          · have htrue : M.1 i = true := by cases h' : M.1 i <;> simp_all
            simp only [hMi, hbg_eq M htrue]
            by_cases hw1 : Cube.weight M.1 = 1
            · have hidx : singV5Idx M.1 = i := singV5Idx_of_true_wt1_g i M.1 htrue hw1
              simp [hw1, hidx, hvs_i, τ]
            · simp [hw1, τ]
        induction P using MvPolynomial.induction_on with
        | C r => simp [restBi, τ]
        | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.coe_add, hp, hq, eval₂_add]
        | mul_X p M ih =>
          simp only [map_mul, Polynomial.coe_mul, ih, hlhs]
          rw [eval₂_mul, eval₂_X]
      set pA_s := eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] (τ (A_m (S a)))
      set pB_s := eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] (τ (B_m (S a)))
      set pH_s := eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C s * Polynomial.X] (τ (B_m (S a)) - C φ * τ (A_m (S a)))
      have hA_ps : (pA_s : PowerSeries K) = eval₂ PowerSeries.C f_s (lowerA4 (polyFn R) (S a)) := hτ_ps _
      have hA_c0 : PowerSeries.coeff 0 (pA_s : PowerSeries K) = α := by
        rw [hA_ps]
        have h0 : ∀ P : MvPolynomial (InitialVertex 4) K,
            PowerSeries.coeff 0 (eval₂ PowerSeries.C f_s P) = eval (oneStepBg5 R x) P := by
          intro P; induction P using MvPolynomial.induction_on with
          | C r => simp
          | add p q hp hq => rw [eval₂_add, map_add, map_add, hp, hq]
          | mul_X p M ih =>
            rw [eval₂_mul, eval₂_X, ps_coeff_mul_0, ih, map_mul, eval_X]
            dsimp only [f_s]
            rw [map_add, PowerSeries.coeff_zero_C, pertCurve_coeff0, add_zero]
        rw [h0, eval_lowerA4_oneStepBg5_g hMAR, eval_allDegA_eq R x]
        have hmid : midTriple x = ![r₁, r₂, r₃] := by funext j; fin_cases j <;> rfl
        rw [hmid]; dsimp only [x, r₀, α]
        rw [Matrix.cons_val_zero, mul_add, mul_div_cancel₀ _ hαR]; ring
      have hpH_eq : (pH_s : PowerSeries K) =
          (pA_s : PowerSeries K) * (genLowerZ R x (pertCurve vs 0) (S a) - PowerSeries.C φ) := by
        have hB_ps : (pB_s : PowerSeries K) = -eval₂ PowerSeries.C f_s (lowerB4 (polyFn R) (S a)) := by
          dsimp only [pB_s, B_m]; rw [map_neg, map_neg, Polynomial.coe_neg, hτ_ps]
        have hinv : (pA_s : PowerSeries K) * (pA_s : PowerSeries K)⁻¹ = 1 :=
          PowerSeries.mul_inv_cancel _ (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA_c0]; exact hαR)
        have hH_decomp : (pH_s : PowerSeries K) = (pB_s : PowerSeries K) - PowerSeries.C φ * (pA_s : PowerSeries K) := by
          dsimp only [pH_s, pB_s, pA_s]; simp
        rw [hH_decomp, mul_sub]
        congr 1
        · unfold genLowerZ
          rw [← hA_ps, hB_ps, neg_mul]
          calc -eval₂ PowerSeries.C f_s (lowerB4 (polyFn R) (S a))
              = -eval₂ PowerSeries.C f_s (lowerB4 (polyFn R) (S a)) * 1 := (mul_one _).symm
            _ = -eval₂ PowerSeries.C f_s (lowerB4 (polyFn R) (S a)) *
                  ((pA_s : PowerSeries K) * (pA_s : PowerSeries K)⁻¹) := by rw [hinv]
            _ = (pA_s : PowerSeries K) *
                  -(eval₂ PowerSeries.C f_s (lowerB4 (polyFn R) (S a)) * (pA_s : PowerSeries K)⁻¹) := by ring
        · ring
      have hlow_s := genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot (one_ne_zero) hαR vs 0 (S a)
      have hZ0 : PowerSeries.coeff 0 (genLowerZ R x (pertCurve vs 0) (S a) - PowerSeries.C φ) = 0 := hlow_s.1
      have hZ1 : PowerSeries.coeff 1 (genLowerZ R x (pertCurve vs 0) (S a) - PowerSeries.C φ) = 0 := hlow_s.2.1
      have hZ2 : PowerSeries.coeff 2 (genLowerZ R x (pertCurve vs 0) (S a) - PowerSeries.C φ) =
          -(q5Val pA qA vs (S a) / α) := by
        have h := hlow_s.2.2
        rw [h]; simp only [zero_mul, zero_div, ite_self, sub_zero]; rfl
      have hcoe_c (n : ℕ) : pH_s.coeff n = PowerSeries.coeff n (pH_s : PowerSeries K) :=
        (Polynomial.coeff_coe pH_s n).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [hcoe_c 0, hpH_eq, ps_coeff_mul_0, hZ0, mul_zero]
      · rw [hcoe_c 1, hpH_eq, ps_coeff_mul_1, hZ0, hZ1]; ring
      · rw [hcoe_c 2, hpH_eq, ps_coeff_mul_2, hZ0, hZ1, hZ2, hA_c0]
        field_simp [hαR]; ring
  intro h0
  have hσ0 : σ J₃.det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hσ0
  have hcoeff3 : (J₃.map σ).det.coeff 3 = 0 := by rw [hσ0, Polynomial.coeff_zero]
  have hmul3 (p q r : Polynomial K) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) (hr : r.coeff 0 = 0) :
      (p * q * r).coeff 3 = p.coeff 1 * q.coeff 1 * r.coeff 1 := by
    have hpq0 : (p * q).coeff 0 = 0 := by rw [poly_coeff_mul_0, hp, zero_mul]
    have hpq1 : (p * q).coeff 1 = 0 := by rw [poly_coeff_mul_1, hp, hq]; ring
    have hpq2 : (p * q).coeff 2 = p.coeff 1 * q.coeff 1 := by rw [poly_coeff_mul_2, hp, hq]; ring
    rw [poly_coeff_mul_3, hpq0, hpq1, hpq2, hr]; ring
  rw [Matrix.det_fin_three] at hcoeff3
  simp only [Matrix.map_apply, Polynomial.coeff_add, Polynomial.coeff_sub] at hcoeff3
  repeat rw [hmul3 _ _ _ (hJ3_entry _ _).1 (hJ3_entry _ _).1 (hJ3_entry _ _).1] at hcoeff3
  have hdet_eq : 8 * (0 : K) =
      α ^ 3 * (Matrix.of fun a b : Fin 3 ↦
        q5Val pA qA (update v₁ (S b) 0) (S a) - q5Val pA qA (update v₁ (S b) 2) (S a)).det := by
    have h8 : 8 * (0 : K) =
        (2 * (σ (J₃ 0 0)).coeff 1) * (2 * (σ (J₃ 1 1)).coeff 1) * (2 * (σ (J₃ 2 2)).coeff 1) -
        (2 * (σ (J₃ 0 0)).coeff 1) * (2 * (σ (J₃ 1 2)).coeff 1) * (2 * (σ (J₃ 2 1)).coeff 1) -
        (2 * (σ (J₃ 0 1)).coeff 1) * (2 * (σ (J₃ 1 0)).coeff 1) * (2 * (σ (J₃ 2 2)).coeff 1) +
        (2 * (σ (J₃ 0 1)).coeff 1) * (2 * (σ (J₃ 1 2)).coeff 1) * (2 * (σ (J₃ 2 0)).coeff 1) +
        (2 * (σ (J₃ 0 2)).coeff 1) * (2 * (σ (J₃ 1 0)).coeff 1) * (2 * (σ (J₃ 2 1)).coeff 1) -
        (2 * (σ (J₃ 0 2)).coeff 1) * (2 * (σ (J₃ 1 1)).coeff 1) * (2 * (σ (J₃ 2 0)).coeff 1) := by
      linear_combination -8 * hcoeff3
    rw [h8, Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    rw [(hJ3_entry 0 0).2, (hJ3_entry 1 1).2, (hJ3_entry 2 2).2,
      (hJ3_entry 2 1).2, (hJ3_entry 1 2).2, (hJ3_entry 1 0).2,
      (hJ3_entry 0 1).2, (hJ3_entry 0 2).2, (hJ3_entry 2 0).2]
    ring
  rw [mul_zero] at hdet_eq
  exact mul_ne_zero (pow_ne_zero 3 hαR) (det3_q5_ne_zero hi_ne2 hpq) hdet_eq.symm

private lemma pderiv_restBi_lower_eq_zero_g [Infinite K] [CharZero K]
    (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) (i m : Fin 5) (w : FreeVert i)
    (hw : w.1.1 m = true) :
    pderiv w (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) = 0 ∧
    pderiv w (-restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) m)) = 0 := by
  have hpd_lower (P : MvPolynomial (InitialVertex 4) K)
      (hP : ∀ M : InitialVertex 4, M.1 m = true → P.degreeOf M = 0) :
      pderiv w (restBi i r₁ r₂ r₃ P) = 0 := by
    have hdeg0 : (restBi i r₁ r₂ r₃ P).degreeOf w = 0 := by
      unfold restBi
      rw [coe_eval₂Hom, P.as_sum, eval₂_sum]
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun s hs ↦ ?_))
      rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine (degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le w _ _).trans ?_)
      refine le_of_eq (Finset.sum_eq_zero fun M _ ↦ ?_)
      by_cases hMw : M = w.1
      · subst hMw
        have hs0 : s w.1 = 0 := Nat.eq_zero_of_le_zero
          ((MvPolynomial.monomial_le_degreeOf w.1 hs).trans (le_of_eq (hP w.1 hw)))
        simp [hs0]
      · refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pow_le w _ _).trans ?_)
        have h0 : (if h : M.1 i = false then (X ⟨M, h⟩ : MvPolynomial (FreeVert i) K) else C (layBi r₁ r₂ r₃ M)).degreeOf w = 0 := by
          split_ifs with h
          · have hne : (⟨M, h⟩ : FreeVert i) ≠ w := fun heq ↦ hMw (congrArg Subtype.val heq)
            simp [degreeOf_X, hne.symm]
          · simp [degreeOf_C]
        simp [h0]
    ext s; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    have hc0 : (restBi i r₁ r₂ r₃ P).coeff (s + Finsupp.single w 1) = 0 := by
      by_contra hne
      have hle := MvPolynomial.monomial_le_degreeOf w (MvPolynomial.mem_support_iff.mpr hne)
      simp [hdeg0] at hle
    rw [hc0, zero_mul]; rfl
  have hdeg_homog (c : MvPolynomial (InitialVertex 4) K) (hc : ∀ M, M.1 m = true → c.degreeOf M = 0)
      (M : InitialVertex 4) (hMm : M.1 m = true) :
      (homog4 (polyFn R) (lowerVec4 c m) 1).degreeOf M = 0 := by
    have hev_indep (a : InitialData 4 K) (t : K) :
        eval (update a M t) (homog4 (polyFn R) (lowerVec4 c m) 1) =
          eval a (homog4 (polyFn R) (lowerVec4 c m) 1) := by
      rw [eval_homog4, eval_homog4, eval_lowerVec4, eval_lowerVec4]
      simp only [Pi.one_apply, map_one]
      congr 1
      funext u
      by_cases hu : u = top4V
      · subst hu; simp only [update_self]
        have hce : eval (update a M t) c = eval a c := by
          rw [c.as_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          congr 1; refine Finset.prod_congr rfl fun M' _ ↦ ?_
          by_cases hM' : M' = M
          · subst hM'
            have hs0 : s M' = 0 := Nat.eq_zero_of_le_zero
              ((MvPolynomial.monomial_le_degreeOf M' hs).trans (le_of_eq (hc M' hMm)))
            simp [hs0]
          · rw [update_of_ne hM']
        exact hce
      · rw [update_of_ne hu, update_of_ne hu]
        have hlt := lower4_of_ne_top m hu
        simp only [lower4, ext0, hlt, ↓reduceDIte]
        have hneM : (⟨Fin.insertNth m false u, hlt⟩ : InitialVertex 4) ≠ M := by
          intro heq
          have hfalse : (Fin.insertNth m false u : Vertex 5) m = false :=
            Fin.insertNth_apply_same (α := fun _ ↦ Bool) m false u
          have hval := congrArg (fun z : InitialVertex 4 ↦ z.1 m) heq
          dsimp only at hval
          rw [hfalse, hMm] at hval; exact Bool.false_ne_true hval
        rw [update_of_ne hneM]
    set P := homog4 (polyFn R) (lowerVec4 c m) 1
    have hpd0 : pderiv M P = 0 := by
      refine MvPolynomial.funext fun a ↦ ?_
      rw [map_zero]
      let q : Polynomial K := eval₂Hom Polynomial.C (fun M' ↦ if M' = M then Polynomial.X else Polynomial.C (a M')) P
      have hq_ev (t : K) : q.eval t = eval (update a M t) P := by
        dsimp only [q]; rw [coe_eval₂Hom]
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ h₁ h₂ => rw [eval₂_add, Polynomial.eval_add, map_add, h₁, h₂]
        | mul_X p₁ M' ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, ih, map_mul, eval_X]
          by_cases hM' : M' = M
          · subst hM'; simp
          · simp [hM']
      have hq_const : q = Polynomial.C (eval a P) := by
        apply Polynomial.funext fun t ↦ by rw [hq_ev, hev_indep, Polynomial.eval_C]
      have hderiv : q.derivative.eval (a M) = eval a (pderiv M P) := by
        have hd_eq : q.derivative =
            eval₂Hom Polynomial.C (fun M' ↦ if M' = M then Polynomial.X else Polynomial.C (a M')) (pderiv M P) := by
          dsimp only [q]
          induction P using MvPolynomial.induction_on with
          | C r => simp
          | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
          | mul_X p₁ M' ih =>
            rw [map_mul, Polynomial.derivative_mul, ih, pderiv_mul, pderiv_X, map_add,
              map_mul, map_mul, coe_eval₂Hom, eval₂_X]
            by_cases hM' : M' = M
            · subst hM'; simp [Pi.single_eq_same]
            · simp [hM']
        rw [hd_eq]
        have hupd : eval (update a M (a M)) (pderiv M P) = eval a (pderiv M P) := by rw [update_eq_self]
        rw [← hupd]
        have hev_pd : ∀ Q : MvPolynomial (InitialVertex 4) K,
            (eval₂Hom Polynomial.C (fun M' ↦ if M' = M then Polynomial.X else Polynomial.C (a M')) Q).eval (a M) =
              eval (update a M (a M)) Q := by
          intro Q; induction Q using MvPolynomial.induction_on with
          | C r => simp
          | add p₁ p₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
          | mul_X p₁ M' ih =>
            rw [map_mul, Polynomial.eval_mul, ih, map_mul, eval_X, coe_eval₂Hom, eval₂_X]
            by_cases hM' : M' = M
            · subst hM'; simp
            · simp [hM']
        exact hev_pd (pderiv M P)
      rw [← hderiv, hq_const, Polynomial.derivative_C, Polynomial.eval_zero]
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    by_contra hpos
    have hne0 : s M ≠ 0 := by omega
    have h0 := congrArg (fun Q : MvPolynomial (InitialVertex 4) K ↦ Q.coeff (s - Finsupp.single M 1)) hpd0
    rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at h0
    have hadd : s - Finsupp.single M 1 + Finsupp.single M 1 = s := by
      ext M'; by_cases hM' : M' = M
      · subst hM'; simp; omega
      · simp [hM']
    rw [hadd] at h0
    have hcast : (((s - Finsupp.single M 1 : InitialVertex 4 →₀ ℕ) M : K) + 1) = (s M : K) := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)
    rw [hcast] at h0
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hs) (Nat.cast_ne_zero.mpr hne0) h0
  constructor
  · refine hpd_lower (lowerA4 (polyFn R) m) fun M hMm ↦ ?_
    unfold lowerA4 lowerB4
    exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le M _ _).trans
      (max_le (le_of_eq (hdeg_homog 1 (fun _ _ ↦ by simp) M hMm))
        (le_of_eq (hdeg_homog 0 (fun _ _ ↦ by simp) M hMm))))
  · rw [map_neg, neg_eq_zero]
    exact hpd_lower (lowerB4 (polyFn R) m) (fun M hMm ↦ hdeg_homog 0 (fun _ _ ↦ by simp) M hMm)

private noncomputable def biV11 (i l : Fin 5) (hli : l ≠ i) (k : Fin 11) : FreeVert i :=
  if h : k.val < 7 then
    ⟨⟨Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) ⟨k.val, h⟩),
      free_ins_lt_g i l hli ⟨k.val, h⟩⟩,
      free_ins_false_g i l hli ⟨k.val, h⟩⟩
  else
    let q : Fin 4 := ⟨k.val - 7, by omega⟩
    if hqi : q = partnerIdx i l hli then
      ⟨⟨fun j ↦ decide (j ≠ i ∧ j ≠ l), by rw [wt_t_i_vert_g i l hli]; decide⟩, by simp⟩
    else
      ⟨⟨sing5Vert (l.succAbove q), by have := wt_sing5Vert_g (l.succAbove q); omega⟩, by
        simp only [sing5Vert, decide_eq_false_iff_not]
        intro heq; apply hqi
        exact Fin.succAbove_right_injective (heq.symm.trans (succAbove_partnerIdx i l hli).symm)⟩

set_option maxHeartbeats 1200000 in
private lemma j11_det_eq_j4_g [Infinite K] [CharZero K]
    (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) (i l : Fin 5) (hli : l ≠ i) :
    let J₁₁ : Matrix (Fin 11) (Fin 11) (MvPolynomial (FreeVert i) K) :=
      Matrix.of fun a b ↦
        biD11 R r₁ r₂ r₃ i l b * pderiv (biV11 i l hli a) (biN11 R r₁ r₂ r₃ i l hli b) -
        biN11 R r₁ r₂ r₃ i l hli b * pderiv (biV11 i l hli a) (biD11 R r₁ r₂ r₃ i l b)
    J₁₁.det = (Matrix.of fun a b : Fin 4 ↦ J₁₁ (Fin.natAdd 7 a) (Fin.natAdd 7 b)).det := by
  intro J₁₁
  let i' := partnerIdx i l hli
  refine det_block_eye_upper_11 J₁₁ ?_ ?_
  · intro a b
    have ha : (Fin.castAdd 4 a : Fin 11).val < 7 := a.isLt
    have hb : (Fin.castAdd 4 b : Fin 11).val < 7 := b.isLt
    simp only [J₁₁, Matrix.of_apply, biD11, biN11, biV11, ha, hb, ↓reduceDIte,
      pderiv_one, mul_zero, sub_zero, one_mul, pderiv_X, Pi.single_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨⟨Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) b), free_ins_lt_g i l hli b⟩,
          free_ins_false_g i l hli b⟩ : FreeVert i) ≠
          ⟨⟨Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) a), free_ins_lt_g i l hli a⟩,
            free_ins_false_g i l hli a⟩ := by
        intro heq
        have hv : (Fin.insertNth l true (freeWtLe2 i' b) : Vertex 5) = Fin.insertNth l true (freeWtLe2 i' a) :=
          congrArg (fun z : FreeVert i ↦ z.1.1) heq
        have hfw : freeWtLe2 i' b = freeWtLe2 i' a := by
          funext j
          have := congrFun hv (l.succAbove j)
          simpa [Fin.insertNth_apply_succAbove] using this
        exact hab (freeWtLe2_injective i' hfw).symm
      simp [hab, hne]
  · intro a b
    have ha : ¬ (Fin.natAdd 7 a : Fin 11).val < 7 := by simp
    have hb : (Fin.castAdd 4 b : Fin 11).val < 7 := b.isLt
    simp only [J₁₁, Matrix.of_apply, biD11, biN11, hb, ↓reduceDIte,
      pderiv_one, mul_zero, sub_zero, one_mul, pderiv_X, Pi.single_apply]
    have hne : (⟨⟨Fin.insertNth l true (freeWtLe2 (partnerIdx i l hli) b), free_ins_lt_g i l hli b⟩,
          free_ins_false_g i l hli b⟩ : FreeVert i) ≠ biV11 i l hli (Fin.natAdd 7 a) := by
      intro heq
      have hl_eq := congrArg (fun z : FreeVert i ↦ z.1.1 l) heq
      simp only [Fin.insertNth_apply_same] at hl_eq
      dsimp only [biV11] at hl_eq
      simp only [ha, ↓reduceDIte] at hl_eq
      split_ifs at hl_eq with hqi
      · simp at hl_eq
      · simp [sing5Vert] at hl_eq
    simp only [Fin.val_castAdd, Fin.eta]
    exact ite_eq_right fun h ↦ absurd h hne

private lemma biD11_natAdd7_g (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) (i l : Fin 5) (q : Fin 4) :
    biD11 R r₁ r₂ r₃ i l (Fin.natAdd 7 q) = restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (l.succAbove q)) := by
  have h : ¬ (Fin.natAdd 7 q : Fin 11).val < 7 := by simp
  have hq : (⟨(Fin.natAdd 7 q).val - 7, by omega⟩ : Fin 4) = q := by ext; simp
  dsimp only [biD11]; simp only [h, ↓reduceDIte, hq]

private lemma biN11_natAdd7_g (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) (i l : Fin 5) (hli : l ≠ i) (q : Fin 4) :
    biN11 R r₁ r₂ r₃ i l hli (Fin.natAdd 7 q) = -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (l.succAbove q)) := by
  have h : ¬ (Fin.natAdd 7 q : Fin 11).val < 7 := by simp
  have hq : (⟨(Fin.natAdd 7 q).val - 7, by omega⟩ : Fin 4) = q := by ext; simp
  dsimp only [biN11]; simp only [h, ↓reduceDIte, hq]

private lemma biV11_natAdd7_partner_g (i l : Fin 5) (hli : l ≠ i) :
    biV11 i l hli (Fin.natAdd 7 (partnerIdx i l hli)) =
      ⟨⟨fun j ↦ decide (j ≠ i ∧ j ≠ l), by rw [wt_t_i_vert_g i l hli]; decide⟩, by simp⟩ := by
  have h : ¬ (Fin.natAdd 7 (partnerIdx i l hli) : Fin 11).val < 7 := by simp
  have hq : (⟨(Fin.natAdd 7 (partnerIdx i l hli)).val - 7, by omega⟩ : Fin 4) = partnerIdx i l hli := by ext; simp
  dsimp only [biV11]; simp only [h, ↓reduceDIte, hq]

private lemma biV11_natAdd7_succAbove_g (i l : Fin 5) (hli : l ≠ i) (b : Fin 3) :
    biV11 i l hli (Fin.natAdd 7 ((partnerIdx i l hli).succAbove b)) =
      ⟨⟨sing5Vert (remain3 i l hli b), by have := wt_sing5Vert_g (remain3 i l hli b); omega⟩,
        by simp only [sing5Vert, decide_eq_false_iff_not]; exact (remain3_ne_i i l hli b).symm⟩ := by
  have h : ¬ (Fin.natAdd 7 ((partnerIdx i l hli).succAbove b) : Fin 11).val < 7 := by simp
  have hq : (⟨(Fin.natAdd 7 ((partnerIdx i l hli).succAbove b)).val - 7, by omega⟩ : Fin 4) =
      (partnerIdx i l hli).succAbove b := by ext; simp
  have hne : (partnerIdx i l hli).succAbove b ≠ partnerIdx i l hli := Fin.succAbove_ne _ b
  dsimp only [biV11]; simp only [h, ↓reduceDIte, hq, hne]; rfl

private lemma j4_det_eq_diag_mul_j3_abstract
    (i l : Fin 5) (hli : l ≠ i)
    (A_m B_m : Fin 5 → MvPolynomial (FreeVert i) K)
    (hrow : ∀ q : Fin 4, q ≠ partnerIdx i l hli →
      let t_i : FreeVert i := ⟨⟨fun j ↦ decide (j ≠ i ∧ j ≠ l), by rw [wt_t_i_vert_g i l hli]; decide⟩, by simp⟩
      pderiv t_i (A_m (l.succAbove q)) = 0 ∧ pderiv t_i (B_m (l.succAbove q)) = 0) :
    let i' := partnerIdx i l hli
    let S := remain3 i l hli
    let t_i : FreeVert i := ⟨⟨fun j ↦ decide (j ≠ i ∧ j ≠ l), by rw [wt_t_i_vert_g i l hli]; decide⟩, by simp⟩
    (Matrix.of fun a b : Fin 4 ↦
      A_m (l.succAbove b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (B_m (l.succAbove b)) -
      B_m (l.succAbove b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (A_m (l.succAbove b))).det =
      (A_m i * pderiv t_i (B_m i) - B_m i * pderiv t_i (A_m i)) *
      (Matrix.of fun b a : Fin 3 ↦
        let wb : FreeVert i := ⟨⟨sing5Vert (S b), by have := wt_sing5Vert_g (S b); omega⟩,
          by simp only [sing5Vert, decide_eq_false_iff_not]; exact (remain3_ne_i i l hli b).symm⟩
        A_m (S a) * pderiv wb (B_m (S a)) - B_m (S a) * pderiv wb (A_m (S a))).det := by
  intro i' S t_i
  let J₄ : Matrix (Fin 4) (Fin 4) (MvPolynomial (FreeVert i) K) :=
    Matrix.of fun a b ↦
      A_m (l.succAbove b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (B_m (l.succAbove b)) -
      B_m (l.succAbove b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (A_m (l.succAbove b))
  have hJ4_row : ∀ q : Fin 4, q ≠ i' → J₄ i' q = 0 := by
    intro q hqi
    dsimp only [J₄, Matrix.of_apply]
    rw [biV11_natAdd7_partner_g i l hli]
    obtain ⟨hA0, hB0⟩ := hrow q hqi
    rw [hA0, hB0, mul_zero, mul_zero, sub_self]
  have hJ4_det := det_fin4_single_row J₄ i' hJ4_row
  have hJ4_diag : J₄ i' i' = A_m i * pderiv t_i (B_m i) - B_m i * pderiv t_i (A_m i) := by
    dsimp only [J₄, Matrix.of_apply]
    rw [biV11_natAdd7_partner_g i l hli, succAbove_partnerIdx i l hli]
  have hJ3_mat : (Matrix.of fun b a : Fin 3 ↦ J₄ (i'.succAbove b) (i'.succAbove a)) =
      Matrix.of fun b a : Fin 3 ↦
        let wb : FreeVert i := ⟨⟨sing5Vert (S b), by have := wt_sing5Vert_g (S b); omega⟩,
          by simp only [sing5Vert, decide_eq_false_iff_not]; exact (remain3_ne_i i l hli b).symm⟩
        A_m (S a) * pderiv wb (B_m (S a)) - B_m (S a) * pderiv wb (A_m (S a)) := by
    refine Matrix.ext fun b a ↦ ?_
    dsimp only [J₄, Matrix.of_apply]
    rw [biV11_natAdd7_succAbove_g i l hli b]
    rfl
  show J₄.det = _
  rw [hJ4_det, hJ4_diag, hJ3_mat]

private lemma j4_det_eq_diag_mul_j3_g [Infinite K] [CharZero K]
    (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) (i l : Fin 5) (hli : l ≠ i) :
    let _i' := partnerIdx i l hli
    let S := remain3 i l hli
    let A_m (m : Fin 5) : MvPolynomial (FreeVert i) K := restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)
    let B_m (m : Fin 5) : MvPolynomial (FreeVert i) K := -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) m)
    let t_i_vert : Vertex 5 := fun j ↦ decide (j ≠ i ∧ j ≠ l)
    let t_i : FreeVert i := ⟨⟨t_i_vert, by dsimp [t_i_vert]; rw [wt_t_i_vert_g i l hli]; decide⟩, by simp [t_i_vert]⟩
    (Matrix.of fun a b : Fin 4 ↦
      biD11 R r₁ r₂ r₃ i l (Fin.natAdd 7 b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (biN11 R r₁ r₂ r₃ i l hli (Fin.natAdd 7 b)) -
      biN11 R r₁ r₂ r₃ i l hli (Fin.natAdd 7 b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (biD11 R r₁ r₂ r₃ i l (Fin.natAdd 7 b))).det =
      (A_m i * pderiv t_i (B_m i) - B_m i * pderiv t_i (A_m i)) *
      (Matrix.of fun b a : Fin 3 ↦
        let wb : FreeVert i := ⟨⟨sing5Vert (S b), by have := wt_sing5Vert_g (S b); omega⟩,
          by simp only [sing5Vert, decide_eq_false_iff_not]; exact (remain3_ne_i i l hli b).symm⟩
        A_m (S a) * pderiv wb (B_m (S a)) - B_m (S a) * pderiv wb (A_m (S a))).det := by
  intro _i' S A_m B_m t_i_vert t_i
  have hmat : (Matrix.of fun a b : Fin 4 ↦
      biD11 R r₁ r₂ r₃ i l (Fin.natAdd 7 b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (biN11 R r₁ r₂ r₃ i l hli (Fin.natAdd 7 b)) -
      biN11 R r₁ r₂ r₃ i l hli (Fin.natAdd 7 b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (biD11 R r₁ r₂ r₃ i l (Fin.natAdd 7 b))) =
      Matrix.of fun a b : Fin 4 ↦
        A_m (l.succAbove b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (B_m (l.succAbove b)) -
        B_m (l.succAbove b) * pderiv (biV11 i l hli (Fin.natAdd 7 a)) (A_m (l.succAbove b)) := by
    refine Matrix.ext fun a b ↦ ?_
    dsimp only [Matrix.of_apply]
    rw [biD11_natAdd7_g, biN11_natAdd7_g]
  rw [hmat]
  refine j4_det_eq_diag_mul_j3_abstract i l hli A_m B_m fun q hqi ↦ ?_
  have ht_true : t_i.1.1 (l.succAbove q) = true := by
    have hne_i : l.succAbove q ≠ i := fun h ↦ hqi (Fin.succAbove_right_injective (h.trans (succAbove_partnerIdx i l hli).symm))
    have hne_l : l.succAbove q ≠ l := Fin.succAbove_ne l q
    simp [t_i, t_i_vert, hne_i, hne_l]
  exact pderiv_restBi_lower_eq_zero_g R r₁ r₂ r₃ i (l.succAbove q) t_i ht_true

private lemma j11_det_eq_j4_mul_j3_g [Infinite K] [CharZero K]
    (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) (i l : Fin 5) (hli : l ≠ i) :
    let _i' := partnerIdx i l hli
    let S := remain3 i l hli
    let A_m (m : Fin 5) : MvPolynomial (FreeVert i) K := restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)
    let B_m (m : Fin 5) : MvPolynomial (FreeVert i) K := -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) m)
    let t_i_vert : Vertex 5 := fun j ↦ decide (j ≠ i ∧ j ≠ l)
    let t_i : FreeVert i := ⟨⟨t_i_vert, by dsimp [t_i_vert]; rw [wt_t_i_vert_g i l hli]; decide⟩, by simp [t_i_vert]⟩
    (Matrix.of fun a b : Fin 11 ↦
      biD11 R r₁ r₂ r₃ i l b * pderiv (biV11 i l hli a) (biN11 R r₁ r₂ r₃ i l hli b) -
      biN11 R r₁ r₂ r₃ i l hli b * pderiv (biV11 i l hli a) (biD11 R r₁ r₂ r₃ i l b)).det =
      (A_m i * pderiv t_i (B_m i) - B_m i * pderiv t_i (A_m i)) *
      (Matrix.of fun b a : Fin 3 ↦
        let wb : FreeVert i := ⟨⟨sing5Vert (S b), by have := wt_sing5Vert_g (S b); omega⟩,
          by simp only [sing5Vert, decide_eq_false_iff_not]; exact (remain3_ne_i i l hli b).symm⟩
        A_m (S a) * pderiv wb (B_m (S a)) - B_m (S a) * pderiv wb (A_m (S a))).det :=
  (j11_det_eq_j4_g R r₁ r₂ r₃ i l hli).trans (j4_det_eq_diag_mul_j3_g R r₁ r₂ r₃ i l hli)

set_option maxHeartbeats 1200000 in
/-- **Step 7 (Extracted Jacobian Collapse):** once `clearEval (biN11 ...) (biD11 ...) (specTopAt11 ...) = 0`
on `B_i` for `i ≠ 2` and `l := chooseL i qA`, the `11 × 11` Jacobian determinant splits as
`J₁₁.det = J₄.det = J₄ i' i' * J₃.det ≠ 0`, forcing **`specTopAt11 i' r₂ r₃ c₀ R = 0`**! -/
private theorem specTopAt11_eq_zero_of_clearEval [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    {r₁ r₂ r₃ c₀ : K} (hαR : eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0)
    (hpq : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
              eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 ∨
           (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
              eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 1}) ≠ 0)
    {i : Fin 5} (hi_ne2 : i ≠ 2)
    (hclear11_zero :
      let R := complementPoly Q
      let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
      let qA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1})
      let l := chooseL i qA
      let hli := chooseL_ne hi_ne2 qA
      clearEval (biN11 R r₁ r₂ r₃ i l hli) (biD11 R r₁ r₂ r₃ i l)
        (specTopAt11 (partnerIdx i l hli) r₂ r₃ c₀ R) = 0) :
    let R := complementPoly Q
    let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
    let qA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1})
    let l := chooseL i qA
    let hli := chooseL_ne hi_ne2 qA
    specTopAt11 (partnerIdx i l hli) r₂ r₃ c₀ R = 0 := by
  dsimp only at hclear11_zero ⊢
  set R := complementPoly Q
  have hQR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hQR).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  set α := eval ![r₁, r₂, r₃] (allDegAlpha R)
  set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / α
  set r₀ := -eval ![r₁, r₂, r₃] (allDegGamma R) / α
  set qA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1})
  set l : Fin 5 := chooseL i qA
  have hli : l ≠ i := chooseL_ne hi_ne2 qA
  set i' : Fin 4 := partnerIdx i l hli
  set x : Fin 4 → K := ![r₀ + 1, r₁, r₂, r₃]
  have hAx_ne : eval x (allDegA R) ≠ 0 := by
    rw [eval_allDegA_eq R x]
    have hmid : midTriple x = ![r₁, r₂, r₃] := by funext j; fin_cases j <;> rfl
    rw [hmid]; dsimp only [x, r₀, α]
    have h1 : eval ![r₁, r₂, r₃] (allDegAlpha R) *
        (-eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R) + 1) +
        eval ![r₁, r₂, r₃] (allDegGamma R) = eval ![r₁, r₂, r₃] (allDegAlpha R) := by
      rw [mul_add, mul_div_cancel₀ _ hαR]; ring
    simpa only [Matrix.cons_val_zero, h1] using hαR
  have hbg_eq (M : InitialVertex 4) (hM : M.1 i = true) :
      oneStepBg5 R x M = layBi r₁ r₂ r₃ M := by
    have hle : Cube.weight M.1 ≤ 3 := Nat.lt_succ_iff.mp M.2
    have hpos : 1 ≤ Cube.weight M.1 := by
      have : 1 ≤ Finset.card (Finset.univ.filter fun j : Fin 5 ↦ M.1 j = true) :=
        Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩
      simpa [Cube.weight] using this
    have hc : Cube.weight M.1 = 1 ∨ Cube.weight M.1 = 2 ∨ Cube.weight M.1 = 3 := by omega
    unfold oneStepBg5 layBi
    rcases hc with h | h | h <;> simp [h, x]
  let b0 : FreeVert i → K := fun M ↦ oneStepBg5 R x M.1
  have hext_b0 : extendBi i r₁ r₂ r₃ b0 = oneStepBg5 R x := by
    funext M; unfold extendBi
    by_cases h : M.1 i = false
    · simp [h, b0]
    · have htrue : M.1 i = true := by cases h' : M.1 i <;> simp_all
      simp [h, hbg_eq M htrue]
  have hD₁₁_ne : ∀ k : Fin 11, biD11 R r₁ r₂ r₃ i l k ≠ 0 := by
    intro k; dsimp only [biD11]
    by_cases h : k.val < 7
    · simp [h]
    · simp only [h, ↓reduceDIte]
      intro h0
      have hev := congrArg (eval b0) h0
      rw [map_zero, eval_restBi, hext_b0, eval_lowerA4_oneStepBg5_g hMAR] at hev
      exact hAx_ne hev
  have hJ11_ne : (Matrix.of fun a b : Fin 11 ↦
      biD11 R r₁ r₂ r₃ i l b * pderiv (biV11 i l hli a) (biN11 R r₁ r₂ r₃ i l hli b) -
      biN11 R r₁ r₂ r₃ i l hli b * pderiv (biV11 i l hli a) (biD11 R r₁ r₂ r₃ i l b)).det ≠ 0 := by
    rw [j11_det_eq_j4_mul_j3_g R r₁ r₂ r₃ i l hli]
    exact mul_ne_zero (j4_diag_ne_zero_g hCR r₁ r₂ r₃ i l hli)
      (j3_det_ne_zero_g hQ hΔ hW0R hflat hbot hαR hpq hi_ne2)
  exact eq_zero_of_clearEval_eq_zero_of_det_ne_zero hD₁₁_ne (biV11 i l hli) hJ11_ne
    (specTopAt11 i' r₂ r₃ c₀ R).totalDegree (specTopAt11 i' r₂ r₃ c₀ R) le_rfl
    (isMultiAffine_specTopAt11 hMAR i' r₂ r₃ c₀) hclear11_zero

private theorem mul_add_mul_eq_zero_g {S : Type*} [CommRing S] {p s b a c : S}
    (h : b + c * a = 0) : p * (s * b + c * (s * a)) = 0 := by
  linear_combination p * s * h

private theorem cross_elim_of_prop_g {S : Type*} [CommRing S] {ai al bi bl c : S}
    (hcr : bi * al - bl * ai = 0) (hp : bi + c * ai = 0) :
    ai * (bl + c * al) = 0 := by
  linear_combination -hcr + al * hp

private theorem scale_mul_add_eq_zero_g {S : Type*} [CommRing S] {s r d c : S}
    (h : s * r + c * (s * d) = 0) : s * (r + c * d) = 0 := by
  linear_combination h

private theorem upper4_i_eq_topProfile_g {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (r₁ r₂ r₃ : K) (i : Fin 5) (b : FreeVert i → K) :
    upper4 (polyFn R) (extendBi i r₁ r₂ r₃ b) i =
      topProfile r₁ r₂ r₃
        (fun q ↦ eval b (-restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (i.succAbove q))) /
          eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (i.succAbove q)))) 0 := by
  have hQMAR : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMAR
  funext u
  have hle := Cube.CountingCompletion.weight_le u
  have hwt : Cube.weight (Fin.insertNth i true u : Vertex 5) = Cube.weight u + 1 := wt_ins_true_g i u
  have hcases : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
      Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
  unfold upper4 ext1
  rcases hcases with h | h | h | h | h
  · have htrue : (Fin.insertNth i true u : Vertex 5) i = true :=
      Fin.insertNth_apply_same (α := fun _ ↦ Bool) i true u
    have hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by omega
    have h1 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 1 := by omega
    simp only [hlt, ↓reduceDIte]
    simp only [extendBi, htrue, Bool.true_eq_false, ↓reduceDIte, layBi, h1, h,
      topProfile, ↓reduceIte]
  · have htrue : (Fin.insertNth i true u : Vertex 5) i = true :=
      Fin.insertNth_apply_same (α := fun _ ↦ Bool) i true u
    have hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by omega
    have h2 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 2 := by omega
    simp only [hlt, ↓reduceDIte]
    simp only [extendBi, htrue, Bool.true_eq_false, ↓reduceDIte, layBi, h2, h,
      topProfile, Nat.reduceEqDiff, ↓reduceIte]
  · have htrue : (Fin.insertNth i true u : Vertex 5) i = true :=
      Fin.insertNth_apply_same (α := fun _ ↦ Bool) i true u
    have hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by omega
    have h3 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 3 := by omega
    simp only [hlt, ↓reduceDIte]
    simp only [extendBi, htrue, Bool.true_eq_false, ↓reduceDIte, layBi, h3, h,
      topProfile, Nat.reduceEqDiff, ↓reduceIte]
  · have h4 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 := by omega
    have hlt : ¬ Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by omega
    have hmiss : missCoord (Fin.insertNth i true u : Vertex 5) = i.succAbove (lagW3Idx u) :=
      missCoord_ins_true_wt3_g i u h
    simp only [hlt, ↓reduceDIte]
    simp only [h4, ↓reduceIte, hmiss, topProfile, h, Nat.reduceEqDiff,
      lowerVal4, solve4, lower4_update_top, map_neg, eval_restBi, eval_lowerB4 hQMAR,
      eval_lowerA4 hQMAR]
  · have hlt : ¬ Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by omega
    have h4 : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4 := by omega
    simp only [hlt, ↓reduceDIte, h4, ↓reduceIte, topProfile, h, Nat.reduceEqDiff]

private theorem restBi_upper_i_prop_g [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (r₁ r₂ r₃ c₀ : K) (i : Fin 5)
    (hAm_ne : ∀ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m) ≠ 0)
    (hprop_c₀ : topB R r₁ r₂ r₃ + C c₀ * topA R r₁ r₂ r₃ = 0) :
    restBi i r₁ r₂ r₃ (upperB4 (polyFn R) i) + C c₀ * restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i) = 0 := by
  have hQMAR : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMAR
  have hslope_eq (w : Vertex 4 → K) : slope4 (polyFn R) w = eval w (pderiv top4V R) := by
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMAR top4V) w 1
    linear_combination h1
  have hprod_ne : (∏ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAm_ne m
  suffices hmul : (∏ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) *
      (restBi i r₁ r₂ r₃ (upperB4 (polyFn R) i) + C c₀ * restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i)) = 0 from
    (mul_eq_zero.mp hmul).resolve_left hprod_ne
  refine MvPolynomial.funext fun b ↦ ?_
  rw [map_zero, map_mul, map_prod]
  by_cases hlow : ∀ m : Fin 5, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0
  · have hlow' : ∀ m : Fin 5, slope4 (polyFn R) (lower4 (extendBi i r₁ r₂ r₃ b) m) ≠ 0 := fun m ↦ by
      rw [← eval_lowerA4 hQMAR, ← eval_restBi]; exact hlow m
    rw [map_add, map_mul, eval_C, eval_restBi, eval_restBi,
      eval_upperB4 hQMAR _ hlow', eval_upperA4 hQMAR _ hlow', hslope_eq,
      upper4_i_eq_topProfile_g hMAR r₁ r₂ r₃ i b]
    set y : Fin 4 → K :=
      fun q ↦ eval b (-restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (i.succAbove q))) /
        eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (i.succAbove q)))
    have hB : polyFn R (topProfile r₁ r₂ r₃ y 0) = eval y (topB R r₁ r₂ r₃) :=
      (eval_topB R r₁ r₂ r₃ y).symm
    have hA : eval (topProfile r₁ r₂ r₃ y 0) (pderiv top4V R) = eval y (topA R r₁ r₂ r₃) :=
      (eval_topA R r₁ r₂ r₃ y).symm
    have hy0 := congrArg (eval y) hprop_c₀
    rw [map_zero, map_add, map_mul, eval_C] at hy0
    rw [hB, hA]
    exact mul_add_mul_eq_zero_g hy0
  · push Not at hlow
    obtain ⟨m, hm⟩ := hlow
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul]

private theorem restBi_upperA_i_eq_clearEval_g [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (r₁ r₂ r₃ : K) (i : Fin 5)
    (hAm_ne : ∀ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m) ≠ 0) :
    restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i) =
      clearEval (fun q : Fin 4 ↦ -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (i.succAbove q)))
        (fun q : Fin 4 ↦ restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (i.succAbove q)))
        (topA R r₁ r₂ r₃) := by
  have hQMAR : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMAR
  have hslope_eq (w : Vertex 4 → K) : slope4 (polyFn R) w = eval w (pderiv top4V R) := by
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMAR top4V) w 1
    linear_combination h1
  have hprod_ne : (∏ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAm_ne m
  apply sub_eq_zero.mp
  suffices hmul : (∏ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) *
      (restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i) -
        clearEval (fun q : Fin 4 ↦ -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (i.succAbove q)))
          (fun q : Fin 4 ↦ restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (i.succAbove q)))
          (topA R r₁ r₂ r₃)) = 0 from
    (mul_eq_zero.mp hmul).resolve_left hprod_ne
  refine MvPolynomial.funext fun b ↦ ?_
  rw [map_zero, map_mul, map_prod]
  by_cases hlow : ∀ m : Fin 5, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0
  · have hlow' : ∀ m : Fin 5, slope4 (polyFn R) (lower4 (extendBi i r₁ r₂ r₃ b) m) ≠ 0 := fun m ↦ by
      rw [← eval_lowerA4 hQMAR, ← eval_restBi]; exact hlow m
    rw [map_sub, eval_restBi, eval_upperA4 hQMAR _ hlow', hslope_eq,
      upper4_i_eq_topProfile_g hMAR r₁ r₂ r₃ i b,
      eval_clearEval (isMultiAffine_topA hMAR r₁ r₂ r₃) b (fun q ↦ hlow (i.succAbove q)),
      ← eval_topA]
    have hscale : upperScale4 (polyFn R) (extendBi i r₁ r₂ r₃ b) i =
        ∏ q : Fin 4, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (i.succAbove q))) := by
      unfold upperScale4
      have hsplit : (∏ v : Vertex 4, eval (extendBi i r₁ r₂ r₃ b) (upperD4 (polyFn R) 1 i v)) =
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
            eval (extendBi i r₁ r₂ r₃ b) (upperD4 (polyFn R) 1 i v)) *
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ ¬ Cube.weight v = 3),
            eval (extendBi i r₁ r₂ r₃ b) (upperD4 (polyFn R) 1 i v)) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
      rw [hsplit]
      have hnon3 : (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ ¬ Cube.weight v = 3),
          eval (extendBi i r₁ r₂ r₃ b) (upperD4 (polyFn R) 1 i v)) = 1 := by
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hne3 : Cube.weight v ≠ 3 := (Finset.mem_filter.mp hv).2
        have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := wt_ins_true_g i v
        have hne4 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
        unfold upperD4
        by_cases hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
        · simp [hlt]
        · simp [hlt, hne4]
      rw [hnon3, mul_one]
      refine Finset.prod_bij (fun v _ ↦ lagW3Idx v) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        exact wt3_eq_of_lagW3Idx_eq_g v₁ v₂ (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 heq
      · intro q _
        exact ⟨lagW3 q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_lagW3_g q⟩, lagW3Idx_lagW3_g q⟩
      · intro v hv
        have h3 := (Finset.mem_filter.mp hv).2
        have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by rw [wt_ins_true_g, h3]
        have hlt : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hmiss : missCoord (Fin.insertNth i true v : Vertex 5) = i.succAbove (lagW3Idx v) :=
          missCoord_ins_true_wt3_g i v h3
        unfold upperD4
        simp only [hlt, ↓reduceIte]
        simp only [hwt, ↓reduceIte, hmiss, eval_restBi]
    rw [hscale, sub_self, mul_zero]
  · push Not at hlow; obtain ⟨m, hm⟩ := hlow
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul]

private theorem biN11_of_ge7_g {R : MvPolynomial (Vertex 4) K} (r₁ r₂ r₃ : K)
    (i l : Fin 5) (hli : l ≠ i) (k : Fin 11) (hk : ¬ k.val < 7) (q : Fin 4) (hq : q.val = k.val - 7) :
    biN11 R r₁ r₂ r₃ i l hli k = -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (l.succAbove q)) := by
  unfold biN11
  simp only [hk, ↓reduceDIte]
  exact congrArg (fun j : Fin 4 ↦ -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (l.succAbove j)))
    (Fin.ext hq.symm)

private theorem biD11_of_ge7_g {R : MvPolynomial (Vertex 4) K} (r₁ r₂ r₃ : K)
    (i l : Fin 5) (k : Fin 11) (hk : ¬ k.val < 7) (q : Fin 4) (hq : q.val = k.val - 7) :
    biD11 R r₁ r₂ r₃ i l k = restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (l.succAbove q)) := by
  unfold biD11
  simp only [hk, ↓reduceDIte]
  exact congrArg (fun j : Fin 4 ↦ restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (l.succAbove j)))
    (Fin.ext hq.symm)

private theorem freeVert11_of_ge7_g (i' : Fin 4) (k : Fin 11) (hk : ¬ k.val < 7)
    (q : Fin 4) (hq : q.val = k.val - 7) :
    freeVert11 i' k = lagW3 q := by
  unfold freeVert11
  simp only [hk, ↓reduceDIte]
  exact congrArg lagW3 (Fin.ext hq.symm)

private theorem upper4_lagW3_eq_g {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (r₁ r₂ r₃ : K) (i l : Fin 5) (b : FreeVert i → K) (q : Fin 4) :
    eval b (-restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) (l.succAbove q))) /
      eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) (l.succAbove q))) =
    upper4 (polyFn R) (extendBi i r₁ r₂ r₃ b) l (lagW3 q) := by
  have hQMAR : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMAR
  rw [map_neg, eval_restBi, eval_lowerB4 hQMAR, eval_restBi, eval_lowerA4 hQMAR]
  unfold upper4 ext1
  have hwt4 : Cube.weight (Fin.insertNth l true (lagW3 q) : Vertex 5) = 4 :=
    wt_ins_true_lagW3_g l q
  have hlt4 : ¬ Cube.weight (Fin.insertNth l true (lagW3 q) : Vertex 5) < 4 := by
    rw [hwt4]; decide
  have hmiss : missCoord (Fin.insertNth l true (lagW3 q) : Vertex 5) = l.succAbove q :=
    missCoord_ins_true_lagW3_g l q
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlt4)]
  simp only [hwt4, ↓reduceIte, hmiss, lowerVal4, solve4, lower4_update_top]

private theorem upper4_l_eq_bi11_g {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (r₁ r₂ r₃ : K) (i l : Fin 5) (hli : l ≠ i) (b : FreeVert i → K) :
    (fun u : Vertex 4 ↦
      match freeVert11Idx (partnerIdx i l hli) u with
      | some k => eval b (biN11 R r₁ r₂ r₃ i l hli k) / eval b (biD11 R r₁ r₂ r₃ i l k)
      | none => if Cube.weight u = 1 then r₂ else if Cube.weight u = 2 then r₃ else 0) =
    upper4 (polyFn R) (extendBi i r₁ r₂ r₃ b) l := by
  set i' : Fin 4 := partnerIdx i l hli
  have hi'_eq : l.succAbove i' = i := succAbove_partnerIdx i l hli
  funext u
  cases hidx : freeVert11Idx i' u with
  | some k =>
    have hu : freeVert11 i' k = u := freeVert11_of_idx_some i' u k hidx
    subst hu
    by_cases hk : k.val < 7
    · dsimp only [freeVert11, biN11, biD11]
      simp only [hk, ↓reduceDIte, eval_X, map_one, div_one]
      unfold upper4 ext1
      simp only [i', free_ins_lt_g i l hli ⟨k.val, hk⟩, ↓reduceDIte, extendBi,
        free_ins_false_g i l hli ⟨k.val, hk⟩]
    · set q : Fin 4 := ⟨k.val - 7, by omega⟩
      dsimp only
      rw [biN11_of_ge7_g r₁ r₂ r₃ i l hli k hk q rfl,
        biD11_of_ge7_g r₁ r₂ r₃ i l k hk q rfl,
        freeVert11_of_ge7_g i' k hk q rfl]
      exact upper4_lagW3_eq_g hMAR r₁ r₂ r₃ i l b q
  | none =>
    have hcond := (freeVert11Idx_none_iff i' u).mp hidx
    unfold upper4 ext1
    rcases hcond with rfl | ⟨hw1, hui⟩ | ⟨hw2, hui⟩
    · have h5 : Cube.weight (Fin.insertNth l true top4V : Vertex 5) = 5 := wt_ins_true_top4V_g l
      have hlt : ¬ Cube.weight (Fin.insertNth l true top4V : Vertex 5) < 4 := by omega
      have hne4 : Cube.weight (Fin.insertNth l true top4V : Vertex 5) ≠ 4 := by omega
      simp [hlt, hne4, show Cube.weight (top4V : Vertex 4) = 4 by decide]
    · have hwt2 : Cube.weight (Fin.insertNth l true u : Vertex 5) = 2 := by rw [wt_ins_true_g, hw1]
      have htrue : (Fin.insertNth l true u : Vertex 5) i = true := by
        rw [← hi'_eq, Fin.insertNth_apply_succAbove]; exact hui
      simp [hw1, extendBi, htrue, layBi, hwt2]
    · have hwt3 : Cube.weight (Fin.insertNth l true u : Vertex 5) = 3 := by rw [wt_ins_true_g, hw2]
      have htrue : (Fin.insertNth l true u : Vertex 5) i = true := by
        rw [← hi'_eq, Fin.insertNth_apply_succAbove]; exact hui
      simp [hw2, extendBi, htrue, layBi, hwt3]

private theorem eval_upper4_l_topAtPoly_eq_zero_g {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (r₁ r₂ r₃ c₀ : K) (i l : Fin 5)
    (hup_l_zero :
      restBi i r₁ r₂ r₃ (upperB4 (polyFn R) l) + C c₀ * restBi i r₁ r₂ r₃ (upperA4 (polyFn R) l) = 0)
    (b : FreeVert i → K)
    (hlow : ∀ m : Fin 5, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0) :
    eval (upper4 (polyFn R) (extendBi i r₁ r₂ r₃ b) l) (topAtPoly c₀ R) = 0 := by
  have hQMAR : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMAR
  have hlow' : ∀ m : Fin 5, slope4 (polyFn R) (lower4 (extendBi i r₁ r₂ r₃ b) m) ≠ 0 := fun m ↦ by
    rw [← eval_lowerA4 hQMAR, ← eval_restBi]; exact hlow m
  have hslope_eq (w : Vertex 4 → K) : slope4 (polyFn R) w = eval w (pderiv top4V R) := by
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMAR top4V) w 1
    linear_combination h1
  have hl_ev := congrArg (eval b) hup_l_zero
  rw [map_zero, map_add, map_mul, eval_C, eval_restBi, eval_restBi,
    eval_upperB4 hQMAR _ hlow', eval_upperA4 hQMAR _ hlow', hslope_eq] at hl_ev
  dsimp only [polyFn] at hl_ev
  have hsc := upperScale4_ne_zero hQMAR (extendBi i r₁ r₂ r₃ b) hlow' l
  unfold topAtPoly
  rw [map_add, map_mul, eval_C, eval_killVarBT, upper4_update_top]
  exact (mul_eq_zero.mp (scale_mul_add_eq_zero_g hl_ev)).resolve_left hsc

private theorem clearEval_specTopAt11_eq_zero_gen_g [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (r₁ r₂ r₃ c₀ : K) (i l : Fin 5) (hli : l ≠ i)
    (hAm_ne : ∀ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m) ≠ 0)
    (hN hD : Fin 11 → MvPolynomial (FreeVert i) K)
    (hD_nz : ∀ b, (∀ m : Fin 5, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0) →
      ∀ k : Fin 11, eval b (hD k) ≠ 0)
    (hpt : ∀ b, (∀ m : Fin 5, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0) →
      (fun u : Vertex 4 ↦
        match freeVert11Idx (partnerIdx i l hli) u with
        | some k => eval b (hN k) / eval b (hD k)
        | none => if Cube.weight u = 1 then r₂ else if Cube.weight u = 2 then r₃ else 0) =
      upper4 (polyFn R) (extendBi i r₁ r₂ r₃ b) l)
    (htop : ∀ b, (∀ m : Fin 5, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0) →
      eval (upper4 (polyFn R) (extendBi i r₁ r₂ r₃ b) l) (topAtPoly c₀ R) = 0) :
    clearEval hN hD (specTopAt11 (partnerIdx i l hli) r₂ r₃ c₀ R) = 0 := by
  have hprod_ne : (∏ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAm_ne m
  suffices hmul : (∏ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) *
      clearEval hN hD (specTopAt11 (partnerIdx i l hli) r₂ r₃ c₀ R) = 0 from
    (mul_eq_zero.mp hmul).resolve_left hprod_ne
  refine MvPolynomial.funext fun b ↦ ?_
  rw [map_zero, map_mul, map_prod]
  by_cases hlow : ∀ m : Fin 5, eval b (restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)) ≠ 0
  · rw [eval_clearEval (isMultiAffine_specTopAt11 hMAR (partnerIdx i l hli) r₂ r₃ c₀) b (hD_nz b hlow),
      eval_specTopAt11 hMAR (partnerIdx i l hli) r₂ r₃ c₀]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      ((congrArg (fun f ↦ eval f (topAtPoly c₀ R)) (hpt b hlow)).trans (htop b hlow)))
  · push Not at hlow; obtain ⟨m, hm⟩ := hlow
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul]

private theorem clearEval_specTopAt11_eq_zero_g [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (r₁ r₂ r₃ c₀ : K) (i l : Fin 5) (hli : l ≠ i)
    (hAm_ne : ∀ m : Fin 5, restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m) ≠ 0)
    (hup_l_zero :
      restBi i r₁ r₂ r₃ (upperB4 (polyFn R) l) + C c₀ * restBi i r₁ r₂ r₃ (upperA4 (polyFn R) l) = 0) :
    clearEval (biN11 R r₁ r₂ r₃ i l hli) (biD11 R r₁ r₂ r₃ i l)
      (specTopAt11 (partnerIdx i l hli) r₂ r₃ c₀ R) = 0 :=
  clearEval_specTopAt11_eq_zero_gen_g hMAR r₁ r₂ r₃ c₀ i l hli hAm_ne
    (biN11 R r₁ r₂ r₃ i l hli) (biD11 R r₁ r₂ r₃ i l)
    (fun b hlow k ↦ by
      dsimp only [biD11]
      split_ifs
      · simp
      · exact hlow _)
    (fun b _ ↦ upper4_l_eq_bi11_g hMAR r₁ r₂ r₃ i l hli b)
    (fun b hlow ↦ eval_upper4_l_topAtPoly_eq_zero_g hMAR r₁ r₂ r₃ c₀ i l hup_l_zero b hlow)

set_option maxHeartbeats 1600000 in
/-- **Core Single-Pair `(i, l)` `B_i` Collapse Theorem:**
Given `Q` in `W2Zero` with `R := complementPoly Q` satisfying `TopPropAt R` everywhere and
`wronskian2 R = 0`, for any fixed `r₃` with `eval ![a₀, r₃, t₀] (allDegAlpha R) ≠ 0` (setting
`c₀ := -β_R(a₀, r₃, t₀) / α_R(a₀, r₃, t₀)`) and ANY `(r₁, r₂)` such that:
- `eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0`,
- `(pA, qA) ≠ (0, 0)` where `pA, qA` are the `(sqExp4 {0,2}), (sqExp4 {0,1})` coeffs of `topA Q φ r₃ r₂`,
- `topA R r₁ r₂ r₃ ≠ 0`,
there exists an index `i' : Fin 4` such that **`specTopAt11 i' r₂ r₃ c₀ R = 0`**! -/
theorem exists_specTopAt11_eq_zero_of_w2Zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1R : clearedAlpha1 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0)
    (hB1R : clearedB1 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hTopR : ∀ a b c : K, TopPropAt (complementPoly Q) a b c)
    (hW2R : wronskian2 (complementPoly Q) = 0)
    {a₀ r₃ t₀ : K} (hα₀ : eval ![a₀, r₃, t₀] (allDegAlpha (complementPoly Q)) ≠ 0)
    {r₁ r₂ : K} (hαR : eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0)
    (hpq : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
              eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 ∨
           (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
              eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 1}) ≠ 0)
    (htopAR_ne : topA (complementPoly Q) r₁ r₂ r₃ ≠ 0) :
    let R := complementPoly Q
    let c₀ := -eval ![a₀, r₃, t₀] (allDegBeta R) / eval ![a₀, r₃, t₀] (allDegAlpha R)
    ∃ i' : Fin 4, specTopAt11 i' r₂ r₃ c₀ R = 0 := by
  intro R c₀
  have hQR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hQR).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hQMAR : MultiAffine4 (polyFn R) := multiAffine4_polyFn hMAR
  have hΔR : allDegDisc R = 0 := by
    unfold allDegDisc at hΔ ⊢
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
      linear_combination hΔ
    rw [hc, map_zero]
  set α := eval ![r₁, r₂, r₃] (allDegAlpha R)
  set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / α
  set r₀ := -eval ![r₁, r₂, r₃] (allDegGamma R) / α
  set pA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 2})
  set qA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1})
  set x : Fin 4 → K := ![r₀ + 1, r₁, r₂, r₃]
  have hAx_ne : eval x (allDegA R) ≠ 0 := by
    rw [eval_allDegA_eq R x]
    have hmid : midTriple x = ![r₁, r₂, r₃] := by funext j; fin_cases j <;> rfl
    rw [hmid]; dsimp only [x, r₀, α]
    have h1 : eval ![r₁, r₂, r₃] (allDegAlpha R) *
        (-eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R) + 1) +
        eval ![r₁, r₂, r₃] (allDegGamma R) = eval ![r₁, r₂, r₃] (allDegAlpha R) := by
      rw [mul_add, mul_div_cancel₀ _ hαR]; ring
    simpa only [Matrix.cons_val_zero, h1] using hαR
  -- Step 1: pick minimal nonzero homogeneous part `F := homogPartBT d₀ Ash` (`1 ≤ d₀ ≤ 4`) and find `i ≠ 2`!
  set Ash := shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)
  have hAsh_ne : Ash ≠ 0 := by
    intro h0
    apply htopAR_ne
    have hsh : shiftPolyBT (fun _ ↦ -φ) Ash = topA R r₁ r₂ r₃ := by
      dsimp only [Ash]; unfold shiftPolyBT
      rw [eval₂_eval₂_C_g]
      have hf : (fun m : Fin 4 ↦ eval₂ C (fun j ↦ X j + C (-φ)) (X m + C φ)) = X := by
        funext m; simp
      rw [hf, eval₂_eta]
    rw [← hsh, h0]; simp [shiftPolyBT]
  have hMA_Ash : ∀ m, Ash.degreeOf m ≤ 1 := fun m ↦ by
    have hdeg_le : ∀ P : MvPolynomial (Fin 4) K, (∀ j, P.degreeOf j ≤ 1) →
        (shiftPolyBT (fun _ ↦ φ) P).degreeOf m ≤ 1 := by
      intro P hP
      unfold shiftPolyBT
      rw [P.as_sum, eval₂_sum]
      refine (MvPolynomial.degreeOf_sum_le m _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine (degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le m _ _).trans ?_)
      have hterm (j : Fin 4) : ((X j + C φ : MvPolynomial (Fin 4) K) ^ s j).degreeOf m ≤
          if j = m then s m else 0 := by
        refine (MvPolynomial.degreeOf_pow_le m _ _).trans ?_
        by_cases hjm : j = m
        · subst hjm
          have h1 : (X j + C φ : MvPolynomial (Fin 4) K).degreeOf j ≤ 1 :=
            (degreeOf_add_le j _ _).trans (max_le (by simp) (by simp [degreeOf_C]))
          simpa using Nat.mul_le_mul_left (s j) h1
        · have h0 : (X j + C φ : MvPolynomial (Fin 4) K).degreeOf m = 0 :=
            Nat.eq_zero_of_le_zero ((degreeOf_add_le m _ _).trans
              (max_le (by simp [degreeOf_X, Ne.symm hjm]) (by simp [degreeOf_C])))
          simp [hjm, h0]
      calc ∑ j : Fin 4, ((X j + C φ : MvPolynomial (Fin 4) K) ^ s j).degreeOf m
          ≤ ∑ j : Fin 4, if j = m then s m else 0 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = s m := by simp
        _ ≤ 1 := (MvPolynomial.monomial_le_degreeOf m hs).trans (hP m)
    exact hdeg_le _ (isMultiAffine_topA hMAR r₁ r₂ r₃)
  have h0_Ash : homogPartBT 0 Ash = 0 := by
    have hev0 : eval 0 Ash = 0 := (eval_zero_topAB_sh_eq_zero hMAR hW0R hα1R hA1R hB1R hαR r₁).1
    ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
    by_cases hs : s.sum (fun _ e ↦ e) = 0
    · have hs0 : s = 0 := by
        ext m; by_contra hsm
        have hsm' : s m ≠ 0 := by simpa [Finsupp.zero_apply] using hsm
        have hle := Finset.single_le_sum (f := fun j : Fin 4 ↦ s j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hsm')
        change s m ≤ s.sum (fun _ e ↦ e) at hle
        omega
      subst hs0
      simp only [hs, ↓reduceIte]
      rw [← constantCoeff_eq, ← eval_zero]; exact hev0
    · simp [hs]
  have hex_d₀ : ∃ d₀ : ℕ, 1 ≤ d₀ ∧ d₀ ≤ 4 ∧ (∀ m < d₀, homogPartBT m Ash = 0) ∧ homogPartBT d₀ Ash ≠ 0 := by
    by_cases h1 : homogPartBT 1 Ash ≠ 0
    · exact ⟨1, by omega, by omega, (fun m hm ↦ by interval_cases m; exact h0_Ash), h1⟩
    push Not at h1
    by_cases h2 : homogPartBT 2 Ash ≠ 0
    · exact ⟨2, by omega, by omega, (fun m hm ↦ by interval_cases m <;> assumption), h2⟩
    push Not at h2
    by_cases h3 : homogPartBT 3 Ash ≠ 0
    · exact ⟨3, by omega, by omega, (fun m hm ↦ by interval_cases m <;> assumption), h3⟩
    push Not at h3
    by_cases h4 : homogPartBT 4 Ash ≠ 0
    · exact ⟨4, by omega, by omega, (fun m hm ↦ by interval_cases m <;> assumption), h4⟩
    push Not at h4
    exfalso; apply hAsh_ne
    ext s; rw [AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have hs := MvPolynomial.mem_support_iff.mpr hne
    have hsum_le : s.sum (fun _ e ↦ e) ≤ 4 := by
      have : s.sum (fun _ e ↦ e) = ∑ j : Fin 4, s j :=
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      rw [this]
      calc ∑ j : Fin 4, s j ≤ ∑ _ : Fin 4, 1 :=
            Finset.sum_le_sum fun j _ ↦ (MvPolynomial.monomial_le_degreeOf j hs).trans (hMA_Ash j)
        _ = 4 := by decide
    have h0 := congrArg (fun P : MvPolynomial (Fin 4) K ↦ P.coeff s) (show homogPartBT (s.sum fun _ e ↦ e) Ash = 0 by
      interval_cases (s.sum fun _ e ↦ e) <;> assumption)
    rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero] at h0
    simp only [↓reduceIte] at h0; exact hne h0
  obtain ⟨d₀, hd₀_ge, hd₀_le, hvan_Ash, hF_ne⟩ := hex_d₀
  set F := homogPartBT d₀ Ash
  have hMA_F : ∀ m, F.degreeOf m ≤ 1 := fun m ↦ by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne := MvPolynomial.mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hne
    split_ifs at hne with h
    · exact (MvPolynomial.monomial_le_degreeOf m (MvPolynomial.mem_support_iff.mpr hne)).trans (hMA_Ash m)
    · exact absurd rfl hne
  have hHom_F : F.IsHomogeneous d₀ := by
    intro s hs
    have hne := hs
    rw [coeff_homogPartBT] at hne
    split_ifs at hne with h
    · simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h
    · exact absurd rfl hne
  -- Apply `eq_zero_of_four_faces_zero` with `j₀ = 2` to obtain `i ≠ 2` and `u` with `eval (w5Vec pA qA u i) F ≠ 0`!
  have hex_iu : ∃ i : Fin 5, i ≠ 2 ∧ ∃ u : Fin 5 → K, eval (w5Vec pA qA u i) F ≠ 0 := by
    by_contra hno; push Not at hno
    exact hF_ne (eq_zero_of_four_faces_zero hpq hMA_F hHom_F hd₀_ge 2 hno)
  obtain ⟨i, hi_ne2, u₀, hu₀⟩ := hex_iu
  -- Shift `v₀ := fun k ↦ u₀ k - u₀ i` so `v₀ i = 0` AND `eval (w5Vec pA qA v₀ i) F ≠ 0`!
  set v₀ : Fin 5 → K := fun k ↦ u₀ k - u₀ i
  have hv₀_i : v₀ i = 0 := sub_self _
  have hv₀_ne : eval (w5Vec pA qA v₀ i) F ≠ 0 := by
    have heq : w5Vec pA qA v₀ i = w5Vec pA qA u₀ i := by
      have := w5Vec_add_const pA qA u₀ (-u₀ i) i
      simpa [v₀, sub_eq_add_neg] using this
    rwa [heq]
  -- Pick partner `l := chooseL i qA ≠ i` and `i' := partnerIdx i l hli`!
  set l : Fin 5 := chooseL i qA
  have hli : l ≠ i := chooseL_ne hi_ne2 qA
  set i' : Fin 4 := partnerIdx i l hli
  have hi'_eq : l.succAbove i' = i := succAbove_partnerIdx i l hli
  refine ⟨i', ?_⟩
  -- Step 2: define `A_m` and `B_m` on `FreeVert i`, check `A_m ≠ 0`, and check `restBi` of `upperB4/upperA4`!
  let A_m (m : Fin 5) : MvPolynomial (FreeVert i) K := restBi i r₁ r₂ r₃ (lowerA4 (polyFn R) m)
  let B_m (m : Fin 5) : MvPolynomial (FreeVert i) K := -restBi i r₁ r₂ r₃ (lowerB4 (polyFn R) m)
  have hbg_eq (M : InitialVertex 4) (hM : M.1 i = true) :
      oneStepBg5 R x M = layBi r₁ r₂ r₃ M := by
    have hle : Cube.weight M.1 ≤ 3 := Nat.lt_succ_iff.mp M.2
    have hpos : 1 ≤ Cube.weight M.1 := by
      have : 1 ≤ Finset.card (Finset.univ.filter fun j : Fin 5 ↦ M.1 j = true) :=
        Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩
      simpa [Cube.weight] using this
    have hc : Cube.weight M.1 = 1 ∨ Cube.weight M.1 = 2 ∨ Cube.weight M.1 = 3 := by omega
    unfold oneStepBg5 layBi
    rcases hc with h | h | h <;> simp [h, x]
  let b0 : FreeVert i → K := fun M ↦ oneStepBg5 R x M.1
  have hext_b0 : extendBi i r₁ r₂ r₃ b0 = oneStepBg5 R x := by
    funext M; unfold extendBi
    by_cases h : M.1 i = false
    · simp [h, b0]
    · have htrue : M.1 i = true := by cases h' : M.1 i <;> simp_all
      simp [h, hbg_eq M htrue]
  have hAm_ne (m : Fin 5) : A_m m ≠ 0 := by
    intro h0
    have hev := congrArg (eval b0) h0
    rw [map_zero, eval_restBi, hext_b0, eval_lowerA4_oneStepBg5_g hMAR] at hev
    exact hAx_ne hev
  -- Exact proportionality `topB R r₁ r₂ r₃ + C c₀ * topA R r₁ r₂ r₃ = 0`!
  have hprop_c₀ : topB R r₁ r₂ r₃ + C c₀ * topA R r₁ r₂ r₃ = 0 :=
    topB_add_C_mul_topA_eq_zero_of_w0_w2_topPropAt hMAR hΔR hW0R hW2R hTopR hα₀ r₁ r₂
  -- Step 3: `restBi (upperB4 i) + C c₀ * restBi (upperA4 i) = 0`!
  have hup_i_prop :
      restBi i r₁ r₂ r₃ (upperB4 (polyFn R) i) + C c₀ * restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i) = 0 :=
    restBi_upper_i_prop_g hMAR r₁ r₂ r₃ c₀ i hAm_ne hprop_c₀
  -- Step 4: `restBi (upperA4 i) ≠ 0` by comparing with `clearEval` along `pertCurve v₀ 0`!
  have hupA_i_eq_clear :
      restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i) =
        clearEval (fun q : Fin 4 ↦ B_m (i.succAbove q)) (fun q : Fin 4 ↦ A_m (i.succAbove q))
          (topA R r₁ r₂ r₃) :=
    restBi_upperA_i_eq_clearEval_g hMAR r₁ r₂ r₃ i hAm_ne
  have hupA_i_ne : restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i) ≠ 0 := by
    -- Evaluate along `f_ps M := C (oneStepBg5 R x M.1) + pertCurve v₀ 0 M.1`!
    let f_ps : FreeVert i → PowerSeries K :=
      fun M ↦ PowerSeries.C (oneStepBg5 R x M.1) + pertCurve v₀ 0 M.1
    have hpert_true (M : InitialVertex 4) (hM : M.1 i = true) : pertCurve v₀ 0 M = 0 := by
      unfold pertCurve
      have h2 : (if M.1 = w0Vert5 then PowerSeries.C (0 : K) * PowerSeries.X ^ 2 else 0) = 0 := by
        split_ifs <;> simp
      rw [h2, add_zero]
      by_cases hw1 : Cube.weight M.1 = 1
      · have hidx : singV5Idx M.1 = i := singV5Idx_of_true_wt1_g i M.1 hM hw1
        simp [hw1, hidx, hv₀_i]
      · simp [hw1]
    have hrest_ps (P : MvPolynomial (InitialVertex 4) K) :
        eval₂ PowerSeries.C f_ps (restBi i r₁ r₂ r₃ P) =
          eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 R x M) + pertCurve v₀ 0 M) P := by
      induction P using MvPolynomial.induction_on with
      | C r => simp [restBi]
      | add p q hp hq => rw [map_add, eval₂_add, eval₂_add, hp, hq]
      | mul_X p M ih =>
        rw [map_mul, eval₂_mul, eval₂_mul, ih]
        congr 1
        unfold restBi; rw [coe_eval₂Hom, eval₂_X, eval₂_X]
        by_cases h : M.1 i = false
        · simp [h, f_ps]
        · have htrue : M.1 i = true := by cases h' : M.1 i <;> simp_all
          simp [h, hbg_eq M htrue, hpert_true M htrue]
    have hA_c0 (m : Fin 5) :
        PowerSeries.coeff 0 (eval₂ PowerSeries.C f_ps (A_m m)) = eval x (allDegA R) := by
      dsimp only [A_m]; rw [hrest_ps]
      have h0 : ∀ P : MvPolynomial (InitialVertex 4) K,
          PowerSeries.coeff 0 (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 R x M) + pertCurve v₀ 0 M) P) =
            eval (oneStepBg5 R x) P := by
        intro P; induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [eval₂_add, map_add, map_add, hp, hq]
        | mul_X p M ih =>
          rw [eval₂_mul, eval₂_X, ps_coeff_mul_0, ih, map_mul, eval_X, map_add,
            PowerSeries.coeff_zero_C, pertCurve_coeff0, add_zero]
      rw [h0, eval_lowerA4_oneStepBg5_g hMAR]
    have hZ_eq (m : Fin 5) :
        eval₂ PowerSeries.C f_ps (B_m m) * (eval₂ PowerSeries.C f_ps (A_m m))⁻¹ =
          genLowerZ R x (pertCurve v₀ 0) m := by
      dsimp only [A_m, B_m]; unfold genLowerZ
      rw [eval₂_neg, hrest_ps, hrest_ps, neg_mul]
    have hev_upA :
        eval₂ PowerSeries.C f_ps (restBi i r₁ r₂ r₃ (upperA4 (polyFn R) i)) =
          (∏ q : Fin 4, eval₂ PowerSeries.C f_ps (A_m (i.succAbove q))) *
            genUpASer R x (pertCurve v₀ 0) i := by
      rw [hupA_i_eq_clear, eval₂_PS_clearEval (isMultiAffine_topA hMAR r₁ r₂ r₃) f_ps
        (fun q ↦ by rw [hA_c0]; exact hAx_ne)]
      congr 1
      simp_rw [hZ_eq]
      have hshift := (genUp_pertCurve_eq_shifted hMAR r₀ 1 r₁ r₂ r₃ φ v₀ 0 i (Or.inl rfl)).1
      rw [hshift, hv₀_i, map_zero, zero_mul, zero_mul, add_zero]
      unfold shiftPolyBT
      rw [eval₂_eval₂_C_g]
      have harg : (fun m : Fin 4 ↦ eval₂ PowerSeries.C
            (fun q ↦ genLowerZ R x (pertCurve v₀ 0) (i.succAbove q) - PowerSeries.C φ)
            (X m + C φ)) =
          (fun q : Fin 4 ↦ genLowerZ R x (pertCurve v₀ 0) (i.succAbove q)) :=
        funext fun q ↦ by rw [eval₂_add, eval₂_X, eval₂_C, sub_add_cancel]
      rw [harg]
    have hgenUp_ne : genUpASer R x (pertCurve v₀ 0) i ≠ 0 := by
      have hshift := (genUp_pertCurve_eq_shifted hMAR r₀ 1 r₁ r₂ r₃ φ v₀ 0 i (Or.inl rfl)).1
      rw [hshift, hv₀_i, map_zero, zero_mul, zero_mul, add_zero]
      have hlow_c (q : Fin 4) :=
        genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot (one_ne_zero) hαR v₀ 0 (i.succAbove q)
      have hc2d := (coeff_eval₂_PS_of_minDeg2
        (f := fun q : Fin 4 ↦ genLowerZ R x (pertCurve v₀ 0) (i.succAbove q) - PowerSeries.C φ)
        (fun q ↦ (hlow_c q).1) (fun q ↦ (hlow_c q).2.1) hvan_Ash).2
      have hc2_vec : (fun q : Fin 4 ↦ PowerSeries.coeff 2
          (genLowerZ R x (pertCurve v₀ 0) (i.succAbove q) - PowerSeries.C φ)) =
          fun q ↦ (-α⁻¹) * w5Vec pA qA v₀ i q := by
        funext q
        have hq := (hlow_c q).2.2
        rw [hq]
        simp only [zero_mul, zero_div, ite_self, sub_zero]
        dsimp only [w5Vec]; ring
      rw [hc2_vec] at hc2d
      have hsmul : eval (fun q ↦ (-α⁻¹) * w5Vec pA qA v₀ i q) F = (-α⁻¹) ^ d₀ * eval (w5Vec pA qA v₀ i) F := by
        rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hdeg : s.sum (fun _ e ↦ e) = d₀ := by
          have := hHom_F (MvPolynomial.mem_support_iff.mp hs)
          simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
        rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hmul_pow : (∏ m : Fin 4, ((-α⁻¹) * w5Vec pA qA v₀ i m) ^ s m) =
            (-α⁻¹) ^ (∑ m : Fin 4, s m) * ∏ m : Fin 4, w5Vec pA qA v₀ i m ^ s m := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hmul_pow, show ∑ m : Fin 4, s m = d₀ by
          rw [← hdeg]; exact (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm]
        ring
      rw [hsmul] at hc2d
      intro h0
      rw [h0, map_zero] at hc2d
      exact mul_ne_zero (pow_ne_zero d₀ (neg_ne_zero.mpr (inv_ne_zero hαR))) hv₀_ne hc2d.symm
    intro h0
    rw [h0, eval₂_zero] at hev_upA
    have hprod_ne : (∏ q : Fin 4, eval₂ PowerSeries.C f_ps (A_m (i.succAbove q))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun q _ hq0 ↦ ?_
      have := congrArg (PowerSeries.coeff 0) hq0
      rw [map_zero, hA_c0] at this; exact hAx_ne this
    exact mul_ne_zero hprod_ne hgenUp_ne hev_upA.symm
  -- Step 5: `crossPoly4 = 0` on `B_i` forces `restBi (upperB4 l) + C c₀ * restBi (upperA4 l) = 0`!
  have hup_l_zero :
      restBi i r₁ r₂ r₃ (upperB4 (polyFn R) l) + C c₀ * restBi i r₁ r₂ r₃ (upperA4 (polyFn R) l) = 0 := by
    have hcr := congrArg (restBi i r₁ r₂ r₃) (crossPoly4_eq_zero_of_consistent5 hQMAR hCR.consistent i l)
    unfold crossPoly4 at hcr
    simp only [map_sub, map_mul, map_zero] at hcr
    exact (mul_eq_zero.mp (cross_elim_of_prop_g hcr hup_i_prop)).resolve_left hupA_i_ne
  -- Step 6: Identify `restBi (upperB4 l) + C c₀ * restBi (upperA4 l)` with `clearEval (biN11 ...) (biD11 ...) (specTopAt11 ...)`!
  have hclear11_zero :
      clearEval (biN11 R r₁ r₂ r₃ i l hli) (biD11 R r₁ r₂ r₃ i l)
        (specTopAt11 i' r₂ r₃ c₀ R) = 0 :=
    clearEval_specTopAt11_eq_zero_g hMAR r₁ r₂ r₃ c₀ i l hli hAm_ne hup_l_zero
  -- Step 7: Extracted `11 × 11` Jacobian collapse (`J₁₁.det = J₄ i' i' * J₃.det ≠ 0`)!
  exact specTopAt11_eq_zero_of_clearEval hQ hΔ hW0R hflat hbot hαR hpq hi_ne2 hclear11_zero

/-! ### 6. Five-Point Pigeonhole & Unconditional `topA Q = 0 ∧ topB Q = 0` inside `W2Zero` -/

/-- Pick `c : K` such that a nonzero 3-variable polynomial `P` does not vanish identically when its
slot `idx : Fin 3` is fixed to `c` (avoiding any finite bad set `bad`). -/
private theorem exists_slice_ne_zero_3 [Infinite K] (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0) :
    (Set.Finite {r : K | eval₂Hom C ![X (0 : Fin 2), C r, X 1] P = 0}) ∧
    (Set.Finite {r : K | eval₂Hom C ![X (0 : Fin 2), X 1, C r] P = 0}) := by
  classical
  have hfin_aux (e : Fin 3 → MvPolynomial (Fin 2) (Polynomial K))
      (hspec : ∀ r : K, MvPolynomial.map (Polynomial.evalRingHom r) (eval₂Hom (C.comp Polynomial.C) e P) =
        eval₂Hom C (fun j ↦ MvPolynomial.map (Polynomial.evalRingHom r) (e j)) P)
      (hne : eval₂Hom (C.comp Polynomial.C) e P ≠ 0) :
      Set.Finite {r : K | eval₂Hom C (fun j ↦ MvPolynomial.map (Polynomial.evalRingHom r) (e j)) P = 0} := by
    set Q := eval₂Hom (C.comp Polynomial.C) e P
    have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨s, hs⟩ := hsupp
    have hcs : Q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    refine (Q.coeff s).roots.toFinset.finite_toSet.subset fun r hr ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hcs]
    have h0 : MvPolynomial.map (Polynomial.evalRingHom r) Q = 0 := by rw [hspec r]; exact hr
    have := congrArg (fun F : MvPolynomial (Fin 2) K ↦ F.coeff s) h0
    rw [coeff_map, AddMonoidAlgebra.coeff_zero] at this
    exact this
  constructor
  · let e1 : Fin 3 → MvPolynomial (Fin 2) (Polynomial K) := ![X 0, C Polynomial.X, X 1]
    have hne1 : eval₂Hom (C.comp Polynomial.C) e1 P ≠ 0 := by
      intro h0; apply hP; refine MvPolynomial.funext fun u ↦ ?_; rw [map_zero]
      have h1 := congrArg (fun F ↦ eval ![u 0, u 2] (MvPolynomial.map (Polynomial.evalRingHom (u 1)) F)) h0
      rw [map_zero, map_zero, coe_eval₂Hom, hom_eval₂] at h1
      have hc : (MvPolynomial.map (Polynomial.evalRingHom (u 1))).comp
          ((C : Polynomial K →+* MvPolynomial (Fin 2) (Polynomial K)).comp Polynomial.C) = C := by
        ext r; simp
      rw [hc, eval_eval₂] at h1
      have hc2 : (eval ![u 0, u 2]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
        ext r; simp
      rw [hc2] at h1
      have hf : (fun j : Fin 3 ↦ eval ![u 0, u 2] (MvPolynomial.map (Polynomial.evalRingHom (u 1)) (e1 j))) = u := by
        funext j; fin_cases j <;> simp [e1]
      rw [hf] at h1; exact h1
    have hspec1 (r : K) :
        MvPolynomial.map (Polynomial.evalRingHom r) (eval₂Hom (C.comp Polynomial.C) e1 P) =
          eval₂Hom C ![X 0, C r, X 1] P := by
      rw [coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
      have hc : (MvPolynomial.map (Polynomial.evalRingHom r)).comp
          ((C : Polynomial K →+* MvPolynomial (Fin 2) (Polynomial K)).comp Polynomial.C) = C := by
        ext x; simp
      rw [hc]
      refine congrArg (fun g ↦ eval₂ C g P) (funext fun j ↦ ?_)
      fin_cases j <;> simp [e1]
    have hfin := hfin_aux e1 (fun r ↦ by
      rw [hspec1 r]; refine congrArg (fun g ↦ eval₂Hom C g P) (funext fun j ↦ by fin_cases j <;> simp [e1])) hne1
    refine hfin.subset fun r hr ↦ ?_
    simpa [show (fun j : Fin 3 ↦ MvPolynomial.map (Polynomial.evalRingHom r) (e1 j)) = ![X 0, C r, X 1] by
      funext j; fin_cases j <;> simp [e1]] using hr
  · let e2 : Fin 3 → MvPolynomial (Fin 2) (Polynomial K) := ![X 0, X 1, C Polynomial.X]
    have hne2 : eval₂Hom (C.comp Polynomial.C) e2 P ≠ 0 := by
      intro h0; apply hP; refine MvPolynomial.funext fun u ↦ ?_; rw [map_zero]
      have h1 := congrArg (fun F ↦ eval ![u 0, u 1] (MvPolynomial.map (Polynomial.evalRingHom (u 2)) F)) h0
      rw [map_zero, map_zero, coe_eval₂Hom, hom_eval₂] at h1
      have hc : (MvPolynomial.map (Polynomial.evalRingHom (u 2))).comp
          ((C : Polynomial K →+* MvPolynomial (Fin 2) (Polynomial K)).comp Polynomial.C) = C := by
        ext r; simp
      rw [hc, eval_eval₂] at h1
      have hc2 : (eval ![u 0, u 1]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
        ext r; simp
      rw [hc2] at h1
      have hf : (fun j : Fin 3 ↦ eval ![u 0, u 1] (MvPolynomial.map (Polynomial.evalRingHom (u 2)) (e2 j))) = u := by
        funext j; fin_cases j <;> simp [e2]
      rw [hf] at h1; exact h1
    have hspec2 (r : K) :
        MvPolynomial.map (Polynomial.evalRingHom r) (eval₂Hom (C.comp Polynomial.C) e2 P) =
          eval₂Hom C ![X 0, X 1, C r] P := by
      rw [coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
      have hc : (MvPolynomial.map (Polynomial.evalRingHom r)).comp
          ((C : Polynomial K →+* MvPolynomial (Fin 2) (Polynomial K)).comp Polynomial.C) = C := by
        ext x; simp
      rw [hc]
      refine congrArg (fun g ↦ eval₂ C g P) (funext fun j ↦ ?_)
      fin_cases j <;> simp [e2]
    have hfin := hfin_aux e2 (fun r ↦ by
      rw [hspec2 r]; refine congrArg (fun g ↦ eval₂Hom C g P) (funext fun j ↦ by fin_cases j <;> simp [e2])) hne2
    refine hfin.subset fun r hr ↦ ?_
    simpa [show (fun j : Fin 3 ↦ MvPolynomial.map (Polynomial.evalRingHom r) (e2 j)) = ![X 0, X 1, C r] by
      funext j; fin_cases j <;> simp [e2]] using hr

set_option maxHeartbeats 800000 in
/-- **Unconditional Elimination of `topA Q ≠ 0` inside `HypWorldIIS2FifthFlatPropBotW2Zero K`:**
no `Q` in `HypWorldIIS2FifthFlatPropBotW2Zero K` can have `topA Q x₀ x₁ x₂ ≠ 0` at any
`GenericPoleTriple Q x₀ x₁ x₂`! -/
theorem false_of_w2Zero_of_topA_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hW2 : wronskian2 Q = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (_hprop : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂))
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (htopA_ne : ∃ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ ∧ topA Q x₀ x₁ x₂ ≠ 0) :
    False := by
  classical
  set R := complementPoly Q
  have hQR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hQR).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR_ne : allDegAlpha R ≠ 0 := by
    intro h0; rw [allDegAlpha_complementPoly] at h0
    exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  -- Apply `RevN1` + `RevS2Top`: `R` is in S2 AND satisfies `TopPropAt R` everywhere AND `wronskian2 R = 0`!
  obtain ⟨_, hα1R, hA1R, hB1R, _⟩ :=
    rev_in_S2_of_flatPropBotW2Zero_of_topA_ne_zero hQ hα hΔ hW0 hW0R hW2 hα1 hA1 hB1 hflat hbot htopA_ne
  obtain ⟨hTopR, hW2R⟩ :=
    topPropAt_rev_of_w2Zero_of_topA_ne_zero hQ hα hΔ hW0R hflat hbot hα1R hA1R hB1R htopA_ne
  -- From `htopA_ne`, one of `P1 := clearTopACoeffPoly3 Q (sqExp4 {0, 2})` or `P2 := clearTopACoeffPoly3 Q (sqExp4 {0, 1})` is nonzero!
  set P1 := clearTopACoeffPoly3 Q (sqExp4 {0, 2})
  set P2 := clearTopACoeffPoly3 Q (sqExp4 {0, 1})
  have hP12_ne : P1 ≠ 0 ∨ P2 ≠ 0 := by
    obtain ⟨x₀, x₁, x₂, hgen, hneA⟩ := htopA_ne
    obtain ⟨t₀, hαt₀, hx₀t₀⟩ := hgen
    have hrev : ((![t₀, x₂, x₁] : Fin 3 → K) ∘ Fin.rev) = ![x₁, x₂, t₀] := by
      funext i; fin_cases i <;> rfl
    have hαRt₀ : eval ![t₀, x₂, x₁] (allDegAlpha R) ≠ 0 := by
      dsimp only [R]; rw [allDegAlpha_complementPoly, eval_rename, hrev]; exact hαt₀
    have hφ_eq : -eval ![t₀, x₂, x₁] (allDegBeta R) / eval ![t₀, x₂, x₁] (allDegAlpha R) = x₀ := by
      dsimp only [R]
      rw [allDegBeta_complementPoly, allDegAlpha_complementPoly, eval_rename, eval_rename, hrev]
      field_simp [hαt₀]; linear_combination -hx₀t₀
    have hpoleQ := poleTriple_of_genericPoleTriple hMA hΔ hW0R ⟨t₀, hαt₀, hx₀t₀⟩
    obtain ⟨hA1Q, _⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat x₀ x₁ x₂ · ⟨t₀, hαt₀, hx₀t₀⟩)
    have hspan := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂) hpoleQ.1 hA1Q
    have hpq : (topA Q x₀ x₁ x₂).coeff (sqExp4 {0, 2}) ≠ 0 ∨ (topA Q x₀ x₁ x₂).coeff (sqExp4 {0, 1}) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hneA (by rw [hspan, h0.1, h0.2]; simp)
    rcases hpq with hp | hq
    · left; intro hP1
      have hv := congrArg (MvPolynomial.eval ![t₀, x₂, x₁]) hP1
      rw [map_zero, eval_clearTopACoeffPoly3 hMA _ hαRt₀, hφ_eq] at hv
      exact mul_ne_zero hαRt₀ hp hv
    · right; intro hP2
      have hv := congrArg (MvPolynomial.eval ![t₀, x₂, x₁]) hP2
      rw [map_zero, eval_clearTopACoeffPoly3 hMA _ hαRt₀, hφ_eq] at hv
      exact mul_ne_zero hαRt₀ hq hv
  -- Pick `P_* ∈ {P1, P2}` nonzero!
  obtain ⟨Pstar, hPstar_ne, hPstar_or⟩ :
      ∃ Pstar : MvPolynomial (Fin 3) K, Pstar ≠ 0 ∧ (Pstar = P1 ∨ Pstar = P2) := by
    rcases hP12_ne with h1 | h2
    · exact ⟨P1, h1, Or.inl rfl⟩
    · exact ⟨P2, h2, Or.inr rfl⟩
  -- Pick a fixed `r₃ : K` avoiding all 3 finite bad sets simultaneously!
  -- 1. `eval₂Hom C ![X 0, C r₃, X 1] Pstar ≠ 0` (so `∃ r₁' t', eval ![r₁', r₃, t'] Pstar ≠ 0`)
  -- 2. `eval₂Hom C ![X 0, X 1, C r₃] (allDegAlpha R * Pstar) ≠ 0` (nonempty Zariski-open locus in `(r₁, r₂)`)
  -- 3. `eval₂Hom C ![X 0, C r₃, X 1] (allDegAlpha R) ≠ 0` (so `c₀ := φ_R(r₃)` is well-defined)
  have hfin1 := (exists_slice_ne_zero_3 Pstar hPstar_ne).1
  have hfin2 := (exists_slice_ne_zero_3 (allDegAlpha R * Pstar) (mul_ne_zero hαR_ne hPstar_ne)).2
  have hfin3 := (exists_slice_ne_zero_3 (allDegAlpha R) hαR_ne).1
  have hbad_fin : Set.Finite
      ({r : K | eval₂Hom C ![X (0 : Fin 2), C r, X 1] Pstar = 0} ∪
       {r : K | eval₂Hom C ![X (0 : Fin 2), X 1, C r] (allDegAlpha R * Pstar) = 0} ∪
       {r : K | eval₂Hom C ![X (0 : Fin 2), C r, X 1] (allDegAlpha R) = 0}) :=
    (hfin1.union hfin2).union hfin3
  obtain ⟨r₃, hr₃⟩ := (Set.Infinite.sdiff Set.infinite_univ hbad_fin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_and, not_or] at hr₃
  obtain ⟨⟨hPstar_r3, hD_r3⟩, hα_r3⟩ := hr₃
  -- Extract witness `(a₀, t₀)` with `eval ![a₀, r₃, t₀] (allDegAlpha R) ≠ 0`, defining `c₀ = φ_R(r₃)`!
  have hex_α0 : ∃ a₀ t₀ : K, eval ![a₀, r₃, t₀] (allDegAlpha R) ≠ 0 := by
    by_contra hno; push Not at hno; apply hα_r3
    refine MvPolynomial.funext fun u ↦ ?_; rw [map_zero, coe_eval₂Hom, eval_eval₂]
    have hc : (eval u).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by ext r; simp
    rw [hc]
    have hf : (fun j : Fin 3 ↦ eval u (![X (0 : Fin 2), C r₃, X 1] j)) = ![u 0, r₃, u 1] := by
      funext j; fin_cases j <;> simp
    rw [hf]; exact hno (u 0) (u 1)
  obtain ⟨a₀, t₀, hα₀⟩ := hex_α0
  set c₀ := -eval ![a₀, r₃, t₀] (allDegBeta R) / eval ![a₀, r₃, t₀] (allDegAlpha R)
  have hβα := beta_add_const_mul_alpha_eq_zero_of_w0_w2 hW0R hW2R hα₀
  -- Also extract witness `(r₁', t')` with `eval ![r₁', r₃, t'] Pstar ≠ 0` ⇒ `topA Q c₀ t' r₃ ≠ 0`!
  have hex_topA_ne : ∃ t' : K, topA Q c₀ t' r₃ ≠ 0 := by
    have hPα_ne : eval₂Hom C ![X (0 : Fin 2), C r₃, X 1] (allDegAlpha R * Pstar) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hα_r3 hPstar_r3
    have hex_u : ∃ u : Fin 2 → K, eval u (eval₂Hom C ![X (0 : Fin 2), C r₃, X 1] (allDegAlpha R * Pstar)) ≠ 0 := by
      by_contra hno; push Not at hno; exact hPα_ne (MvPolynomial.funext fun u ↦ by rw [map_zero]; exact hno u)
    obtain ⟨u, hu⟩ := hex_u
    rw [coe_eval₂Hom, eval_eval₂] at hu
    have hc : (eval u).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by ext r; simp
    rw [hc] at hu
    have hf : (fun j : Fin 3 ↦ eval u (![X (0 : Fin 2), C r₃, X 1] j)) = ![u 0, r₃, u 1] := by
      funext j; fin_cases j <;> simp
    rw [hf] at hu
    change eval ![u 0, r₃, u 1] (allDegAlpha R * Pstar) ≠ 0 at hu
    rw [map_mul] at hu
    have hαu : eval ![u 0, r₃, u 1] (allDegAlpha R) ≠ 0 := left_ne_zero_of_mul hu
    have hPu : eval ![u 0, r₃, u 1] Pstar ≠ 0 := right_ne_zero_of_mul hu
    have hφ_c0 : -eval ![u 0, r₃, u 1] (allDegBeta R) / eval ![u 0, r₃, u 1] (allDegAlpha R) = c₀ := by
      have h1 := hβα (u 0) (u 1)
      rw [div_eq_iff hαu]; linear_combination -h1
    refine ⟨u 1, fun h0 ↦ ?_⟩
    rcases hPstar_or with rfl | rfl
    · rw [eval_clearTopACoeffPoly3 hMA _ hαu, hφ_c0, h0] at hPu; simp at hPu
    · rw [eval_clearTopACoeffPoly3 hMA _ hαu, hφ_c0, h0] at hPu; simp at hPu
  obtain ⟨t', ht'_ne⟩ := hex_topA_ne
  -- Build a single nonzero 2-var polynomial `G2(r₁, r₂)` whose nonvanishing guarantees ALL hypotheses
  -- of `exists_specTopAt11_eq_zero_of_w2Zero`!
  let A_t0 : MvPolynomial (Fin 2) K := eval₂Hom C ![X 0, X 1, C r₃, C t₀] (allDegA R)
  have hAt0_ne : A_t0 ≠ 0 := by
    intro h0
    set g := eval ![a₀, r₃, t₀] (allDegGamma R)
    set a := eval ![a₀, r₃, t₀] (allDegAlpha R)
    have hev := congrArg (eval ![(-g / a) + 1, a₀]) h0
    dsimp only [A_t0] at hev
    rw [map_zero, coe_eval₂Hom, eval_eval₂] at hev
    have hc : (eval ![(-g / a) + 1, a₀]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
      ext r; simp
    rw [hc] at hev
    have hf : (fun j : Fin 4 ↦ eval ![(-g / a) + 1, a₀] (![X 0, X 1, C r₃, C t₀] j)) =
        ![(-g / a) + 1, a₀, r₃, t₀] := by funext j; fin_cases j <;> simp
    rw [hf] at hev
    change eval ![(-g / a) + 1, a₀, r₃, t₀] (allDegA R) = 0 at hev
    rw [eval_allDegA_eq R] at hev
    have hmid : midTriple ![(-g / a) + 1, a₀, r₃, t₀] = ![a₀, r₃, t₀] := by funext j; fin_cases j <;> rfl
    rw [hmid] at hev; simp only [Matrix.cons_val_zero] at hev
    have hcalc : a * (-g / a + 1) + g = a := by rw [mul_add, mul_div_cancel₀ _ hα₀]; ring
    exact hα₀ (by linear_combination hev - hcalc)
  let G2 : MvPolynomial (Fin 2) K := eval₂Hom C ![X 0, X 1, C r₃] (allDegAlpha R * Pstar) * A_t0
  have hG2_ne : G2 ≠ 0 := mul_ne_zero hD_r3 hAt0_ne
  -- For cofinitely many `r₂ : K`, there exists `r₁ : K` with `eval ![r₁, r₂] G2 ≠ 0`!
  -- Extract 5 distinct valid `r₂` values (`Fin 5 → K`)!
  let G2_poly : MvPolynomial (Fin 1) (Polynomial K) :=
    eval₂Hom (C.comp Polynomial.C) ![X 0, C Polynomial.X] G2
  have hG2p_ne : G2_poly ≠ 0 := by
    intro h0; apply hG2_ne; refine MvPolynomial.funext fun u ↦ ?_; rw [map_zero]
    have h1 := congrArg (fun F ↦ eval (fun _ ↦ u 0) (MvPolynomial.map (Polynomial.evalRingHom (u 1)) F)) h0
    dsimp only [G2_poly] at h1
    rw [map_zero, map_zero, coe_eval₂Hom, hom_eval₂] at h1
    have hc : (MvPolynomial.map (Polynomial.evalRingHom (u 1))).comp
        ((C : Polynomial K →+* MvPolynomial (Fin 1) (Polynomial K)).comp Polynomial.C) = C := by
      ext r; simp
    rw [hc, eval_eval₂] at h1
    have hc2 : (eval (fun _ : Fin 1 ↦ u 0)).comp (C : K →+* MvPolynomial (Fin 1) K) = RingHom.id K := by
      ext r; simp
    rw [hc2] at h1
    have hf : (fun j : Fin 2 ↦ eval (fun _ : Fin 1 ↦ u 0)
        (MvPolynomial.map (Polynomial.evalRingHom (u 1)) (![X 0, C Polynomial.X] j))) = u := by
      funext j; fin_cases j <;> simp
    rw [hf] at h1; exact h1
  obtain ⟨sG, hsG⟩ := MvPolynomial.support_nonempty.mpr hG2p_ne
  have hcG_ne : G2_poly.coeff sG ≠ 0 := MvPolynomial.mem_support_iff.mp hsG
  let bad_r2 : Finset K := (G2_poly.coeff sG).roots.toFinset
  have hvalid_r2 (r₂ : K) (hr₂ : r₂ ∉ bad_r2) :
      ∃ i' : Fin 4, specTopAt11 i' r₂ r₃ c₀ R = 0 := by
    have hnz : (G2_poly.coeff sG).eval r₂ ≠ 0 := fun h0 ↦
      hr₂ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hcG_ne).mpr h0))
    have hG2_r2_ne : MvPolynomial.map (Polynomial.evalRingHom r₂) G2_poly ≠ 0 := by
      intro h0
      have := congrArg (fun F : MvPolynomial (Fin 1) K ↦ F.coeff sG) h0
      rw [coeff_map, AddMonoidAlgebra.coeff_zero] at this; exact hnz this
    have hex_r1 : ∃ r₁ : K, eval ![r₁, r₂] G2 ≠ 0 := by
      by_contra hno; push Not at hno; apply hG2_r2_ne
      refine MvPolynomial.funext fun u ↦ ?_; rw [map_zero]
      dsimp only [G2_poly]; rw [coe_eval₂Hom, hom_eval₂]
      have hc : (MvPolynomial.map (Polynomial.evalRingHom r₂)).comp
          ((C : Polynomial K →+* MvPolynomial (Fin 1) (Polynomial K)).comp Polynomial.C) = C := by
        ext r; simp
      rw [hc, eval_eval₂]
      have hc2 : (eval u).comp (C : K →+* MvPolynomial (Fin 1) K) = RingHom.id K := by ext r; simp
      rw [hc2]
      have hf : (fun j : Fin 2 ↦ eval u (MvPolynomial.map (Polynomial.evalRingHom r₂) (![X 0, C Polynomial.X] j))) =
          ![u 0, r₂] := by funext j; fin_cases j <;> simp
      rw [hf]; exact hno (u 0)
    obtain ⟨r₁, hr₁⟩ := hex_r1
    dsimp only [G2] at hr₁
    rw [map_mul] at hr₁
    have hD_ev : eval ![r₁, r₂, r₃] (allDegAlpha R * Pstar) ≠ 0 := by
      have h1 := left_ne_zero_of_mul hr₁
      rw [coe_eval₂Hom, eval_eval₂] at h1
      have hc : (eval ![r₁, r₂]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by ext r; simp
      rw [hc] at h1
      have hf : (fun j : Fin 3 ↦ eval ![r₁, r₂] (![X 0, X 1, C r₃] j)) = ![r₁, r₂, r₃] := by
        funext j; fin_cases j <;> simp
      rw [hf] at h1; exact h1
    have hα_ev : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hD_ev)
    have hP_ev : eval ![r₁, r₂, r₃] Pstar ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hD_ev)
    have hpq_ev :
        (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 ∨
        (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)) r₃ r₂).coeff (sqExp4 {0, 1}) ≠ 0 := by
      rcases hPstar_or with rfl | rfl
      · rw [eval_clearTopACoeffPoly3 hMA _ hα_ev] at hP_ev
        exact Or.inl (right_ne_zero_of_mul hP_ev)
      · rw [eval_clearTopACoeffPoly3 hMA _ hα_ev] at hP_ev
        exact Or.inr (right_ne_zero_of_mul hP_ev)
    have htopAR_ne : topA R r₁ r₂ r₃ ≠ 0 := by
      intro h0
      have h2 := right_ne_zero_of_mul hr₁
      dsimp only [A_t0] at h2; rw [coe_eval₂Hom, eval_eval₂] at h2
      have hc : (eval ![r₁, r₂]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by ext r; simp
      rw [hc] at h2
      have hf : (fun j : Fin 4 ↦ eval ![r₁, r₂] (![X 0, X 1, C r₃, C t₀] j)) = ![r₁, r₂, r₃, t₀] := by
        funext j; fin_cases j <;> simp
      rw [hf] at h2
      have hdiag : eval (fun _ ↦ t₀) (topA R r₁ r₂ r₃) = eval ![r₁, r₂, r₃, t₀] (allDegA R) :=
        (eval_diag_topA_topB_eq_allDeg hMAR r₁ r₂ r₃ t₀).1
      rw [h0, map_zero] at hdiag; exact h2 hdiag.symm
    exact exists_specTopAt11_eq_zero_of_w2Zero hQ hΔ hW0R hα1R hA1R hB1R hflat hbot hTopR hW2R
      hα₀ hα_ev hpq_ev htopAR_ne
  -- Pick 5 distinct elements `r2_vec : Fin 5 → K` outside `bad_r2`!
  obtain ⟨r2_0, h0⟩ := Infinite.exists_notMem_finset bad_r2
  obtain ⟨r2_1, h1⟩ := Infinite.exists_notMem_finset (insert r2_0 bad_r2)
  obtain ⟨r2_2, h2⟩ := Infinite.exists_notMem_finset (insert r2_1 (insert r2_0 bad_r2))
  obtain ⟨r2_3, h3⟩ := Infinite.exists_notMem_finset (insert r2_2 (insert r2_1 (insert r2_0 bad_r2)))
  obtain ⟨r2_4, h4⟩ := Infinite.exists_notMem_finset (insert r2_3 (insert r2_2 (insert r2_1 (insert r2_0 bad_r2))))
  let r2_vec : Fin 5 → K := ![r2_0, r2_1, r2_2, r2_3, r2_4]
  have hr2_inj : Function.Injective r2_vec := by
    simp only [Finset.mem_insert, not_or] at h1 h2 h3 h4
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [r2_vec] at hab <;>
      first | rfl
            | exact absurd hab h1.1 | exact absurd hab.symm h1.1
            | exact absurd hab h2.1 | exact absurd hab.symm h2.1
            | exact absurd hab h2.2.1 | exact absurd hab.symm h2.2.1
            | exact absurd hab h3.1 | exact absurd hab.symm h3.1
            | exact absurd hab h3.2.1 | exact absurd hab.symm h3.2.1
            | exact absurd hab h3.2.2.1 | exact absurd hab.symm h3.2.2.1
            | exact absurd hab h4.1 | exact absurd hab.symm h4.1
            | exact absurd hab h4.2.1 | exact absurd hab.symm h4.2.1
            | exact absurd hab h4.2.2.1 | exact absurd hab.symm h4.2.2.1
            | exact absurd hab h4.2.2.2.1 | exact absurd hab.symm h4.2.2.2.1
  have hr2_notMem : ∀ k : Fin 5, r2_vec k ∉ bad_r2 := by
    simp only [Finset.mem_insert, not_or] at h1 h2 h3 h4
    intro k; fin_cases k <;> dsimp [r2_vec]
    · exact h0
    · exact h1.2
    · exact h2.2.2
    · exact h3.2.2.2
    · exact h4.2.2.2.2
  -- By Pigeonhole `Fin 5 → Fin 4`, two distinct `r2_a ≠ r2_b` share the SAME index `i' : Fin 4`!
  let idx : Fin 5 → Fin 4 := fun k ↦ Classical.choose (hvalid_r2 (r2_vec k) (hr2_notMem k))
  have hidx_spec (k : Fin 5) : specTopAt11 (idx k) (r2_vec k) r₃ c₀ R = 0 :=
    Classical.choose_spec (hvalid_r2 (r2_vec k) (hr2_notMem k))
  obtain ⟨ka, kb, hkab, hidx_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt idx (by decide : Fintype.card (Fin 4) < Fintype.card (Fin 5))
  set i' := idx ka
  have hspec_a : specTopAt11 i' (r2_vec ka) r₃ c₀ R = 0 := hidx_spec ka
  have hspec_b : specTopAt11 i' (r2_vec kb) r₃ c₀ R = 0 := by
    have := hidx_spec kb; rwa [← hidx_eq] at this
  have hr2_ne : r2_vec ka ≠ r2_vec kb := fun heq ↦ hkab (hr2_inj heq)
  -- Now deduce `eval (topProfile c₀ t' r₃ y a) Q = 0` for ALL `y : Fin 4 → K` and ALL `a : K`!
  have hspec_eval (r₂ : K) (hsp : specTopAt11 i' r₂ r₃ c₀ R = 0)
      (a : K) (y : Fin 4 → K) (hy : y i' = r₂) :
      eval (topProfile c₀ t' r₃ (fun j ↦ y j) a) Q = 0 := by
    -- Build `z : Fin 11 → K` setting `bot4V = a`, `singV (i'.succAbove q) = y (i'.succAbove q)`,
    -- `W₂` free = `r₃`, and `lagW3 q = t'`!
    let z : Fin 11 → K := fun k ↦
      if h : k.val < 7 then
        let u := freeWtLe2 i' ⟨k.val, h⟩
        if Cube.weight u = 0 then a
        else if Cube.weight u = 1 then y (singVIdx u)
        else r₃
      else t'
    have hev := congrArg (eval z) hsp
    rw [map_zero, eval_specTopAt11 hMAR i' r₂ r₃ c₀ z, eval_topAtPoly hMAR c₀] at hev
    -- Evaluate `R = complementPoly Q` via `vertexComplement`!
    dsimp only [R] at hev
    rw [complementPoly, eval_rename] at hev
    rw [← hev]
    refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
    dsimp only [Function.comp_apply]
    have hcomp_wt : Cube.weight (vertexComplement v) = 4 - Cube.weight v := wt_vertexComplement_g v
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hcases with hw | hw | hw | hw | hw
    · have hv0 : v = bot4V := eq_bot4V_of_wt0_g v hw
      subst hv0
      have hvc : vertexComplement (bot4V : Vertex 4) = top4V := by decide
      simp [topProfile, hw, hvc]
    · have hvc_ne : vertexComplement v ≠ top4V := vc_ne_top4V_of_wt_ne0_g v (by omega)
      rw [update_of_ne hvc_ne]
      have hvc_wt : Cube.weight (vertexComplement v) = 3 := by omega
      obtain ⟨k, hk, hge7⟩ := freeVert11Idx_vc_wt1_g i' v hw
      simp [topProfile, hw, hk, z, hge7]
    · have hvc_ne : vertexComplement v ≠ top4V := vc_ne_top4V_of_wt_ne0_g v (by omega)
      rw [update_of_ne hvc_ne]
      have hvc_wt : Cube.weight (vertexComplement v) = 2 := by omega
      cases hidx : freeVert11Idx i' (vertexComplement v) with
      | none => simp [topProfile, hw, hvc_wt]
      | some k =>
        have hu : freeVert11 i' k = vertexComplement v := freeVert11_of_idx_some i' _ k hidx
        have hk7 : k.val < 7 := by
          by_contra hge
          dsimp only [freeVert11] at hu; simp only [hge, ↓reduceDIte] at hu
          have hw3 : Cube.weight (lagW3 ⟨k.val - 7, by omega⟩) = 3 := wt_lagW3_g _
          rw [hu, hvc_wt] at hw3; omega
        have hfw : freeWtLe2 i' ⟨k.val, hk7⟩ = vertexComplement v := by
          dsimp only [freeVert11] at hu; simpa [hk7] using hu
        simp [topProfile, hw, z, hk7, hfw, hvc_wt]
    · have hvc_ne : vertexComplement v ≠ top4V := vc_ne_top4V_of_wt_ne0_g v (by omega)
      rw [update_of_ne hvc_ne]
      have hvc_wt : Cube.weight (vertexComplement v) = 1 := by omega
      have hsing_eq : singVIdx (vertexComplement v) = lagW3Idx v := singVIdx_vc_g v hw
      cases hidx : freeVert11Idx i' (vertexComplement v) with
      | none =>
        have hcond := (freeVert11Idx_none_iff i' (vertexComplement v)).mp hidx
        have hi'_true : (vertexComplement v) i' = true := by
          rcases hcond with h | ⟨_, h⟩ | ⟨h2, _⟩
          · exact absurd h hvc_ne
          · exact h
          · omega
        have hidx_eq : lagW3Idx v = i' := by
          rw [← hsing_eq]; exact singVIdx_of_true_wt1_g i' (vertexComplement v) hvc_wt hi'_true
        simp [topProfile, hw, hvc_wt, hidx_eq, hy]
      | some k =>
        have hu : freeVert11 i' k = vertexComplement v := freeVert11_of_idx_some i' _ k hidx
        have hk7 : k.val < 7 := by
          by_contra hge
          dsimp only [freeVert11] at hu; simp only [hge, ↓reduceDIte] at hu
          have hw3 : Cube.weight (lagW3 ⟨k.val - 7, by omega⟩) = 3 := wt_lagW3_g _
          rw [hu, hvc_wt] at hw3; omega
        have hfw : freeWtLe2 i' ⟨k.val, hk7⟩ = vertexComplement v := by
          dsimp only [freeVert11] at hu; simpa [hk7] using hu
        simp [topProfile, hw, z, hk7, hfw, hvc_wt, hsing_eq]
    · have hv4 : v = top4V := eq_top4V_of_wt4_g v hw
      subst hv4
      have hvc : vertexComplement (top4V : Vertex 4) = bot4V := by decide
      have hvc_ne : bot4V ≠ top4V := by decide
      rw [hvc, update_of_ne hvc_ne]
      have hidx0 : freeVert11Idx i' bot4V = some 0 := freeVert11Idx_bot4V_g i'
      have hfw0 : freeWtLe2 i' 0 = bot4V := rfl
      simp [topProfile, hw, hidx0, z, hfw0, show Cube.weight (bot4V : Vertex 4) = 0 by decide]
  -- Eliminate `y i' = r₂` using `r2_vec ka ≠ r2_vec kb` (affine-linearity in `y i'`)!
  apply ht'_ne
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero]
  have htopA_zero (r₂ : K) (hsp : specTopAt11 i' r₂ r₃ c₀ R = 0) :
      eval (update y i' r₂) (topA Q c₀ t' r₃) = 0 := by
    have h1 := hspec_eval r₂ hsp 1 (update y i' r₂) (update_self i' r₂ y)
    have h0 := hspec_eval r₂ hsp 0 (update y i' r₂) (update_self i' r₂ y)
    have hdec := eval_update_of_degreeOf_le_one (hMA top4V) (topProfile c₀ t' r₃ (update y i' r₂) 0) 1
    have hupd1 : update (topProfile c₀ t' r₃ (update y i' r₂) 0) top4V 1 =
        topProfile c₀ t' r₃ (update y i' r₂) 1 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
      · rw [update_of_ne hv]
        have hle := Cube.CountingCompletion.weight_le v
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_g v h4)
        have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hc with h | h | h | h <;> simp [topProfile, h]
    have hupd0 : update (topProfile c₀ t' r₃ (update y i' r₂) 0) top4V 0 =
        topProfile c₀ t' r₃ (update y i' r₂) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
      · rw [update_of_ne hv]
    rw [hupd1, hupd0, h1, h0] at hdec
    rw [eval_topA]
    linear_combination -hdec
  have ha0 := htopA_zero (r2_vec ka) hspec_a
  have hb0 := htopA_zero (r2_vec kb) hspec_b
  have hdeg := isMultiAffine_topA hMA c₀ t' r₃ i'
  have hla := eval_update_of_degreeOf_le_one hdeg y (r2_vec ka)
  have hlb := eval_update_of_degreeOf_le_one hdeg y (r2_vec kb)
  have hly := eval_update_of_degreeOf_le_one hdeg y (y i')
  rw [update_eq_self] at hly
  rw [ha0] at hla; rw [hb0] at hlb
  have hpd_zero : eval y (pderiv i' (topA Q c₀ t' r₃)) = 0 := by
    have hmul : (r2_vec ka - r2_vec kb) * eval y (pderiv i' (topA Q c₀ t' r₃)) = 0 := by
      linear_combination hlb - hla
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hr2_ne)
  have h0_zero : eval (update y i' 0) (topA Q c₀ t' r₃) = 0 := by
    linear_combination -hla - r2_vec ka * hpd_zero
  linear_combination hly + y i' * hpd_zero + h0_zero

/-- **Unconditional `topA Q = 0 ∧ topB Q = 0` inside `HypWorldIIS2FifthFlatPropBotW2Zero K`:**
every `Q` in `HypWorldIIS2FifthFlatPropBotW2Zero K` must satisfy `topA Q = 0 ∧ topB Q = 0` on
every `GenericPoleTriple Q`! -/
theorem topAB_eq_zero_of_flatPropBotW2Zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hW2 : wronskian2 Q = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hprop : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂))
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) :
    ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0 := by
  intro x₀ x₁ x₂ hgen
  have hA0 : topA Q x₀ x₁ x₂ = 0 := by
    by_contra hne
    exact false_of_w2Zero_of_topA_ne_zero hQ hα hΔ hW0 hW0R hW2 hα1 hA1 hB1 hflat hprop hbot
      ⟨x₀, x₁, x₂, hgen, hne⟩
  refine ⟨hA0, ?_⟩
  obtain ⟨x₃, hα3, hx₃⟩ := hgen
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero]
  have hb := hbot x₀ x₁ x₂ x₃ ⟨x₃, hα3, hx₃⟩ y
  rw [hA0, map_zero, mul_zero] at hb
  exact (mul_eq_zero.mp hb.symm).resolve_left hα3

/-- **Direct Reduction of `HypWorldIIS2FifthFlatPropBotW2Zero K` to `HypWorldIIS2FifthFlatPropBotPoleVanish K`:**
combining `topAB_eq_zero_of_flatPropBotW2Zero` with `HypWorldIIS2FifthFlatPropBotPoleVanish K`
eliminates the `W2Zero` branch completely in 3 lines! -/
theorem hypWorldIIS2FifthFlatPropBotW2Zero_of_poleVanish [IsAlgClosed K] [CharZero K]
    (hPV : HypWorldIIS2FifthFlatPropBotPoleVanish K) :
    HypWorldIIS2FifthFlatPropBotW2Zero K := by
  intro Q hQ hα hΔ hW0 hW0R hW2 hα1 hA1 hB1 hflat hprop hbot hS2Z
  exact hPV Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1
    (topAB_eq_zero_of_flatPropBotW2Zero hQ hα hΔ hW0 hW0R hW2 hα1 hA1 hB1 hflat hprop hbot) hS2Z

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

