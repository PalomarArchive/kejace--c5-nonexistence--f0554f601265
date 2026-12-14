module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroRevN1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroRevS2Alg

/-!
# World II, Subcase S2, `FlatPropBotW2Zero`: Complete `TopPropAt (REV Q)`, `Sing(REV Q)`, and `G_R[W₃] = 0` (`World2S2FlatBotW2ZeroRevS2Top`)

Closes **Piece 3a** of `HypWorldIIS2FifthFlatPropBotW2Zero K` unconditionally over any algebraically
closed field `K` of characteristic `0`:

Given `Q` in `HypWorldIIS2FifthFlatPropBotW2Zero K` with `topA Q ≠ 0` at some `GenericPoleTriple`
(so `World2S2FlatBotW2ZeroRevN1.rev_in_S2_of_flatPropBotW2Zero_of_topA_ne_zero` gives `Sing(Q)`
and `R := complementPoly Q ∈ S2`):

1. **`PowerSeries` weight-1 perturbation on `R` (`Section 1`):**
   Using `allDeg_oneStep_general_series_cross_eq` at `x = ![r₀ + s, r₁, r₂, r₃]` with `u` shifting
   weight-1 vertices by `ε * v` (and optionally `w0Vert5 = ![false, true, true, true, false]` by
   `ε² * t`), computes the exact `ε²` leading coefficient of `genLowerZ R x u j - φ_R` as
   `-(q5Val pA qA v j / α_R) - (if w0Vert5 j = false then t * g_j / (s * α_R) else 0)`.
2. **4-step degree induction (`Section 2`):**
   Combines `prop_or_zero_of_q_ne_zero`, `prop_or_zero_or_twin_of_q_zero`, and
   `slope_eq_zero_of_shift_cross` (`World2S2FlatBotW2ZeroRevS2Alg`) to prove that at EVERY
   `(r₁, r₂, r₃)` with `α_R(r₁, r₂, r₃) ≠ 0` and `(pA, qA) ≠ (0, 0)`:
   - if `qA ≠ 0`: `TopPropAt R r₁ r₂ r₃` holds directly;
   - if `qA = 0`: either `TopPropAt R r₁ r₂ r₃` holds, OR `(A_sh r₁, B_sh r₁)` has leading parts
     `P₁ = C a₀ * (X 0 - X 1 + X 2), S̃₂ = C μ₀ * (X 0 - X 1 + X 2) * X 3` (`a₀ ≠ 0, μ₀ ≠ 0`)
     (or its `Fin.rev` twin).
3. **5-line `W₀ = (0, 1, 1, 1, 0)` twin kill & global `TopPropAt R` (`Section 3`):**
   The `t¹` coefficient at `ε⁶` of `B̃_R(0) * A_R(4) - B̃_R(4) * A_R(0)` forces `g₃ = 0` (resp.
   `g₀ = 0`), contradicting `[δ²] (A_sh * ∂₃ B̃_sh - B̃_sh * ∂₃ A_sh) = a₀ * μ₀ ≠ 0`!
   Concludes **`topPropAt_rev_of_w2Zero_of_topA_ne_zero : (∀ r₁ r₂ r₃, TopPropAt R r₁ r₂ r₃) ∧ wronskian2 R = 0`**.
4. **Immediate consequences on `R` (`Section 4`):**
   - **`sing_rev_of_w2Zero_of_topA_ne_zero`**: `Sing(R)` (`G_pole_R[W₂] = 0`) via
     `World2S2VPoleLineClose` + `World2S2TCorMain`.
   - **`eval_splitProfX_rev_pderiv_w3_eq_zero_of_topPropAt`**: `G_R[W₃] = 0` at every regular
     layered point of `R`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Section 1: `PowerSeries` Coefficient Extraction & Weight-1 Perturbation Setup -/

private theorem eq_bot4V_of_wt0_rst (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_rst (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem singV_singVIdx_rst (v : Vertex 4) (h : Cube.weight v = 1) : singV (singVIdx v) = v := by
  revert v h; decide

private theorem lagW3_lagW3Idx_rst (v : Vertex 4) (h : Cube.weight v = 3) : lagW3 (lagW3Idx v) = v := by
  revert v h; decide

private theorem weight_vertexComplement_rst (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem lagW3Idx_vertexComplement_of_wt1_rst (v : Vertex 4) (h : Cube.weight v = 1) :
    lagW3Idx (vertexComplement v) = singVIdx v := by
  revert v h; decide

private theorem wt_ins_true_rst (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem wt_ins_false_rst (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k false v : Vertex 5) = Cube.weight v := by
  revert k v; decide

private theorem missCoord_ins_true_wt3_rst (k : Fin 5) (v : Vertex 4) (h : Cube.weight v = 3) :
    missCoord (Fin.insertNth k true v : Vertex 5) = k.succAbove (lagW3Idx v) := by
  revert k v h; decide

private theorem wt_lagW3_rst (m : Fin 4) : Cube.weight (lagW3 m) = 3 := by
  revert m; decide

private theorem lagW3Idx_lagW3_rst (m : Fin 4) : lagW3Idx (lagW3 m) = m := by
  revert m; decide

private theorem vertexComplement_invol_rst (u : Vertex 4) :
    vertexComplement (vertexComplement u) = u := by
  revert u; decide

private theorem eval₂_eval₂_C_rst {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (g : σ → MvPolynomial τ R) (h : R →+* S) (k : τ → S) (P : MvPolynomial σ R) :
    eval₂ h k (eval₂ C g P) = eval₂ h (fun v ↦ eval₂ h k (g v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, ih]

private theorem poly_eval_eval₂_rst {σ : Type*} (f : σ → Polynomial K) (P : MvPolynomial σ K) (t : K) :
    (eval₂ Polynomial.C f P).eval t = MvPolynomial.eval (fun v ↦ (f v).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]

private theorem topA_eq_eval₂Hom (P : MvPolynomial (Vertex 4) K) (a b c : K) :
    topA P a b c = eval₂Hom C (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then C a
      else if Cube.weight v = 1 then C b
      else if Cube.weight v = 2 then C c
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) (pderiv top4V P) := by
  unfold topA; rw [aeval_def, coe_eval₂Hom]; congr 1
  funext v; unfold topSubstVec; split_ifs <;> simp

private theorem topB_eq_eval₂Hom (P : MvPolynomial (Vertex 4) K) (a b c : K) :
    topB P a b c = eval₂Hom C (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then C a
      else if Cube.weight v = 1 then C b
      else if Cube.weight v = 2 then C c
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) P := by
  unfold topB; rw [aeval_def, coe_eval₂Hom]; congr 1
  funext v; unfold topSubstVec; split_ifs <;> simp

private theorem topB_eq_eval₂Hom_kill (P : MvPolynomial (Vertex 4) K) (a b c : K) :
    topB P a b c = eval₂Hom C (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then C a
      else if Cube.weight v = 1 then C b
      else if Cube.weight v = 2 then C c
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) (killVarBT top4V P) := by
  rw [topB_eq_eval₂Hom]; unfold killVarBT
  rw [coe_eval₂Hom, eval₂_eval₂_C_rst]
  congr 1; funext v
  by_cases hv : v = top4V
  · subst hv; simp [show Cube.weight (top4V : Vertex 4) = 4 by decide]
  · simp [hv]

private theorem eval_allDegB_eq_rst (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    eval x (allDegB P) =
      eval (midTriple x) (allDegBeta P) * x 0 + eval (midTriple x) (allDegDelta P) := by
  have hsucc : (x ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
  unfold allDegB; simp only [map_add, map_mul, eval_rename, eval_X, hsucc]

private theorem eval_layer_allDegB_rst {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (y : Fin 5 → K) (hy4 : y 4 = 0) :
    eval (fun v : Vertex 4 ↦ y (weightFin5 v)) P = eval ![y 0, y 1, y 2, y 3] (allDegB P) := by
  have hprof : (fun v : Vertex 4 ↦ y (weightFin5 v)) = topProfile (y 0) (y 1) (y 2) (fun _ ↦ y 3) 0 := by
    funext v
    have hle := Cube.CountingCompletion.weight_le v
    have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hc with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h, hy4]
  rw [hprof, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA (y 0) (y 1) (y 2) (y 3)).2

private theorem oneStepBg5_eq_of_wt (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (w : Cube.InitialVertex 4) (k : Fin 5) (hk : Cube.weight w.val = k.val) :
    oneStepBg5 P x w = (![x 0, x 1, x 2, x 3, x4Val P x] : Fin 5 → K) k := by
  unfold oneStepBg5
  exact congrArg (![x 0, x 1, x 2, x 3, x4Val P x] : Fin 5 → K) (Fin.ext hk)

/-- Index `k : Fin 5` of a weight-1 5-cube vertex. -/
def singV5Idx (w : Vertex 5) : Fin 5 :=
  if w 0 then 0 else if w 1 then 1 else if w 2 then 2 else if w 3 then 3 else 4

private theorem singV5Idx_ins_true_bot_rst (k : Fin 5) :
    singV5Idx (Fin.insertNth k true bot4V : Vertex 5) = k := by
  revert k; decide

private theorem singV5Idx_ins_false_wt1_rst (j : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 1) :
    singV5Idx (Fin.insertNth j false v : Vertex 5) = j.succAbove (singVIdx v) := by
  revert j v hv; decide

/-- The palindromic weight-3 5-cube vertex `W₀ = (0, 1, 1, 1, 0)` used for the 5-line `(1, 0)` twin kill! -/
def w0Vert5 : Vertex 5 := ![false, true, true, true, false]

private theorem wt_w0Vert5_rst : Cube.weight w0Vert5 = 3 := by decide

private theorem w0Vert5_ins_true_ne_rst (k : Fin 5) (hk : k = 0 ∨ k = 4) (v : Vertex 4) :
    (Fin.insertNth k true v : Vertex 5) ≠ w0Vert5 := by
  revert k hk v; decide

private theorem w0Vert5_ins_false_iff_rst (j : Fin 5) (v : Vertex 4) :
    (Fin.insertNth j false v : Vertex 5) = w0Vert5 ↔
      (j = 0 ∧ v = lagW3 3) ∨ (j = 4 ∧ v = lagW3 0) := by
  revert j v; decide

/-- Order-2 `PowerSeries` evaluation: if every `f m` vanishes to order `< 2` (`coeff 0 = coeff 1 = 0`),
then `eval₂ PowerSeries.C f (monomial s 1)` vanishes below `2 * |s|` and has `2 * |s|`-th
coefficient equal to `eval (fun m ↦ coeff 2 (f m)) (monomial s 1)`. -/
private theorem coeff_eval₂_PS_monomial_minDeg2 {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : σ → PowerSeries K} (hf0 : ∀ m, PowerSeries.coeff 0 (f m) = 0)
    (hf1 : ∀ m, PowerSeries.coeff 1 (f m) = 0) (s : σ →₀ ℕ) :
    (∀ n < 2 * s.sum (fun _ e ↦ e),
      PowerSeries.coeff n (eval₂ PowerSeries.C f (monomial s (1 : K))) = 0) ∧
    PowerSeries.coeff (2 * s.sum (fun _ e ↦ e)) (eval₂ PowerSeries.C f (monomial s (1 : K))) =
      MvPolynomial.eval (fun m ↦ PowerSeries.coeff 2 (f m)) (monomial s (1 : K)) := by
  classical
  induction s using Finsupp.induction_linear with
  | zero =>
    simp only [Finsupp.sum_zero_index, mul_zero, monomial_zero', eval₂_one, map_one,
      PowerSeries.coeff_zero_one]
    exact ⟨fun n hn ↦ by omega, trivial⟩
  | single a e =>
    have hs_sum : (Finsupp.single a e).sum (fun _ n ↦ n) = e := Finsupp.sum_single_index rfl
    have hs_p1 : ((Finsupp.single a e).prod fun n k ↦ f n ^ k) = f a ^ e :=
      Finsupp.prod_single_index (pow_zero _)
    have hs_p2 : ((Finsupp.single a e).prod fun n k ↦ (PowerSeries.coeff 2 (f n)) ^ k) =
        (PowerSeries.coeff 2 (f a)) ^ e :=
      Finsupp.prod_single_index (pow_zero _)
    rw [eval₂_monomial, eval_monomial, map_one, one_mul, one_mul, hs_sum, hs_p1, hs_p2]
    clear hs_sum hs_p1 hs_p2
    induction e with
    | zero =>
      simp only [mul_zero, pow_zero, PowerSeries.coeff_zero_one]
      exact ⟨fun n hn ↦ by omega, trivial⟩
    | succ k ih =>
      rw [pow_succ, pow_succ]
      constructor
      · intro n hn
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : x.2 < 2
        · have hx2' : x.2 = 0 ∨ x.2 = 1 := by omega
          rcases hx2' with h0 | h1
          · rw [h0, hf0 a, mul_zero]
          · rw [h1, hf1 a, mul_zero]
        · rw [ih.1 x.1 (by omega), zero_mul]
      · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2 * k, 2)]
        · rw [ih.2]
        · rintro ⟨a', b'⟩ hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases hb2 : b' < 2
          · have hb2' : b' = 0 ∨ b' = 1 := by omega
            rcases hb2' with h0 | h1
            · rw [h0, hf0 a, mul_zero]
            · rw [h1, hf1 a, mul_zero]
          · have ha' : a' < 2 * k := by
              simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
            rw [ih.1 a' ha', zero_mul]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  | add s₁ s₂ ih₁ ih₂ =>
    have hmul : (monomial (s₁ + s₂) (1 : K) : MvPolynomial σ K) =
        monomial s₁ 1 * monomial s₂ 1 := by rw [monomial_mul_monomial, one_mul]
    have hsum : (s₁ + s₂).sum (fun _ e ↦ e) = s₁.sum (fun _ e ↦ e) + s₂.sum (fun _ e ↦ e) :=
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [hmul, eval₂_mul, hsum]
    constructor
    · intro n hn
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxs := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < 2 * s₁.sum (fun _ e ↦ e)
      · rw [ih₁.1 x.1 h1, zero_mul]
      · rw [ih₂.1 x.2 (by omega), mul_zero]
    · rw [PowerSeries.coeff_mul,
        Finset.sum_eq_single (2 * s₁.sum (fun _ e ↦ e), 2 * s₂.sum (fun _ e ↦ e))]
      · rw [ih₁.2, ih₂.2, map_mul]
      · rintro ⟨a', b'⟩ hab hne
        have hxs := Finset.mem_antidiagonal.mp hab
        by_cases h1 : a' < 2 * s₁.sum (fun _ e ↦ e)
        · rw [ih₁.1 a' h1, zero_mul]
        · have h2 : b' < 2 * s₂.sum (fun _ e ↦ e) := by
            simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
          rw [ih₂.1 b' h2, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

/-- Order-2 leading-term extraction for any polynomial `F` with `homogPartBT m F = 0` for `m < d`. -/
theorem coeff_eval₂_PS_of_minDeg2 {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : σ → PowerSeries K} (hf0 : ∀ m, PowerSeries.coeff 0 (f m) = 0)
    (hf1 : ∀ m, PowerSeries.coeff 1 (f m) = 0)
    {F : MvPolynomial σ K} {d : ℕ} (hvan : ∀ m < d, homogPartBT m F = 0) :
    (∀ n < 2 * d, PowerSeries.coeff n (eval₂ PowerSeries.C f F) = 0) ∧
    PowerSeries.coeff (2 * d) (eval₂ PowerSeries.C f F) =
      MvPolynomial.eval (fun m ↦ PowerSeries.coeff 2 (f m)) (homogPartBT d F) := by
  classical
  have hge (s : σ →₀ ℕ) (hs : s ∈ F.support) : d ≤ s.sum (fun _ e ↦ e) := by
    by_contra hlt; push Not at hlt
    have h0 := congrArg (fun P : MvPolynomial σ K ↦ P.coeff s) (hvan _ hlt)
    rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero] at h0
    simp only [↓reduceIte] at h0
    exact (mem_support_iff.mp hs) h0
  have hdecomp (n : ℕ) :
      PowerSeries.coeff n (eval₂ PowerSeries.C f F) =
        ∑ s ∈ F.support, F.coeff s * PowerSeries.coeff n (eval₂ PowerSeries.C f (monomial s (1 : K))) := by
    conv_lhs => rw [F.as_sum, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmon : monomial s (F.coeff s) = C (F.coeff s) * monomial s (1 : K) := by
      rw [C_mul_monomial, mul_one]
    rw [hmon, eval₂_mul, eval₂_C, PowerSeries.coeff_C_mul]
  constructor
  · intro n hn
    rw [hdecomp n]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hds := hge s hs
    rw [(coeff_eval₂_PS_monomial_minDeg2 hf0 hf1 s).1 n (by omega), mul_zero]
  · rw [hdecomp (2 * d)]
    unfold homogPartBT
    rw [map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not F.support (fun s ↦ s.sum (fun _ e ↦ e) = d)]
    have hrest : ∑ s ∈ F.support.filter (fun s ↦ ¬ s.sum (fun _ e ↦ e) = d),
        F.coeff s * PowerSeries.coeff (2 * d) (eval₂ PowerSeries.C f (monomial s (1 : K))) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hds := hge s (Finset.mem_filter.mp hs).1
      have hne := (Finset.mem_filter.mp hs).2
      rw [(coeff_eval₂_PS_monomial_minDeg2 hf0 hf1 s).1 (2 * d) (by omega), mul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd := (Finset.mem_filter.mp hs).2
    rw [← hsd, (coeff_eval₂_PS_monomial_minDeg2 hf0 hf1 s).2]
    have hmon : monomial s (F.coeff s) = C (F.coeff s) * monomial s (1 : K) := by
      rw [C_mul_monomial, mul_one]
    rw [hmon, map_mul, eval_C]

/-- The formal perturbation curve `u` shifting weight-1 vertices by `ε * v` and `w0Vert5` by `ε² * t`. -/
def pertCurve (v : Fin 5 → K) (t : K) : InitialVertex 4 → PowerSeries K :=
  fun M ↦
    (if Cube.weight M.1 = 1 then PowerSeries.C (v (singV5Idx M.1)) * PowerSeries.X else 0) +
    (if M.1 = w0Vert5 then PowerSeries.C t * PowerSeries.X ^ 2 else 0)

theorem pertCurve_coeff0 (v : Fin 5 → K) (t : K) (M : InitialVertex 4) :
    PowerSeries.coeff 0 (pertCurve v t M) = 0 := by
  unfold pertCurve
  rw [map_add]
  have h1 : PowerSeries.coeff 0 (if Cube.weight M.1 = 1 then PowerSeries.C (v (singV5Idx M.1)) * PowerSeries.X else 0) = 0 := by
    split_ifs <;> simp
  have h2 : PowerSeries.coeff 0 (if M.1 = w0Vert5 then PowerSeries.C t * PowerSeries.X ^ 2 else 0) = 0 := by
    split_ifs <;> simp [pow_two]
  rw [h1, h2, add_zero]

private theorem allDegAlpha_rev_ne_rst {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0) :
    allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0; rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_rst {Q : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc Q = 0) :
    allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

set_option maxHeartbeats 600000 in
/-- Exact formula for `eval₂ PowerSeries.C (topProfile_PS ...) Q` on a `PowerSeries` weight-3 profile! -/
private theorem eval₂_PS_topProfile_eq {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → PowerSeries K) (z : PowerSeries K) :
    eval₂ PowerSeries.C (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then PowerSeries.C x₀
      else if Cube.weight v = 1 then PowerSeries.C x₁
      else if Cube.weight v = 2 then PowerSeries.C x₂
      else if Cube.weight v = 3 then y (lagW3Idx v)
      else z) P =
    eval₂ PowerSeries.C y (topB P x₀ x₁ x₂) + z * eval₂ PowerSeries.C y (topA P x₀ x₁ x₂) := by
  let f : Vertex 4 → PowerSeries K := fun v ↦
    if Cube.weight v = 0 then PowerSeries.C x₀
    else if Cube.weight v = 1 then PowerSeries.C x₁
    else if Cube.weight v = 2 then PowerSeries.C x₂
    else if Cube.weight v = 3 then y (lagW3Idx v)
    else z
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hev := congrArg (eval₂ PowerSeries.C f) hdec
  rw [eval₂_add, eval₂_mul, eval₂_X] at hev
  have hf_top : f top4V = z := by
    dsimp only [f]; simp [show Cube.weight (top4V : Vertex 4) = 4 by decide]
  rw [hf_top] at hev
  have hB : eval₂ PowerSeries.C f (killVarBT top4V P) = eval₂ PowerSeries.C y (topB P x₀ x₁ x₂) := by
    rw [eval₂_killVarBT, topB_eq_eval₂Hom, coe_eval₂Hom, eval₂_eval₂_C_rst]
    congr 1; funext v
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight (top4V : Vertex 4) = 4 by decide]
    · rw [update_of_ne hv]
      dsimp only [f]
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h | h | h | h <;> simp [h]
  have hA : eval₂ PowerSeries.C f (pderiv top4V P) = eval₂ PowerSeries.C y (topA P x₀ x₁ x₂) := by
    have hAdeg : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have hkillA : pderiv top4V P = killVarBT top4V (pderiv top4V P) := by
      have h1 := eq_killVarBT_add_X_mul_pderiv (show (pderiv top4V P).degreeOf top4V ≤ 1 by omega)
      have h2 : pderiv top4V (pderiv top4V P) = 0 := by
        ext s; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
        have hc0 : (pderiv top4V P).coeff (s + Finsupp.single top4V 1) = 0 := by
          by_contra hne
          have hle := MvPolynomial.monomial_le_degreeOf top4V (MvPolynomial.mem_support_iff.mpr hne)
          simp [hAdeg] at hle
        rw [hc0, zero_mul]; rfl
      simpa [h2] using h1
    rw [topA_eq_eval₂Hom, coe_eval₂Hom, eval₂_eval₂_C_rst]
    conv_lhs => rw [hkillA]
    rw [eval₂_killVarBT]
    congr 1; funext v
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight (top4V : Vertex 4) = 4 by decide]
    · rw [update_of_ne hv]
      dsimp only [f]
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h | h | h | h <;> simp [h]
  rw [hev, hB, hA]

/-- Exact `coeff 0`, `coeff 1`, `coeff 2` of `genLowerZ R x (pertCurve v t) j - C φ_R`! -/
theorem genLowerZ_pertCurve_coeffs [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    {r₁ r₂ r₃ s : K} (hs : s ≠ 0)
    (hαR : eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0)
    (v : Fin 5 → K) (t : K) (j : Fin 5) :
    let R := complementPoly Q
    let α := eval ![r₁, r₂, r₃] (allDegAlpha R)
    let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / α
    let r₀ := -eval ![r₁, r₂, r₃] (allDegGamma R) / α
    let x : Fin 4 → K := ![r₀ + s, r₁, r₂, r₃]
    let pA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 2})
    let qA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1})
    let w := genLowerZ R x (pertCurve v t) j - PowerSeries.C φ
    PowerSeries.coeff 0 w = 0 ∧ PowerSeries.coeff 1 w = 0 ∧
    PowerSeries.coeff 2 w =
      -(q5Val pA qA v j / α) -
        (if j = 0 then t * eval (splitProfX R x) (pderiv (lagW3 3) R) / (s * α)
         else if j = 4 then t * eval (splitProfX R x) (pderiv (lagW3 0) R) / (s * α)
         else 0) := by
  intro R α φ r₀ x pA qA w
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMA
  have hrev_r : ((![r₁, r₂, r₃] : Fin 3 → K) ∘ Fin.rev) = ![r₃, r₂, r₁] := by
    funext i; fin_cases i <;> rfl
  have hαQ : eval ![r₃, r₂, r₁] (allDegAlpha Q) ≠ 0 := by
    rw [allDegAlpha_complementPoly, eval_rename, hrev_r] at hαR; exact hαR
  have hgenQ : GenericPoleTriple Q φ r₃ r₂ := by
    refine ⟨r₁, hαQ, ?_⟩
    dsimp only [φ, α, R]
    rw [allDegBeta_complementPoly, allDegAlpha_complementPoly, eval_rename, eval_rename, hrev_r]
    rw [div_mul_cancel₀ _ hαQ]; ring
  have hpoleQ := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgenQ
  obtain ⟨hA1Q, _⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat φ r₃ r₂ · hgenQ)
  have htopA_span : topA Q φ r₃ r₂ = C pA * b1Poly + C qA * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA φ r₃ r₂) hpoleQ.1 hA1Q
  have htopB_eq : topB Q φ r₃ r₂ = C (-r₀) * topA Q φ r₃ r₂ := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_mul, eval_C]
    have hb := hbot φ r₃ r₂ r₁ hgenQ y
    have hβQ : eval ![r₃, r₂, r₁] (allDegBeta Q) = eval ![r₁, r₂, r₃] (allDegGamma R) := by
      dsimp only [R]; rw [allDegGamma_complementPoly, eval_rename, hrev_r]
    have hαQ' : eval ![r₃, r₂, r₁] (allDegAlpha Q) = α := by
      dsimp only [α, R]; rw [allDegAlpha_complementPoly, eval_rename, hrev_r]
    rw [hβQ, hαQ'] at hb
    dsimp only [r₀]; rw [neg_div, neg_neg, div_mul_eq_mul_div, eq_div_iff hαR]
    linear_combination -hb
  -- Express `genLowerZ R x (pertCurve v t) j - C φ = -(eval₂ (update (lowerCurveSer) top4V (C φ)) R) * (A_j)⁻¹`!
  let lc := lowerCurveSer R x (pertCurve v t) j
  let Aj : PowerSeries K := eval₂ PowerSeries.C lc (pderiv top4V R)
  let Bj : PowerSeries K := eval₂ PowerSeries.C lc (killVarBT top4V R)
  have hAj_c0 : PowerSeries.coeff 0 Aj = s * α := by
    dsimp only [Aj]
    rw [coeff_zero_eval₂_PS_bt]
    have hlc0 : (fun u ↦ PowerSeries.coeff 0 (lc u)) =
        fun u ↦ ![r₀ + s, r₁, r₂, r₃, 0] (weightFin5 u) := by
      funext u; dsimp only [lc, lowerCurveSer]
      by_cases hu : u = top4V
      · subst hu; simp [show weightFin5 (top4V : Vertex 4) = 4 by decide]
      · simp only [hu, ne_eq, not_false_eq_true, ↓reduceDIte, map_add, PowerSeries.coeff_zero_C,
          pertCurve_coeff0, add_zero]
        have hle := Cube.CountingCompletion.weight_le u
        have h4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_rst u h4)
        have hc : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨ Cube.weight u = 3 := by omega
        rcases hc with h | h | h | h
        · rw [oneStepBg5_eq_of_wt R x _ 0 (by simp [wt_ins_false_rst, h])]
          have hw0 : weightFin5 u = 0 := Fin.ext (by simp [weightFin5, h]); simp [x, hw0]
        · rw [oneStepBg5_eq_of_wt R x _ 1 (by simp [wt_ins_false_rst, h])]
          have hw1 : weightFin5 u = 1 := Fin.ext (by simp [weightFin5, h]); simp [x, hw1]
        · rw [oneStepBg5_eq_of_wt R x _ 2 (by simp [wt_ins_false_rst, h])]
          have hw2 : weightFin5 u = 2 := Fin.ext (by simp [weightFin5, h]); simp [x, hw2]
        · rw [oneStepBg5_eq_of_wt R x _ 3 (by simp [wt_ins_false_rst, h])]
          have hw3 : weightFin5 u = 3 := Fin.ext (by simp [weightFin5, h]); simp [x, hw3]
    rw [hlc0, eval_pderiv_top4V_layer_allDeg hMAR]
    have hx_eq : (![![r₀ + s, r₁, r₂, r₃, 0] 0, ![r₀ + s, r₁, r₂, r₃, 0] 1,
        ![r₀ + s, r₁, r₂, r₃, 0] 2, ![r₀ + s, r₁, r₂, r₃, 0] 3] : Fin 4 → K) = x := by
      funext i; fin_cases i <;> rfl
    rw [hx_eq]
    have hA_x : eval x (allDegA R) = (r₀ + s) * α + eval ![r₁, r₂, r₃] (allDegGamma R) := by
      have h := eval_allDegA_eq R x
      have hmid : midTriple x = ![r₁, r₂, r₃] := by funext i; fin_cases i <;> rfl
      rw [hmid] at h; dsimp only [x] at h; simp only [Matrix.cons_val_zero] at h
      dsimp only [α, x]; linear_combination h
    rw [hA_x]; dsimp only [r₀, α]; rw [add_mul, neg_div, neg_mul, div_mul_cancel₀ _ hαR]; ring
  have hAj_inv : Aj * Aj⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel Aj (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hAj_c0]; exact mul_ne_zero hs hαR)
  have hAj_inv0 : PowerSeries.coeff 0 Aj⁻¹ = (s * α)⁻¹ := by
    have hm := congrArg PowerSeries.constantCoeff hAj_inv
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hAj_c0] at hm
    have hsa : s * α ≠ 0 := mul_ne_zero hs hαR
    exact eq_inv_of_mul_eq_one_right hm
  have hw_eq : w = -(eval₂ PowerSeries.C (update lc top4V (PowerSeries.C φ)) R) * Aj⁻¹ := by
    have hgl : genLowerZ R x (pertCurve v t) j = -Bj * Aj⁻¹ := by
      unfold genLowerZ
      rw [eval₂_lowerA4_eq_pderiv_top4V hMAR, eval₂_lowerB4_eq_killVarBT_top4V hMAR]
    have hdec := congrArg (eval₂ PowerSeries.C (update lc top4V (PowerSeries.C φ)))
      (eq_killVarBT_add_X_mul_pderiv (hMAR top4V))
    rw [eval₂_add, eval₂_mul, eval₂_X, update_self,
      eval₂_eq_of_degreeOf_zero_bt PowerSeries.C (degreeOf_killVarBT_self top4V R) (fun u hu ↦ update_of_ne hu _ _),
      eval₂_eq_of_degreeOf_zero_bt PowerSeries.C (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))
        (fun u hu ↦ update_of_ne hu _ _)] at hdec
    dsimp only [w]
    rw [hgl, hdec]
    calc -Bj * Aj⁻¹ - PowerSeries.C φ
        = -Bj * Aj⁻¹ - PowerSeries.C φ * (Aj * Aj⁻¹) := by rw [hAj_inv, mul_one]
      _ = -(Bj + PowerSeries.C φ * Aj) * Aj⁻¹ := by ring
  -- Now evaluate `eval₂ PowerSeries.C (update lc top4V (PowerSeries.C φ)) R`!
  let lc0 := lowerCurveSer R x (pertCurve v 0) j
  have hR_base : eval₂ PowerSeries.C (update lc0 top4V (PowerSeries.C φ)) R =
      PowerSeries.C (s * q5Val pA qA v j) * PowerSeries.X ^ 2 := by
    dsimp only [R]; unfold complementPoly
    rw [eval₂_rename]
    let yj : Fin 4 → PowerSeries K := fun k ↦ PowerSeries.C r₁ + PowerSeries.C (v (j.succAbove k)) * PowerSeries.X
    have hprof : (update lc0 top4V (PowerSeries.C φ) ∘ vertexComplement) =
        fun u : Vertex 4 ↦
          if Cube.weight u = 0 then PowerSeries.C φ
          else if Cube.weight u = 1 then PowerSeries.C r₃
          else if Cube.weight u = 2 then PowerSeries.C r₂
          else if Cube.weight u = 3 then yj (lagW3Idx u)
          else PowerSeries.C (r₀ + s) := by
      funext u; simp only [Function.comp_apply]
      have hwc := weight_vertexComplement_rst u
      have hle := Cube.CountingCompletion.weight_le u
      have hc : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
          Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
      rcases hc with h | h | h | h | h
      · have hvc : vertexComplement u = top4V := eq_top4V_of_wt4_rst _ (by omega)
        rw [hvc, update_self]; simp [h]
      · have hvc : vertexComplement u ≠ top4V := fun h4 ↦ by
          have : Cube.weight (vertexComplement u) = 4 := by rw [h4]; decide
          omega
        rw [update_of_ne hvc]; dsimp only [lc0, lowerCurveSer]
        simp only [hvc, ne_eq, not_false_eq_true, ↓reduceDIte]
        have hw5 : Cube.weight (Fin.insertNth j false (vertexComplement u) : Vertex 5) = 3 := by
          rw [wt_ins_false_rst]; omega
        rw [oneStepBg5_eq_of_wt R x _ 3 (by simp [hw5])]
        unfold pertCurve; simp [hw5, h, x]
      · have hvc : vertexComplement u ≠ top4V := fun h4 ↦ by
          have : Cube.weight (vertexComplement u) = 4 := by rw [h4]; decide
          omega
        rw [update_of_ne hvc]; dsimp only [lc0, lowerCurveSer]
        simp only [hvc, ne_eq, not_false_eq_true, ↓reduceDIte]
        have hw5 : Cube.weight (Fin.insertNth j false (vertexComplement u) : Vertex 5) = 2 := by
          rw [wt_ins_false_rst]; omega
        rw [oneStepBg5_eq_of_wt R x _ 2 (by simp [hw5])]
        unfold pertCurve; simp [hw5, h, x]
      · have hvc : vertexComplement u ≠ top4V := fun h4 ↦ by
          have : Cube.weight (vertexComplement u) = 4 := by rw [h4]; decide
          omega
        rw [update_of_ne hvc]; dsimp only [lc0, lowerCurveSer]
        simp only [hvc, ne_eq, not_false_eq_true, ↓reduceDIte]
        have hw5 : Cube.weight (Fin.insertNth j false (vertexComplement u) : Vertex 5) = 1 := by
          rw [wt_ins_false_rst]; omega
        rw [oneStepBg5_eq_of_wt R x _ 1 (by simp [hw5])]
        have hidx : singV5Idx (Fin.insertNth j false (vertexComplement u) : Vertex 5) =
            j.succAbove (lagW3Idx u) := by
          rw [singV5Idx_ins_false_wt1_rst j _ (by omega)]
          have hvc_inv : vertexComplement (vertexComplement u) = u := vertexComplement_invol_rst u
          have hlg := lagW3Idx_vertexComplement_of_wt1_rst (vertexComplement u) (by omega)
          rw [hvc_inv] at hlg; rw [hlg]
        unfold pertCurve; simp [hw5, hidx, h, x, yj]
      · have hvc : vertexComplement u ≠ top4V := fun h4 ↦ by
          have : Cube.weight (vertexComplement u) = 4 := by rw [h4]; decide
          omega
        rw [update_of_ne hvc]; dsimp only [lc0, lowerCurveSer]
        simp only [hvc, ne_eq, not_false_eq_true, ↓reduceDIte]
        have hw5 : Cube.weight (Fin.insertNth j false (vertexComplement u) : Vertex 5) = 0 := by
          rw [wt_ins_false_rst]; omega
        rw [oneStepBg5_eq_of_wt R x _ 0 (by simp [hw5])]
        unfold pertCurve; simp [hw5, h, x]
    rw [hprof, eval₂_PS_topProfile_eq hMA, htopB_eq, eval₂_mul, eval₂_C, htopA_span]
    simp only [eval₂_add, eval₂_mul, eval₂_C, b1Poly, b2Poly, eval₂_sub, eval₂_X, yj, q5Val]
    simp only [map_mul, map_add, map_sub, map_neg]
    ring
  -- Express `eval₂ PowerSeries.C (update lc top4V (C φ)) R` in terms of `hR_base` + the `t * X^2` shift!
  let E : PowerSeries K := eval₂ PowerSeries.C (update lc top4V (PowerSeries.C φ)) R
  have hE_coeffs :
      PowerSeries.coeff 0 E = 0 ∧ PowerSeries.coeff 1 E = 0 ∧
      PowerSeries.coeff 2 E =
        s * q5Val pA qA v j +
          (if j = 0 then t * eval (splitProfX R x) (pderiv (lagW3 3) R)
           else if j = 4 then t * eval (splitProfX R x) (pderiv (lagW3 0) R)
           else 0) := by
    have hsplit_j (u₀ : Vertex 4) (hu₀_top : u₀ ≠ top4V)
        (hupd : update lc top4V (PowerSeries.C φ) =
          update (update lc0 top4V (PowerSeries.C φ)) u₀
            (update lc0 top4V (PowerSeries.C φ) u₀ + PowerSeries.C t * PowerSeries.X ^ 2)) :
        PowerSeries.coeff 0 E = 0 ∧ PowerSeries.coeff 1 E = 0 ∧
        PowerSeries.coeff 2 E = s * q5Val pA qA v j + t * eval (splitProfX R x) (pderiv u₀ R) := by
      have hlin : E = eval₂ PowerSeries.C (update lc0 top4V (PowerSeries.C φ)) R +
          (PowerSeries.C t * PowerSeries.X ^ 2) *
            eval₂ PowerSeries.C (update lc0 top4V (PowerSeries.C φ)) (pderiv u₀ R) := by
        dsimp only [E]
        rw [hupd]
        have hdec := eq_killVarBT_add_X_mul_pderiv (hMAR u₀)
        have h1 := congrArg (eval₂ PowerSeries.C (update (update lc0 top4V (PowerSeries.C φ)) u₀
            (update lc0 top4V (PowerSeries.C φ) u₀ + PowerSeries.C t * PowerSeries.X ^ 2))) hdec
        have h0 := congrArg (eval₂ PowerSeries.C (update lc0 top4V (PowerSeries.C φ))) hdec
        rw [eval₂_add, eval₂_mul, eval₂_X, update_self,
          eval₂_eq_of_degreeOf_zero_bt PowerSeries.C (degreeOf_killVarBT_self u₀ R)
            (fun u hu ↦ update_of_ne hu _ _),
          eval₂_eq_of_degreeOf_zero_bt PowerSeries.C (degreeOf_pderiv_self_eq_zero_bt (hMAR u₀))
            (fun u hu ↦ update_of_ne hu _ _)] at h1
        rw [eval₂_add, eval₂_mul, eval₂_X] at h0
        linear_combination h1 - h0
      have hpd0 : PowerSeries.coeff 0
          (eval₂ PowerSeries.C (update lc0 top4V (PowerSeries.C φ)) (pderiv u₀ R)) =
          eval (splitProfX R x) (pderiv u₀ R) := by
        rw [coeff_zero_eval₂_PS_bt]
        refine congrArg (fun f ↦ eval f (pderiv u₀ R)) (funext fun u ↦ ?_)
        rw [splitProfX_eq_weightFin5]
        by_cases hu : u = top4V
        · subst hu
          have hmid : midTriple x = ![r₁, r₂, r₃] := by funext i; fin_cases i <;> rfl
          simp [show weightFin5 (top4V : Vertex 4) = 4 by decide, x4Val, φ, α, hmid]
        · rw [update_of_ne hu]; dsimp only [lc0, lowerCurveSer]
          simp only [hu, ne_eq, not_false_eq_true, ↓reduceDIte, map_add, PowerSeries.coeff_zero_C,
            pertCurve_coeff0, add_zero]
          have hle := Cube.CountingCompletion.weight_le u
          have h4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_rst u h4)
          have hc : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨ Cube.weight u = 3 := by omega
          rcases hc with h | h | h | h
          · rw [oneStepBg5_eq_of_wt R x _ 0 (by simp [wt_ins_false_rst, h])]
            have hw0 : weightFin5 u = 0 := Fin.ext (by simp [weightFin5, h]); simp [x, hw0]
          · rw [oneStepBg5_eq_of_wt R x _ 1 (by simp [wt_ins_false_rst, h])]
            have hw1 : weightFin5 u = 1 := Fin.ext (by simp [weightFin5, h]); simp [x, hw1]
          · rw [oneStepBg5_eq_of_wt R x _ 2 (by simp [wt_ins_false_rst, h])]
            have hw2 : weightFin5 u = 2 := Fin.ext (by simp [weightFin5, h]); simp [x, hw2]
          · rw [oneStepBg5_eq_of_wt R x _ 3 (by simp [wt_ins_false_rst, h])]
            have hw3 : weightFin5 u = 3 := Fin.ext (by simp [weightFin5, h]); simp [x, hw3]
      rw [hlin, hR_base]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
        simp
      · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
        simp
      · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
        have hX2 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 : PowerSeries K) = 1 := by
          rw [PowerSeries.coeff_X_pow]; simp
        have hX2m : PowerSeries.coeff 2 ((PowerSeries.X ^ 2 : PowerSeries K) *
            eval₂ PowerSeries.C (update lc0 top4V (PowerSeries.C φ)) (pderiv u₀ R)) =
            eval (splitProfX R x) (pderiv u₀ R) := by
          rw [PowerSeries.coeff_X_pow_mul']
          simp [hpd0]
        rw [hX2, mul_one, hX2m]
    by_cases hj0 : j = 0
    · subst hj0
      have hupd : update lc top4V (PowerSeries.C φ) =
          update (update lc0 top4V (PowerSeries.C φ)) (lagW3 3)
            (update lc0 top4V (PowerSeries.C φ) (lagW3 3) + PowerSeries.C t * PowerSeries.X ^ 2) := by
        funext u
        by_cases hu : u = top4V
        · subst hu
          have hne : (top4V : Vertex 4) ≠ lagW3 3 := by decide
          rw [update_self, update_of_ne hne, update_self]
        · by_cases hl : u = lagW3 3
          · subst hl
            rw [update_self, update_of_ne hu, update_of_ne hu]
            dsimp only [lc, lc0, lowerCurveSer]
            simp only [hu, ne_eq, not_false_eq_true, ↓reduceDIte]
            unfold pertCurve
            have hEq : (Fin.insertNth (0 : Fin 5) false (lagW3 3) : Vertex 5) = w0Vert5 := by decide
            simp [hEq]; ring
          · rw [update_of_ne hl, update_of_ne hu, update_of_ne hu]
            dsimp only [lc, lc0, lowerCurveSer]
            simp only [hu, ne_eq, not_false_eq_true, ↓reduceDIte]
            unfold pertCurve
            have hneW : (Fin.insertNth (0 : Fin 5) false u : Vertex 5) ≠ w0Vert5 := by
              intro h; rcases (w0Vert5_ins_false_iff_rst 0 u).mp h with ⟨_, h1⟩ | ⟨h04, _⟩
              · exact hl h1
              · exact absurd h04 (by decide)
            simp only [hneW, ↓reduceIte]
      simpa using hsplit_j (lagW3 3) (by decide) hupd
    · by_cases hj4 : j = 4
      · subst hj4
        have hupd : update lc top4V (PowerSeries.C φ) =
            update (update lc0 top4V (PowerSeries.C φ)) (lagW3 0)
              (update lc0 top4V (PowerSeries.C φ) (lagW3 0) + PowerSeries.C t * PowerSeries.X ^ 2) := by
          funext u
          by_cases hu : u = top4V
          · subst hu
            have hne : (top4V : Vertex 4) ≠ lagW3 0 := by decide
            rw [update_self, update_of_ne hne, update_self]
          · by_cases hl : u = lagW3 0
            · subst hl
              rw [update_self, update_of_ne hu, update_of_ne hu]
              dsimp only [lc, lc0, lowerCurveSer]
              simp only [hu, ne_eq, not_false_eq_true, ↓reduceDIte]
              unfold pertCurve
              have hEq : (Fin.insertNth (4 : Fin 5) false (lagW3 0) : Vertex 5) = w0Vert5 := by decide
              simp [hEq]; ring
            · rw [update_of_ne hl, update_of_ne hu, update_of_ne hu]
              dsimp only [lc, lc0, lowerCurveSer]
              simp only [hu, ne_eq, not_false_eq_true, ↓reduceDIte]
              unfold pertCurve
              have hneW : (Fin.insertNth (4 : Fin 5) false u : Vertex 5) ≠ w0Vert5 := by
                intro h; rcases (w0Vert5_ins_false_iff_rst 4 u).mp h with ⟨h40, _⟩ | ⟨_, h1⟩
                · exact absurd h40 (by decide)
                · exact hl h1
              simp [hneW]
        simpa [hj0] using hsplit_j (lagW3 0) (by decide) hupd
      · have hlc_eq : lc = lc0 := by
          funext u; dsimp only [lc, lc0, lowerCurveSer]
          split_ifs with hlt
          · unfold pertCurve
            have hneW : (Fin.insertNth j false u : Vertex 5) ≠ w0Vert5 := by
              intro h; rcases (w0Vert5_ins_false_iff_rst j u).mp h with ⟨h0, _⟩ | ⟨h4, _⟩
              · exact hj0 h0
              · exact hj4 h4
            simp [hneW]
          · rfl
        have hE_eq : E = PowerSeries.C (s * q5Val pA qA v j) * PowerSeries.X ^ 2 := by
          dsimp only [E]; rw [hlc_eq, hR_base]
        rw [hE_eq]; simp only [hj0, hj4, ↓reduceIte, add_zero]
        refine ⟨by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp,
          by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp, ?_⟩
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp
  -- Multiply `E` by `-Aj⁻¹` and extract `coeff 0, 1, 2`!
  rw [hw_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hant0 : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
    rw [neg_mul, map_neg, PowerSeries.coeff_mul, hant0, Finset.sum_singleton,
      hE_coeffs.1, zero_mul, neg_zero]
  · have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [neg_mul, map_neg, PowerSeries.coeff_mul, hant1,
      Finset.sum_pair (by decide : ((0, 1) : ℕ × ℕ) ≠ (1, 0)),
      hE_coeffs.1, hE_coeffs.2.1, zero_mul, zero_mul, add_zero, neg_zero]
  · have hant2 : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [neg_mul, map_neg, PowerSeries.coeff_mul, hant2,
      Finset.sum_insert (by decide : ((0, 2) : ℕ × ℕ) ∉ ({(1, 1), (2, 0)} : Finset _)),
      Finset.sum_pair (by decide : ((1, 1) : ℕ × ℕ) ≠ (2, 0)),
      hE_coeffs.1, hE_coeffs.2.1, zero_mul, zero_mul, zero_add, zero_add, hE_coeffs.2.2, hAj_inv0]
    split_ifs <;> (field_simp [hs, hαR]; ring)

set_option maxHeartbeats 600000 in
/-- Upper-face `genUpASer` / `genUpBSer` expansion in terms of `A_sh`, `A_sl`, `B_sh`, `B_sl`! -/
theorem genUp_pertCurve_eq_shifted {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (r₀ s r₁ r₂ r₃ φ : K) (v : Fin 5 → K) (t : K) (k : Fin 5)
    (hk : t = 0 ∨ k = 0 ∨ k = 4) :
    let x : Fin 4 → K := ![r₀ + s, r₁, r₂, r₃]
    let wUp : Fin 4 → PowerSeries K := fun m ↦ genLowerZ R x (pertCurve v t) (k.succAbove m) - PowerSeries.C φ
    let Ash : MvPolynomial (Fin 4) K := shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)
    let Asl : MvPolynomial (Fin 4) K := shiftPolyBT (fun _ ↦ φ) (topA R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topA R 0 r₂ r₃)
    let Bsh : MvPolynomial (Fin 4) K := shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃)
    let Bsl : MvPolynomial (Fin 4) K := shiftPolyBT (fun _ ↦ φ) (topB R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topB R 0 r₂ r₃)
    genUpASer R x (pertCurve v t) k =
      eval₂ PowerSeries.C wUp Ash + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C wUp Asl ∧
    genUpBSer R x (pertCurve v t) k 0 =
      eval₂ PowerSeries.C wUp Bsh + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C wUp Bsl := by
  intro x wUp Ash Asl Bsh Bsl
  -- Express `genUpSer R x (pertCurve v t) k 0` explicitly on all 16 vertices!
  have hup_eq : genUpSer R x (pertCurve v t) k 0 =
      fun u : Vertex 4 ↦
        if Cube.weight u = 0 then PowerSeries.C r₁ + PowerSeries.C (v k) * PowerSeries.X
        else if Cube.weight u = 1 then PowerSeries.C r₂
        else if Cube.weight u = 2 then PowerSeries.C r₃
        else if Cube.weight u = 3 then PowerSeries.C φ + wUp (lagW3Idx u)
        else 0 := by
    funext u
    unfold genUpSer
    have hwt := wt_ins_true_rst k u
    have hle := Cube.CountingCompletion.weight_le u
    have hcases : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
        Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
    rcases hcases with h | h | h | h | h
    · have hu0 : u = bot4V := eq_bot4V_of_wt0_rst u h
      subst hu0
      have hlt : Cube.weight (Fin.insertNth k true bot4V : Vertex 5) < 4 := by omega
      simp only [hlt, ↓reduceDIte]
      have h1 : Cube.weight (Fin.insertNth k true bot4V : Vertex 5) = 1 := by omega
      rw [oneStepBg5_eq_of_wt R x _ 1 (by simp [h1])]
      unfold pertCurve
      have hneW : (Fin.insertNth k true bot4V : Vertex 5) ≠ w0Vert5 := by
        intro heq; have := congrArg Cube.weight heq; rw [h1, wt_w0Vert5_rst] at this; omega
      simp [h, h1, hneW, singV5Idx_ins_true_bot_rst, x]
    · have hlt : Cube.weight (Fin.insertNth k true u : Vertex 5) < 4 := by omega
      simp only [hlt, ↓reduceDIte]
      have h2 : Cube.weight (Fin.insertNth k true u : Vertex 5) = 2 := by omega
      rw [oneStepBg5_eq_of_wt R x _ 2 (by simp [h2])]
      unfold pertCurve
      have hneW : (Fin.insertNth k true u : Vertex 5) ≠ w0Vert5 := by
        intro heq; have := congrArg Cube.weight heq; rw [h2, wt_w0Vert5_rst] at this; omega
      simp [h, h2, hneW, x]
    · have hlt : Cube.weight (Fin.insertNth k true u : Vertex 5) < 4 := by omega
      simp only [hlt, ↓reduceDIte]
      have h3 : Cube.weight (Fin.insertNth k true u : Vertex 5) = 3 := by omega
      rw [oneStepBg5_eq_of_wt R x _ 3 (by simp [h3])]
      unfold pertCurve
      have hW0 : (if (Fin.insertNth k true u : Vertex 5) = w0Vert5 then PowerSeries.C t * PowerSeries.X ^ 2 else 0) = 0 := by
        rcases hk with rfl | hk04
        · simp
        · simp [w0Vert5_ins_true_ne_rst k hk04 u]
      simp [h, h3, hW0, x]
    · have h4 : Cube.weight (Fin.insertNth k true u : Vertex 5) = 4 := by omega
      simp only [h4, ↓reduceIte, missCoord_ins_true_wt3_rst k u h]
      simp [h, wUp]
    · have hlt : ¬ Cube.weight (Fin.insertNth k true u : Vertex 5) < 4 := by omega
      have h4 : Cube.weight (Fin.insertNth k true u : Vertex 5) ≠ 4 := by omega
      simp only [hlt, ↓reduceDIte, h4, ↓reduceIte]; simp [h]
  -- Helper: evaluate a multiaffine `F` (independent of `top4V`) on `hup_eq`!
  have heval_lin (F : MvPolynomial (Vertex 4) K) (hFMA : F.degreeOf bot4V ≤ 1) (hFtop : F.degreeOf top4V = 0) :
      let T (z : K) : MvPolynomial (Fin 4) K :=
        eval₂Hom C (fun u : Vertex 4 ↦
          if Cube.weight u = 0 then C z
          else if Cube.weight u = 1 then C r₂
          else if Cube.weight u = 2 then C r₃
          else if Cube.weight u = 3 then X (lagW3Idx u)
          else 0) F
      eval₂ PowerSeries.C (genUpSer R x (pertCurve v t) k 0) F =
        eval₂ PowerSeries.C wUp (shiftPolyBT (fun _ ↦ φ) (T r₁)) +
        PowerSeries.C (v k) * PowerSeries.X *
          eval₂ PowerSeries.C wUp (shiftPolyBT (fun _ ↦ φ) (T 1) - shiftPolyBT (fun _ ↦ φ) (T 0)) := by
    intro T
    let y : Fin 4 → PowerSeries K := fun m ↦ PowerSeries.C φ + wUp m
    have hsh (G : MvPolynomial (Fin 4) K) :
        eval₂ PowerSeries.C wUp (shiftPolyBT (fun _ ↦ φ) G) = eval₂ PowerSeries.C y G := by
      unfold shiftPolyBT
      rw [eval₂_eval₂_C_rst]
      congr 1; funext m; simp [y]; ring
    rw [eval₂_sub, hsh, hsh, hsh]
    have hT_ev (z : K) :
        eval₂ PowerSeries.C y (T z) =
          eval₂ PowerSeries.C (fun u : Vertex 4 ↦
            if Cube.weight u = 0 then PowerSeries.C z
            else if Cube.weight u = 1 then PowerSeries.C r₂
            else if Cube.weight u = 2 then PowerSeries.C r₃
            else if Cube.weight u = 3 then y (lagW3Idx u)
            else 0) F := by
      dsimp only [T]
      rw [coe_eval₂Hom, eval₂_eval₂_C_rst]
      congr 1; funext u
      have hle := Cube.CountingCompletion.weight_le u
      have hc : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
          Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
      rcases hc with h | h | h | h | h <;> simp [h]
    rw [hT_ev r₁, hT_ev 1, hT_ev 0, hup_eq]
    -- Expand `F = killVarBT bot4V F + X bot4V * pderiv bot4V F`!
    let base : Vertex 4 → PowerSeries K := fun u ↦
      if Cube.weight u = 0 then 0
      else if Cube.weight u = 1 then PowerSeries.C r₂
      else if Cube.weight u = 2 then PowerSeries.C r₃
      else if Cube.weight u = 3 then y (lagW3Idx u)
      else 0
    have hupd_eq (a : PowerSeries K) :
        (fun u : Vertex 4 ↦
          if Cube.weight u = 0 then a
          else if Cube.weight u = 1 then PowerSeries.C r₂
          else if Cube.weight u = 2 then PowerSeries.C r₃
          else if Cube.weight u = 3 then y (lagW3Idx u)
          else 0) = update base bot4V a := by
      funext u
      by_cases hu : u = bot4V
      · subst hu; simp [show Cube.weight (bot4V : Vertex 4) = 0 by decide]
      · rw [update_of_ne hu]
        have hne0 : Cube.weight u ≠ 0 := fun h0 ↦ hu (eq_bot4V_of_wt0_rst u h0)
        simp [base, hne0]
    have hstep (a : PowerSeries K) :
        eval₂ PowerSeries.C (update base bot4V a) F =
          eval₂ PowerSeries.C base (killVarBT bot4V F) + a * eval₂ PowerSeries.C base (pderiv bot4V F) := by
      have hdec := congrArg (eval₂ PowerSeries.C (update base bot4V a)) (eq_killVarBT_add_X_mul_pderiv hFMA)
      rw [eval₂_add, eval₂_mul, eval₂_X, update_self,
        eval₂_eq_of_degreeOf_zero_bt PowerSeries.C (degreeOf_killVarBT_self bot4V F)
          (fun u hu ↦ update_of_ne hu _ _),
        eval₂_eq_of_degreeOf_zero_bt PowerSeries.C (degreeOf_pderiv_self_eq_zero_bt hFMA)
          (fun u hu ↦ update_of_ne hu _ _)] at hdec
      exact hdec
    rw [hupd_eq (PowerSeries.C r₁ + PowerSeries.C (v k) * PowerSeries.X),
      hupd_eq (PowerSeries.C r₁), hupd_eq (PowerSeries.C 1), hupd_eq (PowerSeries.C 0),
      hstep, hstep, hstep, hstep, map_one, map_zero]
    ring
  constructor
  · unfold genUpASer
    have h := heval_lin (pderiv top4V R) ((pderiv_degreeOf_le_bt top4V bot4V R).trans (hMAR bot4V))
      (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))
    simpa only [← topA_eq_eval₂Hom] using h
  · unfold genUpBSer
    have hkill : eval₂ PowerSeries.C (genUpSer R x (pertCurve v t) k 0) R =
        eval₂ PowerSeries.C (genUpSer R x (pertCurve v t) k 0) (killVarBT top4V R) := by
      rw [eval₂_killVarBT]; congr 1; funext u
      by_cases hu : u = top4V
      · subst hu; rw [update_self, hup_eq]; simp [show Cube.weight (top4V : Vertex 4) = 4 by decide]
      · rw [update_of_ne hu]
    rw [hkill]
    have h := heval_lin (killVarBT top4V R) ((degreeOf_killVarBT_le top4V bot4V R).trans (hMAR bot4V))
      (degreeOf_killVarBT_self top4V R)
    simpa only [← topB_eq_eval₂Hom_kill] using h

/-! ### Section 2: Zero-Order Vanishing & 4-Step Pointwise Degree Induction -/

private theorem degreeOf_shiftPolyBT_le_one_rst {σ : Type*} [DecidableEq σ]
    (base : σ → K) {P : MvPolynomial σ K} {v : σ} (hdeg : P.degreeOf v ≤ 1) :
    (shiftPolyBT base P).degreeOf v ≤ 1 := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [P.as_sum, eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have hsv : s v ≤ 1 := (monomial_le_degreeOf v hs).trans hdeg
  have hprod_le : ∀ T : Finset σ,
      (∏ w ∈ T, (X w + C (base w) : MvPolynomial σ K) ^ s w).degreeOf v ≤
        if v ∈ T then s v else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      refine (degreeOf_mul_le v _ _).trans ?_
      have hpow : ((X a + C (base a) : MvPolynomial σ K) ^ s a).degreeOf v ≤
          if a = v then s a else 0 := by
        refine (degreeOf_pow_le v _ _).trans ?_
        have h1 : (X a + C (base a) : MvPolynomial σ K).degreeOf v ≤ if a = v then 1 else 0 := by
          refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
          by_cases hav : a = v
          · subst hav; simp
          · simp [degreeOf_X, hav, Ne.symm hav]
        calc s a * (X a + C (base a) : MvPolynomial σ K).degreeOf v
            ≤ s a * (if a = v then 1 else 0) := Nat.mul_le_mul_left _ h1
          _ = if a = v then s a else 0 := by split_ifs <;> simp
      refine (Nat.add_le_add hpow ih).trans ?_
      by_cases hav : a = v
      · subst hav; simp [ha]
      · simp [hav, Ne.symm hav]
  exact (hprod_le s.support).trans (by split_ifs <;> omega)

private theorem isMultiAffine_topB_rst {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (i : Fin 4) : (topB P x₀ x₁ x₂).degreeOf i ≤ 1 := by
  classical
  rw [topB_eq_eval₂Hom, coe_eval₂Hom]
  conv_lhs => rw [P.as_sum, eval₂_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le i _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have hprod_le : ∀ T : Finset (Vertex 4),
      (∏ v ∈ T, (if Cube.weight v = 0 then C x₀
        else if Cube.weight v = 1 then C x₁
        else if Cube.weight v = 2 then C x₂
        else if Cube.weight v = 3 then (X (lagW3Idx v) : MvPolynomial (Fin 4) K)
        else 0) ^ s v).degreeOf i ≤ if lagW3 i ∈ T then s (lagW3 i) else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      refine (degreeOf_mul_le i _ _).trans ?_
      have hpow : ((if Cube.weight a = 0 then C x₀
          else if Cube.weight a = 1 then C x₁
          else if Cube.weight a = 2 then C x₂
          else if Cube.weight a = 3 then (X (lagW3Idx a) : MvPolynomial (Fin 4) K)
          else 0) ^ s a).degreeOf i ≤ if a = lagW3 i then s a else 0 := by
        refine (degreeOf_pow_le i _ _).trans ?_
        have h1 : (if Cube.weight a = 0 then C x₀
            else if Cube.weight a = 1 then C x₁
            else if Cube.weight a = 2 then C x₂
            else if Cube.weight a = 3 then (X (lagW3Idx a) : MvPolynomial (Fin 4) K)
            else 0).degreeOf i ≤ if a = lagW3 i then 1 else 0 := by
          have hle := Cube.CountingCompletion.weight_le a
          have hc : Cube.weight a = 0 ∨ Cube.weight a = 1 ∨ Cube.weight a = 2 ∨
              Cube.weight a = 3 ∨ Cube.weight a = 4 := by omega
          rcases hc with h | h | h | h | h
          · simp [h]
          · simp [h]
          · simp [h]
          · simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
            by_cases hai : a = lagW3 i
            · subst hai; simp [lagW3Idx_lagW3_rst i]
            · have hidx : lagW3Idx a ≠ i := fun h0 ↦ hai (by rw [← lagW3_lagW3Idx_rst a h, h0])
              simp [degreeOf_X, hai, Ne.symm hidx]
          · simp [h]
        calc s a * _ ≤ s a * (if a = lagW3 i then 1 else 0) := Nat.mul_le_mul_left _ h1
          _ = if a = lagW3 i then s a else 0 := by split_ifs <;> simp
      refine (Nat.add_le_add hpow ih).trans ?_
      by_cases hai : a = lagW3 i
      · subst hai; simp [ha]
      · simp [hai, Ne.symm hai]
  have hsv : s (lagW3 i) ≤ 1 := (monomial_le_degreeOf (lagW3 i) hs).trans (hMA (lagW3 i))
  exact (hprod_le s.support).trans (by split_ifs <;> omega)

private theorem homogPartBT_zero_eq_zero_of_eval_zero {F : MvPolynomial (Fin 4) K}
    (h0 : MvPolynomial.eval 0 F = 0) : homogPartBT 0 F = 0 := by
  ext s
  rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
  split_ifs with hs
  · have hs0 : s = 0 := by
      ext i; by_contra hi
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hle : s i ≤ s.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun k ↦ s k) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
      omega
    subst hs0
    rwa [← constantCoeff_eq, ← MvPolynomial.eval_zero]
  · rfl

private theorem eq_sum_homogPartBT_le4 {F : MvPolynomial (Fin 4) K} (hMA : ∀ i, F.degreeOf i ≤ 1) :
    F = homogPartBT 0 F + homogPartBT 1 F + homogPartBT 2 F + homogPartBT 3 F + homogPartBT 4 F := by
  ext s
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPartBT]
  by_cases hs : s ∈ F.support
  · have hle : s.sum (fun _ e ↦ e) ≤ 4 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have h1 (i : Fin 4) : s i ≤ 1 := (monomial_le_degreeOf i hs).trans (hMA i)
      rw [Fin.sum_univ_four]
      have := h1 0; have := h1 1; have := h1 2; have := h1 3; omega
    have hc : s.sum (fun _ e ↦ e) = 0 ∨ s.sum (fun _ e ↦ e) = 1 ∨ s.sum (fun _ e ↦ e) = 2 ∨
        s.sum (fun _ e ↦ e) = 3 ∨ s.sum (fun _ e ↦ e) = 4 := by omega
    rcases hc with h | h | h | h | h <;> simp [h]
  · have h0 : F.coeff s = 0 := notMem_support_iff.mp hs
    simp [h0]

private theorem eval_smul_homogPartBT_rst (d : ℕ) (F : MvPolynomial (Fin 4) K) (c : K) (x : Fin 4 → K) :
    MvPolynomial.eval (fun i ↦ c * x i) (homogPartBT d F) = c ^ d * MvPolynomial.eval x (homogPartBT d F) := by
  classical
  have hF := homogPartBT_isHomogeneous d F
  conv_lhs => rw [(homogPartBT d F).as_sum]
  conv_rhs => rw [(homogPartBT d F).as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial]
  have hdeg : s.sum (fun _ e ↦ e) = d := by
    have h := hF (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i ∈ s.support, s i = d from hdeg]
  ring

/-- In `R ∈ S2` with `wronskian0 R = 0`, BOTH `A_sh z` and `B_sh z` vanish at `0` for ALL `z : K`! -/
theorem eval_zero_topAB_sh_eq_zero [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hW0R : wronskian0 R = 0) (_hα1R : clearedAlpha1 R = 0)
    (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    {r₁ r₂ r₃ : K} (hαR : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0) (z : K) :
    let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
    MvPolynomial.eval 0 (shiftPolyBT (fun _ ↦ φ) (topA R z r₂ r₃)) = 0 ∧
    MvPolynomial.eval 0 (shiftPolyBT (fun _ ↦ φ) (topB R z r₂ r₃)) = 0 := by
  intro φ
  have hsh0 (F : MvPolynomial (Fin 4) K) :
      MvPolynomial.eval 0 (shiftPolyBT (fun _ ↦ φ) F) = MvPolynomial.eval (fun _ ↦ φ) F := by
    unfold shiftPolyBT
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p i ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih, Pi.zero_apply, zero_add]
  rw [hsh0, hsh0, eval_topA, eval_topB]
  have htop_eq (y : K) : topProfile z r₂ r₃ (fun _ ↦ y) 0 =
      fun v : Vertex 4 ↦ ![z, r₂, r₃, y, 0] (weightFin5 v) := by
    funext v
    have hle := Cube.CountingCompletion.weight_le v
    have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hc with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
  have hEvA (w : K) : eval (topProfile w r₂ r₃ (fun _ ↦ φ) 0) (pderiv top4V R) =
      eval ![w, r₂, r₃, φ] (allDegA R) := by
    have h1 := eval_pderiv_top4V_layer_allDeg hMAR ![w, r₂, r₃, φ, 0]
    have h2 : (![![w, r₂, r₃, φ, 0] 0, ![w, r₂, r₃, φ, 0] 1, ![w, r₂, r₃, φ, 0] 2,
        ![w, r₂, r₃, φ, 0] 3] : Fin 4 → K) = ![w, r₂, r₃, φ] := by funext i; fin_cases i <;> rfl
    rw [h2] at h1
    have h3 : topProfile w r₂ r₃ (fun _ ↦ φ) 0 = fun v ↦ ![w, r₂, r₃, φ, 0] (weightFin5 v) := by
      funext v
      have hle := Cube.CountingCompletion.weight_le v
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hc with h | h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 4 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    rw [h3, h1]
  have hEvB (w : K) : eval (topProfile w r₂ r₃ (fun _ ↦ φ) 0) R =
      eval ![w, r₂, r₃, φ] (allDegB R) := by
    have h1 := eval_layer_allDegB_rst hMAR ![w, r₂, r₃, φ, 0] rfl
    have h2 : (![![w, r₂, r₃, φ, 0] 0, ![w, r₂, r₃, φ, 0] 1, ![w, r₂, r₃, φ, 0] 2,
        ![w, r₂, r₃, φ, 0] 3] : Fin 4 → K) = ![w, r₂, r₃, φ] := by funext i; fin_cases i <;> rfl
    rw [h2] at h1
    have h3 : topProfile w r₂ r₃ (fun _ ↦ φ) 0 = fun v ↦ ![w, r₂, r₃, φ, 0] (weightFin5 v) := by
      funext v
      have hle := Cube.CountingCompletion.weight_le v
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hc with h | h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 4 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    rw [h3]; exact h1
  rw [hEvA z, hEvB z]
  have hmid (w : K) : midTriple ![0, w, r₂, r₃] = ![w, r₂, r₃] := by funext i; fin_cases i <;> rfl
  have hsh_φ (w : K) (hαw : eval ![w, r₂, r₃] (allDegAlpha R) ≠ 0) :
      shift4Val R ![0, w, r₂, r₃] = ![w, r₂, r₃, φ] := by
    have hx4 : x4Val R ![0, w, r₂, r₃] = φ := by
      have h := x4Val_indep_x1_of_wronskian0_zero hW0R 0 0 w r₁ r₂ r₃ hαw hαR
      rw [h]; unfold x4Val; rw [hmid r₁]
    funext i; fin_cases i <;> simp [shift4Val, hx4]
  have hA_at (w : K) (hαw : eval ![w, r₂, r₃] (allDegAlpha R) ≠ 0) :
      eval ![w, r₂, r₃, φ] (allDegA R) = 0 := by
    have h := eval_clearedA1 R ![0, w, r₂, r₃] (by rw [hmid w]; exact hαw)
    rw [hA1R, map_zero, hsh_φ w hαw, hmid w] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαw)
  have hB_at (w : K) (hαw : eval ![w, r₂, r₃] (allDegAlpha R) ≠ 0) :
      eval ![w, r₂, r₃, φ] (allDegB R) = 0 := by
    have h := eval_clearedB1 R ![0, w, r₂, r₃] (by rw [hmid w]; exact hαw)
    rw [hB1R, map_zero, hsh_φ w hαw, hmid w] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαw)
  -- Since `w ↦ eval ![w, r₂, r₃] (allDegAlpha R)` is nonzero at `r₁`, it is nonzero at infinitely many `w`!
  let pα : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C r₂, Polynomial.C r₃] (allDegAlpha R)
  have hpα_ev (w : K) : pα.eval w = eval ![w, r₂, r₃] (allDegAlpha R) := by
    dsimp only [pα]; rw [poly_eval_eval₂_rst]
    refine congrArg (fun f ↦ eval f (allDegAlpha R)) (funext fun i ↦ ?_)
    fin_cases i <;> simp
  have hpα_ne : pα ≠ 0 := fun h0 ↦ hαR (by rw [← hpα_ev r₁, h0, Polynomial.eval_zero])
  have hlin_zero (a b : K) (h : ∀ w : K, eval ![w, r₂, r₃] (allDegAlpha R) ≠ 0 → a * w + b = 0) :
      a * z + b = 0 := by
    let pL : Polynomial K := Polynomial.C a * Polynomial.X + Polynomial.C b
    have hpL_ev (w : K) : pL.eval w = a * w + b := by simp [pL]
    have hmul : pα * pL = 0 := Polynomial.funext fun w ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_zero, hpα_ev, hpL_ev]
      by_cases hw : eval ![w, r₂, r₃] (allDegAlpha R) = 0
      · rw [hw, zero_mul]
      · rw [h w hw, mul_zero]
    have hpL0 : pL = 0 := (mul_eq_zero.mp hmul).resolve_left hpα_ne
    have hz := congrArg (Polynomial.eval z) hpL0
    rwa [hpL_ev, Polynomial.eval_zero] at hz
  constructor
  · rw [eval_allDegA_eq R ![z, r₂, r₃, φ]]
    have hmz : midTriple ![z, r₂, r₃, φ] = ![r₂, r₃, φ] := by funext i; fin_cases i <;> rfl
    rw [hmz]
    exact hlin_zero _ _ fun w hw ↦ by
      have h := hA_at w hw
      rw [eval_allDegA_eq R ![w, r₂, r₃, φ]] at h
      have hmw : midTriple ![w, r₂, r₃, φ] = ![r₂, r₃, φ] := by funext i; fin_cases i <;> rfl
      rw [hmw] at h; exact h
  · rw [eval_allDegB_eq_rst R ![z, r₂, r₃, φ]]
    have hmz : midTriple ![z, r₂, r₃, φ] = ![r₂, r₃, φ] := by funext i; fin_cases i <;> rfl
    rw [hmz]
    exact hlin_zero _ _ fun w hw ↦ by
      have h := hB_at w hw
      rw [eval_allDegB_eq_rst R ![w, r₂, r₃, φ]] at h
      have hmw : midTriple ![w, r₂, r₃, φ] = ![r₂, r₃, φ] := by funext i; fin_cases i <;> rfl
      rw [hmw] at h; exact h

/-- Symmetric left/right `(1, 2)` twin pair predicates on `(F, G)`. -/
private def IsLeftTwinPair (F G : MvPolynomial (Fin 4) K) : Prop :=
  ∃ c a₀ μ₀ : K, a₀ ≠ 0 ∧ μ₀ ≠ 0 ∧
    homogPartBT 1 F = C a₀ * (X 0 - X 1 + X 2) ∧
    homogPartBT 1 (G - C c * F) = 0 ∧
    homogPartBT 2 (G - C c * F) = C μ₀ * (X 0 - X 1 + X 2) * X 3

private def IsRightTwinPair (F G : MvPolynomial (Fin 4) K) : Prop :=
  ∃ c a₀ μ₀ : K, a₀ ≠ 0 ∧ μ₀ ≠ 0 ∧
    homogPartBT 1 F = C a₀ * (X 1 - X 2 + X 3) ∧
    homogPartBT 1 (G - C c * F) = 0 ∧
    homogPartBT 2 (G - C c * F) = C μ₀ * X 0 * (X 1 - X 2 + X 3)

private def IsLeftTwinAt (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) : Prop :=
  let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
  let Ash := shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)
  let Bsh := shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃)
  IsLeftTwinPair Ash Bsh ∨ IsLeftTwinPair Bsh Ash

private def IsRightTwinAt (R : MvPolynomial (Vertex 4) K) (r₁ r₂ r₃ : K) : Prop :=
  let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
  let Ash := shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)
  let Bsh := shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃)
  IsRightTwinPair Ash Bsh ∨ IsRightTwinPair Bsh Ash

private theorem eval_q5Val_twin_test (p : K) :
    q5Val p 0 ![0, 1, 2, 0, 3] 0 = 3 * p ∧
    q5Val p 0 ![0, 1, 2, 0, 3] 1 = 6 * p ∧
    q5Val p 0 ![0, 1, 2, 0, 3] 2 = 3 * p ∧
    q5Val p 0 ![0, 1, 2, 0, 3] 3 = p ∧
    q5Val p 0 ![0, 1, 2, 0, 3] 4 = -(2 * p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold q5Val; dsimp only; rw [zero_mul, add_zero]; simp [Fin.succAbove]; ring)

set_option maxHeartbeats 1600000 in
/-- **Pointwise 4-Step Degree Induction (parameterized by exact leading degree `d₀ ∈ {1, 2, 3, 4}`):**
at any `(r₁, r₂, r₃)` with `α_R(r₁, r₂, r₃) ≠ 0`, `(pA, qA) ≠ (0, 0)`, and all 4 polynomials
`Ash, Asl, Bsh, Bsl` vanishing below `d₀` while `homogPartBT d₀ Ash ≠ 0 ∨ homogPartBT d₀ Bsh ≠ 0`,
proves `TopPropAt R r₁ r₂ r₃` (unconditionally if `qA ≠ 0` or `d₀ ≥ 2`, and up to the exact
`IsLeftTwinAt ∨ IsRightTwinAt` twin if `qA = 0 ∧ d₀ = 1`)! -/
private theorem pointwise_topPropAt_or_twin_of_minDeg [IsAlgClosed K] [CharZero K]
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
    {d₀ : ℕ} (hd₀_ge : 1 ≤ d₀) (hd₀_le : d₀ ≤ 4)
    (hvan_all : ∀ m < d₀,
      let R := complementPoly Q
      let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
      homogPartBT m (shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)) = 0 ∧
      homogPartBT m (shiftPolyBT (fun _ ↦ φ) (topA R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topA R 0 r₂ r₃)) = 0 ∧
      homogPartBT m (shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃)) = 0 ∧
      homogPartBT m (shiftPolyBT (fun _ ↦ φ) (topB R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topB R 0 r₂ r₃)) = 0)
    (hne_d₀ :
      let R := complementPoly Q
      let φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
      homogPartBT d₀ (shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)) ≠ 0 ∨
      homogPartBT d₀ (shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃)) ≠ 0) :
    TopPropAt (complementPoly Q) r₁ r₂ r₃ ∨
    ((topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
        eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 1}) = 0 ∧
     d₀ = 1 ∧
     (IsLeftTwinAt (complementPoly Q) r₁ r₂ r₃ ∨ IsRightTwinAt (complementPoly Q) r₁ r₂ r₃)) := by
  set R := complementPoly Q
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hCR : AllDegCandidate R :=
    (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  set α := eval ![r₁, r₂, r₃] (allDegAlpha R)
  set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / α
  set r₀ := -eval ![r₁, r₂, r₃] (allDegGamma R) / α
  set pA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 2})
  set qA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1})
  set x : Fin 4 → K := ![r₀ + 1, r₁, r₂, r₃]
  have hAx_ne : eval x (allDegA R) ≠ 0 := by
    rw [eval_allDegA_eq R x]
    have hmid : midTriple x = ![r₁, r₂, r₃] := by funext i; fin_cases i <;> rfl
    rw [hmid]; dsimp only [x, r₀, α]
    have h1 : eval ![r₁, r₂, r₃] (allDegAlpha R) *
        (-eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R) + 1) +
        eval ![r₁, r₂, r₃] (allDegGamma R) = eval ![r₁, r₂, r₃] (allDegAlpha R) := by
      rw [mul_add, mul_div_cancel₀ _ hαR]; ring
    simpa only [Matrix.cons_val_zero, h1] using hαR
  set Ash := shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)
  set Asl := shiftPolyBT (fun _ ↦ φ) (topA R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topA R 0 r₂ r₃)
  set Bsh := shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃)
  set Bsl := shiftPolyBT (fun _ ↦ φ) (topB R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topB R 0 r₂ r₃)
  have hMA_Ash : ∀ m, Ash.degreeOf m ≤ 1 := fun m ↦
    degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topA hMAR r₁ r₂ r₃ m)
  have hMA_Bsh : ∀ m, Bsh.degreeOf m ≤ 1 := fun m ↦
    degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topB_rst hMAR r₁ r₂ r₃ m)
  have hMA_Asl : ∀ m, Asl.degreeOf m ≤ 1 := fun m ↦
    (degreeOf_sub_le m _ _).trans (max_le
      (degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topA hMAR 1 r₂ r₃ m))
      (degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topA hMAR 0 r₂ r₃ m)))
  have hMA_Bsl : ∀ m, Bsl.degreeOf m ≤ 1 := fun m ↦
    (degreeOf_sub_le m _ _).trans (max_le
      (degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topB_rst hMAR 1 r₂ r₃ m))
      (degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topB_rst hMAR 0 r₂ r₃ m)))
  have hPS_base (v : Fin 5 → K) (i j : Fin 5) :
      let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
        fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
      (eval₂ PowerSeries.C (wUp i) Bsh + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Bsl) *
      (eval₂ PowerSeries.C (wUp j) Ash + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Asl) =
      (eval₂ PowerSeries.C (wUp j) Bsh + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Bsl) *
      (eval₂ PowerSeries.C (wUp i) Ash + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Asl) := by
    have hcr := allDeg_oneStep_general_series_cross_eq hMAR hCR.consistent hAx_ne
      (pertCurve v 0) (pertCurve_coeff0 v 0) i j 0
    obtain ⟨hAi, hBi⟩ := genUp_pertCurve_eq_shifted hMAR r₀ 1 r₁ r₂ r₃ φ v 0 i (Or.inl rfl)
    obtain ⟨hAj, hBj⟩ := genUp_pertCurve_eq_shifted hMAR r₀ 1 r₁ r₂ r₃ φ v 0 j (Or.inl rfl)
    rwa [hAi, hBi, hAj, hBj] at hcr
  have hw_coeffs (v : Fin 5 → K) (k : Fin 5) :
      let wUp : Fin 4 → PowerSeries K :=
        fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
      (∀ m, PowerSeries.coeff 0 (wUp m) = 0) ∧
      (∀ m, PowerSeries.coeff 1 (wUp m) = 0) ∧
      (fun m ↦ PowerSeries.coeff 2 (wUp m)) = fun m ↦ (-α⁻¹) * w5Vec pA qA v k m := by
    refine ⟨fun m ↦ (genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot one_ne_zero hαR v 0 (k.succAbove m)).1,
      fun m ↦ (genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot one_ne_zero hαR v 0 (k.succAbove m)).2.1, ?_⟩
    funext m
    have hc2 := (genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot one_ne_zero hαR v 0 (k.succAbove m)).2.2
    rw [hc2]; simp only [zero_mul, zero_div, ite_self, sub_zero, w5Vec]; ring
  -- Helper: extract leading cross identity at `2 * (d₁ + d₂)`!
  have hextract_cross {A As B Bs : MvPolynomial (Fin 4) K} {d₁ d₂ : ℕ}
      (hA_van : ∀ m < d₁, homogPartBT m A = 0) (hAs_van : ∀ m < d₁, homogPartBT m As = 0)
      (hB_van : ∀ m < d₂, homogPartBT m B = 0) (hBs_van : ∀ m < d₂, homogPartBT m Bs = 0)
      (hPS : ∀ v i j,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
        (eval₂ PowerSeries.C (wUp i) B + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Bs) *
        (eval₂ PowerSeries.C (wUp j) A + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) As) =
        (eval₂ PowerSeries.C (wUp j) B + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Bs) *
        (eval₂ PowerSeries.C (wUp i) A + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) As)) :
      ∀ (v : Fin 5 → K) (i j : Fin 5),
        MvPolynomial.eval (w5Vec pA qA v i) (homogPartBT d₂ B) *
          MvPolynomial.eval (w5Vec pA qA v j) (homogPartBT d₁ A) =
        MvPolynomial.eval (w5Vec pA qA v j) (homogPartBT d₂ B) *
          MvPolynomial.eval (w5Vec pA qA v i) (homogPartBT d₁ A) := by
    intro v i j
    let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
      fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
    have hcoeff_comb (F Fs : MvPolynomial (Fin 4) K) (d : ℕ)
        (hFv : ∀ m < d, homogPartBT m F = 0) (hFsv : ∀ m < d, homogPartBT m Fs = 0) (k : Fin 5) :
        (∀ n < 2 * d, PowerSeries.coeff n
          (eval₂ PowerSeries.C (wUp k) F + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) Fs) = 0) ∧
        PowerSeries.coeff (2 * d)
          (eval₂ PowerSeries.C (wUp k) F + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) Fs) =
        (-α⁻¹) ^ d * MvPolynomial.eval (w5Vec pA qA v k) (homogPartBT d F) := by
      obtain ⟨h0, h1, h2⟩ := hw_coeffs v k
      obtain ⟨hF_lt, hF_eq⟩ := coeff_eval₂_PS_of_minDeg2 h0 h1 hFv
      obtain ⟨hFs_lt, _⟩ := coeff_eval₂_PS_of_minDeg2 h0 h1 hFsv
      have hX (n : ℕ) (hn : n ≤ 2 * d) :
          PowerSeries.coeff n (PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) Fs) = 0 := by
        rw [mul_assoc, PowerSeries.coeff_C_mul]
        cases n with
        | zero => simp
        | succ m => rw [PowerSeries.coeff_succ_X_mul, hFs_lt m (by omega), mul_zero]
      constructor
      · intro n hn; rw [map_add, hF_lt n hn, hX n (by omega), add_zero]
      · rw [map_add, hF_eq, h2, hX (2 * d) le_rfl, add_zero]
        exact eval_smul_homogPartBT_rst d F (-α⁻¹) (w5Vec pA qA v k)
    have hmul_c (i' j' : Fin 5) :
        PowerSeries.coeff (2 * d₂ + 2 * d₁)
          ((eval₂ PowerSeries.C (wUp i') B + PowerSeries.C (v i') * PowerSeries.X * eval₂ PowerSeries.C (wUp i') Bs) *
           (eval₂ PowerSeries.C (wUp j') A + PowerSeries.C (v j') * PowerSeries.X * eval₂ PowerSeries.C (wUp j') As)) =
        (-α⁻¹) ^ (d₂ + d₁) *
          (MvPolynomial.eval (w5Vec pA qA v i') (homogPartBT d₂ B) *
           MvPolynomial.eval (w5Vec pA qA v j') (homogPartBT d₁ A)) := by
      obtain ⟨hB_lt, hB_eq⟩ := hcoeff_comb B Bs d₂ hB_van hBs_van i'
      obtain ⟨hA_lt, hA_eq⟩ := hcoeff_comb A As d₁ hA_van hAs_van j'
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2 * d₂, 2 * d₁)]
      · rw [hB_eq, hA_eq, pow_add]; ring
      · rintro ⟨a', b'⟩ hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases ha : a' < 2 * d₂
        · rw [hB_lt a' ha, zero_mul]
        · have hb : b' < 2 * d₁ := by simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
          rw [hA_lt b' hb, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    have hceq := congrArg (PowerSeries.coeff (2 * d₂ + 2 * d₁)) (hPS v i j)
    rw [hmul_c i j, hmul_c j i] at hceq
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hαR))) hceq
  -- Helper: extract slope identity at `2 * d₂ + 1 + 2 * d₁`!
  have hextract_slope_gen {A As B Bs : MvPolynomial (Fin 4) K} {d₁ d₂ : ℕ}
      (hA_van : ∀ m < d₁, homogPartBT m A = 0) (hAs_van : ∀ m < d₁, homogPartBT m As = 0)
      (hB_van : ∀ m ≤ d₂, homogPartBT m B = 0) (hBs_van : ∀ m < d₂, homogPartBT m Bs = 0)
      (hPS : ∀ v i j,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
        (eval₂ PowerSeries.C (wUp i) B + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Bs) *
        (eval₂ PowerSeries.C (wUp j) A + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) As) =
        (eval₂ PowerSeries.C (wUp j) B + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Bs) *
        (eval₂ PowerSeries.C (wUp i) A + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) As)) :
      ∀ (v : Fin 5 → K) (i j : Fin 5),
        v i * MvPolynomial.eval (w5Vec pA qA v i) (homogPartBT d₂ Bs) *
          MvPolynomial.eval (w5Vec pA qA v j) (homogPartBT d₁ A) =
        v j * MvPolynomial.eval (w5Vec pA qA v j) (homogPartBT d₂ Bs) *
          MvPolynomial.eval (w5Vec pA qA v i) (homogPartBT d₁ A) := by
    intro v i j
    let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
      fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
    have hcoeff_A (k : Fin 5) :
        (∀ n < 2 * d₁, PowerSeries.coeff n
          (eval₂ PowerSeries.C (wUp k) A + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) As) = 0) ∧
        PowerSeries.coeff (2 * d₁)
          (eval₂ PowerSeries.C (wUp k) A + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) As) =
        (-α⁻¹) ^ d₁ * MvPolynomial.eval (w5Vec pA qA v k) (homogPartBT d₁ A) := by
      obtain ⟨h0, h1, h2⟩ := hw_coeffs v k
      obtain ⟨hA_lt, hA_eq⟩ := coeff_eval₂_PS_of_minDeg2 h0 h1 hA_van
      obtain ⟨hAs_lt, _⟩ := coeff_eval₂_PS_of_minDeg2 h0 h1 hAs_van
      have hX (n : ℕ) (hn : n ≤ 2 * d₁) :
          PowerSeries.coeff n (PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) As) = 0 := by
        rw [mul_assoc, PowerSeries.coeff_C_mul]
        cases n with
        | zero => simp
        | succ m => rw [PowerSeries.coeff_succ_X_mul, hAs_lt m (by omega), mul_zero]
      exact ⟨fun n hn ↦ by rw [map_add, hA_lt n hn, hX n (by omega), add_zero],
        by rw [map_add, hA_eq, h2, hX (2 * d₁) le_rfl, add_zero]; exact eval_smul_homogPartBT_rst d₁ A (-α⁻¹) _⟩
    have hcoeff_B (k : Fin 5) :
        (∀ n < 2 * d₂ + 1, PowerSeries.coeff n
          (eval₂ PowerSeries.C (wUp k) B + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) Bs) = 0) ∧
        PowerSeries.coeff (2 * d₂ + 1)
          (eval₂ PowerSeries.C (wUp k) B + PowerSeries.C (v k) * PowerSeries.X * eval₂ PowerSeries.C (wUp k) Bs) =
        v k * (-α⁻¹) ^ d₂ * MvPolynomial.eval (w5Vec pA qA v k) (homogPartBT d₂ Bs) := by
      obtain ⟨h0, h1, h2⟩ := hw_coeffs v k
      obtain ⟨hB_lt, _⟩ := coeff_eval₂_PS_of_minDeg2 h0 h1 (d := d₂ + 1) (fun m hm ↦ hB_van m (by omega))
      obtain ⟨hBs_lt, hBs_eq⟩ := coeff_eval₂_PS_of_minDeg2 h0 h1 hBs_van
      constructor
      · intro n hn
        rw [map_add, hB_lt n (by omega), zero_add, mul_assoc, PowerSeries.coeff_C_mul]
        cases n with
        | zero => simp
        | succ m => rw [PowerSeries.coeff_succ_X_mul, hBs_lt m (by omega), mul_zero]
      · rw [map_add, hB_lt (2 * d₂ + 1) (by omega), zero_add, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, hBs_eq, h2, eval_smul_homogPartBT_rst d₂ Bs (-α⁻¹) (w5Vec pA qA v k)]
        ring
    have hmul_c (i' j' : Fin 5) :
        PowerSeries.coeff (2 * d₂ + 1 + 2 * d₁)
          ((eval₂ PowerSeries.C (wUp i') B + PowerSeries.C (v i') * PowerSeries.X * eval₂ PowerSeries.C (wUp i') Bs) *
           (eval₂ PowerSeries.C (wUp j') A + PowerSeries.C (v j') * PowerSeries.X * eval₂ PowerSeries.C (wUp j') As)) =
        (-α⁻¹) ^ (d₂ + d₁) *
          (v i' * MvPolynomial.eval (w5Vec pA qA v i') (homogPartBT d₂ Bs) *
           MvPolynomial.eval (w5Vec pA qA v j') (homogPartBT d₁ A)) := by
      obtain ⟨hB_lt, hB_eq⟩ := hcoeff_B i'
      obtain ⟨hA_lt, hA_eq⟩ := hcoeff_A j'
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2 * d₂ + 1, 2 * d₁)]
      · rw [hB_eq, hA_eq, pow_add]; ring
      · rintro ⟨a', b'⟩ hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases ha : a' < 2 * d₂ + 1
        · rw [hB_lt a' ha, zero_mul]
        · have hb : b' < 2 * d₁ := by simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
          rw [hA_lt b' hb, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    have hceq := congrArg (PowerSeries.coeff (2 * d₂ + 1 + 2 * d₁)) (hPS v i j)
    rw [hmul_c i j, hmul_c j i] at hceq
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hαR))) hceq
  -- Helper: from `Bsh = C c * Ash` (or `Ash = C c * Bsh`), deduce `TopPropAt R r₁ r₂ r₃`!
  have hsh_ev (F : MvPolynomial (Fin 4) K) (u : Fin 4 → K) :
      MvPolynomial.eval u F = MvPolynomial.eval (fun m ↦ u m - φ) (shiftPolyBT (fun _ ↦ φ) F) := by
    unfold shiftPolyBT
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p m ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]; ring
  have htop_of_prop_AB (c : K) (h : Bsh = C c * Ash) : TopPropAt R r₁ r₂ r₃ := by
    intro y w
    rw [hsh_ev (topB R r₁ r₂ r₃) y, hsh_ev (topB R r₁ r₂ r₃) w,
      hsh_ev (topA R r₁ r₂ r₃) y, hsh_ev (topA R r₁ r₂ r₃) w]
    change MvPolynomial.eval _ Bsh * MvPolynomial.eval _ Ash =
      MvPolynomial.eval _ Bsh * MvPolynomial.eval _ Ash
    rw [h]; simp only [map_mul, eval_C]; ring
  have htop_of_prop_BA (c : K) (h : Ash = C c * Bsh) : TopPropAt R r₁ r₂ r₃ := by
    intro y w
    rw [hsh_ev (topB R r₁ r₂ r₃) y, hsh_ev (topB R r₁ r₂ r₃) w,
      hsh_ev (topA R r₁ r₂ r₃) y, hsh_ev (topA R r₁ r₂ r₃) w]
    change MvPolynomial.eval _ Bsh * MvPolynomial.eval _ Ash =
      MvPolynomial.eval _ Bsh * MvPolynomial.eval _ Ash
    rw [h]; simp only [map_mul, eval_C]; ring
  -- Core step: given `homogPartBT d₀ A ≠ 0`, prove `∃ c, B = C c * A` OR `qA = 0 ∧ d₀ = 1 ∧ (IsLeftTwinPair A B ∨ IsRightTwinPair A B)`!
  have hind_step : ∀ {A As B Bs : MvPolynomial (Fin 4) K}
      (hMA_A : ∀ m, A.degreeOf m ≤ 1) (hMA_As : ∀ m, As.degreeOf m ≤ 1)
      (hMA_B : ∀ m, B.degreeOf m ≤ 1) (hMA_Bs : ∀ m, Bs.degreeOf m ≤ 1)
      (hA_van : ∀ m < d₀, homogPartBT m A = 0) (hAs_van : ∀ m < d₀, homogPartBT m As = 0)
      (hB_van : ∀ m < d₀, homogPartBT m B = 0) (hBs_van : ∀ m < d₀, homogPartBT m Bs = 0)
      (hAd₁ : homogPartBT d₀ A ≠ 0)
      (hPS : ∀ v i j,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
        (eval₂ PowerSeries.C (wUp i) B + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Bs) *
        (eval₂ PowerSeries.C (wUp j) A + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) As) =
        (eval₂ PowerSeries.C (wUp j) B + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Bs) *
        (eval₂ PowerSeries.C (wUp i) A + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) As)),
      (∃ c : K, B = C c * A) ∨
      (qA = 0 ∧ d₀ = 1 ∧ (IsLeftTwinPair A B ∨ IsRightTwinPair A B)) := by
    intro A As B Bs hMA_A hMA_As hMA_B hMA_Bs hA_van hAs_van hB_van hBs_van hAd₁ hPS
    have hcr_d1 := hextract_cross hA_van hAs_van hB_van hBs_van hPS
    have hdeg_hp (F : MvPolynomial (Fin 4) K) (hFMA : ∀ m, F.degreeOf m ≤ 1) (k : ℕ) (m : Fin 4) :
        (homogPartBT k F).degreeOf m ≤ 1 := (degreeOf_homogPartBT_le k m F).trans (hFMA m)
    have hprop_d1 : ∃ c : K, homogPartBT d₀ B = C c * homogPartBT d₀ A := by
      by_cases hq : qA ≠ 0
      · exact (prop_or_zero_of_q_ne_zero hq (hdeg_hp A hMA_A d₀) (hdeg_hp B hMA_B d₀)
          (homogPartBT_isHomogeneous d₀ A) (homogPartBT_isHomogeneous d₀ B) hd₀_ge hd₀_ge hAd₁ hcr_d1).1 rfl
      · push Not at hq
        have hp : pA ≠ 0 := hpq.resolve_right (not_not.mpr hq)
        rw [hq] at hcr_d1
        exact (prop_or_zero_or_twin_of_q_zero hp (hdeg_hp A hMA_A d₀) (hdeg_hp B hMA_B d₀)
          (homogPartBT_isHomogeneous d₀ A) (homogPartBT_isHomogeneous d₀ B) hd₀_ge le_rfl hAd₁ hcr_d1).1 rfl
    obtain ⟨c, hc_d1⟩ := hprop_d1
    set Bt := B - C c * A
    set Bts := Bs - C c * As
    have hMA_Bt : ∀ m, Bt.degreeOf m ≤ 1 := fun m ↦
      (degreeOf_sub_le m _ _).trans (max_le (hMA_B m)
        ((degreeOf_mul_le m _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_A m)))
    have hMA_Bts : ∀ m, Bts.degreeOf m ≤ 1 := fun m ↦
      (degreeOf_sub_le m _ _).trans (max_le (hMA_Bs m)
        ((degreeOf_mul_le m _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA_As m)))
    have hhp_sub (F G : MvPolynomial (Fin 4) K) (k : ℕ) :
        homogPartBT k (F - C c * G) = homogPartBT k F - C c * homogPartBT k G := by
      ext s
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_homogPartBT, coeff_C_mul]
      split_ifs <;> ring
    have hBt_van : ∀ m ≤ d₀, homogPartBT m Bt = 0 := fun m hm ↦ by
      rw [hhp_sub]
      rcases lt_or_eq_of_le hm with hlt | rfl
      · rw [hB_van m hlt, hA_van m hlt]; simp
      · rw [hc_d1, sub_self]
    have hBts_van_lt : ∀ m < d₀, homogPartBT m Bts = 0 := fun m hm ↦ by
      rw [hhp_sub, hBs_van m hm, hAs_van m hm]; simp
    have hPS_t : ∀ v i j,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
        (eval₂ PowerSeries.C (wUp i) Bt + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Bts) *
        (eval₂ PowerSeries.C (wUp j) A + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) As) =
        (eval₂ PowerSeries.C (wUp j) Bt + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Bts) *
        (eval₂ PowerSeries.C (wUp i) A + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) As) := by
      intro v i j
      have h := hPS v i j
      dsimp only [Bt, Bts]
      simp only [eval₂_sub, eval₂_mul, eval₂_C]
      linear_combination h
    have hBts_d1 : homogPartBT d₀ Bts = 0 :=
      slope_eq_zero_of_shift_cross hpq (hdeg_hp A hMA_A d₀) (hdeg_hp Bts hMA_Bts d₀)
        (homogPartBT_isHomogeneous d₀ A) (homogPartBT_isHomogeneous d₀ Bts) hd₀_ge hAd₁
        (hextract_slope_gen hA_van hAs_van hBt_van hBts_van_lt hPS_t)
    have hBts_van : ∀ m ≤ d₀, homogPartBT m Bts = 0 := fun m hm ↦ by
      rcases lt_or_eq_of_le hm with hlt | rfl
      · exact hBts_van_lt m hlt
      · exact hBts_d1
    have hkill_deg (d₂ : ℕ) (hd12 : d₀ < d₂)
        (hBt_lt : ∀ m < d₂, homogPartBT m Bt = 0) (hBts_lt : ∀ m < d₂, homogPartBT m Bts = 0) :
        (homogPartBT d₂ Bt = 0 ∧ homogPartBT d₂ Bts = 0) ∨
        (qA = 0 ∧ d₀ = 1 ∧ d₂ = 2 ∧ (IsLeftTwinPair A B ∨ IsRightTwinPair A B)) := by
      have hcr_d2 := hextract_cross hA_van hAs_van hBt_lt hBts_lt hPS_t
      have hd₂_ge : 1 ≤ d₂ := by omega
      have hBt_d2_or : homogPartBT d₂ Bt = 0 ∨
          (qA = 0 ∧ d₀ = 1 ∧ d₂ = 2 ∧ (IsLeftTwinPair A B ∨ IsRightTwinPair A B)) := by
        by_cases hq : qA ≠ 0
        · left
          exact (prop_or_zero_of_q_ne_zero hq (hdeg_hp A hMA_A d₀) (hdeg_hp Bt hMA_Bt d₂)
            (homogPartBT_isHomogeneous d₀ A) (homogPartBT_isHomogeneous d₂ Bt) hd₀_ge hd₂_ge hAd₁ hcr_d2).2
            (ne_of_lt hd12)
        · push Not at hq
          have hp : pA ≠ 0 := hpq.resolve_right (not_not.mpr hq)
          rw [hq] at hcr_d2
          rcases (prop_or_zero_or_twin_of_q_zero hp (hdeg_hp A hMA_A d₀) (hdeg_hp Bt hMA_Bt d₂)
              (homogPartBT_isHomogeneous d₀ A) (homogPartBT_isHomogeneous d₂ Bt) hd₀_ge (le_of_lt hd12) hAd₁ hcr_d2).2
              hd12 with h0 | ⟨rfl, rfl, htw⟩
          · exact Or.inl h0
          · rcases htw with ⟨a₀, μ₀, ha₀, hμ₀, hA1, hB2⟩ | ⟨a₀, μ₀, ha₀, hμ₀, hA1, hB2⟩
            · exact Or.inr ⟨hq, rfl, rfl, Or.inl ⟨c, a₀, μ₀, ha₀, hμ₀, hA1, hBt_van 1 le_rfl, hB2⟩⟩
            · exact Or.inr ⟨hq, rfl, rfl, Or.inr ⟨c, a₀, μ₀, ha₀, hμ₀, hA1, hBt_van 1 le_rfl, hB2⟩⟩
      rcases hBt_d2_or with hBt_d2 | htw
      · have hBt_le : ∀ m ≤ d₂, homogPartBT m Bt = 0 := fun m hm ↦ by
          rcases lt_or_eq_of_le hm with hlt | rfl; exacts [hBt_lt m hlt, hBt_d2]
        have hsh_d2 := hextract_slope_gen hA_van hAs_van hBt_le hBts_lt hPS_t
        have hcr_s : ∀ v i j,
            MvPolynomial.eval (w5Vec pA qA v i) (homogPartBT d₂ Bts) *
              MvPolynomial.eval (w5Vec pA qA v j) (homogPartBT d₀ A) =
            MvPolynomial.eval (w5Vec pA qA v j) (homogPartBT d₂ Bts) *
              MvPolynomial.eval (w5Vec pA qA v i) (homogPartBT d₀ A) := by
          intro v i j
          have h0 := hsh_d2 v i j
          have h1 := hsh_d2 (fun r ↦ v r + 1) i j
          simp only [w5Vec_add_const] at h1
          linear_combination h1 - h0
        have hBts_d2 : homogPartBT d₂ Bts = 0 := by
          by_cases hq : qA ≠ 0
          · exact (prop_or_zero_of_q_ne_zero hq (hdeg_hp A hMA_A d₀) (hdeg_hp Bts hMA_Bts d₂)
              (homogPartBT_isHomogeneous d₀ A) (homogPartBT_isHomogeneous d₂ Bts) hd₀_ge hd₂_ge hAd₁ hcr_s).2
              (ne_of_lt hd12)
          · push Not at hq
            have hp : pA ≠ 0 := hpq.resolve_right (not_not.mpr hq)
            rw [hq] at hcr_s hsh_d2
            rcases (prop_or_zero_or_twin_of_q_zero hp (hdeg_hp A hMA_A d₀) (hdeg_hp Bts hMA_Bts d₂)
                (homogPartBT_isHomogeneous d₀ A) (homogPartBT_isHomogeneous d₂ Bts) hd₀_ge (le_of_lt hd12) hAd₁ hcr_s).2
                hd12 with h0 | ⟨rfl, rfl, htw⟩
            · exact h0
            · exfalso
              have hdiff (v : Fin 5 → K) (i j : Fin 5) :
                  (v i - v j) * MvPolynomial.eval (w5Vec pA 0 v i) (homogPartBT 2 Bts) *
                    MvPolynomial.eval (w5Vec pA 0 v j) (homogPartBT 1 A) = 0 := by
                linear_combination hsh_d2 v i j - v j * hcr_s v i j
              have hqv := eval_q5Val_twin_test pA
              rcases htw with ⟨a₀, μ₀, ha₀, hμ₀, hA1, hBs2⟩ | ⟨a₀, μ₀, ha₀, hμ₀, hA1, hBs2⟩
              · have h := hdiff ![0, 1, 2, 0, 3] 0 1
                rw [hA1, hBs2] at h
                have hw0 : w5Vec pA 0 ![0, 1, 2, 0, 3] 0 = ![6 * pA, 3 * pA, pA, -(2 * pA)] := by
                  funext m; fin_cases m <;> simp [w5Vec, Fin.succAbove, hqv.2.1, hqv.2.2.1, hqv.2.2.2.1, hqv.2.2.2.2]
                have hw1 : w5Vec pA 0 ![0, 1, 2, 0, 3] 1 = ![3 * pA, 3 * pA, pA, -(2 * pA)] := by
                  funext m; fin_cases m <;> simp [w5Vec, Fin.succAbove, hqv.1, hqv.2.2.1, hqv.2.2.2.1, hqv.2.2.2.2]
                rw [hw0, hw1] at h
                simp only [map_mul, map_add, map_sub, eval_C, eval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
                have hfac : a₀ * μ₀ * pA ^ 3 * 8 = 0 := by linear_combination h
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha₀ hμ₀) (pow_ne_zero 3 hp)) (by norm_num) hfac
              · have h := hdiff ![0, 1, 2, 0, 3] 3 4
                rw [hA1, hBs2] at h
                have hw3 : w5Vec pA 0 ![0, 1, 2, 0, 3] 3 = ![3 * pA, 6 * pA, 3 * pA, -(2 * pA)] := by
                  funext m; fin_cases m <;> simp [w5Vec, Fin.succAbove, hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2.2]
                have hw4 : w5Vec pA 0 ![0, 1, 2, 0, 3] 4 = ![3 * pA, 6 * pA, 3 * pA, pA] := by
                  funext m; fin_cases m <;> simp [w5Vec, Fin.succAbove, hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2.1]
                rw [hw3, hw4] at h
                simp only [map_mul, map_add, map_sub, eval_C, eval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
                have hfac : a₀ * μ₀ * pA ^ 3 * (-36) = 0 := by linear_combination h
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha₀ hμ₀) (pow_ne_zero 3 hp)) (by norm_num) hfac
        exact Or.inl ⟨hBt_d2, hBts_d2⟩
      · exact Or.inr htw
    have hfinish (h2 : homogPartBT 2 Bt = 0) (h3 : homogPartBT 3 Bt = 0) (h4 : homogPartBT 4 Bt = 0)
        (h1 : homogPartBT 1 Bt = 0) (h0 : homogPartBT 0 Bt = 0) : B = C c * A := by
      have hBt0 : Bt = 0 := by rw [eq_sum_homogPartBT_le4 hMA_Bt, h0, h1, h2, h3, h4]; simp
      exact sub_eq_zero.mp hBt0
    have hd1_cases : d₀ = 1 ∨ d₀ = 2 ∨ d₀ = 3 ∨ d₀ = 4 := by omega
    rcases hd1_cases with rfl | rfl | rfl | rfl
    · rcases hkill_deg 2 (by omega) (fun m hm ↦ hBt_van m (by omega)) (fun m hm ↦ hBts_van m (by omega)) with
        ⟨hBt2, hBts2⟩ | ⟨hq0, _, _, htw⟩
      · have hBt_lt3 : ∀ m < 3, homogPartBT m Bt = 0 := fun m hm ↦ by
          rcases show m ≤ 1 ∨ m = 2 by omega with h | rfl; exacts [hBt_van m h, hBt2]
        have hBts_lt3 : ∀ m < 3, homogPartBT m Bts = 0 := fun m hm ↦ by
          rcases show m ≤ 1 ∨ m = 2 by omega with h | rfl; exacts [hBts_van m h, hBts2]
        rcases hkill_deg 3 (by omega) hBt_lt3 hBts_lt3 with ⟨hBt3, hBts3⟩ | ⟨_, _, h32, _⟩
        · have hBt_lt4 : ∀ m < 4, homogPartBT m Bt = 0 := fun m hm ↦ by
            rcases show m < 3 ∨ m = 3 by omega with h | rfl; exacts [hBt_lt3 m h, hBt3]
          have hBts_lt4 : ∀ m < 4, homogPartBT m Bts = 0 := fun m hm ↦ by
            rcases show m < 3 ∨ m = 3 by omega with h | rfl; exacts [hBts_lt3 m h, hBts3]
          rcases hkill_deg 4 (by omega) hBt_lt4 hBts_lt4 with ⟨hBt4, _⟩ | ⟨_, _, h42, _⟩
          · exact Or.inl ⟨c, hfinish hBt2 hBt3 hBt4 (hBt_van 1 le_rfl) (hBt_van 0 (by omega))⟩
          · omega
        · omega
      · exact Or.inr ⟨hq0, rfl, htw⟩
    · rcases hkill_deg 3 (by omega) (fun m hm ↦ hBt_van m (by omega)) (fun m hm ↦ hBts_van m (by omega)) with
        ⟨hBt3, hBts3⟩ | ⟨_, h21, _, _⟩
      · have hBt_lt4 : ∀ m < 4, homogPartBT m Bt = 0 := fun m hm ↦ by
          rcases show m ≤ 2 ∨ m = 3 by omega with h | rfl; exacts [hBt_van m h, hBt3]
        have hBts_lt4 : ∀ m < 4, homogPartBT m Bts = 0 := fun m hm ↦ by
          rcases show m ≤ 2 ∨ m = 3 by omega with h | rfl; exacts [hBts_van m h, hBts3]
        rcases hkill_deg 4 (by omega) hBt_lt4 hBts_lt4 with ⟨hBt4, _⟩ | ⟨_, h21, _, _⟩
        · exact Or.inl ⟨c, hfinish (hBt_van 2 le_rfl) hBt3 hBt4 (hBt_van 1 (by omega)) (hBt_van 0 (by omega))⟩
        · omega
      · omega
    · rcases hkill_deg 4 (by omega) (fun m hm ↦ hBt_van m (by omega)) (fun m hm ↦ hBts_van m (by omega)) with
        ⟨hBt4, _⟩ | ⟨_, h31, _, _⟩
      · exact Or.inl ⟨c, hfinish (hBt_van 2 (by omega)) (hBt_van 3 le_rfl) hBt4 (hBt_van 1 (by omega)) (hBt_van 0 (by omega))⟩
      · omega
    · exact Or.inl ⟨c, hfinish (hBt_van 2 (by omega)) (hBt_van 3 (by omega)) (hBt_van 4 le_rfl)
        (hBt_van 1 (by omega)) (hBt_van 0 (by omega))⟩
  rcases hne_d₀ with hA_ne | hB_ne
  · rcases hind_step hMA_Ash hMA_Asl hMA_Bsh hMA_Bsl
        (fun m hm ↦ (hvan_all m hm).1) (fun m hm ↦ (hvan_all m hm).2.1)
        (fun m hm ↦ (hvan_all m hm).2.2.1) (fun m hm ↦ (hvan_all m hm).2.2.2) hA_ne hPS_base with
      ⟨c, hB_eq⟩ | ⟨hq0, hd1, htw⟩
    · exact Or.inl (htop_of_prop_AB c hB_eq)
    · exact Or.inr ⟨hq0, hd1, htw.imp Or.inl Or.inl⟩
  · have hPS_swap : ∀ v i j,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v 0) (k.succAbove m) - PowerSeries.C φ
        (eval₂ PowerSeries.C (wUp i) Ash + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Asl) *
        (eval₂ PowerSeries.C (wUp j) Bsh + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Bsl) =
        (eval₂ PowerSeries.C (wUp j) Ash + PowerSeries.C (v j) * PowerSeries.X * eval₂ PowerSeries.C (wUp j) Asl) *
        (eval₂ PowerSeries.C (wUp i) Bsh + PowerSeries.C (v i) * PowerSeries.X * eval₂ PowerSeries.C (wUp i) Bsl) :=
      fun v i j ↦ by have h := hPS_base v j i; linear_combination h
    rcases hind_step hMA_Bsh hMA_Bsl hMA_Ash hMA_Asl
        (fun m hm ↦ (hvan_all m hm).2.2.1) (fun m hm ↦ (hvan_all m hm).2.2.2)
        (fun m hm ↦ (hvan_all m hm).1) (fun m hm ↦ (hvan_all m hm).2.1) hB_ne hPS_swap with
      ⟨c, hA_eq⟩ | ⟨hq0, hd1, htw⟩
    · exact Or.inl (htop_of_prop_BA c hA_eq)
    · exact Or.inr ⟨hq0, hd1, htw.imp Or.inr Or.inr⟩

/-- Affine-linearity of `z ↦ topA R z r₂ r₃` and `z ↦ topB R z r₂ r₃`! -/
private theorem topA_affine_z {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (z r₂ r₃ : K) :
    topA R z r₂ r₃ = topA R 0 r₂ r₃ + C z * (topA R 1 r₂ r₃ - topA R 0 r₂ r₃) := by
  have hdec := eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt top4V bot4V R).trans (hMAR bot4V))
  have hEv (w : K) : topA R w r₂ r₃ =
      eval₂Hom C (fun u : Vertex 4 ↦
        if Cube.weight u = 0 then (0 : MvPolynomial (Fin 4) K)
        else if Cube.weight u = 1 then C r₂
        else if Cube.weight u = 2 then C r₃
        else if Cube.weight u = 3 then X (lagW3Idx u)
        else 0) (killVarBT bot4V (pderiv top4V R)) +
      C w * eval₂Hom C (fun u : Vertex 4 ↦
        if Cube.weight u = 0 then (0 : MvPolynomial (Fin 4) K)
        else if Cube.weight u = 1 then C r₂
        else if Cube.weight u = 2 then C r₃
        else if Cube.weight u = 3 then X (lagW3Idx u)
        else 0) (pderiv bot4V (pderiv top4V R)) := by
    rw [topA_eq_eval₂Hom]
    let g0 : Vertex 4 → MvPolynomial (Fin 4) K := fun u ↦
      if Cube.weight u = 0 then 0
      else if Cube.weight u = 1 then C r₂
      else if Cube.weight u = 2 then C r₃
      else if Cube.weight u = 3 then X (lagW3Idx u)
      else 0
    have hupd : (fun u : Vertex 4 ↦
        if Cube.weight u = 0 then C w
        else if Cube.weight u = 1 then C r₂
        else if Cube.weight u = 2 then C r₃
        else if Cube.weight u = 3 then X (lagW3Idx u)
        else 0) = update g0 bot4V (C w) := by
      funext u
      by_cases hu : u = bot4V
      · subst hu; simp [show Cube.weight (bot4V : Vertex 4) = 0 by decide]
      · rw [update_of_ne hu]
        have hne : Cube.weight u ≠ 0 := fun h0 ↦ hu (eq_bot4V_of_wt0_rst u h0)
        simp [g0, hne]
    rw [hupd, coe_eval₂Hom]
    have h1 := congrArg (eval₂ C (update g0 bot4V (C w))) hdec
    rw [eval₂_add, eval₂_mul, eval₂_X, update_self,
      eval₂_eq_of_degreeOf_zero_bt C (degreeOf_killVarBT_self bot4V _) (fun u hu ↦ update_of_ne hu _ _),
      eval₂_eq_of_degreeOf_zero_bt C (degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V bot4V R).trans (hMAR bot4V)))
        (fun u hu ↦ update_of_ne hu _ _)] at h1
    exact h1
  rw [hEv z, hEv 1, hEv 0, map_one, map_zero]; ring

private theorem topB_affine_z {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (z r₂ r₃ : K) :
    topB R z r₂ r₃ = topB R 0 r₂ r₃ + C z * (topB R 1 r₂ r₃ - topB R 0 r₂ r₃) := by
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMAR bot4V)
  have hEv (w : K) : topB R w r₂ r₃ =
      eval₂Hom C (fun u : Vertex 4 ↦
        if Cube.weight u = 0 then (0 : MvPolynomial (Fin 4) K)
        else if Cube.weight u = 1 then C r₂
        else if Cube.weight u = 2 then C r₃
        else if Cube.weight u = 3 then X (lagW3Idx u)
        else 0) (killVarBT bot4V R) +
      C w * eval₂Hom C (fun u : Vertex 4 ↦
        if Cube.weight u = 0 then (0 : MvPolynomial (Fin 4) K)
        else if Cube.weight u = 1 then C r₂
        else if Cube.weight u = 2 then C r₃
        else if Cube.weight u = 3 then X (lagW3Idx u)
        else 0) (pderiv bot4V R) := by
    rw [topB_eq_eval₂Hom]
    let g0 : Vertex 4 → MvPolynomial (Fin 4) K := fun u ↦
      if Cube.weight u = 0 then 0
      else if Cube.weight u = 1 then C r₂
      else if Cube.weight u = 2 then C r₃
      else if Cube.weight u = 3 then X (lagW3Idx u)
      else 0
    have hupd : (fun u : Vertex 4 ↦
        if Cube.weight u = 0 then C w
        else if Cube.weight u = 1 then C r₂
        else if Cube.weight u = 2 then C r₃
        else if Cube.weight u = 3 then X (lagW3Idx u)
        else 0) = update g0 bot4V (C w) := by
      funext u
      by_cases hu : u = bot4V
      · subst hu; simp [show Cube.weight (bot4V : Vertex 4) = 0 by decide]
      · rw [update_of_ne hu]
        have hne : Cube.weight u ≠ 0 := fun h0 ↦ hu (eq_bot4V_of_wt0_rst u h0)
        simp [g0, hne]
    rw [hupd, coe_eval₂Hom]
    have h1 := congrArg (eval₂ C (update g0 bot4V (C w))) hdec
    rw [eval₂_add, eval₂_mul, eval₂_X, update_self,
      eval₂_eq_of_degreeOf_zero_bt C (degreeOf_killVarBT_self bot4V _) (fun u hu ↦ update_of_ne hu _ _),
      eval₂_eq_of_degreeOf_zero_bt C (degreeOf_pderiv_self_eq_zero_bt (hMAR bot4V))
        (fun u hu ↦ update_of_ne hu _ _)] at h1
    exact h1
  rw [hEv z, hEv 1, hEv 0, map_one, map_zero]; ring

private theorem shiftPolyBT_add_rst {σ : Type*} [DecidableEq σ] (b : σ → K) (F G : MvPolynomial σ K) :
    shiftPolyBT b (F + G) = shiftPolyBT b F + shiftPolyBT b G := by
  unfold shiftPolyBT; exact eval₂_add _ _

private theorem shiftPolyBT_C_mul_rst {σ : Type*} [DecidableEq σ] (b : σ → K) (c : K) (F : MvPolynomial σ K) :
    shiftPolyBT b (C c * F) = C c * shiftPolyBT b F := by
  unfold shiftPolyBT; rw [eval₂_mul, eval₂_C]

private theorem homogPartBT_add_rst (k : ℕ) (F G : MvPolynomial (Fin 4) K) :
    homogPartBT k (F + G) = homogPartBT k F + homogPartBT k G := by
  ext s; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPartBT]; split_ifs <;> ring

private theorem homogPartBT_sub_rst (k : ℕ) (F G : MvPolynomial (Fin 4) K) :
    homogPartBT k (F - G) = homogPartBT k F - homogPartBT k G := by
  ext s; simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_homogPartBT]; split_ifs <;> ring

private theorem homogPartBT_C_mul_rst (k : ℕ) (c : K) (F : MvPolynomial (Fin 4) K) :
    homogPartBT k (C c * F) = C c * homogPartBT k F := by
  ext s; simp only [coeff_homogPartBT, coeff_C_mul]; split_ifs <;> simp

/-- An affine family `z ↦ F₀ + C z * F₁` that is not identically zero vanishes at AT MOST ONE `z : K`! -/
private theorem exists_at_most_one_zero_affine {F₀ F₁ : MvPolynomial (Fin 4) K}
    (hne : ∃ z : K, F₀ + C z * F₁ ≠ 0) :
    ∃ z₀ : K, ∀ z : K, z ≠ z₀ → F₀ + C z * F₁ ≠ 0 := by
  by_cases h0 : ∃ z₀ : K, F₀ + C z₀ * F₁ = 0
  · obtain ⟨z₀, hz₀⟩ := h0
    refine ⟨z₀, fun z hne' h0' ↦ ?_⟩
    have hdiff : C (z - z₀) * F₁ = 0 := by rw [map_sub]; linear_combination h0' - hz₀
    have hF1 : F₁ = 0 := (mul_eq_zero.mp hdiff).resolve_left (fun h0 ↦
      sub_ne_zero.mpr hne' (by simpa using congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0))
    have hF0 : F₀ = 0 := by rw [hF1, mul_zero, add_zero] at hz₀; exact hz₀
    obtain ⟨w, hw⟩ := hne
    exact hw (by rw [hF0, hF1, mul_zero, add_zero])
  · push Not at h0
    exact ⟨0, fun z _ ↦ h0 z⟩

/-- Lifting `TopPropAt R r₁ r₂ r₃` from a cofinite set of `r₁` (avoiding `α_R = 0` and one bad point)
to ALL `r₁ : K`! -/
private theorem forall_topPropAt_of_cofinite_r1 [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    {r₂ r₃ : K} {r₁₀ : K} (hα₀ : eval ![r₁₀, r₂, r₃] (allDegAlpha R) ≠ 0)
    (z₀ : K) (h : ∀ r₁ : K, r₁ ≠ z₀ → eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0 → TopPropAt R r₁ r₂ r₃) :
    ∀ r₁ : K, TopPropAt R r₁ r₂ r₃ := by
  let pα : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C r₂, Polynomial.C r₃] (allDegAlpha R)
  have hpα_ev (z : K) : pα.eval z = eval ![z, r₂, r₃] (allDegAlpha R) := by
    dsimp only [pα]; rw [poly_eval_eval₂_rst]
    exact congrArg (fun f ↦ eval f (allDegAlpha R)) (funext fun i ↦ by fin_cases i <;> simp)
  have hpα_ne : pα ≠ 0 := fun h0 ↦ hα₀ (by rw [← hpα_ev r₁₀, h0, Polynomial.eval_zero])
  intro r₁ y w
  let a0 := eval y (topA R 0 r₂ r₃); let a1 := eval y (topA R 1 r₂ r₃) - a0
  let a0' := eval w (topA R 0 r₂ r₃); let a1' := eval w (topA R 1 r₂ r₃) - a0'
  let b0 := eval y (topB R 0 r₂ r₃); let b1 := eval y (topB R 1 r₂ r₃) - b0
  let b0' := eval w (topB R 0 r₂ r₃); let b1' := eval w (topB R 1 r₂ r₃) - b0'
  let pC : Polynomial K :=
    (Polynomial.C b0 + Polynomial.C b1 * Polynomial.X) * (Polynomial.C a0' + Polynomial.C a1' * Polynomial.X) -
    (Polynomial.C b0' + Polynomial.C b1' * Polynomial.X) * (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X)
  have hpC_ev (z : K) : pC.eval z =
      eval y (topB R z r₂ r₃) * eval w (topA R z r₂ r₃) -
        eval w (topB R z r₂ r₃) * eval y (topA R z r₂ r₃) := by
    rw [topA_affine_z hMAR z r₂ r₃, topB_affine_z hMAR z r₂ r₃]
    simp only [pC, a0, a1, a0', a1', b0, b1, b0', b1', Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, map_sub, eval_C]
    ring
  have hmul : pα * (Polynomial.X - Polynomial.C z₀) * pC = 0 := Polynomial.funext fun z ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero, hpα_ev, hpC_ev]
    by_cases hzz : z = z₀
    · rw [hzz, sub_self, mul_zero, zero_mul]
    · by_cases hαz : eval ![z, r₂, r₃] (allDegAlpha R) = 0
      · rw [hαz, zero_mul, zero_mul]
      · rw [h z hzz hαz y w, sub_self, mul_zero]
  have hXne : (Polynomial.X - Polynomial.C z₀ : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero z₀
  have hpC0 : pC = 0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hpα_ne hXne)
  have h0 := congrArg (Polynomial.eval r₁) hpC0
  rw [hpC_ev, Polynomial.eval_zero] at h0
  exact sub_eq_zero.mp h0

/-- **Fiber-Level 4-Step Induction (FIXED `(r₂, r₃)`):**
either `TopPropAt R r₁ r₂ r₃` holds for ALL `r₁ : K`, OR `qA = 0` AND outside at most one `z₀ : K`,
every `r₁` with `α_R(r₁, r₂, r₃) ≠ 0` satisfies `TopPropAt R r₁ r₂ r₃ ∨ IsLeftTwinAt ∨ IsRightTwinAt`! -/
private theorem fiber_topPropAt_or_twin [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hα1R : clearedAlpha1 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0)
    (hB1R : clearedB1 (complementPoly Q) = 0)
    {r₁₀ r₂ r₃ : K} (hα₀ : eval ![r₁₀, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0)
    (hpq₀ : (topA Q (-eval ![r₁₀, r₂, r₃] (allDegBeta (complementPoly Q)) /
        eval ![r₁₀, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 ∨
      (topA Q (-eval ![r₁₀, r₂, r₃] (allDegBeta (complementPoly Q)) /
        eval ![r₁₀, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 1}) ≠ 0) :
    (∀ r₁ : K, TopPropAt (complementPoly Q) r₁ r₂ r₃) ∨
    ((topA Q (-eval ![r₁₀, r₂, r₃] (allDegBeta (complementPoly Q)) /
        eval ![r₁₀, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 1}) = 0 ∧
     ∃ z₀ : K, ∀ r₁ : K, r₁ ≠ z₀ → eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0 →
       TopPropAt (complementPoly Q) r₁ r₂ r₃ ∨
       IsLeftTwinAt (complementPoly Q) r₁ r₂ r₃ ∨ IsRightTwinAt (complementPoly Q) r₁ r₂ r₃) := by
  set R := complementPoly Q
  have hMAR : IsMultiAffine R :=
    (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1.multiAffine
  set φ := -eval ![r₁₀, r₂, r₃] (allDegBeta R) / eval ![r₁₀, r₂, r₃] (allDegAlpha R)
  have hφ_indep (r₁ : K) (hα : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0) :
      -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R) = φ := by
    have h := x4Val_indep_x1_of_wronskian0_zero hW0R 0 0 r₁ r₁₀ r₂ r₃ hα hα₀
    have hm1 : midTriple ![0, r₁, r₂, r₃] = ![r₁, r₂, r₃] := by funext i; fin_cases i <;> rfl
    have hm0 : midTriple ![0, r₁₀, r₂, r₃] = ![r₁₀, r₂, r₃] := by funext i; fin_cases i <;> rfl
    unfold x4Val at h; rwa [hm1, hm0] at h
  let Ash (z : K) : MvPolynomial (Fin 4) K := shiftPolyBT (fun _ ↦ φ) (topA R z r₂ r₃)
  let Bsh (z : K) : MvPolynomial (Fin 4) K := shiftPolyBT (fun _ ↦ φ) (topB R z r₂ r₃)
  have hAsh_aff (z : K) (d : ℕ) :
      homogPartBT d (Ash z) = homogPartBT d (Ash 0) + C z * homogPartBT d (Ash 1 - Ash 0) := by
    dsimp only [Ash]
    rw [topA_affine_z hMAR z r₂ r₃, shiftPolyBT_add_rst, shiftPolyBT_C_mul_rst,
      homogPartBT_add_rst, homogPartBT_C_mul_rst]
    have hsub : shiftPolyBT (fun _ ↦ φ) (topA R 1 r₂ r₃ - topA R 0 r₂ r₃) =
        shiftPolyBT (fun _ ↦ φ) (topA R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topA R 0 r₂ r₃) := by
      unfold shiftPolyBT; rw [eval₂_sub]
    rw [hsub]
  have hBsh_aff (z : K) (d : ℕ) :
      homogPartBT d (Bsh z) = homogPartBT d (Bsh 0) + C z * homogPartBT d (Bsh 1 - Bsh 0) := by
    dsimp only [Bsh]
    rw [topB_affine_z hMAR z r₂ r₃, shiftPolyBT_add_rst, shiftPolyBT_C_mul_rst,
      homogPartBT_add_rst, homogPartBT_C_mul_rst]
    have hsub : shiftPolyBT (fun _ ↦ φ) (topB R 1 r₂ r₃ - topB R 0 r₂ r₃) =
        shiftPolyBT (fun _ ↦ φ) (topB R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ) (topB R 0 r₂ r₃) := by
      unfold shiftPolyBT; rw [eval₂_sub]
    rw [hsub]
  have h0_all (z : K) : homogPartBT 0 (Ash z) = 0 ∧ homogPartBT 0 (Bsh z) = 0 :=
    ⟨homogPartBT_zero_eq_zero_of_eval_zero (eval_zero_topAB_sh_eq_zero hMAR hW0R hα1R hA1R hB1R hα₀ z).1,
     homogPartBT_zero_eq_zero_of_eval_zero (eval_zero_topAB_sh_eq_zero hMAR hW0R hα1R hA1R hB1R hα₀ z).2⟩
  -- Helper: from `∀ z, homogPartBT m (Ash z) = 0 ∧ homogPartBT m (Bsh z) = 0`, also `Asl, Bsl` vanish at `m`!
  have hvan_of_all (m : ℕ) (h : ∀ z : K, homogPartBT m (Ash z) = 0 ∧ homogPartBT m (Bsh z) = 0)
      (r₁ : K) (hα : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0) :
      let φ' := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
      homogPartBT m (shiftPolyBT (fun _ ↦ φ') (topA R r₁ r₂ r₃)) = 0 ∧
      homogPartBT m (shiftPolyBT (fun _ ↦ φ') (topA R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ') (topA R 0 r₂ r₃)) = 0 ∧
      homogPartBT m (shiftPolyBT (fun _ ↦ φ') (topB R r₁ r₂ r₃)) = 0 ∧
      homogPartBT m (shiftPolyBT (fun _ ↦ φ') (topB R 1 r₂ r₃) - shiftPolyBT (fun _ ↦ φ') (topB R 0 r₂ r₃)) = 0 := by
    intro φ'
    have hφeq : φ' = φ := hφ_indep r₁ hα
    rw [hφeq]
    exact ⟨(h r₁).1, by rw [homogPartBT_sub_rst, (h 1).1, (h 0).1, sub_self],
      (h r₁).2, by rw [homogPartBT_sub_rst, (h 1).2, (h 0).2, sub_self]⟩
  -- Helper for `d₀ ∈ {2, 3, 4}`: if `∀ m < d₀, ∀ z, ... = 0` and `∃ z, ... ≠ 0`, then `∀ r₁, TopPropAt R r₁ r₂ r₃`!
  have hhigher (d₀ : ℕ) (hd₀_ge : 2 ≤ d₀) (hd₀_le : d₀ ≤ 4)
      (hbelow : ∀ m < d₀, ∀ z : K, homogPartBT m (Ash z) = 0 ∧ homogPartBT m (Bsh z) = 0)
      (hne : ∃ z : K, homogPartBT d₀ (Ash z) ≠ 0 ∨ homogPartBT d₀ (Bsh z) ≠ 0) :
      ∀ r₁ : K, TopPropAt R r₁ r₂ r₃ := by
    have hz₀ : ∃ z₀ : K, ∀ z ≠ z₀, homogPartBT d₀ (Ash z) ≠ 0 ∨ homogPartBT d₀ (Bsh z) ≠ 0 := by
      rcases hne with ⟨z, hz | hz⟩
      · obtain ⟨z₀, hz₀⟩ := exists_at_most_one_zero_affine (F₀ := homogPartBT d₀ (Ash 0))
          (F₁ := homogPartBT d₀ (Ash 1 - Ash 0)) ⟨z, by rwa [← hAsh_aff z d₀]⟩
        exact ⟨z₀, fun w hw ↦ Or.inl (by rw [hAsh_aff w d₀]; exact hz₀ w hw)⟩
      · obtain ⟨z₀, hz₀⟩ := exists_at_most_one_zero_affine (F₀ := homogPartBT d₀ (Bsh 0))
          (F₁ := homogPartBT d₀ (Bsh 1 - Bsh 0)) ⟨z, by rwa [← hBsh_aff z d₀]⟩
        exact ⟨z₀, fun w hw ↦ Or.inr (by rw [hBsh_aff w d₀]; exact hz₀ w hw)⟩
    obtain ⟨z₀, hz₀⟩ := hz₀
    refine forall_topPropAt_of_cofinite_r1 hMAR hα₀ z₀ fun r₁ hr₁ hα ↦ ?_
    have hφeq := hφ_indep r₁ hα
    have hpq' := hpq₀; rw [← hφeq] at hpq'
    have hne' : homogPartBT d₀ (shiftPolyBT (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) /
        eval ![r₁, r₂, r₃] (allDegAlpha R)) (topA R r₁ r₂ r₃)) ≠ 0 ∨
      homogPartBT d₀ (shiftPolyBT (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) /
        eval ![r₁, r₂, r₃] (allDegAlpha R)) (topB R r₁ r₂ r₃)) ≠ 0 := by
      rw [hφeq]; exact hz₀ r₁ hr₁
    rcases pointwise_topPropAt_or_twin_of_minDeg hQ hΔ hW0R hflat hbot hα hpq' (by omega) hd₀_le
        (fun m hm ↦ hvan_of_all m (hbelow m hm) r₁ hα) hne' with hT | ⟨_, hd1, _⟩
    · exact hT
    · omega
  -- Outer 4-step split on `d = 1, 2, 3, 4`!
  by_cases h1 : ∃ z : K, homogPartBT 1 (Ash z) ≠ 0 ∨ homogPartBT 1 (Bsh z) ≠ 0
  · have hz₀ : ∃ z₀ : K, ∀ z ≠ z₀, homogPartBT 1 (Ash z) ≠ 0 ∨ homogPartBT 1 (Bsh z) ≠ 0 := by
      rcases h1 with ⟨z, hz | hz⟩
      · obtain ⟨z₀, hz₀⟩ := exists_at_most_one_zero_affine (F₀ := homogPartBT 1 (Ash 0))
          (F₁ := homogPartBT 1 (Ash 1 - Ash 0)) ⟨z, by rwa [← hAsh_aff z 1]⟩
        exact ⟨z₀, fun w hw ↦ Or.inl (by rw [hAsh_aff w 1]; exact hz₀ w hw)⟩
      · obtain ⟨z₀, hz₀⟩ := exists_at_most_one_zero_affine (F₀ := homogPartBT 1 (Bsh 0))
          (F₁ := homogPartBT 1 (Bsh 1 - Bsh 0)) ⟨z, by rwa [← hBsh_aff z 1]⟩
        exact ⟨z₀, fun w hw ↦ Or.inr (by rw [hBsh_aff w 1]; exact hz₀ w hw)⟩
    obtain ⟨z₀, hz₀⟩ := hz₀
    by_cases hq0 : (topA Q φ r₃ r₂).coeff (sqExp4 {0, 1}) = 0
    · right; refine ⟨hq0, z₀, fun r₁ hr₁ hα ↦ ?_⟩
      have hφeq := hφ_indep r₁ hα
      have hpq' := hpq₀; rw [← hφeq] at hpq'
      have hne' : homogPartBT 1 (shiftPolyBT (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) /
          eval ![r₁, r₂, r₃] (allDegAlpha R)) (topA R r₁ r₂ r₃)) ≠ 0 ∨
        homogPartBT 1 (shiftPolyBT (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) /
          eval ![r₁, r₂, r₃] (allDegAlpha R)) (topB R r₁ r₂ r₃)) ≠ 0 := by
        rw [hφeq]; exact hz₀ r₁ hr₁
      rcases pointwise_topPropAt_or_twin_of_minDeg hQ hΔ hW0R hflat hbot hα hpq' le_rfl (by omega)
          (fun m hm ↦ hvan_of_all m (fun z ↦ by have hm0 : m = 0 := (by omega); rw [hm0]; exact h0_all z) r₁ hα) hne' with
        hT | ⟨_, _, htw⟩
      · exact Or.inl hT
      · exact Or.inr htw
    · left
      refine forall_topPropAt_of_cofinite_r1 hMAR hα₀ z₀ fun r₁ hr₁ hα ↦ ?_
      have hφeq := hφ_indep r₁ hα
      have hpq' := hpq₀; rw [← hφeq] at hpq'
      have hne' : homogPartBT 1 (shiftPolyBT (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) /
          eval ![r₁, r₂, r₃] (allDegAlpha R)) (topA R r₁ r₂ r₃)) ≠ 0 ∨
        homogPartBT 1 (shiftPolyBT (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) /
          eval ![r₁, r₂, r₃] (allDegAlpha R)) (topB R r₁ r₂ r₃)) ≠ 0 := by
        rw [hφeq]; exact hz₀ r₁ hr₁
      rcases pointwise_topPropAt_or_twin_of_minDeg hQ hΔ hW0R hflat hbot hα hpq' le_rfl (by omega)
          (fun m hm ↦ hvan_of_all m (fun z ↦ by have hm0 : m = 0 := (by omega); rw [hm0]; exact h0_all z) r₁ hα) hne' with
        hT | ⟨hq0', _, _⟩
      · exact hT
      · rw [hφeq] at hq0'; exact absurd hq0' hq0
  · push Not at h1
    by_cases h2 : ∃ z : K, homogPartBT 2 (Ash z) ≠ 0 ∨ homogPartBT 2 (Bsh z) ≠ 0
    · left
      exact hhigher 2 le_rfl (by omega)
        (fun m hm ↦ by rcases show m = 0 ∨ m = 1 by omega with rfl | rfl; exacts [h0_all, h1]) h2
    · push Not at h2
      by_cases h3 : ∃ z : K, homogPartBT 3 (Ash z) ≠ 0 ∨ homogPartBT 3 (Bsh z) ≠ 0
      · left
        exact hhigher 3 (by omega) (by omega)
          (fun m hm ↦ by rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl; exacts [h0_all, h1, h2]) h3
      · push Not at h3
        by_cases h4 : ∃ z : K, homogPartBT 4 (Ash z) ≠ 0 ∨ homogPartBT 4 (Bsh z) ≠ 0
        · left
          exact hhigher 4 (by omega) le_rfl
            (fun m hm ↦ by
              rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega with rfl | rfl | rfl | rfl
              exacts [h0_all, h1, h2, h3]) h4
        · push Not at h4
          left
          intro r₁ y w
          have hAsh0 : Ash r₁ = 0 := by
            dsimp only [Ash]
            rw [eq_sum_homogPartBT_le4 (fun m ↦ degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topA hMAR r₁ r₂ r₃ m))]
            change homogPartBT 0 (Ash r₁) + homogPartBT 1 (Ash r₁) + homogPartBT 2 (Ash r₁) +
              homogPartBT 3 (Ash r₁) + homogPartBT 4 (Ash r₁) = 0
            rw [(h0_all r₁).1, (h1 r₁).1, (h2 r₁).1, (h3 r₁).1, (h4 r₁).1]; simp
          have hA0 : topA R r₁ r₂ r₃ = 0 := by
            refine MvPolynomial.funext fun u ↦ ?_
            rw [map_zero]
            have hsh_ev : MvPolynomial.eval u (topA R r₁ r₂ r₃) =
                MvPolynomial.eval (fun m ↦ u m - φ) (Ash r₁) := by
              dsimp only [Ash]; unfold shiftPolyBT
              induction topA R r₁ r₂ r₃ using MvPolynomial.induction_on with
              | C a => simp
              | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
              | mul_X p m ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]; ring
            rw [hsh_ev, hAsh0, map_zero]
          rw [hA0, map_zero, map_zero, mul_zero, mul_zero]

/-! ### Section 3: 5-Line `W₀` Twin Kill & Global `TopPropAt (REV Q)` -/

private theorem eval_q5Val_twin_v04 (p : K) :
    q5Val p 0 ![0, 1, 2, 3, 0] 0 = -(3 * p) ∧
    q5Val p 0 ![0, 1, 2, 3, 0] 1 = -(6 * p) ∧
    q5Val p 0 ![0, 1, 2, 3, 0] 2 = -(3 * p) ∧
    q5Val p 0 ![0, 1, 2, 3, 0] 3 = -(2 * p) ∧
    q5Val p 0 ![0, 1, 2, 3, 0] 4 = p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold q5Val; dsimp only; rw [zero_mul, add_zero]; simp [Fin.succAbove]; ring)

set_option maxHeartbeats 800000 in
/-- **5-Line `W₀ = (0, 1, 1, 1, 0)` Twin Kill:**
using `v = ![0, 1, 2, 3, 0]` (`v 0 = v 4 = 0`, so the slope terms `Asl, Bsl` vanish identically on
faces `0` and `4`!), at ANY `(r₁, r₂, r₃)` with `α_R(r₁, r₂, r₃) ≠ 0`, `qA = 0`, `pA ≠ 0`, and ANY `s ≠ 0`:
- `IsLeftTwinAt R r₁ r₂ r₃` forces `eval (splitProfX R ![r₀ + s, r₁, r₂, r₃]) (pderiv (lagW3 3) R) = 0`;
- `IsRightTwinAt R r₁ r₂ r₃` forces `eval (splitProfX R ![r₀ + s, r₁, r₂, r₃]) (pderiv (lagW3 0) R) = 0`! -/
private theorem twin_kill_g3_or_g0 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hα1R : clearedAlpha1 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0)
    (hB1R : clearedB1 (complementPoly Q) = 0)
    {r₁ r₂ r₃ s : K} (hs : s ≠ 0) (hαR : eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0)
    (hpA : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
        eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0)
    (hqA : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
        eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff (sqExp4 {0, 1}) = 0) :
    let R := complementPoly Q
    let r₀ := -eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
    (IsLeftTwinAt R r₁ r₂ r₃ → eval (splitProfX R ![r₀ + s, r₁, r₂, r₃]) (pderiv (lagW3 3) R) = 0) ∧
    (IsRightTwinAt R r₁ r₂ r₃ → eval (splitProfX R ![r₀ + s, r₁, r₂, r₃]) (pderiv (lagW3 0) R) = 0) := by
  intro R r₀
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hCR : AllDegCandidate R :=
    (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  set α := eval ![r₁, r₂, r₃] (allDegAlpha R)
  set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / α
  set pA := (topA Q φ r₃ r₂).coeff (sqExp4 {0, 2})
  set x : Fin 4 → K := ![r₀ + s, r₁, r₂, r₃]
  set v : Fin 5 → K := ![0, 1, 2, 3, 0]
  set g₃ := eval (splitProfX R x) (pderiv (lagW3 3) R)
  set g₀ := eval (splitProfX R x) (pderiv (lagW3 0) R)
  have hAx_ne : eval x (allDegA R) ≠ 0 := by
    rw [eval_allDegA_eq R x]
    have hmid : midTriple x = ![r₁, r₂, r₃] := by funext i; fin_cases i <;> rfl
    rw [hmid]; dsimp only [x, r₀, α]
    have h1 : eval ![r₁, r₂, r₃] (allDegAlpha R) *
        (-eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R) + s) +
        eval ![r₁, r₂, r₃] (allDegGamma R) = s * eval ![r₁, r₂, r₃] (allDegAlpha R) := by
      rw [mul_add, mul_div_cancel₀ _ hαR]; ring
    simpa only [Matrix.cons_val_zero, h1] using mul_ne_zero hs hαR
  set Ash := shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃)
  set Bsh := shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃)
  have h0_Ash : homogPartBT 0 Ash = 0 :=
    homogPartBT_zero_eq_zero_of_eval_zero (eval_zero_topAB_sh_eq_zero hMAR hW0R hα1R hA1R hB1R hαR r₁).1
  have h0_Bsh : homogPartBT 0 Bsh = 0 :=
    homogPartBT_zero_eq_zero_of_eval_zero (eval_zero_topAB_sh_eq_zero hMAR hW0R hα1R hA1R hB1R hαR r₁).2
  have hqv := eval_q5Val_twin_v04 pA
  have hPS_04_AB (t : K) :
      let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
        fun m ↦ genLowerZ R x (pertCurve v t) (k.succAbove m) - PowerSeries.C φ
      eval₂ PowerSeries.C (wUp 0) Bsh * eval₂ PowerSeries.C (wUp 4) Ash =
        eval₂ PowerSeries.C (wUp 4) Bsh * eval₂ PowerSeries.C (wUp 0) Ash := by
    have hcr := allDeg_oneStep_general_series_cross_eq hMAR hCR.consistent hAx_ne
      (pertCurve v t) (pertCurve_coeff0 v t) 0 4 0
    obtain ⟨hA0, hB0⟩ := genUp_pertCurve_eq_shifted hMAR r₀ s r₁ r₂ r₃ φ v t 0 (Or.inr (Or.inl rfl))
    obtain ⟨hA4, hB4⟩ := genUp_pertCurve_eq_shifted hMAR r₀ s r₁ r₂ r₃ φ v t 4 (Or.inr (Or.inr rfl))
    have hv0 : v 0 = 0 := rfl
    have hv4 : v 4 = 0 := rfl
    rw [hA0, hB0, hA4, hB4, hv0, hv4] at hcr
    simpa only [map_zero, zero_mul, add_zero] using hcr
  -- Extract `[ε⁶]` for ANY `(F, G)` satisfying the `(0, 4)` cross identity!
  have heps6_eq {F G : MvPolynomial (Fin 4) K} (c : K)
      (hF0 : homogPartBT 0 F = 0) (hG0 : homogPartBT 0 G = 0)
      (hGt1 : homogPartBT 1 (G - C c * F) = 0)
      (hPS_04 : ∀ t : K,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v t) (k.succAbove m) - PowerSeries.C φ
        eval₂ PowerSeries.C (wUp 0) G * eval₂ PowerSeries.C (wUp 4) F =
          eval₂ PowerSeries.C (wUp 4) G * eval₂ PowerSeries.C (wUp 0) F)
      (t : K) :
      let w0 : Fin 4 → K := ![6 * pA / α, 3 * pA / α, 2 * pA / α, -(pA / α) - t * g₀ / (s * α)]
      let w4 : Fin 4 → K := ![3 * pA / α - t * g₃ / (s * α), 6 * pA / α, 3 * pA / α, 2 * pA / α]
      MvPolynomial.eval w0 (homogPartBT 2 (G - C c * F)) * MvPolynomial.eval w4 (homogPartBT 1 F) =
        MvPolynomial.eval w4 (homogPartBT 2 (G - C c * F)) * MvPolynomial.eval w0 (homogPartBT 1 F) := by
    intro w0 w4
    set Gt := G - C c * F
    let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
      fun m ↦ genLowerZ R x (pertCurve v t) (k.succAbove m) - PowerSeries.C φ
    have hPS_t : eval₂ PowerSeries.C (wUp 0) Gt * eval₂ PowerSeries.C (wUp 4) F =
        eval₂ PowerSeries.C (wUp 4) Gt * eval₂ PowerSeries.C (wUp 0) F := by
      have h := hPS_04 t
      dsimp only [Gt]; simp only [eval₂_sub, eval₂_mul, eval₂_C]; linear_combination h
    have hGt_van : ∀ m < 2, homogPartBT m Gt = 0 := fun m hm ↦ by
      rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
      · dsimp only [Gt]; rw [homogPartBT_sub_rst, homogPartBT_C_mul_rst, hG0, hF0]; simp
      · exact hGt1
    have hF_van : ∀ m < 1, homogPartBT m F = 0 := fun m hm ↦ by
      have hm0 : m = 0 := (by omega); rw [hm0]; exact hF0
    have hw_c (k : Fin 5) :
        (∀ m, PowerSeries.coeff 0 (wUp k m) = 0) ∧ (∀ m, PowerSeries.coeff 1 (wUp k m) = 0) :=
      ⟨fun m ↦ (genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot hs hαR v t (k.succAbove m)).1,
       fun m ↦ (genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot hs hαR v t (k.succAbove m)).2.1⟩
    have hc2_j (j : Fin 5) := (genLowerZ_pertCurve_coeffs hMA hΔ hW0R hflat hbot hs hαR v t j).2.2
    have hw0_c2 : (fun m ↦ PowerSeries.coeff 2 (wUp 0 m)) = w0 := by
      funext m
      fin_cases m
      · change PowerSeries.coeff 2 (wUp 0 0) = 6 * pA / α
        have hc := hc2_j 1; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.2.1] at hc
        dsimp only [wUp]; rw [show (0 : Fin 5).succAbove 0 = 1 by decide, hc]; simp; ring
      · change PowerSeries.coeff 2 (wUp 0 1) = 3 * pA / α
        have hc := hc2_j 2; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.2.2.1] at hc
        dsimp only [wUp]; rw [show (0 : Fin 5).succAbove 1 = 2 by decide, hc]; simp; ring
      · change PowerSeries.coeff 2 (wUp 0 2) = 2 * pA / α
        have hc := hc2_j 3; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.2.2.2.1] at hc
        dsimp only [wUp]; rw [show (0 : Fin 5).succAbove 2 = 3 by decide, hc]; simp; ring
      · change PowerSeries.coeff 2 (wUp 0 3) = -(pA / α) - t * g₀ / (s * α)
        have hc := hc2_j 4; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.2.2.2.2] at hc
        dsimp only [wUp]; rw [show (0 : Fin 5).succAbove 3 = 4 by decide, hc]; simp [g₀, x, r₀, α]; ring
    have hw4_c2 : (fun m ↦ PowerSeries.coeff 2 (wUp 4 m)) = w4 := by
      funext m
      fin_cases m
      · change PowerSeries.coeff 2 (wUp 4 0) = 3 * pA / α - t * g₃ / (s * α)
        have hc := hc2_j 0; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.1] at hc
        dsimp only [wUp]; rw [show (4 : Fin 5).succAbove 0 = 0 by decide, hc]; simp [g₃, x, r₀, α]; ring
      · change PowerSeries.coeff 2 (wUp 4 1) = 6 * pA / α
        have hc := hc2_j 1; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.2.1] at hc
        dsimp only [wUp]; rw [show (4 : Fin 5).succAbove 1 = 1 by decide, hc]; simp; ring
      · change PowerSeries.coeff 2 (wUp 4 2) = 3 * pA / α
        have hc := hc2_j 2; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.2.2.1] at hc
        dsimp only [wUp]; rw [show (4 : Fin 5).succAbove 2 = 2 by decide, hc]; simp; ring
      · change PowerSeries.coeff 2 (wUp 4 3) = 2 * pA / α
        have hc := hc2_j 3; rw [hqA] at hc; dsimp only [v] at hc; rw [hqv.2.2.2.1] at hc
        dsimp only [wUp]; rw [show (4 : Fin 5).succAbove 3 = 3 by decide, hc]; simp; ring
    have hmul_c (k1 k2 : Fin 5) :
        PowerSeries.coeff 6 (eval₂ PowerSeries.C (wUp k1) Gt * eval₂ PowerSeries.C (wUp k2) F) =
          MvPolynomial.eval (fun m ↦ PowerSeries.coeff 2 (wUp k1 m)) (homogPartBT 2 Gt) *
          MvPolynomial.eval (fun m ↦ PowerSeries.coeff 2 (wUp k2 m)) (homogPartBT 1 F) := by
      obtain ⟨hGt_lt, hGt_eq⟩ := coeff_eval₂_PS_of_minDeg2 (hw_c k1).1 (hw_c k1).2 hGt_van
      obtain ⟨hF_lt, hF_eq⟩ := coeff_eval₂_PS_of_minDeg2 (hw_c k2).1 (hw_c k2).2 hF_van
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (4, 2)]
      · rw [hGt_eq, hF_eq]
      · rintro ⟨a', b'⟩ hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases ha : a' < 4
        · rw [hGt_lt a' ha, zero_mul]
        · have hb : b' < 2 := by simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
          rw [hF_lt b' hb, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    have hceq := congrArg (PowerSeries.coeff 6) hPS_t
    rw [hmul_c 0 4, hmul_c 4 0, hw0_c2, hw4_c2] at hceq
    exact hceq
  have hPS_04_BA (t : K) :
      let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
        fun m ↦ genLowerZ R x (pertCurve v t) (k.succAbove m) - PowerSeries.C φ
      eval₂ PowerSeries.C (wUp 0) Ash * eval₂ PowerSeries.C (wUp 4) Bsh =
        eval₂ PowerSeries.C (wUp 4) Ash * eval₂ PowerSeries.C (wUp 0) Bsh := by
    have h := hPS_04_AB t; linear_combination -h
  -- Left twin ⇒ `g₃ = 0` (`t = 1` minus `t = -1`)!
  have hleft_core {F G : MvPolynomial (Fin 4) K}
      (hF0 : homogPartBT 0 F = 0) (hG0 : homogPartBT 0 G = 0)
      (hPS_04 : ∀ t : K,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v t) (k.succAbove m) - PowerSeries.C φ
        eval₂ PowerSeries.C (wUp 0) G * eval₂ PowerSeries.C (wUp 4) F =
          eval₂ PowerSeries.C (wUp 4) G * eval₂ PowerSeries.C (wUp 0) F)
      (hL : IsLeftTwinPair F G) : g₃ = 0 := by
    obtain ⟨c, a₀, μ₀, ha₀, hμ₀, hF1, hGt1, hGt2⟩ := hL
    have he1 := heps6_eq c hF0 hG0 hGt1 hPS_04 1
    have hem1 := heps6_eq c hF0 hG0 hGt1 hPS_04 (-1)
    rw [hF1, hGt2] at he1 hem1
    simp only [map_mul, map_add, map_sub, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he1 hem1
    have hdiff : (6 * pA * s) * g₃ = 0 := by
      field_simp [hs, hαR, ha₀, hμ₀, hpA] at he1 hem1
      linear_combination he1 - hem1
    have hcoeff_ne : (6 * pA * s : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpA) hs
    exact (mul_eq_zero.mp hdiff).resolve_left hcoeff_ne
  -- Right twin ⇒ `g₀ = 0` (`t = 1` minus `t = -1`)!
  have hright_core {F G : MvPolynomial (Fin 4) K}
      (hF0 : homogPartBT 0 F = 0) (hG0 : homogPartBT 0 G = 0)
      (hPS_04 : ∀ t : K,
        let wUp (k : Fin 5) : Fin 4 → PowerSeries K :=
          fun m ↦ genLowerZ R x (pertCurve v t) (k.succAbove m) - PowerSeries.C φ
        eval₂ PowerSeries.C (wUp 0) G * eval₂ PowerSeries.C (wUp 4) F =
          eval₂ PowerSeries.C (wUp 4) G * eval₂ PowerSeries.C (wUp 0) F)
      (hR : IsRightTwinPair F G) : g₀ = 0 := by
    obtain ⟨c, a₀, μ₀, ha₀, hμ₀, hF1, hGt1, hGt2⟩ := hR
    have he1 := heps6_eq c hF0 hG0 hGt1 hPS_04 1
    have hem1 := heps6_eq c hF0 hG0 hGt1 hPS_04 (-1)
    rw [hF1, hGt2] at he1 hem1
    simp only [map_mul, map_add, map_sub, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he1 hem1
    have hdiff : (6 * pA * s) * g₀ = 0 := by
      field_simp [hs, hαR, ha₀, hμ₀, hpA] at he1 hem1
      linear_combination hem1 - he1
    have hcoeff_ne : (6 * pA * s : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpA) hs
    exact (mul_eq_zero.mp hdiff).resolve_left hcoeff_ne
  exact ⟨fun hL ↦ hL.elim (hleft_core h0_Ash h0_Bsh hPS_04_AB) (hleft_core h0_Bsh h0_Ash hPS_04_BA),
         fun hR ↦ hR.elim (hright_core h0_Ash h0_Bsh hPS_04_AB) (hright_core h0_Bsh h0_Ash hPS_04_BA)⟩

/-- Collapse a `Vertex 4` polynomial (independent of `top4V`) onto the 4 layer variables `(x₀, x₁, x₂, x₃)`. -/
private def layEval4 (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  eval₂Hom C (fun v : Vertex 4 ↦ if h : Cube.weight v < 4 then X ⟨Cube.weight v, h⟩ else 0) F

/-- The cleared numerator of `eval (splitProfX R x) (pderiv (lagW3 m) R)` on `K⁴`. -/
private def topGradCrossPoly (R : MvPolynomial (Vertex 4) K) (m : Fin 4) : MvPolynomial (Fin 4) K :=
  layEval4 (pderiv top4V R) * layEval4 (pderiv (lagW3 m) (killVarBT top4V R)) -
    layEval4 (killVarBT top4V R) * layEval4 (pderiv (lagW3 m) (pderiv top4V R))

private theorem eval_layEval4_eq_top (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0)
    (x : Fin 4 → K) :
    MvPolynomial.eval x (layEval4 F) =
      MvPolynomial.eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) F := by
  unfold layEval4
  rw [coe_eval₂Hom, eval_eval₂]
  have hcomp : (MvPolynomial.eval x).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
    ext a; simp
  rw [hcomp]
  refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hFtop fun v hv ↦ ?_
  have hle := Cube.CountingCompletion.weight_le v
  have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
  have hlt : Cube.weight v < 4 := by omega
  simp only [hlt, ↓reduceDIte, eval_X, topProfile]
  have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
  rcases hc with h | h | h | h <;> simp [h]

private theorem pderiv_topA_eq {R : MvPolynomial (Vertex 4) K} (x₀ x₁ x₂ : K) (m : Fin 4) :
    pderiv m (topA R x₀ x₁ x₂) =
      eval₂Hom C (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then C x₀
        else if Cube.weight v = 1 then C x₁
        else if Cube.weight v = 2 then C x₂
        else if Cube.weight v = 3 then X (lagW3Idx v)
        else 0) (pderiv (lagW3 m) (pderiv top4V R)) := by
  let g : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then C x₀
    else if Cube.weight v = 1 then C x₁
    else if Cube.weight v = 2 then C x₂
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0
  have hgen (F : MvPolynomial (Vertex 4) K) :
      pderiv m (eval₂Hom C g F) = eval₂Hom C g (pderiv (lagW3 m) F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, eval₂Hom_X', Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
      have hg_pd : pderiv m (g v) = eval₂Hom C g (Pi.single (M := fun _ : Vertex 4 ↦ MvPolynomial (Vertex 4) K) (lagW3 m) 1 v) := by
        by_cases hvm : v = lagW3 m
        · subst hvm
          simp [g, wt_lagW3_rst m, lagW3Idx_lagW3_rst m]
        · have hpi : Pi.single (M := fun _ : Vertex 4 ↦ MvPolynomial (Vertex 4) K) (lagW3 m) 1 v = 0 :=
            Pi.single_eq_of_ne hvm 1
          rw [hpi, map_zero]
          dsimp only [g]
          have hle := Cube.CountingCompletion.weight_le v
          have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
              Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
          rcases hc with h | h | h | h | h
          · simp [h]
          · simp [h]
          · simp [h]
          · have hidx : lagW3Idx v ≠ m := fun h0 ↦ hvm (by rw [← lagW3_lagW3Idx_rst v h, h0])
            simp [h, pderiv_X, Pi.single_eq_of_ne hidx]
          · simp [h]
      rw [hg_pd]
  rw [topA_eq_eval₂Hom]; exact hgen (pderiv top4V R)

private theorem pderiv_topB_eq {R : MvPolynomial (Vertex 4) K} (x₀ x₁ x₂ : K) (m : Fin 4) :
    pderiv m (topB R x₀ x₁ x₂) =
      eval₂Hom C (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then C x₀
        else if Cube.weight v = 1 then C x₁
        else if Cube.weight v = 2 then C x₂
        else if Cube.weight v = 3 then X (lagW3Idx v)
        else 0) (pderiv (lagW3 m) (killVarBT top4V R)) := by
  let g : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then C x₀
    else if Cube.weight v = 1 then C x₁
    else if Cube.weight v = 2 then C x₂
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0
  rw [topB_eq_eval₂Hom_kill]
  have hgen (F : MvPolynomial (Vertex 4) K) :
      pderiv m (eval₂Hom C g F) = eval₂Hom C g (pderiv (lagW3 m) F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, eval₂Hom_X', Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
      have hg_pd : pderiv m (g v) = eval₂Hom C g (Pi.single (M := fun _ : Vertex 4 ↦ MvPolynomial (Vertex 4) K) (lagW3 m) 1 v) := by
        by_cases hvm : v = lagW3 m
        · subst hvm
          simp [g, wt_lagW3_rst m, lagW3Idx_lagW3_rst m]
        · have hpi : Pi.single (M := fun _ : Vertex 4 ↦ MvPolynomial (Vertex 4) K) (lagW3 m) 1 v = 0 :=
            Pi.single_eq_of_ne hvm 1
          rw [hpi, map_zero]
          dsimp only [g]
          have hle := Cube.CountingCompletion.weight_le v
          have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
              Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
          rcases hc with h | h | h | h | h
          · simp [h]
          · simp [h]
          · simp [h]
          · have hidx : lagW3Idx v ≠ m := fun h0 ↦ hvm (by rw [← lagW3_lagW3Idx_rst v h, h0])
            simp [h, pderiv_X, Pi.single_eq_of_ne hidx]
          · simp [h]
      rw [hg_pd]
  exact hgen (killVarBT top4V R)

private theorem eval_topGradCrossPoly_eq_allDegA_mul_pderiv {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hΔR : allDegDisc R = 0) (m : Fin 4) (x : Fin 4 → K)
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) :
    MvPolynomial.eval x (topGradCrossPoly R m) =
      eval x (allDegA R) * eval (splitProfX R x) (pderiv (lagW3 m) R) := by
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
  have hne : (lagW3 m : Vertex 4) ≠ top4V := by revert m; decide
  have hpd_dec : pderiv (lagW3 m) R =
      pderiv (lagW3 m) (killVarBT top4V R) + X top4V * pderiv (lagW3 m) (pderiv top4V R) := by
    conv_lhs => rw [hdec]
    simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_eq_of_ne hne.symm,
      mul_zero, add_zero]
  have htop_eq (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0) :
      eval (splitProfX R x) F = MvPolynomial.eval x (layEval4 F) := by
    rw [eval_layEval4_eq_top F hFtop x]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hFtop fun v hv ↦ ?_
    rw [splitProfX_eq_weightFin5]
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
    have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hc with h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
  have hA_eq : MvPolynomial.eval x (layEval4 (pderiv top4V R)) = eval x (allDegA R) := by
    rw [eval_layEval4_eq_top _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) x]
    have h1 := eval_pderiv_top4V_layer_allDeg hMAR ![x 0, x 1, x 2, x 3, 0]
    have hx4 : (![![x 0, x 1, x 2, x 3, 0] 0, ![x 0, x 1, x 2, x 3, 0] 1,
        ![x 0, x 1, x 2, x 3, 0] 2, ![x 0, x 1, x 2, x 3, 0] 3] : Fin 4 → K) = x := by
      funext i; fin_cases i <;> rfl
    rw [hx4] at h1; rw [← h1]
    refine congrArg (fun f ↦ eval f (pderiv top4V R)) (funext fun v ↦ ?_)
    have hle := Cube.CountingCompletion.weight_le v
    have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
    rcases hc with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
  have hB_eq : MvPolynomial.eval x (layEval4 (killVarBT top4V R)) = eval x (allDegB R) := by
    rw [eval_layEval4_eq_top _ (degreeOf_killVarBT_self top4V R) x, eval_killVarBT]
    have h1 := eval_layer_allDegB_rst hMAR ![x 0, x 1, x 2, x 3, 0] rfl
    have hx4 : (![![x 0, x 1, x 2, x 3, 0] 0, ![x 0, x 1, x 2, x 3, 0] 1,
        ![x 0, x 1, x 2, x 3, 0] 2, ![x 0, x 1, x 2, x 3, 0] 3] : Fin 4 → K) = x := by
      funext i; fin_cases i <;> rfl
    rw [hx4] at h1; rw [← h1]
    refine congrArg (fun f ↦ eval f R) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [show weightFin5 (top4V : Vertex 4) = 4 by decide]
    · rw [update_of_ne hv]
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
      · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [topProfile, hw, h]
  have hB_form : eval x (allDegB R) =
      eval (midTriple x) (allDegBeta R) * x 0 + eval (midTriple x) (allDegDelta R) :=
    eval_allDegB_eq_rst R x
  have hΔx : eval (midTriple x) (allDegAlpha R) * eval (midTriple x) (allDegDelta R) -
      eval (midTriple x) (allDegBeta R) * eval (midTriple x) (allDegGamma R) = 0 := by
    have h := congrArg (MvPolynomial.eval (midTriple x)) hΔR
    simpa only [allDegDisc, map_sub, map_mul, map_zero] using h
  have hAx_x4 : eval x (allDegA R) * x4Val R x = -eval x (allDegB R) := by
    rw [eval_allDegA_eq R x, hB_form]; unfold x4Val
    field_simp [hαx]; linear_combination hΔx
  have htop_sp : splitProfX R x top4V = x4Val R x := by
    rw [splitProfX_eq_weightFin5]; dsimp only
    rw [show weightFin5 (top4V : Vertex 4) = 4 by decide]; rfl
  have hdeg_kill : (pderiv (lagW3 m) (killVarBT top4V R)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_killVarBT_self _ _).le)
  have hdeg_pd : (pderiv (lagW3 m) (pderiv top4V R)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)).le)
  rw [hpd_dec, map_add, map_mul, eval_X, htop_sp, htop_eq _ hdeg_kill, htop_eq _ hdeg_pd]
  unfold topGradCrossPoly
  simp only [map_sub, map_mul, hA_eq, hB_eq]
  linear_combination -hAx_x4 * MvPolynomial.eval x (layEval4 (pderiv (lagW3 m) (pderiv top4V R)))

/-- Evaluation of `topGradCrossPoly R m` at `![a, b, c, d]` equals the diagonal Wronskian of
`topA R a b c` and `topB R a b c` with respect to coordinate `m`! -/
private theorem eval_topGradCrossPoly_eq_topAB {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (a b c d : K) (m : Fin 4) :
    MvPolynomial.eval ![a, b, c, d] (topGradCrossPoly R m) =
      MvPolynomial.eval (fun _ ↦ d) (topA R a b c) * MvPolynomial.eval (fun _ ↦ d) (pderiv m (topB R a b c)) -
      MvPolynomial.eval (fun _ ↦ d) (topB R a b c) * MvPolynomial.eval (fun _ ↦ d) (pderiv m (topA R a b c)) := by
  have hev_top (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0) :
      MvPolynomial.eval ![a, b, c, d] (layEval4 F) =
        MvPolynomial.eval (fun _ ↦ d) (eval₂Hom C (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then C a
          else if Cube.weight v = 1 then C b
          else if Cube.weight v = 2 then C c
          else if Cube.weight v = 3 then X (lagW3Idx v)
          else 0) F) := by
    rw [eval_layEval4_eq_top F hFtop ![a, b, c, d], coe_eval₂Hom, eval_eval₂]
    have hcomp : (MvPolynomial.eval (fun _ : Fin 4 ↦ d)).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
      ext r; simp
    rw [hcomp]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hFtop fun v hv ↦ ?_
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
    have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hc with h | h | h | h <;> simp [topProfile, h]
  have hdeg_kill : (pderiv (lagW3 m) (killVarBT top4V R)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_killVarBT_self _ _).le)
  have hdeg_pd : (pderiv (lagW3 m) (pderiv top4V R)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)).le)
  unfold topGradCrossPoly
  simp only [map_sub, map_mul]
  rw [hev_top (pderiv top4V R) (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)),
    hev_top (killVarBT top4V R) (degreeOf_killVarBT_self top4V R),
    hev_top (pderiv (lagW3 m) (killVarBT top4V R)) hdeg_kill,
    hev_top (pderiv (lagW3 m) (pderiv top4V R)) hdeg_pd,
    ← pderiv_topA_eq a b c m, ← pderiv_topB_eq a b c m, ← topA_eq_eval₂Hom, ← topB_eq_eval₂Hom_kill]

/-- Univariate diagonal restriction `δ ↦ F(δ, δ, δ, δ)`. -/
private def diagPoly (F : MvPolynomial (Fin 4) K) : Polynomial K :=
  eval₂ Polynomial.C (fun _ ↦ Polynomial.X) F

private theorem diagPoly_eval (F : MvPolynomial (Fin 4) K) (δ : K) :
    (diagPoly F).eval δ = MvPolynomial.eval (fun _ ↦ δ) F := by
  unfold diagPoly; rw [poly_eval_eval₂_rst]; simp only [Polynomial.eval_X]

private theorem diagPoly_add (F G : MvPolynomial (Fin 4) K) :
    diagPoly (F + G) = diagPoly F + diagPoly G := by
  unfold diagPoly; exact eval₂_add _ _

private theorem diagPoly_sub (F G : MvPolynomial (Fin 4) K) :
    diagPoly (F - G) = diagPoly F - diagPoly G := by
  unfold diagPoly; rw [eval₂_sub]

private theorem diagPoly_mul (F G : MvPolynomial (Fin 4) K) :
    diagPoly (F * G) = diagPoly F * diagPoly G := by
  unfold diagPoly; exact eval₂_mul _ _

private theorem diagPoly_C (c : K) : diagPoly (C c) = Polynomial.C c := by
  unfold diagPoly; exact eval₂_C _ _ _

private theorem diagPoly_homogPartBT [CharZero K] (k : ℕ) (F : MvPolynomial (Fin 4) K) :
    diagPoly (homogPartBT k F) =
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT k F)) * Polynomial.X ^ k := by
  refine Polynomial.funext fun δ ↦ ?_
  rw [diagPoly_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    show (fun _ : Fin 4 ↦ δ) = (fun i : Fin 4 ↦ δ * (fun _ : Fin 4 ↦ (1 : K)) i) from funext fun _ ↦ by simp,
    eval_smul_homogPartBT_rst]
  ring

private theorem pderiv_shiftPolyBT_rst (b : Fin 4 → K) (m : Fin 4) (F : MvPolynomial (Fin 4) K) :
    pderiv m (shiftPolyBT b F) = shiftPolyBT b (pderiv m F) := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p i ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih,
      map_add, pderiv_C, add_zero, eval₂_add]
    by_cases him : i = m
    · subst him; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne him]

private theorem homogPartBT_pderiv_rst (k : ℕ) (m : Fin 4) (F : MvPolynomial (Fin 4) K) :
    homogPartBT k (pderiv m F) = pderiv m (homogPartBT (k + 1) F) := by
  ext s
  rw [coeff_homogPartBT, coeff_pderiv, coeff_pderiv, coeff_homogPartBT]
  have hsum : (s + Finsupp.single m 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  rw [hsum]
  by_cases hs : s.sum (fun _ e ↦ e) = k
  · simp only [hs, ↓reduceIte]
  · have hs1 : s.sum (fun _ e ↦ e) + 1 ≠ k + 1 := by omega
    simp only [hs, hs1, ↓reduceIte, zero_mul]

private theorem eval_topGradCrossPoly_eq_diagPoly {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (a b c φ δ : K) (m : Fin 4) :
    let Ash := shiftPolyBT (fun _ ↦ φ) (topA R a b c)
    let Bsh := shiftPolyBT (fun _ ↦ φ) (topB R a b c)
    MvPolynomial.eval ![a, b, c, φ + δ] (topGradCrossPoly R m) =
      (diagPoly Ash * diagPoly (pderiv m Bsh) - diagPoly Bsh * diagPoly (pderiv m Ash)).eval δ := by
  intro Ash Bsh
  rw [eval_topGradCrossPoly_eq_topAB hMAR a b c (φ + δ) m,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    diagPoly_eval, diagPoly_eval, diagPoly_eval, diagPoly_eval]
  have hsh_ev (F : MvPolynomial (Fin 4) K) :
      MvPolynomial.eval (fun _ ↦ δ) (shiftPolyBT (fun _ ↦ φ) F) = MvPolynomial.eval (fun _ ↦ φ + δ) F := by
    unfold shiftPolyBT
    rw [eval_eval₂]
    have hcomp : (MvPolynomial.eval (fun _ : Fin 4 ↦ δ)).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
      ext r; simp
    rw [hcomp]; congr 1; funext i; simp; ring
  dsimp only [Ash, Bsh]
  rw [pderiv_shiftPolyBT_rst, pderiv_shiftPolyBT_rst, hsh_ev, hsh_ev, hsh_ev, hsh_ev]

/-- **Nonzero `[δ²]` Twin Witness:** any `IsLeftTwinPair` (at `m = 3`) or `IsRightTwinPair`
(at `m = 0`) produces a nonzero `coeff 2` of `diagPoly F * diagPoly (pderiv m G) - diagPoly G * diagPoly (pderiv m F)`! -/
private theorem coeff2_diagPoly_twin_ne_zero [CharZero K] {F G : MvPolynomial (Fin 4) K}
    (hMAF : ∀ i, F.degreeOf i ≤ 1) (hMAG : ∀ i, G.degreeOf i ≤ 1)
    (hF0 : homogPartBT 0 F = 0) (hG0 : homogPartBT 0 G = 0) :
    (IsLeftTwinPair F G →
      (diagPoly F * diagPoly (pderiv 3 G) - diagPoly G * diagPoly (pderiv 3 F)).coeff 2 ≠ 0) ∧
    (IsRightTwinPair F G →
      (diagPoly F * diagPoly (pderiv 0 G) - diagPoly G * diagPoly (pderiv 0 F)).coeff 2 ≠ 0) := by
  have hcore (m : Fin 4) (c a₀ μ₀ : K) (ha₀ : a₀ ≠ 0) (hμ₀ : μ₀ ≠ 0)
      (hF1_ev : MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 1 F) = a₀)
      (hF1_pd : pderiv m (homogPartBT 1 F) = 0)
      (hGt1 : homogPartBT 1 (G - C c * F) = 0)
      (hGt2_pd : MvPolynomial.eval (fun _ ↦ 1) (pderiv m (homogPartBT 2 (G - C c * F))) = μ₀) :
      (diagPoly F * diagPoly (pderiv m G) - diagPoly G * diagPoly (pderiv m F)).coeff 2 ≠ 0 := by
    set Gt := G - C c * F
    have hMAGt (i : Fin 4) : Gt.degreeOf i ≤ 1 := by
      dsimp only [Gt]
      refine (degreeOf_sub_le i _ _).trans (max_le (hMAG i) ?_)
      exact (degreeOf_mul_le i _ _).trans (by rw [degreeOf_C, zero_add]; exact hMAF i)
    have hGt0 : homogPartBT 0 Gt = 0 := by
      dsimp only [Gt]; rw [homogPartBT_sub_rst, homogPartBT_C_mul_rst, hG0, hF0]; simp
    have hred : diagPoly F * diagPoly (pderiv m G) - diagPoly G * diagPoly (pderiv m F) =
        diagPoly F * diagPoly (pderiv m Gt) - diagPoly Gt * diagPoly (pderiv m F) := by
      have hGeq : G = Gt + C c * F := by dsimp only [Gt]; ring
      conv_lhs => rw [hGeq]
      rw [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        diagPoly_add, diagPoly_add, diagPoly_mul, diagPoly_mul, diagPoly_C]
      ring
    rw [hred]
    have hexp (H : MvPolynomial (Fin 4) K) (hMAH : ∀ i, H.degreeOf i ≤ 1) :
        diagPoly H =
          Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 0 H)) +
          Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 1 H)) * Polynomial.X +
          Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 H)) * Polynomial.X ^ 2 +
          Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 H)) * Polynomial.X ^ 3 +
          Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 H)) * Polynomial.X ^ 4 := by
      conv_lhs => rw [eq_sum_homogPartBT_le4 hMAH]
      simp only [diagPoly_add, diagPoly_homogPartBT, pow_zero, mul_one, pow_one]
    have hMA_pdF (i : Fin 4) : (pderiv m F).degreeOf i ≤ 1 := (pderiv_degreeOf_le_bt m i F).trans (hMAF i)
    have hMA_pdGt (i : Fin 4) : (pderiv m Gt).degreeOf i ≤ 1 := (pderiv_degreeOf_le_bt m i Gt).trans (hMAGt i)
    have hDF : diagPoly F = Polynomial.X * (Polynomial.C a₀ +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 F)) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 F)) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 F)) * Polynomial.X ^ 3) := by
      rw [hexp F hMAF, hF0, map_zero, map_zero, zero_add, hF1_ev]; ring
    have hDGt : diagPoly Gt = Polynomial.X ^ 2 *
        (Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 Gt)) +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 Gt)) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 Gt)) * Polynomial.X ^ 2) := by
      rw [hexp Gt hMAGt, hGt0, hGt1, map_zero, map_zero, zero_mul, zero_add, zero_add]; ring
    have hDpdF : diagPoly (pderiv m F) = Polynomial.X *
        (Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 1 (pderiv m F))) +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 (pderiv m F))) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 (pderiv m F))) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 (pderiv m F))) * Polynomial.X ^ 3) := by
      rw [hexp (pderiv m F) hMA_pdF, homogPartBT_pderiv_rst 0 m F, hF1_pd, map_zero, map_zero, zero_add]; ring
    have hDpdGt : diagPoly (pderiv m Gt) = Polynomial.X * (Polynomial.C μ₀ +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 (pderiv m Gt))) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 (pderiv m Gt))) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 (pderiv m Gt))) * Polynomial.X ^ 3) := by
      rw [hexp (pderiv m Gt) hMA_pdGt, homogPartBT_pderiv_rst 0 m Gt, hGt1, map_zero, map_zero, map_zero, zero_add,
        homogPartBT_pderiv_rst 1 m Gt, hGt2_pd]; ring
    rw [hDF, hDGt, hDpdF, hDpdGt]
    set P' : Polynomial K := Polynomial.C a₀ +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 F)) * Polynomial.X +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 F)) * Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 F)) * Polynomial.X ^ 3
    set Q' : Polynomial K := Polynomial.C μ₀ +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 (pderiv m Gt))) * Polynomial.X +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 (pderiv m Gt))) * Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 (pderiv m Gt))) * Polynomial.X ^ 3
    set R' : Polynomial K := Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 Gt)) +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 Gt)) * Polynomial.X +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 Gt)) * Polynomial.X ^ 2
    set S' : Polynomial K := Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 1 (pderiv m F))) +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 2 (pderiv m F))) * Polynomial.X +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 3 (pderiv m F))) * Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.eval (fun _ ↦ 1) (homogPartBT 4 (pderiv m F))) * Polynomial.X ^ 3
    have hfac : Polynomial.X * P' * (Polynomial.X * Q') - Polynomial.X ^ 2 * R' * (Polynomial.X * S') =
        Polynomial.X ^ 2 * (P' * Q' - Polynomial.X * (R' * S')) := by ring
    rw [hfac, show (2 : ℕ) = 2 + 0 from rfl, Polynomial.coeff_X_pow_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
    have hP0 : P'.eval 0 = a₀ := by dsimp only [P']; simp
    have hQ0 : Q'.eval 0 = μ₀ := by dsimp only [Q']; simp
    rw [hP0, hQ0]
    exact mul_ne_zero ha₀ hμ₀
  constructor
  · rintro ⟨c, a₀, μ₀, ha₀, hμ₀, hF1, hGt1, hGt2⟩
    refine hcore 3 c a₀ μ₀ ha₀ hμ₀ ?_ ?_ hGt1 ?_
    · rw [hF1]; simp
    · rw [hF1]; simp [pderiv_X, Pi.single_eq_of_ne]
    · rw [hGt2]
      have hpd : pderiv (3 : Fin 4) (C μ₀ * (X 0 - X 1 + X 2) * X 3) = C μ₀ * (X 0 - X 1 + X 2) := by
        simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne, Pi.single_eq_same]
      rw [hpd]; simp
  · rintro ⟨c, a₀, μ₀, ha₀, hμ₀, hF1, hGt1, hGt2⟩
    refine hcore 0 c a₀ μ₀ ha₀ hμ₀ ?_ ?_ hGt1 ?_
    · rw [hF1]; simp
    · rw [hF1]; simp [pderiv_X, Pi.single_eq_of_ne]
    · rw [hGt2]
      have hpd : pderiv (0 : Fin 4) (C μ₀ * X 0 * (X 1 - X 2 + X 3)) = C μ₀ * (X 1 - X 2 + X 3) := by
        simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne, Pi.single_eq_same]; ring
      rw [hpd]; simp

private theorem topGradCrossPoly_ne_zero_of_twin [CharZero K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hW0R : wronskian0 R = 0)
    (hα1R : clearedAlpha1 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    {a b c : K} (hα : eval ![a, b, c] (allDegAlpha R) ≠ 0) :
    (IsLeftTwinAt R a b c → topGradCrossPoly R 3 ≠ 0) ∧
    (IsRightTwinAt R a b c → topGradCrossPoly R 0 ≠ 0) := by
  set φ := -eval ![a, b, c] (allDegBeta R) / eval ![a, b, c] (allDegAlpha R)
  set Ash := shiftPolyBT (fun _ ↦ φ) (topA R a b c)
  set Bsh := shiftPolyBT (fun _ ↦ φ) (topB R a b c)
  have hMAA : ∀ i, Ash.degreeOf i ≤ 1 := fun i ↦ degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topA hMAR a b c i)
  have hMAB : ∀ i, Bsh.degreeOf i ≤ 1 := fun i ↦ degreeOf_shiftPolyBT_le_one_rst _ (isMultiAffine_topB_rst hMAR a b c i)
  have h0A : homogPartBT 0 Ash = 0 :=
    homogPartBT_zero_eq_zero_of_eval_zero (eval_zero_topAB_sh_eq_zero hMAR hW0R hα1R hA1R hB1R hα a).1
  have h0B : homogPartBT 0 Bsh = 0 :=
    homogPartBT_zero_eq_zero_of_eval_zero (eval_zero_topAB_sh_eq_zero hMAR hW0R hα1R hA1R hB1R hα a).2
  have hne_of_c2 (m : Fin 4) (hc2 : (diagPoly Ash * diagPoly (pderiv m Bsh) - diagPoly Bsh * diagPoly (pderiv m Ash)).coeff 2 ≠ 0) :
      topGradCrossPoly R m ≠ 0 := by
    intro h0
    have hp0 : diagPoly Ash * diagPoly (pderiv m Bsh) - diagPoly Bsh * diagPoly (pderiv m Ash) = 0 :=
      Polynomial.funext fun δ ↦ by
        rw [← eval_topGradCrossPoly_eq_diagPoly hMAR a b c φ δ m, h0, map_zero, Polynomial.eval_zero]
    rw [hp0, Polynomial.coeff_zero] at hc2
    exact hc2 rfl
  constructor
  · rintro (hAB | hBA)
    · exact hne_of_c2 3 ((coeff2_diagPoly_twin_ne_zero hMAA hMAB h0A h0B).1 hAB)
    · refine hne_of_c2 3 fun h0 ↦ (coeff2_diagPoly_twin_ne_zero hMAB hMAA h0B h0A).1 hBA ?_
      have hneg : diagPoly Bsh * diagPoly (pderiv 3 Ash) - diagPoly Ash * diagPoly (pderiv 3 Bsh) =
          -(diagPoly Ash * diagPoly (pderiv 3 Bsh) - diagPoly Bsh * diagPoly (pderiv 3 Ash)) := by ring
      rw [hneg, Polynomial.coeff_neg, h0, neg_zero]
  · rintro (hAB | hBA)
    · exact hne_of_c2 0 ((coeff2_diagPoly_twin_ne_zero hMAA hMAB h0A h0B).2 hAB)
    · refine hne_of_c2 0 fun h0 ↦ (coeff2_diagPoly_twin_ne_zero hMAB hMAA h0B h0A).2 hBA ?_
      have hneg : diagPoly Bsh * diagPoly (pderiv 0 Ash) - diagPoly Ash * diagPoly (pderiv 0 Bsh) =
          -(diagPoly Ash * diagPoly (pderiv 0 Bsh) - diagPoly Bsh * diagPoly (pderiv 0 Ash)) := by ring
      rw [hneg, Polynomial.coeff_neg, h0, neg_zero]

/-! ### Cleared 3-variable Polynomials & Zariski Helpers -/

private def topAEvalPoly3 (R : MvPolynomial (Vertex 4) K) (y : Fin 4 → K) : MvPolynomial (Fin 3) K :=
  eval₂Hom C (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then C (y (lagW3Idx v))
    else 0) (pderiv top4V R)

private def topBEvalPoly3 (R : MvPolynomial (Vertex 4) K) (y : Fin 4 → K) : MvPolynomial (Fin 3) K :=
  eval₂Hom C (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then C (y (lagW3Idx v))
    else 0) (killVarBT top4V R)

private def topCrossPoly3 (R : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K) : MvPolynomial (Fin 3) K :=
  topBEvalPoly3 R y * topAEvalPoly3 R w - topBEvalPoly3 R w * topAEvalPoly3 R y

private theorem eval_topAEvalPoly3 (R : MvPolynomial (Vertex 4) K) (y : Fin 4 → K) (a b c : K) :
    eval ![a, b, c] (topAEvalPoly3 R y) = eval y (topA R a b c) := by
  unfold topAEvalPoly3; rw [topA_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval_eval₂, eval_eval₂]
  have h1 : (MvPolynomial.eval ![a, b, c]).comp (C : K →+* MvPolynomial (Fin 3) K) = RingHom.id K := by ext r; simp
  have h2 : (MvPolynomial.eval y).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by ext r; simp
  rw [h1, h2]; congr 1; funext v
  have hle := Cube.CountingCompletion.weight_le v
  have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hc with h | h | h | h | h <;> simp [h]

private theorem eval_topBEvalPoly3 (R : MvPolynomial (Vertex 4) K) (y : Fin 4 → K) (a b c : K) :
    eval ![a, b, c] (topBEvalPoly3 R y) = eval y (topB R a b c) := by
  unfold topBEvalPoly3; rw [topB_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval_eval₂, eval_eval₂]
  have h1 : (MvPolynomial.eval ![a, b, c]).comp (C : K →+* MvPolynomial (Fin 3) K) = RingHom.id K := by ext r; simp
  have h2 : (MvPolynomial.eval y).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by ext r; simp
  rw [h1, h2, eval₂_killVarBT]; congr 1; funext v
  by_cases hv : v = top4V
  · subst hv; simp [show Cube.weight (top4V : Vertex 4) = 4 by decide]
  · rw [update_of_ne hv]
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
    have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hc with h | h | h | h <;> simp [h]

private theorem eval_topCrossPoly3 (R : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K) (a b c : K) :
    eval ![a, b, c] (topCrossPoly3 R y w) =
      eval y (topB R a b c) * eval w (topA R a b c) - eval w (topB R a b c) * eval y (topA R a b c) := by
  unfold topCrossPoly3
  simp only [map_sub, map_mul, eval_topAEvalPoly3, eval_topBEvalPoly3]

/-- Coefficient `e` of `topA Q a b c` as a 3-variable polynomial in `(a, b, c)`. -/
def topACoeffPoly3 (Q : MvPolynomial (Vertex 4) K) (e : Fin 4 →₀ ℕ) : MvPolynomial (Fin 3) K :=
  (eval₂Hom (C.comp C) (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then C (X 0)
    else if Cube.weight v = 1 then C (X 1)
    else if Cube.weight v = 2 then C (X 2)
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0) (pderiv top4V Q)).coeff e

theorem eval_topACoeffPoly3 (Q : MvPolynomial (Vertex 4) K) (e : Fin 4 →₀ ℕ) (a b c : K) :
    eval ![a, b, c] (topACoeffPoly3 Q e) = (topA Q a b c).coeff e := by
  unfold topACoeffPoly3; rw [topA_eq_eval₂Hom, ← coeff_map]
  refine congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff e) ?_
  rw [coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  have hcomp2 : (MvPolynomial.map (MvPolynomial.eval ![a, b, c])).comp
      ((C : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 4) (MvPolynomial (Fin 3) K)).comp C) =
      (C : K →+* MvPolynomial (Fin 4) K) := by
    ext r; simp
  rw [hcomp2]
  refine congrArg (fun g ↦ eval₂ C g (pderiv top4V Q)) (funext fun v ↦ ?_)
  have hle := Cube.CountingCompletion.weight_le v
  have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hc with h | h | h | h | h <;> simp [h]

/-- Cleared 3-variable polynomial `α_R(r₁, r₂, r₃) * (topA Q φ r₃ r₂).coeff e` where `φ = -β_R / α_R`! -/
def clearTopACoeffPoly3 (Q : MvPolynomial (Vertex 4) K) (e : Fin 4 →₀ ℕ) : MvPolynomial (Fin 3) K :=
  let R := complementPoly Q
  let c0 := eval₂Hom C ![0, X 2, X 1] (topACoeffPoly3 Q e)
  let c1 := eval₂Hom C ![1, X 2, X 1] (topACoeffPoly3 Q e) - c0
  allDegAlpha R * c0 - allDegBeta R * c1

theorem eval_clearTopACoeffPoly3 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (e : Fin 4 →₀ ℕ) {r₁ r₂ r₃ : K} (hα : eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) ≠ 0) :
    eval ![r₁, r₂, r₃] (clearTopACoeffPoly3 Q e) =
      eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q)) *
        (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta (complementPoly Q)) /
          eval ![r₁, r₂, r₃] (allDegAlpha (complementPoly Q))) r₃ r₂).coeff e := by
  set R := complementPoly Q
  set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
  have hev_sub (w : K) :
      eval ![r₁, r₂, r₃] (eval₂Hom C ![C w, X 2, X 1] (topACoeffPoly3 Q e)) = (topA Q w r₃ r₂).coeff e := by
    rw [coe_eval₂Hom, eval_eval₂]
    have hcomp : (MvPolynomial.eval ![r₁, r₂, r₃]).comp (C : K →+* MvPolynomial (Fin 3) K) = RingHom.id K := by
      ext r; simp
    rw [hcomp, ← eval_topACoeffPoly3]
    exact congrArg (fun f ↦ eval f (topACoeffPoly3 Q e)) (funext fun i ↦ by fin_cases i <;> simp)
  have haff : (topA Q φ r₃ r₂).coeff e =
      (topA Q 0 r₃ r₂).coeff e + φ * ((topA Q 1 r₃ r₂).coeff e - (topA Q 0 r₃ r₂).coeff e) := by
    conv_lhs => rw [topA_affine_z hMA φ r₃ r₂]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have h0_eq : (![(0 : MvPolynomial (Fin 3) K), X 2, X 1] : Fin 3 → MvPolynomial (Fin 3) K) = ![C 0, X 2, X 1] := by
    funext i; fin_cases i <;> simp
  have h1_eq : (![(1 : MvPolynomial (Fin 3) K), X 2, X 1] : Fin 3 → MvPolynomial (Fin 3) K) = ![C 1, X 2, X 1] := by
    funext i; fin_cases i <;> simp
  unfold clearTopACoeffPoly3
  simp only [map_sub, map_mul, h0_eq, h1_eq, hev_sub]
  rw [haff]; dsimp only [φ, R] at hα ⊢; field_simp [hα]; ring

/-- Clear denominator of substituting `X 3 := num / den` into `F : MvPolynomial (Fin 4) K`. -/
private theorem exists_clear_last_var3 (F : MvPolynomial (Fin 4) K) (num den : MvPolynomial (Fin 3) K) :
    ∃ (N : MvPolynomial (Fin 3) K) (D : ℕ), ∀ r : Fin 3 → K, eval r den ≠ 0 →
      eval r N = eval r den ^ D * eval ![r 0, r 1, r 2, eval r num / eval r den] F := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun r _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨Np, Dp, hp⟩ := hp; obtain ⟨Nq, Dq, hq⟩ := hq
    refine ⟨Np * den ^ Dq + Nq * den ^ Dp, Dp + Dq, fun r hr ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, hp r hr, hq r hr]; ring
  | mul_X p i ih =>
    obtain ⟨Np, Dp, hp⟩ := ih
    fin_cases i
    · exact ⟨Np * X 0, Dp, fun r hr ↦ by simp [hp r hr]; ring⟩
    · exact ⟨Np * X 1, Dp, fun r hr ↦ by simp [hp r hr]; ring⟩
    · exact ⟨Np * X 2, Dp, fun r hr ↦ by simp [hp r hr]; ring⟩
    · refine ⟨Np * num, Dp + 1, fun r hr ↦ ?_⟩
      simp [hp r hr]
      field_simp [hr]; ring

/-- **Cofinite-Fiber Vanishing on `K⁴`:** if `E : MvPolynomial (Fin 3) K` is nonzero and on every
fiber `(r₂, r₃)` meeting `{E ≠ 0}`, outside at most one `z₀` every `r₁` with `E(r₁, r₂, r₃) ≠ 0`
gives `∀ s ≠ 0, G(r₀(r₁, r₂, r₃) + s, r₁, r₂, r₃) = 0`, then `G = 0` identically on `K⁴`! -/
private theorem eq_zero_of_cofinite_r1_eval [CharZero K]
    {E : MvPolynomial (Fin 3) K} (hE : E ≠ 0) {G : MvPolynomial (Fin 4) K}
    (r₀Fn : K → K → K → K)
    (hfib : ∀ r₂ r₃ : K, (∃ r₁₀ : K, eval ![r₁₀, r₂, r₃] E ≠ 0) →
      ∃ z₀ : K, ∀ r₁ : K, r₁ ≠ z₀ → eval ![r₁, r₂, r₃] E ≠ 0 →
        ∀ s : K, s ≠ 0 → eval ![r₀Fn r₁ r₂ r₃ + s, r₁, r₂, r₃] G = 0) :
    G = 0 := by
  -- Step 1: for any fixed `(r₁, r₂, r₃)` with `∀ s ≠ 0, G(r₀ + s, r₁, r₂, r₃) = 0`, `∀ x₀, G(x₀, r₁, r₂, r₃) = 0`.
  have hline_x0 (r₁ r₂ r₃ : K) (h : ∀ s ≠ 0, eval ![r₀Fn r₁ r₂ r₃ + s, r₁, r₂, r₃] G = 0) (x₀ : K) :
      eval ![x₀, r₁, r₂, r₃] G = 0 := by
    let p : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C r₁, Polynomial.C r₂, Polynomial.C r₃] G
    have hp (t : K) : p.eval t = eval ![t, r₁, r₂, r₃] G := by
      dsimp only [p]; rw [poly_eval_eval₂_rst]
      exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by fin_cases i <;> simp)
    have hmul : (Polynomial.X - Polynomial.C (r₀Fn r₁ r₂ r₃)) * p = 0 := Polynomial.funext fun t ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hp, Polynomial.eval_zero]
      by_cases ht : t = r₀Fn r₁ r₂ r₃
      · rw [ht, sub_self, zero_mul]
      · have hs : t - r₀Fn r₁ r₂ r₃ ≠ 0 := sub_ne_zero.mpr ht
        have h0 := h (t - r₀Fn r₁ r₂ r₃) hs
        rw [show r₀Fn r₁ r₂ r₃ + (t - r₀Fn r₁ r₂ r₃) = t by ring] at h0
        rw [h0, mul_zero]
    have hp0 : p = 0 := (mul_eq_zero.mp hmul).resolve_left (Polynomial.X_sub_C_ne_zero _)
    have hx := congrArg (Polynomial.eval x₀) hp0
    rwa [hp, Polynomial.eval_zero] at hx
  -- Step 2: for every `x₀ : K`, `E * G(x₀, ·, ·, ·) = 0` on `K³`, hence `G(x₀, ·, ·, ·) = 0`!
  have hGx0 (x₀ : K) : eval₂Hom C (![C x₀, X (0 : Fin 3), X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) G = 0 := by
    have hprod : E * eval₂Hom C (![C x₀, X (0 : Fin 3), X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) G = 0 := by
      refine MvPolynomial.funext fun r ↦ ?_
      rw [map_zero, map_mul]
      have hr : r = ![r 0, r 1, r 2] := by funext i; fin_cases i <;> rfl
      rw [hr]
      by_cases hEr : eval ![r 0, r 1, r 2] E = 0
      · rw [hEr, zero_mul]
      · obtain ⟨z₀, hz₀⟩ := hfib (r 1) (r 2) ⟨r 0, hEr⟩
        let pE : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (r 1), Polynomial.C (r 2)] E
        let pG : Polynomial K := eval₂ Polynomial.C ![Polynomial.C x₀, Polynomial.X, Polynomial.C (r 1), Polynomial.C (r 2)] G
        have hpE (t : K) : pE.eval t = eval ![t, r 1, r 2] E := by
          dsimp only [pE]; rw [poly_eval_eval₂_rst]
          exact congrArg (fun f ↦ eval f E) (funext fun i ↦ by fin_cases i <;> simp)
        have hpG (t : K) : pG.eval t = eval ![x₀, t, r 1, r 2] G := by
          dsimp only [pG]; rw [poly_eval_eval₂_rst]
          exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by fin_cases i <;> simp)
        have hpE_ne : pE ≠ 0 := fun h0 ↦ hEr (by rw [← hpE (r 0), h0, Polynomial.eval_zero])
        have hmul : pE * (Polynomial.X - Polynomial.C z₀) * pG = 0 := Polynomial.funext fun t ↦ by
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, hpE, hpG, Polynomial.eval_zero]
          by_cases htz : t = z₀
          · rw [htz, sub_self, mul_zero, zero_mul]
          · by_cases hEt : eval ![t, r 1, r 2] E = 0
            · rw [hEt, zero_mul, zero_mul]
            · rw [hline_x0 t (r 1) (r 2) (hz₀ t htz hEt) x₀, mul_zero]
        have hpG0 : pG = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hpE_ne (Polynomial.X_sub_C_ne_zero z₀))
        have hGr0 : eval ![x₀, r 0, r 1, r 2] G = 0 := by
          have h0 := congrArg (Polynomial.eval (r 0)) hpG0; rwa [hpG, Polynomial.eval_zero] at h0
        have hev : eval ![r 0, r 1, r 2] (eval₂Hom C (![C x₀, X (0 : Fin 3), X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) G) =
            eval ![x₀, r 0, r 1, r 2] G := by
          rw [coe_eval₂Hom, eval_eval₂]
          have hc : (MvPolynomial.eval ![r 0, r 1, r 2]).comp (C : K →+* MvPolynomial (Fin 3) K) = RingHom.id K := by
            ext a; simp
          rw [hc]; exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by fin_cases i <;> simp)
        rw [hev, hGr0, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_left hE
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  have h0 := congrArg (MvPolynomial.eval ![x 1, x 2, x 3]) (hGx0 (x 0))
  rw [map_zero, coe_eval₂Hom, eval_eval₂] at h0
  have hc : (MvPolynomial.eval ![x 1, x 2, x 3]).comp (C : K →+* MvPolynomial (Fin 3) K) = RingHom.id K := by
    ext a; simp
  rw [hc] at h0
  have hx_eq : (fun i : Fin 4 ↦ eval ![x 1, x 2, x 3] ((![C (x 0), X (0 : Fin 3), X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) i)) = x := by
    funext i; fin_cases i <;> simp
  rwa [show eval₂ (RingHom.id K) (fun i : Fin 4 ↦ eval ![x 1, x 2, x 3] ((![C (x 0), X (0 : Fin 3), X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) i)) G = eval x G from
    by rw [hx_eq]; rfl] at h0

/-- **Main Piece 3a Theorem:** Under `W2Zero` with `REV Q ∈ S2` and `topA Q ≠ 0` at some
`GenericPoleTriple`, `REV Q` satisfies `TopPropAt` EVERYWHERE and `wronskian2 (REV Q) = 0`! -/
theorem topPropAt_rev_of_w2Zero_of_topA_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hα1R : clearedAlpha1 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0)
    (hB1R : clearedB1 (complementPoly Q) = 0)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ ∧ topA Q x₀ x₁ x₂ ≠ 0) :
    (∀ r₁ r₂ r₃ : K, TopPropAt (complementPoly Q) r₁ r₂ r₃) ∧
    wronskian2 (complementPoly Q) = 0 := by
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR_ne : allDegAlpha R ≠ 0 := by
    intro h0; apply hα
    have h1 := congrArg (rename (Fin.rev : Fin 3 → Fin 3)) h0
    rw [show R = complementPoly Q from rfl, allDegAlpha_complementPoly, rename_rename, map_zero] at h1
    have hrev : ((Fin.rev : Fin 3 → Fin 3) ∘ Fin.rev) = id := by funext i; fin_cases i <;> rfl
    rwa [hrev, rename_id] at h1
  have hΔR : allDegDisc R = 0 := by
    rw [show R = complementPoly Q from rfl, allDegDisc_complementPoly, hΔ, map_zero]
  set P1 : MvPolynomial (Fin 3) K := clearTopACoeffPoly3 Q (sqExp4 {0, 2})
  set P2 : MvPolynomial (Fin 3) K := clearTopACoeffPoly3 Q (sqExp4 {0, 1})
  -- Step 1: `htopA_ne` witnesses `P1 ≠ 0 ∨ P2 ≠ 0`!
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
  -- Step 2: Prove `∀ r₁ r₂ r₃, TopPropAt R r₁ r₂ r₃`!
  have hTopAll : ∀ r₁ r₂ r₃ : K, TopPropAt R r₁ r₂ r₃ := by
    by_cases hP2 : P2 ≠ 0
    · -- Case A (`P2 ≠ 0`): `fiber_topPropAt_or_twin` forces `TopPropAt R` on `{α_R * P2 ≠ 0}`, lifting everywhere!
      set E := allDegAlpha R * P2
      have hE_ne : E ≠ 0 := mul_ne_zero hαR_ne hP2
      intro r₁ r₂ r₃ y w
      have hprod : E * topCrossPoly3 R y w = 0 := by
        refine MvPolynomial.funext fun r ↦ ?_
        rw [map_zero, map_mul]
        have hr : r = ![r 0, r 1, r 2] := by funext i; fin_cases i <;> rfl
        rw [hr]
        by_cases hEr : eval ![r 0, r 1, r 2] E = 0
        · rw [hEr, zero_mul]
        · simp only [E, map_mul, mul_ne_zero_iff] at hEr
          have hq_ne : (topA Q (-eval ![r 0, r 1, r 2] (allDegBeta R) /
              eval ![r 0, r 1, r 2] (allDegAlpha R)) (r 2) (r 1)).coeff (sqExp4 {0, 1}) ≠ 0 := by
            intro hq0
            have := eval_clearTopACoeffPoly3 hMA (sqExp4 {0, 1}) hEr.1
            rw [hq0, mul_zero] at this
            exact hEr.2 this
          rcases fiber_topPropAt_or_twin hQ hΔ hW0R hflat hbot hα1R hA1R hB1R hEr.1 (Or.inr hq_ne) with
            hall | ⟨hq0, _⟩
          · rw [eval_topCrossPoly3, hall (r 0) y w, sub_self, mul_zero]
          · exact absurd hq0 hq_ne
      have hC0 : topCrossPoly3 R y w = 0 := (mul_eq_zero.mp hprod).resolve_left hE_ne
      have hv := congrArg (MvPolynomial.eval ![r₁, r₂, r₃]) hC0
      rw [map_zero, eval_topCrossPoly3] at hv
      exact sub_eq_zero.mp hv
    · -- Case B (`P2 = 0`, so `P1 ≠ 0`): by contradiction, assume `¬ ∀ r₁ r₂ r₃, TopPropAt R r₁ r₂ r₃`!
      push Not at hP2
      have hP1 : P1 ≠ 0 := hP12_ne.resolve_right (fun h ↦ h hP2)
      by_contra hnotTop
      push Not at hnotTop
      obtain ⟨a₀, b₀, c₀, hnotAt⟩ := hnotTop
      have hnotAt' : ∃ y w : Fin 4 → K,
          eval y (topB R a₀ b₀ c₀) * eval w (topA R a₀ b₀ c₀) ≠
            eval w (topB R a₀ b₀ c₀) * eval y (topA R a₀ b₀ c₀) := by
        by_contra h; push Not at h; exact hnotAt h
      obtain ⟨y₀, w₀, hne_top⟩ := hnotAt'
      set M_top : MvPolynomial (Fin 3) K := topCrossPoly3 R y₀ w₀
      have hMtop_ne : M_top ≠ 0 := fun h0 ↦ hne_top (sub_eq_zero.mp (by
        have hv := congrArg (MvPolynomial.eval ![a₀, b₀, c₀]) h0
        rwa [map_zero, eval_topCrossPoly3] at hv))
      set D : MvPolynomial (Fin 3) K := allDegAlpha R * P1 * M_top
      have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero hαR_ne hP1) hMtop_ne
      -- Cleared 3-variable polynomials `C3A, C3B` for `∂₃ (topA R)` and `∂₃ (topB R)` at `x₃ = φ`!
      obtain ⟨C3A, dA, hC3A⟩ :=
        exists_clear_last_var3 (layEval4 (pderiv (lagW3 3) (pderiv top4V R))) (-allDegBeta R) (allDegAlpha R)
      obtain ⟨C3B, dB, hC3B⟩ :=
        exists_clear_last_var3 (layEval4 (pderiv (lagW3 3) (killVarBT top4V R))) (-allDegBeta R) (allDegAlpha R)
      have hC3A_ev (r₁ r₂ r₃ : K) (hαr : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0) :
          eval ![r₁, r₂, r₃] C3A = eval ![r₁, r₂, r₃] (allDegAlpha R) ^ dA *
            eval (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R))
              (pderiv 3 (topA R r₁ r₂ r₃)) := by
        have h1 := hC3A ![r₁, r₂, r₃] hαr
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg] at h1
        rw [h1]; congr 1
        set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
        have hdeg : (pderiv (lagW3 3) (pderiv top4V R)).degreeOf top4V = 0 :=
          Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)).le)
        rw [eval_layEval4_eq_top _ hdeg ![r₁, r₂, r₃, φ], pderiv_topA_eq r₁ r₂ r₃ 3, coe_eval₂Hom, eval_eval₂]
        have hc : (MvPolynomial.eval (fun _ : Fin 4 ↦ φ)).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
          ext r; simp
        rw [hc]
        refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun v hv ↦ ?_
        have hle := Cube.CountingCompletion.weight_le v
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
        have hc' : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hc' with h | h | h | h <;> simp [topProfile, h]
      have hC3B_ev (r₁ r₂ r₃ : K) (hαr : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0) :
          eval ![r₁, r₂, r₃] C3B = eval ![r₁, r₂, r₃] (allDegAlpha R) ^ dB *
            eval (fun _ ↦ -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R))
              (pderiv 3 (topB R r₁ r₂ r₃)) := by
        have h1 := hC3B ![r₁, r₂, r₃] hαr
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg] at h1
        rw [h1]; congr 1
        set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
        have hdeg : (pderiv (lagW3 3) (killVarBT top4V R)).degreeOf top4V = 0 :=
          Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (degreeOf_killVarBT_self _ _).le)
        rw [eval_layEval4_eq_top _ hdeg ![r₁, r₂, r₃, φ], pderiv_topB_eq r₁ r₂ r₃ 3, coe_eval₂Hom, eval_eval₂]
        have hc : (MvPolynomial.eval (fun _ : Fin 4 ↦ φ)).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
          ext r; simp
        rw [hc]
        refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun v hv ↦ ?_
        have hle := Cube.CountingCompletion.weight_le v
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_rst v h4)
        have hc' : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hc' with h | h | h | h <;> simp [topProfile, h]
      -- Connect `eval (fun _ ↦ φ) (pderiv 3 F)` with `(homogPartBT 1 (shiftPolyBT (fun _ ↦ φ) F)).coeff (single 3 1)`!
      have hpd3_eq_coeff (φ : K) (F : MvPolynomial (Fin 4) K) :
          eval (fun _ ↦ φ) (pderiv 3 F) = (homogPartBT 1 (shiftPolyBT (fun _ ↦ φ) F)).coeff (Finsupp.single 3 1) := by
        have h1 : eval (fun _ ↦ φ) (pderiv 3 F) = eval (0 : Fin 4 → K) (pderiv 3 (shiftPolyBT (fun _ ↦ φ) F)) := by
          rw [pderiv_shiftPolyBT_rst]; unfold shiftPolyBT; rw [eval_eval₂]
          have hc : (MvPolynomial.eval (0 : Fin 4 → K)).comp (C : K →+* MvPolynomial (Fin 4) K) = RingHom.id K := by
            ext r; simp
          rw [hc]
          exact congrArg (fun g ↦ eval₂ (RingHom.id K) g (pderiv 3 F)) (funext fun i ↦ by simp)
        rw [h1, eval_zero, constantCoeff_eq, coeff_pderiv, coeff_homogPartBT]
        have hsum : (Finsupp.single (3 : Fin 4) (1 : ℕ)).sum (fun _ e ↦ e) = 1 := Finsupp.sum_single_index rfl
        simp [hsum]
      -- Left twin forces `C3A = 0 ∧ C3B = 0`; Right twin forces `C3A ≠ 0 ∨ C3B ≠ 0`!
      have hleft_C3_zero {r₁ r₂ r₃ : K} (hαr : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0)
          (hL : IsLeftTwinAt R r₁ r₂ r₃) :
          eval ![r₁, r₂, r₃] C3A = 0 ∧ eval ![r₁, r₂, r₃] C3B = 0 := by
        set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
        have hpair {F G : MvPolynomial (Fin 4) K} (hLp : IsLeftTwinPair F G) :
            (homogPartBT 1 F).coeff (Finsupp.single 3 1) = 0 ∧ (homogPartBT 1 G).coeff (Finsupp.single 3 1) = 0 := by
          obtain ⟨c, a₀, _, _, _, hF1, hGt1, _⟩ := hLp
          have hF3 : (homogPartBT 1 F).coeff (Finsupp.single 3 1) = 0 := by
            rw [hF1, coeff_C_mul]
            simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
              Finsupp.sub_apply, MvPolynomial.coeff_X]
            have h03 : Finsupp.single (0 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := fun h ↦ by
              have := congrArg (fun f ↦ f 0) h; simp at this
            have h13 : Finsupp.single (1 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := fun h ↦ by
              have := congrArg (fun f ↦ f 1) h; simp at this
            have h23 : Finsupp.single (2 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := fun h ↦ by
              have := congrArg (fun f ↦ f 2) h; simp at this
            simp [h03, h13, h23]
          have hG1 : homogPartBT 1 G = C c * homogPartBT 1 F := by
            rw [homogPartBT_sub_rst, homogPartBT_C_mul_rst] at hGt1
            exact sub_eq_zero.mp hGt1
          exact ⟨hF3, by rw [hG1, coeff_C_mul, hF3, mul_zero]⟩
        have hAB : (homogPartBT 1 (shiftPolyBT (fun _ ↦ φ) (topA R r₁ r₂ r₃))).coeff (Finsupp.single 3 1) = 0 ∧
            (homogPartBT 1 (shiftPolyBT (fun _ ↦ φ) (topB R r₁ r₂ r₃))).coeff (Finsupp.single 3 1) = 0 :=
          hL.elim hpair fun h ↦ (hpair h).symm
        rw [hC3A_ev r₁ r₂ r₃ hαr, hC3B_ev r₁ r₂ r₃ hαr, hpd3_eq_coeff, hpd3_eq_coeff, hAB.1, hAB.2,
          mul_zero, mul_zero]
        exact ⟨rfl, rfl⟩
      have hright_C3_ne {r₁ r₂ r₃ : K} (hαr : eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0)
          (hRt : IsRightTwinAt R r₁ r₂ r₃) :
          eval ![r₁, r₂, r₃] C3A ≠ 0 ∨ eval ![r₁, r₂, r₃] C3B ≠ 0 := by
        set φ := -eval ![r₁, r₂, r₃] (allDegBeta R) / eval ![r₁, r₂, r₃] (allDegAlpha R)
        have hpair {F G : MvPolynomial (Fin 4) K} (hRp : IsRightTwinPair F G) :
            (homogPartBT 1 F).coeff (Finsupp.single 3 1) ≠ 0 := by
          obtain ⟨_, a₀, _, ha₀, _, hF1, _, _⟩ := hRp
          rw [hF1, coeff_C_mul]
          simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
            Finsupp.sub_apply, MvPolynomial.coeff_X]
          have h13 : Finsupp.single (1 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := fun h ↦ by
            have := congrArg (fun f ↦ f 1) h; simp at this
          have h23 : Finsupp.single (2 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := fun h ↦ by
            have := congrArg (fun f ↦ f 2) h; simp at this
          simpa [h13, h23] using ha₀
        rw [hC3A_ev r₁ r₂ r₃ hαr, hC3B_ev r₁ r₂ r₃ hαr, hpd3_eq_coeff, hpd3_eq_coeff]
        exact hRt.elim
          (fun h ↦ Or.inl (mul_ne_zero (pow_ne_zero dA hαr) (hpair h)))
          (fun h ↦ Or.inr (mul_ne_zero (pow_ne_zero dB hαr) (hpair h)))
      -- Helper: on any `{D ≠ 0}` fiber `(r₂, r₃)`, `fiber_topPropAt_or_twin` gives `z₀` outside which every `{D ≠ 0}` point is a twin!
      have hD_fiber (r₂ r₃ : K) (hEx : ∃ r₁₀ : K, eval ![r₁₀, r₂, r₃] D ≠ 0) :
          ∃ z₀ : K, ∀ r₁ : K, r₁ ≠ z₀ → eval ![r₁, r₂, r₃] D ≠ 0 →
            IsLeftTwinAt R r₁ r₂ r₃ ∨ IsRightTwinAt R r₁ r₂ r₃ := by
        obtain ⟨r₁₀, hDr₁₀⟩ := hEx
        simp only [D, map_mul, mul_ne_zero_iff] at hDr₁₀
        have hp_ne : (topA Q (-eval ![r₁₀, r₂, r₃] (allDegBeta R) /
            eval ![r₁₀, r₂, r₃] (allDegAlpha R)) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 := by
          intro hp0; have h := eval_clearTopACoeffPoly3 hMA (sqExp4 {0, 2}) hDr₁₀.1.1
          rw [hp0, mul_zero] at h; exact hDr₁₀.1.2 h
        rcases fiber_topPropAt_or_twin hQ hΔ hW0R hflat hbot hα1R hA1R hB1R hDr₁₀.1.1 (Or.inl hp_ne) with
          hall | ⟨_, z₀, hz₀⟩
        · exact absurd (by rw [eval_topCrossPoly3, hall r₁₀ y₀ w₀, sub_self]) hDr₁₀.2
        · refine ⟨z₀, fun r₁ hr₁ hDr₁ ↦ ?_⟩
          simp only [D, map_mul, mul_ne_zero_iff] at hDr₁
          rcases hz₀ r₁ hr₁ hDr₁.1.1 with hTop | htw
          · exact absurd (by rw [eval_topCrossPoly3, hTop y₀ w₀, sub_self]) hDr₁.2
          · exact htw
      -- Helper: from `E ≠ 0` (divisible by `D`), pick a point `(r₁, r₂, r₃)` with `E(r₁, r₂, r₃) ≠ 0` and `r₁ ≠ z₀`!
      have hpick_point {E : MvPolynomial (Fin 3) K} (hE_ne : E ≠ 0)
          (hfib : ∀ r₂ r₃ : K, (∃ r₁₀ : K, eval ![r₁₀, r₂, r₃] E ≠ 0) →
            ∃ z₀ : K, ∀ r₁ : K, r₁ ≠ z₀ → eval ![r₁, r₂, r₃] E ≠ 0 →
              IsLeftTwinAt R r₁ r₂ r₃ ∨ IsRightTwinAt R r₁ r₂ r₃) :
          ∃ r₁ r₂ r₃ : K, eval ![r₁, r₂, r₃] E ≠ 0 ∧ (IsLeftTwinAt R r₁ r₂ r₃ ∨ IsRightTwinAt R r₁ r₂ r₃) := by
        have hEx : ∃ r : Fin 3 → K, eval r E ≠ 0 := by
          by_contra h; push Not at h
          exact hE_ne (MvPolynomial.funext fun r ↦ by rw [map_zero]; exact h r)
        obtain ⟨r, hr⟩ := hEx
        have hr' : eval ![r 0, r 1, r 2] E ≠ 0 := by
          rwa [show (![r 0, r 1, r 2] : Fin 3 → K) = r from funext fun i ↦ by fin_cases i <;> rfl]
        obtain ⟨z₀, hz₀⟩ := hfib (r 1) (r 2) ⟨r 0, hr'⟩
        let pE : Polynomial K := eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (r 1), Polynomial.C (r 2)] E
        have hpE (t : K) : pE.eval t = eval ![t, r 1, r 2] E := by
          dsimp only [pE]; rw [poly_eval_eval₂_rst]
          exact congrArg (fun f ↦ eval f E) (funext fun i ↦ by fin_cases i <;> simp)
        have hpE_ne : pE ≠ 0 := fun h0 ↦ hr' (by rw [← hpE (r 0), h0, Polynomial.eval_zero])
        have hprod_ne : pE * (Polynomial.X - Polynomial.C z₀) ≠ 0 :=
          mul_ne_zero hpE_ne (Polynomial.X_sub_C_ne_zero z₀)
        have hEx_t : ∃ t : K, (pE * (Polynomial.X - Polynomial.C z₀)).eval t ≠ 0 := by
          by_contra h; push Not at h
          exact hprod_ne (Polynomial.funext fun t ↦ by rw [Polynomial.eval_zero]; exact h t)
        obtain ⟨t, ht⟩ := hEx_t
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hpE] at ht
        have hEt : eval ![t, r 1, r 2] E ≠ 0 := left_ne_zero_of_mul ht
        have htz : t ≠ z₀ := sub_ne_zero.mp (right_ne_zero_of_mul ht)
        exact ⟨t, r 1, r 2, hEt, hz₀ t htz hEt⟩
      -- Final 2-way split on `C3A = 0 ∧ C3B = 0` vs `C3A ≠ 0 ∨ C3B ≠ 0`!
      by_cases hC3_zero : C3A = 0 ∧ C3B = 0
      · -- Subcase B1 (`C3A = 0 ∧ C3B = 0`): `IsRightTwinAt` is impossible on `{D ≠ 0}` ⇒ `topGradCrossPoly R 3 = 0`!
        have hG3_zero : topGradCrossPoly R 3 = 0 := by
          refine eq_zero_of_cofinite_r1_eval hD_ne
            (fun r₁ r₂ r₃ ↦ -eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R))
            fun r₂ r₃ hEx ↦ ?_
          obtain ⟨z₀, hz₀⟩ := hD_fiber r₂ r₃ hEx
          refine ⟨z₀, fun r₁ hr₁ hDr₁ s hs ↦ ?_⟩
          have htw := hz₀ r₁ hr₁ hDr₁
          simp only [D, map_mul, mul_ne_zero_iff] at hDr₁
          have hL : IsLeftTwinAt R r₁ r₂ r₃ := htw.resolve_right fun hRt ↦ by
            rcases hright_C3_ne hDr₁.1.1 hRt with hA | hB
            · exact hA (by rw [hC3_zero.1, map_zero])
            · exact hB (by rw [hC3_zero.2, map_zero])
          have hp_ne : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta R) /
              eval ![r₁, r₂, r₃] (allDegAlpha R)) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 := by
            intro hp0; have h := eval_clearTopACoeffPoly3 hMA (sqExp4 {0, 2}) hDr₁.1.1
            rw [hp0, mul_zero] at h; exact hDr₁.1.2 h
          have hq_zero : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta R) /
              eval ![r₁, r₂, r₃] (allDegAlpha R)) r₃ r₂).coeff (sqExp4 {0, 1}) = 0 := by
            have h := eval_clearTopACoeffPoly3 hMA (sqExp4 {0, 1}) hDr₁.1.1
            change eval ![r₁, r₂, r₃] P2 = _ at h
            rw [hP2, map_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left hDr₁.1.1
          have hg3 := (twin_kill_g3_or_g0 hQ hΔ hW0R hflat hbot hα1R hA1R hB1R hs hDr₁.1.1 hp_ne hq_zero).1 hL
          have hmid : midTriple ![-eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R) + s,
              r₁, r₂, r₃] = ![r₁, r₂, r₃] := by funext i; fin_cases i <;> rfl
          rw [eval_topGradCrossPoly_eq_allDegA_mul_pderiv hMAR hΔR 3 _ (by rw [hmid]; exact hDr₁.1.1),
            hg3, mul_zero]
        obtain ⟨r₁, r₂, r₃, hDr, htw⟩ := hpick_point hD_ne hD_fiber
        simp only [D, map_mul, mul_ne_zero_iff] at hDr
        have hL : IsLeftTwinAt R r₁ r₂ r₃ := htw.resolve_right fun hRt ↦ by
          rcases hright_C3_ne hDr.1.1 hRt with hA | hB
          · exact hA (by rw [hC3_zero.1, map_zero])
          · exact hB (by rw [hC3_zero.2, map_zero])
        exact (topGradCrossPoly_ne_zero_of_twin hMAR hW0R hα1R hA1R hB1R hDr.1.1).1 hL hG3_zero
      · -- Subcase B2 (`C3A ≠ 0 ∨ C3B ≠ 0`): `IsLeftTwinAt` is impossible on `{D * C3 ≠ 0}` ⇒ `topGradCrossPoly R 0 = 0`!
        have hC3_ne : ∃ C3 : MvPolynomial (Fin 3) K, C3 ≠ 0 ∧
            ∀ r₁ r₂ r₃ : K, eval ![r₁, r₂, r₃] (allDegAlpha R) ≠ 0 →
              IsLeftTwinAt R r₁ r₂ r₃ → eval ![r₁, r₂, r₃] C3 = 0 := by
          by_cases hA : C3A ≠ 0
          · exact ⟨C3A, hA, fun r₁ r₂ r₃ hαr hL ↦ (hleft_C3_zero hαr hL).1⟩
          · push Not at hA
            have hB : C3B ≠ 0 := fun hB ↦ hC3_zero ⟨hA, hB⟩
            exact ⟨C3B, hB, fun r₁ r₂ r₃ hαr hL ↦ (hleft_C3_zero hαr hL).2⟩
        obtain ⟨C3, hC3, hL_kill⟩ := hC3_ne
        set DC := D * C3
        have hDC_ne : DC ≠ 0 := mul_ne_zero hD_ne hC3
        have hDC_fiber (r₂ r₃ : K) (hEx : ∃ r₁₀ : K, eval ![r₁₀, r₂, r₃] DC ≠ 0) :
            ∃ z₀ : K, ∀ r₁ : K, r₁ ≠ z₀ → eval ![r₁, r₂, r₃] DC ≠ 0 →
              IsLeftTwinAt R r₁ r₂ r₃ ∨ IsRightTwinAt R r₁ r₂ r₃ := by
          obtain ⟨r₁₀, hDCr₁₀⟩ := hEx
          simp only [DC, map_mul, mul_ne_zero_iff] at hDCr₁₀
          obtain ⟨z₀, hz₀⟩ := hD_fiber r₂ r₃ ⟨r₁₀, hDCr₁₀.1⟩
          exact ⟨z₀, fun r₁ hr₁ hDCr₁ ↦ hz₀ r₁ hr₁ (by simp only [DC, map_mul, mul_ne_zero_iff] at hDCr₁; exact hDCr₁.1)⟩
        have hG0_zero : topGradCrossPoly R 0 = 0 := by
          refine eq_zero_of_cofinite_r1_eval hDC_ne
            (fun r₁ r₂ r₃ ↦ -eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R))
            fun r₂ r₃ hEx ↦ ?_
          obtain ⟨z₀, hz₀⟩ := hDC_fiber r₂ r₃ hEx
          refine ⟨z₀, fun r₁ hr₁ hDCr₁ s hs ↦ ?_⟩
          have htw := hz₀ r₁ hr₁ hDCr₁
          simp only [DC, D, map_mul, mul_ne_zero_iff] at hDCr₁
          have hRt : IsRightTwinAt R r₁ r₂ r₃ := htw.resolve_left fun hL ↦ hDCr₁.2 (hL_kill r₁ r₂ r₃ hDCr₁.1.1.1 hL)
          have hp_ne : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta R) /
              eval ![r₁, r₂, r₃] (allDegAlpha R)) r₃ r₂).coeff (sqExp4 {0, 2}) ≠ 0 := by
            intro hp0; have h := eval_clearTopACoeffPoly3 hMA (sqExp4 {0, 2}) hDCr₁.1.1.1
            rw [hp0, mul_zero] at h; exact hDCr₁.1.1.2 h
          have hq_zero : (topA Q (-eval ![r₁, r₂, r₃] (allDegBeta R) /
              eval ![r₁, r₂, r₃] (allDegAlpha R)) r₃ r₂).coeff (sqExp4 {0, 1}) = 0 := by
            have h := eval_clearTopACoeffPoly3 hMA (sqExp4 {0, 1}) hDCr₁.1.1.1
            change eval ![r₁, r₂, r₃] P2 = _ at h
            rw [hP2, map_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left hDCr₁.1.1.1
          have hg0 := (twin_kill_g3_or_g0 hQ hΔ hW0R hflat hbot hα1R hA1R hB1R hs hDCr₁.1.1.1 hp_ne hq_zero).2 hRt
          have hmid : midTriple ![-eval ![r₁, r₂, r₃] (allDegGamma R) / eval ![r₁, r₂, r₃] (allDegAlpha R) + s,
              r₁, r₂, r₃] = ![r₁, r₂, r₃] := by funext i; fin_cases i <;> rfl
          rw [eval_topGradCrossPoly_eq_allDegA_mul_pderiv hMAR hΔR 0 _ (by rw [hmid]; exact hDCr₁.1.1.1),
            hg0, mul_zero]
        obtain ⟨r₁, r₂, r₃, hDCr, htw⟩ := hpick_point hDC_ne hDC_fiber
        simp only [DC, D, map_mul, mul_ne_zero_iff] at hDCr
        have hRt : IsRightTwinAt R r₁ r₂ r₃ := htw.resolve_left fun hL ↦ hDCr.2 (hL_kill r₁ r₂ r₃ hDCr.1.1.1 hL)
        exact (topGradCrossPoly_ne_zero_of_twin hMAR hW0R hα1R hA1R hB1R hDCr.1.1.1).2 hRt hG0_zero
  exact ⟨hTopAll, wronskian2_eq_zero_of_topPropAt hMAR hTopAll⟩

/-! ### Section 4: `Sing(REV Q)` & `G_R[W₃] = 0` -/

/-- **`Sing(REV Q)` (`G_pole_R[W₂] = 0`):** once `REV Q ∈ S2` satisfies `TopPropAt` everywhere and
`wronskian2 (REV Q) = 0`, `World2S2VPoleLineClose` + `World2S2TCorMain` force `G_pole_R[W₂] = 0`
at every `GenericPoleTriple` of `REV Q`! -/
theorem sing_rev_of_w2Zero_of_topA_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1R : clearedAlpha1 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0)
    (hB1R : clearedB1 (complementPoly Q) = 0)
    (hTopR : ∀ r₁ r₂ r₃ : K, TopPropAt (complementPoly Q) r₁ r₂ r₃)
    (hW2R : wronskian2 (complementPoly Q) = 0) :
    let R := complementPoly Q
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA R x₀ x₁ x₂ x₃ bot4V * layeredGradB R x₀ x₁ x₂ x₃ v₂ -
        layeredGradB R x₀ x₁ x₂ x₃ bot4V * layeredGradA R x₀ x₁ x₂ x₃ v₂ = 0 := by
  intro R
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hαR : allDegAlpha R ≠ 0 := by
    intro h0; apply hα
    have h1 := congrArg (rename (Fin.rev : Fin 3 → Fin 3)) h0
    rw [show R = complementPoly Q from rfl, allDegAlpha_complementPoly, rename_rename, map_zero] at h1
    have hrev : ((Fin.rev : Fin 3 → Fin 3) ∘ Fin.rev) = id := by funext i; fin_cases i <;> rfl
    rwa [hrev, rename_id] at h1
  have hΔR : allDegDisc R = 0 := by
    rw [show R = complementPoly Q from rfl, allDegDisc_complementPoly, hΔ, map_zero]
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    rw [show complementPoly R = Q from complementPoly_involutive Q]; exact hW0
  by_contra hNonSing
  have hNonSing' := hNonSing
  push Not at hNonSing'
  obtain ⟨u₀, u₁, u₂, u₃, hgu, v₂, hv₂, hGu_ne⟩ := hNonSing'
  by_cases hline : ∃ n : Fin 4, ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
      layeredGradA R x₀ x₁ x₂ x₃ (singV n) = 0
  · exact hypWorldIIS2FifthTopPoleLine_close R hR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hTopR hW2R hNonSing hline
  · push Not at hline
    let MG : MvPolynomial (Fin 4) K :=
      layeredGradAPoly R bot4V * layeredGradBPoly R v₂ - layeredGradBPoly R bot4V * layeredGradAPoly R v₂
    have hMG_ne : ¬ ∀ w₀ w₁ w₂ w₃ : K, GenericPoleTriple R w₀ w₁ w₂ → eval ![w₀, w₁, w₂, w₃] MG = 0 := by
      intro hall
      have h := hall u₀ u₁ u₂ u₃ hgu
      simp only [MG, map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] at h
      exact hGu_ne h
    have hMδ_ne (n : Fin 4) : ¬ ∀ w₀ w₁ w₂ w₃ : K, GenericPoleTriple R w₀ w₁ w₂ →
        eval ![w₀, w₁, w₂, w₃] (layeredGradAPoly R (singV n)) = 0 := by
      intro hall
      obtain ⟨z₀, z₁, z₂, z₃, hgz, hne⟩ := hline n
      exact hne (by have h := hall z₀ z₁ z₂ z₃ hgz; rwa [eval_layeredGradAPoly] at h)
    have hprod_ne :=
      genericPole_mul_not_forall_eq_zero (P := R) _ _
        (genericPole_mul_not_forall_eq_zero (P := R) _ _
          (genericPole_mul_not_forall_eq_zero (P := R) _ _
            (genericPole_mul_not_forall_eq_zero (P := R) MG (layeredGradAPoly R (singV 0)) hMG_ne (hMδ_ne 0))
            (hMδ_ne 1)) (hMδ_ne 2)) (hMδ_ne 3)
    push Not at hprod_ne
    obtain ⟨w₀, w₁, w₂, w₃, hgw, hprod⟩ := hprod_ne
    simp only [map_mul, mul_ne_zero_iff, eval_layeredGradAPoly, MG] at hprod
    have hδ : ∀ n : Fin 4, layeredGradA R w₀ w₁ w₂ w₃ (singV n) ≠ 0 := fun n ↦ by
      fin_cases n
      · exact hprod.1.1.1.2
      · exact hprod.1.1.2
      · exact hprod.1.2
      · exact hprod.2
    have hGw : layeredGradA R w₀ w₁ w₂ w₃ bot4V * layeredGradB R w₀ w₁ w₂ w₃ v₂ -
        layeredGradB R w₀ w₁ w₂ w₃ bot4V * layeredGradA R w₀ w₁ w₂ w₃ v₂ ≠ 0 := by
      simpa [map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly] using hprod.1.1.1.1
    exact false_of_caseT_of_g2_ne_zero_of_noPoleLine_of_weight1 hCR hαR hΔR hW0R hW0RR hTopR
      (fun a₀ a₁ a₂ a₃ hg hDAa n ↦ weight1_fact_of_rev hCR hΔR hW0R hW0RR hg a₃ hDAa n)
      hgw v₂ hv₂ hGw hδ

/-- **`G_R[W₃] = 0` from `TopPropAt R`:** at every regular layered point `x` (`α_R ≠ 0`, `A_R ≠ 0`),
all four weight-3 partial derivatives `pderiv (lagW3 n) R` vanish at `splitProfX R x`! -/
theorem eval_splitProfX_rev_pderiv_w3_eq_zero_of_topPropAt {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hΔR : allDegDisc R = 0)
    (hTopR : ∀ r₁ r₂ r₃ : K, TopPropAt R r₁ r₂ r₃)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (n : Fin 4) :
    eval (splitProfX R x) (pderiv (lagW3 n) R) = 0 := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  have hG0 : MvPolynomial.eval x (topGradCrossPoly R n) = 0 := by
    rw [hx, eval_topGradCrossPoly_eq_topAB hMAR (x 0) (x 1) (x 2) (x 3) n]
    have haff (F : MvPolynomial (Fin 4) K) (hMAF : F.degreeOf n ≤ 1) :
        eval (update (fun _ ↦ x 3) n (x 3 + 1)) F =
          eval (fun _ ↦ x 3) F + eval (fun _ ↦ x 3) (pderiv n F) := by
      have h1 := congrArg (MvPolynomial.eval (update (fun _ ↦ x 3) n (x 3 + 1))) (eq_killVarBT_add_X_mul_pderiv hMAF)
      have h2 := congrArg (MvPolynomial.eval (fun _ ↦ x 3)) (eq_killVarBT_add_X_mul_pderiv hMAF)
      simp only [map_add, map_mul, eval_X, update_self] at h1 h2
      have hk_eq : eval (update (fun _ ↦ x 3) n (x 3 + 1)) (killVarBT n F) =
          eval (fun _ ↦ x 3) (killVarBT n F) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_killVarBT_self n F)
          (fun i hi ↦ update_of_ne hi (x 3 + 1) (fun _ ↦ x 3))
      have hp_eq : eval (update (fun _ ↦ x 3) n (x 3 + 1)) (pderiv n F) =
          eval (fun _ ↦ x 3) (pderiv n F) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt hMAF)
          (fun i hi ↦ update_of_ne hi (x 3 + 1) (fun _ ↦ x 3))
      rw [hk_eq, hp_eq] at h1
      linear_combination h1 - h2
    have hcross := hTopR (x 0) (x 1) (x 2) (fun _ ↦ x 3) (update (fun _ ↦ x 3) n (x 3 + 1))
    rw [haff _ (isMultiAffine_topA hMAR (x 0) (x 1) (x 2) n),
      haff _ (isMultiAffine_topB_rst hMAR (x 0) (x 1) (x 2) n)] at hcross
    linear_combination -hcross
  have hrel := eval_topGradCrossPoly_eq_allDegA_mul_pderiv hMAR hΔR n x hαx
  rw [hG0] at hrel
  exact (mul_eq_zero.mp hrel.symm).resolve_left hAx

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
