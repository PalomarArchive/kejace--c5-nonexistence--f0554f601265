module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0StepA
import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge

/-!
# World II `|N| = 0` Complete Closure (All Degrees `d ≤ 16`)

This module closes the entire `|N| = 0` (`∀ n : Fin 4, clearedGradY P (lagW3 n) = 0`) case of
World II in arbitrary degree `d ≤ 16` over any algebraically closed characteristic-zero field `K`:

1. **Universal `|N| = 0` Power-Series Bridge & Jacobian Algebraic Independence (`GenericN0CurveAndJacobian`):**
   - `coeff_genUpBSer_eq_of_lt_zero_n0`: general curve extraction at `α(midTriple x) ≠ 0`, `A_bot ≠ 0`, `A_top ≠ 0`;
   - `eq_zero_of_eval₂_eq_zero_of_jacobian_det_ne_zero`: universal `Fin 4` Jacobian independence over `K[τ ⊕ σ]`.
2. **Layer-2 Peel `H1` (`Layer2PeelH1`):**
   - `B_top(x₀, x₁, w₂, w₃) = 0` via `World2N0StepA.pure_scalar_dy_dz_eq_zero` (both `r₀ ≥ 1` and `x₃ = 0`).
3. **Layer-1 Peels `H2`, `H3`, `H4` and Final Kill `killVarBT top4V Q = 0`:**
   - `H1 ⇒ H2` (`B_top(x₀, w₁, w₂, 0) = 0`),
   - `H1 + H2 ⇒ H3` (`B_top(x₀, w₁, x₂, w₃) = 0`),
   - `H1 + H2 + H3 ⇒ H4` (`B_top(x₀, w₁, w₂, x₃) = 0`),
   - `H1 + H2 + H3 + H4 ⇒ killVarBT top4V Q = 0 ⇒ False` (contradicting `FullSupport Q`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## 1. General `|N| = 0` Curve Extraction, Weighted Parts & Jacobian Independence -/

section GenericN0CurveAndJacobian

variable {K : Type*} [Field K]

/-- Weight-1 coordinate index of a weight-1 vertex `v : Vertex 4`. -/
def singCoord4 (v : Vertex 4) : Fin 4 :=
  if v 0 then 0 else if v 1 then 1 else if v 2 then 2 else 3

theorem singCoord4_singV (q : Fin 4) : singCoord4 (singV q) = q := by
  revert q; decide

theorem singV_singCoord4 {v : Vertex 4} (hv : weight v = 1) : singV (singCoord4 v) = v := by
  revert v hv; decide

/-- Full 4-cube profile `(x₀, w₁, w₂, w₃, 0)` with arbitrary `w₁ : Fin 4 → K`,
`w₂ : Pair4 → K`, `w₃ : Fin 4 → K`. -/
def prof0w1w2w3 (x₀ : K) (w₁ : Fin 4 → K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K) (v : Vertex 4) : K :=
  if weight v = 0 then x₀
  else if weight v = 1 then w₁ (singCoord4 v)
  else if weight v = 2 then w₂ (vertexToPair4 v)
  else if weight v = 3 then w₃ (missCoord4 v)
  else 0

theorem prof0w1w2w3_const_w1 (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K) :
    prof0w1w2w3 x₀ (fun _ ↦ x₁) w₂ w₃ = prof01w2w3 x₀ x₁ w₂ w₃ := by
  funext v; unfold prof0w1w2w3 prof01w2w3; split_ifs <;> rfl

/-- Weight-2 5-cube initial vertex corresponding to `ed : Edge5` (bit `true` at `ed.1` and `ed.2`). -/
def edge5ToInit2 (ed : Edge5) : Cube.InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = ed.val.1 ∨ k = ed.val.2), by
    rcases ed with ⟨⟨a, b⟩, hab⟩; revert a b hab; decide⟩

/-- Weight-2 `Edge5` index of a weight-2 `InitialVertex 4`. -/
def init2ToEdge5 (M : Cube.InitialVertex 4) : Edge5 :=
  let a : Fin 5 := if M.val 0 then 0 else if M.val 1 then 1 else if M.val 2 then 2 else 3
  let b : Fin 5 := if M.val 4 then 4 else if M.val 3 then 3 else if M.val 2 then 2 else 1
  if h : a < b then ⟨(a, b), h⟩ else ⟨(0, 1), by decide⟩

theorem init2ToEdge5_edge5ToInit2 (ed : Edge5) : init2ToEdge5 (edge5ToInit2 ed) = ed := by
  rcases ed with ⟨⟨a, b⟩, hab⟩; revert a b hab; decide

theorem edge5ToInit2_init2ToEdge5 {M : Cube.InitialVertex 4} (h2 : weight M.val = 2) :
    edge5ToInit2 (init2ToEdge5 M) = M := by
  obtain ⟨v, hv⟩ := M
  suffices ∀ (v : Vertex 5) (hv : weight v < 4), weight v = 2 →
      (edge5ToInit2 (init2ToEdge5 ⟨v, hv⟩)).val = v from Subtype.ext (this v hv h2)
  decide

theorem edge5ToInit2_injective : Function.Injective edge5ToInit2 := by
  intro e₁ e₂ h; have := congrArg init2ToEdge5 h
  rwa [init2ToEdge5_edge5ToInit2, init2ToEdge5_edge5ToInit2] at this

/-- Complementary pair in `Fin 4` (swaps the two `false` bits and two `true` bits of a weight-2 vertex). -/
def pair4Comp (e : Pair4) : Pair4 :=
  let v : Vertex 4 := fun m ↦ decide (m = e.val.1 ∨ m = e.val.2)
  vertexToPair4 v

theorem pair4Comp_involutive (e : Pair4) : pair4Comp (pair4Comp e) = e := by
  revert e; decide

theorem insertNth_false_pair4Comp_eq_edge5ToInit2 (j : Fin 5) (e : Pair4) :
    (Fin.insertNth j false (pair4ToVertex (pair4Comp e)) : Vertex 5) = (edge5ToInit2 (upEdge5 j e)).val := by
  revert j e; decide

theorem insertNth_true_singV_eq_edge5ToInit2 (i : Fin 5) (q : Fin 4) :
    (Fin.insertNth i true (singV q) : Vertex 5) = (edge5ToInit2 (starEdge5 i q)).val := by
  revert i q; decide

/-- Weight-1 5-cube initial vertex `singInit5 k` (bit `true` only at `k : Fin 5`). -/
def singInit5 (k : Fin 5) : Cube.InitialVertex 4 :=
  ⟨fun m : Fin 5 ↦ decide (m = k), by revert k; decide⟩

def init1ToFin5 (M : Cube.InitialVertex 4) : Fin 5 :=
  if M.val 0 then 0 else if M.val 1 then 1 else if M.val 2 then 2 else if M.val 3 then 3 else 4

theorem init1ToFin5_singInit5 (k : Fin 5) : init1ToFin5 (singInit5 k) = k := by
  revert k; decide

theorem singInit5_init1ToFin5 {M : Cube.InitialVertex 4} (h1 : weight M.val = 1) :
    singInit5 (init1ToFin5 M) = M := by
  obtain ⟨v, hv⟩ := M
  suffices ∀ (v : Vertex 5) (hv : weight v < 4), weight v = 1 →
      (singInit5 (init1ToFin5 ⟨v, hv⟩)).val = v from Subtype.ext (this v hv h1)
  decide

theorem insertNth_false_singV_eq_singInit5 (j : Fin 5) (q : Fin 4) :
    (Fin.insertNth j false (singV q) : Vertex 5) = (singInit5 (j.succAbove q)).val := by
  revert j q; decide

theorem insertNth_true_bot4V_eq_singInit5 (i : Fin 5) :
    (Fin.insertNth i true bot4V : Vertex 5) = (singInit5 i).val := by
  revert i; decide

theorem coeff_wHomogPart_n0 {σ : Type*} (wt : σ → ℕ) (D : ℕ) (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (wHomogPart wt D F).coeff m = if m.sum (fun v e ↦ wt v * e) = D then F.coeff m else 0 := by
  classical
  unfold wHomogPart
  rw [coeff_sum]
  by_cases hm : m.sum (fun v e ↦ wt v * e) = D
  · rw [ite_eq_left hm]
    by_cases hms : m ∈ F.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro s _ hsm; rw [coeff_monomial, ite_eq_right hsm]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hms, hm⟩) h
    · have h0 : F.coeff m = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hms)
      rw [h0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsm : s ≠ m := fun h ↦ hms (h ▸ (Finset.mem_filter.mp hs).1)
      rw [coeff_monomial, ite_eq_right hsm]
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsm : s ≠ m := fun h ↦ hm (h ▸ (Finset.mem_filter.mp hs).2)
    rw [coeff_monomial, ite_eq_right hsm]

theorem isMA_wHomogPart_n0 {σ : Type*} (wt : σ → ℕ) (D : ℕ) {F : MvPolynomial σ K} (hMA : IsMA F) :
    IsMA (wHomogPart wt D F) := by
  classical
  intro v
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_wHomogPart_n0] at hne
  split_ifs at hne with h
  · exact (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hMA v)
  · exact absurd rfl hne

theorem coeff_eval₂_PS_of_min_wdeg_n0 {σ : Type*} (wt : σ → ℕ) (D : ℕ)
    (F : MvPolynomial σ K) (hmin : ∀ m ∈ F.support, D ≤ m.sum (fun v e ↦ wt v * e))
    (g : σ → PowerSeries K) (hg : ∀ v k, k < wt v → PowerSeries.coeff k (g v) = 0) :
    (∀ k < D, PowerSeries.coeff k (eval₂ PowerSeries.C g F) = 0) ∧
    PowerSeries.coeff D (eval₂ PowerSeries.C g F) =
      MvPolynomial.eval (fun v ↦ PowerSeries.coeff (wt v) (g v)) (wHomogPart wt D F) := by
  classical
  have hpow : ∀ (v : σ) (e : ℕ),
      (∀ k < wt v * e, PowerSeries.coeff k (g v ^ e) = 0) ∧
      PowerSeries.coeff (wt v * e) (g v ^ e) = (PowerSeries.coeff (wt v) (g v)) ^ e := by
    intro v e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, pow_succ, Nat.mul_succ]
      constructor
      · intro k hk
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < wt v * e
        · rw [ih.1 ab.1 h1, zero_mul]
        · rw [hg v ab.2 (by omega), mul_zero]
      · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (wt v * e, wt v)]
        · rw [ih.2]
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 < wt v * e
          · rw [ih.1 ab.1 h1, zero_mul]
          · have h2 : ab.2 < wt v := by
              by_contra hge
              have h1eq : ab.1 = wt v * e := by omega
              have h2eq : ab.2 = wt v := by omega
              exact hne (Prod.ext h1eq h2eq)
            rw [hg v ab.2 h2, mul_zero]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  have hprod : ∀ (s : Finset σ) (f : σ → ℕ),
      (∀ k < ∑ v ∈ s, wt v * f v, PowerSeries.coeff k (∏ v ∈ s, g v ^ f v) = 0) ∧
      PowerSeries.coeff (∑ v ∈ s, wt v * f v) (∏ v ∈ s, g v ^ f v) =
        ∏ v ∈ s, (PowerSeries.coeff (wt v) (g v)) ^ f v := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
      constructor
      · intro k hk
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < wt a * f a
        · rw [(hpow a (f a)).1 ab.1 h1, zero_mul]
        · rw [ih.1 ab.2 (by omega), mul_zero]
      · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (wt a * f a, ∑ v ∈ s, wt v * f v)]
        · rw [(hpow a (f a)).2, ih.2]
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 < wt a * f a
          · rw [(hpow a (f a)).1 ab.1 h1, zero_mul]
          · have h2 : ab.2 < ∑ v ∈ s, wt v * f v := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [ih.1 ab.2 h2, mul_zero]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  have hmon (m : σ →₀ ℕ) (a : K) :
      (∀ k < m.sum (fun v e ↦ wt v * e), PowerSeries.coeff k (eval₂ PowerSeries.C g (monomial m a)) = 0) ∧
      PowerSeries.coeff (m.sum (fun v e ↦ wt v * e)) (eval₂ PowerSeries.C g (monomial m a)) =
        a * m.prod (fun v e ↦ (PowerSeries.coeff (wt v) (g v)) ^ e) := by
    rw [eval₂_monomial]
    have hsum_eq : m.sum (fun v e ↦ wt v * e) = ∑ v ∈ m.support, wt v * m v := rfl
    have hprod_eq : (m.prod fun v e ↦ g v ^ e) = ∏ v ∈ m.support, g v ^ m v := rfl
    have hprod_ev : (m.prod fun v e ↦ (PowerSeries.coeff (wt v) (g v)) ^ e) =
        ∏ v ∈ m.support, (PowerSeries.coeff (wt v) (g v)) ^ m v := rfl
    rw [hsum_eq, hprod_eq, hprod_ev]
    constructor
    · intro k hk; rw [PowerSeries.coeff_C_mul, (hprod m.support m).1 k hk, mul_zero]
    · rw [PowerSeries.coeff_C_mul, (hprod m.support m).2]
  constructor
  · intro k hk
    conv_lhs => rw [F.as_sum]
    rw [eval₂_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ (hmon m (F.coeff m)).1 k (lt_of_lt_of_le hk (hmin m hm))
  · conv_lhs => rw [F.as_sum]
    rw [eval₂_sum, map_sum]
    unfold wHomogPart
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    by_cases hD : m.sum (fun v e ↦ wt v * e) = D
    · rw [ite_eq_left hD, eval_monomial, ← hD]; exact (hmon m (F.coeff m)).2
    · rw [ite_eq_right hD]
      have hlt : D < m.sum (fun v e ↦ wt v * e) := lt_of_le_of_ne (hmin m hm) (Ne.symm hD)
      exact (hmon m (F.coeff m)).1 D hlt

/-- **General `|N| = 0` Upper-Face Equality Extraction:**
works for ANY curve `u : InitialVertex 4 → PowerSeries K` (`∀ M, coeff 0 (u M) = 0`) and ANY `x`
with `eval (midTriple x) (allDegAlpha Q) ≠ 0`, `eval x (allDegA Q) ≠ 0`, and
`eval (shift4Val Q x) (allDegA Q) ≠ 0`! -/
theorem coeff_genUpBSer_eq_of_lt_zero_n0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hβ : allDegBeta Q = 0)
    {x : Fin 4 → K}
    (hαx : MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : MvPolynomial.eval x (allDegA Q) ≠ 0)
    (hAy : MvPolynomial.eval (shift4Val Q x) (allDegA Q) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (D : ℕ)
    (hlt : ∀ (i : Fin 5) (k : ℕ), k < D → PowerSeries.coeff k (genUpBSer Q x u i 0) = 0)
    (i : Fin 5) :
    PowerSeries.coeff D (genUpBSer Q x u i 0) = PowerSeries.coeff D (genUpBSer Q x u 0 0) := by
  have hcross := allDeg_oneStep_general_series_cross_eq hMA hc hAx u hu0 i 0 0
  have hD := congrArg (PowerSeries.coeff D) hcross
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hD
  have hsplit (j l : Fin 5) :
      (∑ ab ∈ Finset.antidiagonal D,
        PowerSeries.coeff ab.1 (genUpBSer Q x u j 0) * PowerSeries.coeff ab.2 (genUpASer Q x u l)) =
      PowerSeries.coeff D (genUpBSer Q x u j 0) * PowerSeries.coeff 0 (genUpASer Q x u l) := by
    rw [Finset.sum_eq_single (D, 0)]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have h1 : ab.1 < D := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [hlt j ab.1 h1, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero D)) h
  rw [hsplit i 0, hsplit 0 i] at hD
  have hA0 (j : Fin 5) : PowerSeries.coeff 0 (genUpASer Q x u j) =
      MvPolynomial.eval (shift4Val Q x) (allDegA Q) := by
    unfold genUpASer
    have hev0 : ∀ (P : MvPolynomial (Vertex 4) K) (g : Vertex 4 → PowerSeries K),
        PowerSeries.coeff 0 (eval₂ PowerSeries.C g P) = MvPolynomial.eval (fun v ↦ PowerSeries.coeff 0 (g v)) P := by
      intro P g; induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v hp =>
        rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hp]; simp
    rw [hev0]
    have hfg : (fun v ↦ PowerSeries.coeff 0 (genUpSer Q x u j 0 v)) = splitProfY Q x := by
      funext v
      rw [coeff_zero_genUpSer hMA hΔ hαx hAx hu0 j 0 v]
      have hx5 : x5Val Q x = 0 := by unfold x5Val x4Val; simp [hβ]
      rw [congrFun (splitProfY_eq_weightFin5 Q x) v, congrFun (oneStepProfY_eq_weightFin5_bt Q x 0) v, hx5]
    rw [hfg, eval_pderiv_top4V_splitProfY hMA]
  rw [hA0 0, hA0 i] at hD
  have hfac : (PowerSeries.coeff D (genUpBSer Q x u i 0) - PowerSeries.coeff D (genUpBSer Q x u 0 0)) *
      MvPolynomial.eval (shift4Val Q x) (allDegA Q) = 0 := by linear_combination hD
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hAy)

/-- Chain rule for `pderiv` on `eval₂ C f G` in `MvPolynomial`. -/
theorem pderiv_eval₂_C_n0 {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → MvPolynomial β K) (w : β) (G : MvPolynomial α K) :
    pderiv w (eval₂ C f G) = ∑ a : α, eval₂ C f (pderiv a G) * pderiv w (f a) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p a ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply, ih,
      eval₂_add, mul_ite, mul_one, mul_zero, eval₂_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have hsingle : (∑ b : α, (if a = b then eval₂ C f p else 0) * pderiv w (f b)) =
        eval₂ C f p * pderiv w (f a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hite : ∀ b : α, eval₂ C f (if a = b then p else 0) = if a = b then eval₂ C f p else 0 := by
      intro b; split_ifs <;> simp
    simp only [hite, hsingle]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Universal `Fin 4` Jacobian Algebraic Independence Theorem (`CharZero K`):**
if `G : MvPolynomial (τ ⊕ Fin 4) K` vanishes when `Sum.inl t ↦ X (Sum.inl t)` and
`Sum.inr q ↦ z q` (in `MvPolynomial (τ ⊕ σ) K`), and there exist `v : Fin 4 → σ` such that
`(Matrix.of fun k q ↦ pderiv (Sum.inr (v k)) (z q)).det ≠ 0`, then **`G = 0`**! -/
theorem eq_zero_of_eval₂_eq_zero_of_jacobian_det_ne_zero [CharZero K]
    {τ σ : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq σ]
    {z : Fin 4 → MvPolynomial (τ ⊕ σ) K}
    {v : Fin 4 → σ}
    (hdet : (Matrix.of fun k q : Fin 4 ↦ pderiv (Sum.inr (v k)) (z q)).det ≠ 0)
    (G : MvPolynomial (τ ⊕ Fin 4) K)
    (hG : eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z) G = 0) :
    G = 0 := by
  classical
  let zDeg (m : (τ ⊕ Fin 4) →₀ ℕ) : ℕ := ∑ q : Fin 4, m (Sum.inr q)
  have hmain : ∀ d : ℕ, ∀ H : MvPolynomial (τ ⊕ Fin 4) K,
      (∀ m ∈ H.support, zDeg m ≤ d) →
      eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z) H = 0 → H = 0 := by
    intro d
    induction d with
    | zero =>
      intro H hle0 hH0
      have hnoZ (q : Fin 4) : H.degreeOf (Sum.inr q) = 0 := by
        rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
        have h0 := hle0 m hm
        have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (m (Sum.inr x))) (Finset.mem_univ q)
        dsimp only [zDeg] at h0; omega
      let H_base : MvPolynomial τ K :=
        eval₂ C (Sum.elim (fun t ↦ X t) (fun _ ↦ 0)) H
      have hH_eq : H = rename Sum.inl H_base := by
        ext m
        by_cases hz : ∀ q : Fin 4, m (Sum.inr q) = 0
        · let m₀ : τ →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hm_eq : Finsupp.mapDomain Sum.inl m₀ = m := by
            ext u; cases u with
            | inl t => simp [m₀, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            | inr q =>
              rw [hz q]
              exact Finsupp.mapDomain_of_notMem_range m₀ (Sum.inr q) (by rintro ⟨t, ht⟩; cases ht)
          rw [← hm_eq, coeff_rename_mapDomain _ Sum.inl_injective]
          dsimp only [H_base]
          conv_rhs => rw [H.as_sum]
          rw [eval₂_sum, coeff_sum]
          by_cases hmem : Finsupp.mapDomain Sum.inl m₀ ∈ H.support
          · rw [Finset.sum_eq_single (Finsupp.mapDomain Sum.inl m₀)]
            · rw [eval₂_monomial]
              have hprod : ((Finsupp.mapDomain (Sum.inl : τ → τ ⊕ Fin 4) m₀).prod fun u e ↦
                  (Sum.elim (fun t ↦ (X t : MvPolynomial τ K)) (fun _ : Fin 4 ↦ 0) u) ^ e) = monomial m₀ 1 := by
                rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _)
                  (fun _ _ _ ↦ pow_add _ _ _)]
                rfl
              rw [hprod, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
            · intro s hs hne
              rw [eval₂_monomial]
              have hs0 (q : Fin 4) : s (Sum.inr q) = 0 :=
                Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs).trans (hnoZ q).le)
              let s₀ : τ →₀ ℕ := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
              have hs_eq : Finsupp.mapDomain Sum.inl s₀ = s := by
                ext u; cases u with
                | inl t => simp [s₀, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                | inr q =>
                  rw [hs0 q]
                  exact Finsupp.mapDomain_of_notMem_range s₀ (Sum.inr q) (by rintro ⟨t, ht⟩; cases ht)
              rw [← hs_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              have hpr : (s₀.prod fun t e ↦ (X t : MvPolynomial τ K) ^ e) = monomial s₀ 1 := by
                rw [monomial_eq, map_one, one_mul]
              rw [show (s₀.prod fun t e ↦ Sum.elim (fun t' ↦ (X t' : MvPolynomial τ K)) (fun _ ↦ 0) (Sum.inl t) ^ e) =
                  monomial s₀ 1 from hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
              intro heq; exact hne (by rw [← hs_eq, heq])
            · intro h; exact absurd hmem h
          · have h0 : H.coeff (Finsupp.mapDomain Sum.inl m₀) = 0 :=
              Classical.not_not.mp (by simpa [mem_support_iff] using hmem)
            rw [h0]; symm
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            rw [eval₂_monomial]
            have hs0 (q : Fin 4) : s (Sum.inr q) = 0 :=
              Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs).trans (hnoZ q).le)
            let s₀ : τ →₀ ℕ := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
            have hs_eq : Finsupp.mapDomain Sum.inl s₀ = s := by
              ext u; cases u with
              | inl t => simp [s₀, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
              | inr q =>
                rw [hs0 q]
                exact Finsupp.mapDomain_of_notMem_range s₀ (Sum.inr q) (by rintro ⟨t, ht⟩; cases ht)
            rw [← hs_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            have hpr : (s₀.prod fun t e ↦ (X t : MvPolynomial τ K) ^ e) = monomial s₀ 1 := by
              rw [monomial_eq, map_one, one_mul]
            rw [show (s₀.prod fun t e ↦ Sum.elim (fun t' ↦ (X t' : MvPolynomial τ K)) (fun _ ↦ 0) (Sum.inl t) ^ e) =
                monomial s₀ 1 from hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
            intro heq; exact hmem (by rw [← heq, hs_eq]; exact hs)
        · push Not at hz; obtain ⟨q, hq⟩ := hz
          have hL : H.coeff m = 0 := by
            by_contra hne
            have := (monomial_le_degreeOf (Sum.inr q) (mem_support_iff.mpr hne)).trans (hnoZ q).le
            omega
          have hR : (rename Sum.inl H_base).coeff m = 0 := by
            rw [rename_eq_eval₂, H_base.as_sum, eval₂_sum, coeff_sum]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            rw [eval₂_monomial]
            have hpr : (s.prod fun t e ↦ (X (Sum.inl t) : MvPolynomial (τ ⊕ Fin 4) K) ^ e) =
                monomial (Finsupp.mapDomain Sum.inl s) 1 := by
              rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _)
                (fun _ _ _ ↦ pow_add _ _ _)]
            rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
            intro heq
            have h0 := congrArg (fun f : (τ ⊕ Fin 4) →₀ ℕ ↦ f (Sum.inr q)) heq
            rw [Finsupp.mapDomain_of_notMem_range s (Sum.inr q) (by rintro ⟨t, ht⟩; cases ht)] at h0
            exact hq h0.symm
          rw [hL, hR]
      rw [hH_eq] at hH0 ⊢
      have hren : eval₂ C (Sum.elim (fun t ↦ (X (Sum.inl t) : MvPolynomial (τ ⊕ σ) K)) z) (rename Sum.inl H_base) =
          rename Sum.inl H_base := by
        rw [eval₂_rename, rename_eq_eval₂]; congr 1
      rw [hren] at hH0
      have hbase0 : H_base = 0 :=
        MvPolynomial.rename_injective Sum.inl Sum.inl_injective (hH0.trans (map_zero _).symm)
      rw [hbase0, map_zero]
    | succ d ih =>
      intro H hle hH0
      set J : Matrix (Fin 4) (Fin 4) (MvPolynomial (τ ⊕ σ) K) :=
        Matrix.of fun k q ↦ pderiv (Sum.inr (v k)) (z q)
      set w : Fin 4 → MvPolynomial (τ ⊕ σ) K :=
        fun q ↦ eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z) (pderiv (Sum.inr q) H)
      have hJw : J.mulVec w = 0 := by
        funext k
        have hk := congrArg (pderiv (Sum.inr (v k))) hH0
        rw [map_zero, pderiv_eval₂_C_n0] at hk
        rw [Fintype.sum_sum_type] at hk
        have hleft0 : ∑ t : τ, eval₂ C (Sum.elim (fun t' ↦ X (Sum.inl t')) z) (pderiv (Sum.inl t) H) *
            pderiv (Sum.inr (v k)) (Sum.elim (fun t' ↦ X (Sum.inl t')) z (Sum.inl t)) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          simp [pderiv_X, Pi.single_eq_of_ne (show (Sum.inl t : τ ⊕ σ) ≠ Sum.inr (v k) by intro h; cases h)]
        rw [hleft0, zero_add] at hk
        simpa [Matrix.mulVec, dotProduct, J, w, mul_comm] using hk
      have hmul : J.det • w = 0 := by
        calc J.det • w = (J.adjugate * J).mulVec w := by
              rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = J.adjugate.mulVec (J.mulVec w) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hJw, Matrix.mulVec_zero]
      have hw0 (q : Fin 4) : eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z) (pderiv (Sum.inr q) H) = 0 := by
        have hq := congrFun hmul q
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
        exact (mul_eq_zero.mp hq).resolve_left hdet
      have hpd0 (q : Fin 4) : pderiv (Sum.inr q) H = 0 := by
        refine ih (pderiv (Sum.inr q) H) (fun m hm ↦ ?_) (hw0 q)
        have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
        have hle' := hle _ (mem_support_iff.mpr (left_ne_zero_of_mul hne))
        have hinc : zDeg (m + Finsupp.single (Sum.inr q) 1) = zDeg m + 1 := by
          dsimp only [zDeg]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
          have hrest : ∑ r ∈ Finset.univ.erase q, ((m + Finsupp.single (Sum.inr q) 1 : (τ ⊕ Fin 4) →₀ ℕ)) (Sum.inr r) =
              ∑ r ∈ Finset.univ.erase q, m (Sum.inr r) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrq : (Sum.inr r : τ ⊕ Fin 4) ≠ Sum.inr q := fun h ↦ Finset.ne_of_mem_erase hr (Sum.inr.inj h)
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hrq, add_zero]
          rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        omega
      refine ih H (fun m hm ↦ ?_) hH0
      have h0q (q : Fin 4) : m (Sum.inr q) = 0 := by
        by_contra hpos
        have hge1 : 1 ≤ m (Sum.inr q) := by omega
        have hc := congrArg (fun p : MvPolynomial (τ ⊕ Fin 4) K ↦ p.coeff (m - Finsupp.single (Sum.inr q) 1)) (hpd0 q)
        rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
        have hadd : m - Finsupp.single (Sum.inr q) 1 + Finsupp.single (Sum.inr q) 1 = m := by
          ext u; by_cases hu : u = Sum.inr q
          · subst hu; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hu, Nat.sub_zero, add_zero]
        rw [hadd] at hc
        have hnat : ((((m - Finsupp.single (Sum.inr q) (1 : ℕ) : (τ ⊕ Fin 4) →₀ ℕ) (Sum.inr q) : ℕ) : K) + 1) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero ((m - Finsupp.single (Sum.inr q) (1 : ℕ) : (τ ⊕ Fin 4) →₀ ℕ) (Sum.inr q))
        exact mem_support_iff.mp hm ((mul_eq_zero.mp hc).resolve_right hnat)
      have hz0 : zDeg m = 0 := Finset.sum_eq_zero fun q _ ↦ h0q q
      omega
  refine hmain (G.support.sup zDeg) G (fun m hm ↦ Finset.le_sup (f := zDeg) hm) hG

end GenericN0CurveAndJacobian

/-! ## 2. Layer-2 Peel `(H1)`: `B_top(x₀, x₁, w₂, w₃) = 0` -/

section Layer2PeelH1

variable {K : Type*} [Field K]

/-- Weight-2 and weight-3 combined 20-variable power-series perturbation curve on `Q_5`:
puts `C (e (Sum.inl ed)) * X ^ a` on weight-2 vertices (`edge5ToInit2 ed`) and
`C (e (Sum.inr ed)) * X ^ b` on weight-3 vertices (`edge5ToInit ed`), `0` on weights `0, 1`. -/
def edge23Curve (a b : ℕ) (e : Var20 → K) (M : Cube.InitialVertex 4) : PowerSeries K :=
  if weight M.val = 2 then PowerSeries.C (e (Sum.inl (init2ToEdge5 M))) * PowerSeries.X ^ a
  else if weight M.val = 3 then PowerSeries.C (e (Sum.inr (initToEdge5 M))) * PowerSeries.X ^ b
  else 0

theorem coeff_zero_edge23Curve {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (e : Var20 → K)
    (M : Cube.InitialVertex 4) : PowerSeries.coeff 0 (edge23Curve a b e M) = 0 := by
  unfold edge23Curve
  split_ifs
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp [Nat.ne_of_lt ha]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp [Nat.ne_of_lt hb]
  · simp

/-- 10-variable lower-face shifted polynomial `B_top(x 0, x 1, x 2 + dy ∘ pair4Comp, x 3 + dz)` in `Var10`. -/
def shiftP10 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial Var10 K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 0)
    else if weight v = 1 then C (x 1)
    else if weight v = 2 then C (x 2) + X (Sum.inl (pair4Comp (vertexToPair4 v)))
    else if weight v = 3 then C (x 3) + X (Sum.inr (missCoord4 v))
    else 0) (killVarBT top4V Q)

/-- 14-variable upper-face shifted polynomial `B_top(x 1, x 2 + s, x 3 + u, Z)` in `Var14`. -/
def shiftF14 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial Var14 K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 1)
    else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
    else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
    else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
    else 0) (killVarBT top4V Q)

private theorem eval_shiftP10 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Var10 → K) :
    MvPolynomial.eval f (shiftP10 Q x) =
      MvPolynomial.eval (prof01w2w3 (x 0) (x 1) (fun p ↦ x 2 + f (Sum.inl (pair4Comp p))) (fun q ↦ x 3 + f (Sum.inr q)))
        (killVarBT top4V Q) := by
  unfold shiftP10; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof01w2w3; split_ifs <;> simp

private theorem eval_shiftF14 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Var14 → K) :
    MvPolynomial.eval f (shiftF14 Q x) =
      MvPolynomial.eval
        (prof0w1w2w3 (x 1) (fun q ↦ x 2 + f (Sum.inl q))
          (fun p ↦ x 3 + f (Sum.inr (Sum.inl p))) (fun q ↦ f (Sum.inr (Sum.inr q))))
        (killVarBT top4V Q) := by
  unfold shiftF14; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof0w1w2w3; split_ifs <;> simp

private theorem eval₂_PS_eval₂_C_n0 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → PowerSeries K) (P : MvPolynomial σ K) :
    eval₂ PowerSeries.C g (eval₂ C f P) = eval₂ PowerSeries.C (fun v ↦ eval₂ PowerSeries.C g (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p v hp => simp only [eval₂_mul, eval₂_X, hp]

private theorem isMA_killVarBT_top4V_n0 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    IsMultiAffine (killVarBT top4V Q) := by
  classical
  intro v
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_killVarBT] at hne
  split_ifs at hne with h
  · exact (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hMA v)
  · exact absurd rfl hne

private theorem isMA_eval₂_disj {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {P : MvPolynomial σ K} (hMA : IsMA P)
    (f : σ → MvPolynomial τ K)
    (hf_deg : ∀ v u, (f v).degreeOf u ≤ 1)
    (hf_disj : ∀ v₁ v₂ u, v₁ ≠ v₂ → (f v₁).degreeOf u ≠ 0 → (f v₂).degreeOf u = 0) :
    IsMA (eval₂ C f P) := by
  classical
  intro u
  conv_lhs => rw [P.as_sum, eval₂_sum]
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hmne := mem_support_iff.mp hm
  rw [coeff_sum] at hmne
  obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
  refine (monomial_le_degreeOf u (mem_support_iff.mpr hcs)).trans ?_
  rw [eval₂_monomial]
  refine (degreeOf_mul_le u _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have hpow : ∀ (n : ℕ) (R : MvPolynomial τ K), (R ^ n).degreeOf u ≤ n * R.degreeOf u := by
    intro n R; induction n with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ]; refine (degreeOf_mul_le u _ _).trans ?_
      have := add_le_add ihk (le_refl (R.degreeOf u)); nlinarith
  have hprod_le : ∀ (t : Finset σ),
      (∏ v ∈ t, (f v) ^ s v).degreeOf u ≤ ∑ v ∈ t, s v * (f v).degreeOf u := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | insert a w ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (degreeOf_mul_le u _ _).trans (add_le_add (hpow (s a) (f a)) ih)
  refine (hprod_le s.support).trans ?_
  by_cases hex : ∃ v₀ ∈ s.support, (f v₀).degreeOf u ≠ 0
  · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hex
    rw [Finset.sum_eq_single v₀]
    · have h1 : s v₀ ≤ 1 := (monomial_le_degreeOf v₀ hs).trans (hMA v₀)
      have h2 : (f v₀).degreeOf u ≤ 1 := hf_deg v₀ u
      nlinarith
    · intro b _ hbv
      rw [hf_disj v₀ b u (Ne.symm hbv) hv₀_ne, mul_zero]
    · intro h; exact absurd hv₀_mem h
  · push Not at hex
    rw [Finset.sum_eq_zero (fun v hv ↦ by rw [hex v hv, mul_zero])]
    exact Nat.zero_le 1

private theorem isMA_shiftP10 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftP10 Q x) := by
  refine isMA_eval₂_disj (isMA_killVarBT_top4V_n0 hMA) _ (fun v u ↦ ?_) (fun v₁ v₂ u hne h1 ↦ ?_)
  · by_cases h0 : weight v = 0
    · simp [h0]
    · by_cases h1 : weight v = 1
      · simp [h0, h1]
      · by_cases h2 : weight v = 2
        · simp only [h0, h1, h2, ↓reduceIte]
          refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
          rw [degreeOf_X]; split_ifs <;> omega
        · by_cases h3 : weight v = 3
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
            rw [degreeOf_X]; split_ifs <;> omega
          · simp [h0, h1, h2, h3]
  · cases u with
    | inl p =>
      have hv1 : v₁ = pair4ToVertex (pair4Comp p) := by
        by_contra hne1
        apply h1
        split_ifs with hw0 hw1 hw2 hw3
        · simp
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inl (pair4Comp (vertexToPair4 v₁)) : Var10) ≠ Sum.inl p := fun h ↦
            hne1 (by
              have hp' := congrArg pair4Comp (Sum.inl.inj h)
              rw [pair4Comp_involutive] at hp'
              rw [← pair4ToVertex_vertexToPair4 hw2, hp'])
          simp [degreeOf_X, hne'.symm]
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · simp
      have hv2 : v₂ ≠ pair4ToVertex (pair4Comp p) := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · simp
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inl (pair4Comp (vertexToPair4 v₂)) : Var10) ≠ Sum.inl p := fun h ↦
          hv2 (by
            have hp' := congrArg pair4Comp (Sum.inl.inj h)
            rw [pair4Comp_involutive] at hp'
            rw [← pair4ToVertex_vertexToPair4 hw2, hp'])
        simp [degreeOf_X, hne'.symm]
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · simp
    | inr q =>
      have hv1 : v₁ = lagW3 q := by
        by_contra hne1; apply h1
        split_ifs with hw0 hw1 hw2 hw3
        · simp
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inr (missCoord4 v₁) : Var10) ≠ Sum.inr q := fun h ↦
            hne1 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj h])
          simp [degreeOf_X, hne'.symm]
        · simp
      have hv2 : v₂ ≠ lagW3 q := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · simp
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inr (missCoord4 v₂) : Var10) ≠ Sum.inr q := fun h ↦
          hv2 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj h])
        simp [degreeOf_X, hne'.symm]
      · simp

private theorem isMA_shiftF14 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftF14 Q x) := by
  refine isMA_eval₂_disj (isMA_killVarBT_top4V_n0 hMA) _ (fun v u ↦ ?_) (fun v₁ v₂ u hne h1 ↦ ?_)
  · split_ifs
    · simp
    · refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_); rw [degreeOf_X]; split_ifs <;> omega
    · refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_); rw [degreeOf_X]; split_ifs <;> omega
    · rw [degreeOf_X]; split_ifs <;> omega
    · simp
  · rcases u with q | p | q
    · have hv1 : v₁ = singV q := by
        by_contra hne1; apply h1
        split_ifs with hw0 hw1 hw2 hw3
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inl (singCoord4 v₁) : Var14) ≠ Sum.inl q := fun h ↦
            hne1 (by rw [← singV_singCoord4 hw1, Sum.inl.inj h])
          simp [degreeOf_X, hne'.symm]
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · simp [degreeOf_X]
        · simp
      have hv2 : v₂ ≠ singV q := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inl (singCoord4 v₂) : Var14) ≠ Sum.inl q := fun h ↦
          hv2 (by rw [← singV_singCoord4 hw1, Sum.inl.inj h])
        simp [degreeOf_X, hne'.symm]
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · simp [degreeOf_X]
      · simp
    · have hv1 : v₁ = pair4ToVertex p := by
        by_contra hne1; apply h1
        split_ifs with hw0 hw1 hw2 hw3
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inr (Sum.inl (vertexToPair4 v₁)) : Var14) ≠ Sum.inr (Sum.inl p) := fun h ↦
            hne1 (by rw [← pair4ToVertex_vertexToPair4 hw2, Sum.inl.inj (Sum.inr.inj h)])
          simp [degreeOf_X, hne'.symm]
        · simp [degreeOf_X]
        · simp
      have hv2 : v₂ ≠ pair4ToVertex p := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inr (Sum.inl (vertexToPair4 v₂)) : Var14) ≠ Sum.inr (Sum.inl p) := fun h ↦
          hv2 (by rw [← pair4ToVertex_vertexToPair4 hw2, Sum.inl.inj (Sum.inr.inj h)])
        simp [degreeOf_X, hne'.symm]
      · simp [degreeOf_X]
      · simp
    · have hv1 : v₁ = lagW3 q := by
        by_contra hne1; apply h1
        split_ifs with hw0 hw1 hw2 hw3
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · have hne' : (Sum.inr (Sum.inr (missCoord4 v₁)) : Var14) ≠ Sum.inr (Sum.inr q) := fun h ↦
            hne1 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj (Sum.inr.inj h)])
          simp [degreeOf_X, hne'.symm]
        · simp
      have hv2 : v₂ ≠ lagW3 q := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · have hne' : (Sum.inr (Sum.inr (missCoord4 v₂)) : Var14) ≠ Sum.inr (Sum.inr q) := fun h ↦
          hv2 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj (Sum.inr.inj h)])
        simp [degreeOf_X, hne'.symm]
      · simp

/-- Exact connection between `lowerB4 (polyFn Q) j` on `bg5 + edge23Curve a b e` and `shiftP10 Q x`. -/
private theorem eval₂_lowerB4_edge23Curve [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (a b : ℕ) (e : Var20 → K) (j : Fin 5) :
    eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge23Curve a b e M) (lowerB4 (polyFn Q) j) =
      eval₂ PowerSeries.C (fun u : Var10 ↦
        match u with
        | Sum.inl p => PowerSeries.C (e (Sum.inl (upEdge5 j p))) * PowerSeries.X ^ a
        | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 j q))) * PowerSeries.X ^ b) (shiftP10 Q x) := by
  have hlowB : lowerB4 (polyFn Q) j =
      eval₂ C (fun v : Vertex 4 ↦
        if hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 then
          X ⟨Fin.insertNth j false v, hlt⟩
        else 0) (killVarBT top4V Q) := by
    refine MvPolynomial.funext fun f ↦ ?_
    rw [eval_lowerB4 (multiAffine4_polyFn hMA), eval_eval₂]
    have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
    rw [hid]
    change MvPolynomial.eval (lower4 f j) Q = MvPolynomial.eval _ (killVarBT top4V Q)
    rw [eval_killVarBT]
    refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv
      have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
        (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
      simp [lower4, ext0, hw4]
    · rw [Function.update_of_ne hv]
      have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by
        have h1 : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
          (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
        have h2 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        omega
      simp [lower4, ext0, hlt]
  rw [hlowB, eval₂_PS_eval₂_C_n0]
  unfold shiftP10
  rw [eval₂_PS_eval₂_C_n0]
  congr 1; funext v
  have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
    (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hlt, h0, oneStepBg5, edge23Curve, hwt]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hlt, h1, oneStepBg5, edge23Curve, hwt]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit2 (upEdge5 j (pair4Comp (vertexToPair4 v))) := by
      apply Subtype.ext
      rw [← insertNth_false_pair4Comp_eq_edge5ToInit2, pair4Comp_involutive, pair4ToVertex_vertexToPair4 h2]
    simp only [hlt, ↓reduceDIte, eval₂_X, h2, ↓reduceIte, eval₂_add, eval₂_C,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    rw [hM_eq]
    have hw2 : weight (edge5ToInit2 (upEdge5 j (pair4Comp (vertexToPair4 v)))).val = 2 := by
      rw [← insertNth_false_pair4Comp_eq_edge5ToInit2, pair4Comp_involutive, pair4ToVertex_vertexToPair4 h2]; omega
    simp [oneStepBg5, edge23Curve, hw2, init2ToEdge5_edge5ToInit2]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit (starEdge5 j (missCoord4 v)) := by
      apply Subtype.ext
      rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]
    simp only [hlt, ↓reduceDIte, eval₂_X, h3, ↓reduceIte, eval₂_add, eval₂_C,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
    rw [hM_eq]
    have hw3 : weight (edge5ToInit (starEdge5 j (missCoord4 v))).val = 3 := by
      rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]; omega
    simp [oneStepBg5, edge23Curve, hw3, initToEdge5_edge5ToInit]
  · have hge : ¬ weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hge, h4]

/-- Exact connection between `genUpBSer Q x (edge23Curve a b e) i 0` and `shiftF14 Q x`. -/
private theorem eval₂_genUpBSer_edge23Curve {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (a b : ℕ) (e : Var20 → K) (i : Fin 5) :
    genUpBSer Q x (edge23Curve a b e) i 0 =
      eval₂ PowerSeries.C (fun u : Var14 ↦
        match u with
        | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 i q))) * PowerSeries.X ^ a
        | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 i p))) * PowerSeries.X ^ b
        | Sum.inr (Sum.inr q) => genLowerZ Q x (edge23Curve a b e) (i.succAbove q)) (shiftF14 Q x) := by
  unfold genUpBSer shiftF14
  rw [eval₂_PS_eval₂_C_n0, eval₂_killVarBT]
  congr 1; funext v
  have hwt : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by revert i v; decide
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h0
    have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    rw [Function.update_of_ne hvne]
    simp [genUpSer, hlt, h0, oneStepBg5, edge23Curve, hwt]
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h1
    have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    rw [Function.update_of_ne hvne]
    have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit2 (starEdge5 i (singCoord4 v)) := by
      apply Subtype.ext
      rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]
    simp only [genUpSer, hlt, ↓reduceDIte, h1, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, eval₂_add, eval₂_C, eval₂_X]
    rw [hM_eq]
    have hw2 : weight (edge5ToInit2 (starEdge5 i (singCoord4 v))).val = 2 := by
      rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]; omega
    simp [oneStepBg5, edge23Curve, hw2, init2ToEdge5_edge5ToInit2]
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h2
    have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    rw [Function.update_of_ne hvne]
    have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit (upEdge5 i (vertexToPair4 v)) := by
      apply Subtype.ext
      rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]
    simp only [genUpSer, hlt, ↓reduceDIte, h2, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, eval₂_add, eval₂_C, eval₂_X]
    rw [hM_eq]
    have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
      rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
    simp [oneStepBg5, edge23Curve, hw3, initToEdge5_edge5ToInit]
  · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [show weight top4V = 4 by decide] at h3
    have hge : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
    have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (missCoord4 v) := by
      conv_lhs => rw [← lagW3_missCoord4 h3]
      exact (by decide : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q') i (missCoord4 v)
    rw [Function.update_of_ne hvne]
    simp [genUpSer, hge, heq4, h3, hmiss]
  · have hvtop : v = top4V := (by decide : ∀ v' : Vertex 4, weight v' = 4 → v' = top4V) v h4
    subst hvtop
    have hwt5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 :=
      (by decide : ∀ i' : Fin 5, weight (Fin.insertNth i' true top4V : Vertex 5) = 5) i
    simp [genUpSer, hwt5]

/-- Leading-order power-series coefficient of `genLowerZ Q x (edge23Curve a b e) j`. -/
private theorem coeff_genLowerZ_edge23Curve [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : MvPolynomial.eval x (allDegA Q) ≠ 0)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (D₀ : ℕ)
    (hmin : ∀ m ∈ (shiftP10 Q x).support,
      D₀ ≤ m.sum (fun u d ↦ (match u with | Sum.inl _ => a | Sum.inr _ => b) * d))
    (e : Var20 → K) (j : Fin 5) :
    (∀ k < D₀, PowerSeries.coeff k (genLowerZ Q x (edge23Curve a b e) j) = 0) ∧
    PowerSeries.coeff D₀ (genLowerZ Q x (edge23Curve a b e) j) =
      -(MvPolynomial.eval x (allDegA Q))⁻¹ *
        MvPolynomial.eval (fun u : Var10 ↦
          match u with | Sum.inl p => e (Sum.inl (upEdge5 j p)) | Sum.inr q => e (Sum.inr (starEdge5 j q)))
          (wHomogPart (fun u : Var10 ↦ match u with | Sum.inl _ => a | Sum.inr _ => b) D₀ (shiftP10 Q x)) := by
  unfold genLowerZ
  set fB := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge23Curve a b e M) (lowerB4 (polyFn Q) j)
  set fA := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge23Curve a b e M) (lowerA4 (polyFn Q) j)
  set wt10 : Var10 → ℕ := fun u ↦ match u with | Sum.inl _ => a | Sum.inr _ => b
  have hfB_eq := eval₂_lowerB4_edge23Curve hMA x a b e j
  have hlead := coeff_eval₂_PS_of_min_wdeg_n0 wt10 D₀ (shiftP10 Q x) hmin
    (fun u : Var10 ↦ match u with
      | Sum.inl p => PowerSeries.C (e (Sum.inl (upEdge5 j p))) * PowerSeries.X ^ a
      | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 j q))) * PowerSeries.X ^ b)
    (fun u k hk ↦ by
      cases u with
      | inl p =>
        dsimp only [wt10] at hk
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero]
      | inr q =>
        dsimp only [wt10] at hk
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero])
  rw [← hfB_eq] at hlead
  have hA0 : PowerSeries.coeff 0 fA = MvPolynomial.eval x (allDegA Q) := by
    have hf0 : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 Q x M) + edge23Curve a b e M)) = oneStepBg5 Q x := by
      funext M; rw [map_add, PowerSeries.coeff_zero_C, coeff_zero_edge23Curve ha hb, add_zero]
    have hev0 : ∀ (P : MvPolynomial (Cube.InitialVertex 4) K) (g : Cube.InitialVertex 4 → PowerSeries K),
        PowerSeries.coeff 0 (eval₂ PowerSeries.C g P) = MvPolynomial.eval (fun M ↦ PowerSeries.coeff 0 (g M)) P := by
      intro P g; induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p M hp =>
        rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hp]; simp
    rw [hev0, hf0]
    have hlow4 : lower4 (oneStepBg5 Q x) j = Function.update (splitProfX Q x) top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
          (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
        simp [lower4, ext0, hw4]
      · rw [Function.update_of_ne hv]
        have hlt : weight v < 4 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        have hw : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
          (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
        have hlt5 : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
        simp only [lower4, ext0, hlt5, ↓reduceDIte, oneStepBg5, splitProfX_eq_weightFin5]
        congr 1; exact Fin.ext hw
    rw [eval_lowerA4 (multiAffine4_polyFn hMA), hlow4]
    have hs : slope4 (polyFn Q) (Function.update (splitProfX Q x) top4V 0) =
        MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) := by
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX Q x) 1
      have h3 : Function.update (Function.update (splitProfX Q x) top4V 0) top4V 1 = Function.update (splitProfX Q x) top4V 1 := by simp
      have h4 : Function.update (Function.update (splitProfX Q x) top4V 0) top4V 0 = Function.update (splitProfX Q x) top4V 0 := by simp
      unfold slope4 polyFn; rw [h3, h4]; linear_combination h1
    rw [hs, eval_pderiv_top4V_splitProfX hMA]
  have hinv0 : PowerSeries.coeff 0 fA⁻¹ = (MvPolynomial.eval x (allDegA Q))⁻¹ := by
    have hne0 : PowerSeries.constantCoeff fA ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA0]; exact hA
    have h1 := congrArg (PowerSeries.coeff 0) (PowerSeries.mul_inv_cancel fA hne0)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_zero_one, hA0] at h1
    exact eq_inv_of_mul_eq_one_right h1
  constructor
  · intro k hk
    rw [neg_mul, map_neg, PowerSeries.coeff_mul, Finset.sum_eq_zero, neg_zero]
    intro ab hab
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [hlead.1 ab.1 (by omega), zero_mul]
  · rw [neg_mul, map_neg, PowerSeries.coeff_mul, Finset.sum_eq_single (D₀, 0)]
    · rw [hlead.2, hinv0]
      have hev_eq : (fun u : Var10 ↦ PowerSeries.coeff (wt10 u)
          (match u with
            | Sum.inl p => PowerSeries.C (e (Sum.inl (upEdge5 j p))) * PowerSeries.X ^ a
            | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 j q))) * PowerSeries.X ^ b)) =
          (fun u : Var10 ↦ match u with | Sum.inl p => e (Sum.inl (upEdge5 j p)) | Sum.inr q => e (Sum.inr (starEdge5 j q))) := by
        funext u; cases u <;> simp [wt10]
      rw [hev_eq]; ring
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have h1 : ab.1 < D₀ := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [hlead.1 ab.1 h1, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero D₀)) h

/-- Pure-`star_dy` invariance across all 5 faces kills `F : MvPolynomial (Fin 4) K` with `F.coeff 0 = 0`. -/
private theorem pure_star_invariant_eq_zero {F : MvPolynomial (Fin 4) K}
    (h0 : F.coeff 0 = 0)
    (hinv : ∀ i : Fin 5,
      eval₂ C (fun q : Fin 4 ↦ (X (starEdge5 i q) : MvPolynomial Edge5 K)) F =
      eval₂ C (fun q : Fin 4 ↦ (X (starEdge5 0 q) : MvPolynomial Edge5 K)) F) :
    F = 0 := by
  classical
  have hno (q : Fin 4) : F.degreeOf q = 0 := by
    -- On face `0`, `starEdge5 0 q = (0, q + 1)`. Pick a face `i ≠ 0` and `i ≠ q + 1`:
    -- `starEdge5 i` does NOT contain `starEdge5 0 q`!
    obtain ⟨i, hi0, hiq⟩ : ∃ i : Fin 5, i ≠ 0 ∧ i ≠ (0 : Fin 5).succAbove q := by
      revert q; decide
    have hnot : ∀ r : Fin 4, starEdge5 i r ≠ starEdge5 0 q := by
      revert q i hi0 hiq; decide
    have hdeg0 : (eval₂ C (fun r : Fin 4 ↦ (X (starEdge5 i r) : MvPolynomial Edge5 K)) F).degreeOf (starEdge5 0 q) = 0 := by
      conv_lhs => rw [F.as_sum, eval₂_sum]
      rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hmne := mem_support_iff.mp hm; rw [coeff_sum] at hmne
      obtain ⟨s, _, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
      refine (monomial_le_degreeOf _ (mem_support_iff.mpr hcs)).trans ?_
      rw [eval₂_monomial]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      have hpr : ∀ t : Finset (Fin 4),
          (∏ r ∈ t, (X (starEdge5 i r) : MvPolynomial Edge5 K) ^ s r).degreeOf (starEdge5 0 q) = 0 := by
        intro t; induction t using Finset.induction_on with
        | empty => simp
        | insert a w ha ih =>
          rw [Finset.prod_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
          have hp0 : ((X (starEdge5 i a) : MvPolynomial Edge5 K) ^ s a).degreeOf (starEdge5 0 q) = 0 := by
            induction (s a) with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
              rw [ihn, degreeOf_X, ite_eq_right (hnot a).symm]
          rw [hp0, ih]
      exact (hpr s.support).le
    rw [hinv i] at hdeg0
    -- `starEdge5 0 : Fin 4 → Edge5` is injective, so `eval₂ C (X ∘ starEdge5 0) F` is `rename (starEdge5 0) F`!
    have hinj : Function.Injective (starEdge5 (0 : Fin 5)) := by decide
    have hren : eval₂ C (fun r : Fin 4 ↦ (X (starEdge5 0 r) : MvPolynomial Edge5 K)) F = rename (starEdge5 0) F := by
      rw [rename_eq_eval₂]
    rw [hren] at hdeg0
    rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    have hmem : Finsupp.mapDomain (starEdge5 0) m ∈ (rename (starEdge5 0) F).support := by
      rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.mp hm
    have hle := (monomial_le_degreeOf (starEdge5 0 q) hmem).trans hdeg0.le
    rw [Finsupp.mapDomain_apply_of_injective hinj] at hle; exact hle
  ext m
  by_cases hm0 : m = 0
  · subst hm0; simpa using h0
  · rw [AddMonoidAlgebra.coeff_zero]
    have hex : ∃ q : Fin 4, m q ≠ 0 := by
      by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
    obtain ⟨q, hq⟩ := hex
    by_contra hne
    have := (monomial_le_degreeOf q (mem_support_iff.mpr hne)).trans (hno q).le
    omega

/-- **Universal `|N| = 0` Step-A Bridge (`shiftF14_eq_zero_of_shiftP10_r0_pos`):**
at ANY `x : Fin 4 → K` with `α(midTriple x) ≠ 0`, `A(x) ≠ 0`, `A(shift4Val Q x) ≠ 0`,
if `shiftP10 Q x ≠ 0` AND every monomial of `shiftP10 Q x` has positive `dz`-degree (`r₀ ≥ 1`),
then `shiftF14 Q x = 0`! -/
theorem shiftF14_eq_zero_of_shiftP10_r0_pos [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hβ : allDegBeta Q = 0)
    (hP1 : ∀ (x₀ x₁ x₂ : K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof012w x₀ x₁ x₂ w₃) (killVarBT top4V Q) = 0)
    {x : Fin 4 → K}
    (hαx : MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : MvPolynomial.eval x (allDegA Q) ≠ 0)
    (hAy : MvPolynomial.eval (shift4Val Q x) (allDegA Q) ≠ 0)
    (hP10_ne : shiftP10 Q x ≠ 0)
    (hP10_rpos : ∀ m ∈ (shiftP10 Q x).support, 1 ≤ ∑ q : Fin 4, m (Sum.inr q)) :
    shiftF14 Q x = 0 := by
  classical
  -- Use strictly lexicographic weights `a = 10` (for `dy`) and `b = 1` (for `dz`):
  -- since `shiftP10 Q x` is multiaffine, `∑ q, m (inr q) ≤ 4 < 10`, so `10 * d + r` uniquely determines `(d, r)`!
  let wt10 : Var10 → ℕ := fun u ↦ match u with | Sum.inl _ => 10 | Sum.inr _ => 1
  have hP10_supp : (shiftP10 Q x).support.Nonempty := MvPolynomial.support_nonempty.mpr hP10_ne
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
    Finset.exists_min_image (shiftP10 Q x).support (fun m ↦ m.sum (fun u e ↦ wt10 u * e)) hP10_supp
  set D₀ : ℕ := m₀.sum (fun u e ↦ wt10 u * e)
  set P₀_raw : MvPolynomial Var10 K := wHomogPart wt10 D₀ (shiftP10 Q x)
  set cA : K := -(MvPolynomial.eval x (allDegA Q))⁻¹
  have hcA_ne : cA ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hAx)
  set P₀ : MvPolynomial Var10 K := C cA * P₀_raw
  have hP10_MA : IsMA (shiftP10 Q x) := isMA_shiftP10 hMA x
  have hP₀_raw_MA : IsMA P₀_raw := isMA_wHomogPart_n0 wt10 D₀ hP10_MA
  have hP₀_MA : IsMA P₀ := fun u ↦ by
    refine (degreeOf_mul_le u _ _).trans ?_; rw [degreeOf_C, zero_add]; exact hP₀_raw_MA u
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have hc0 : P₀.coeff m₀ = 0 := by simp [h0]
    rw [coeff_C_mul, coeff_wHomogPart_n0, ite_eq_left rfl] at hc0
    exact mem_support_iff.mp hm₀_mem ((mul_eq_zero.mp hc0).resolve_left hcA_ne)
  -- Express `m.sum (fun u e ↦ wt10 u * e)` as `10 * d + r` where `r ≤ 4` for any `m ∈ (shiftP10 Q x).support`.
  have hwt10_eq (m : Var10 →₀ ℕ) :
      m.sum (fun u e ↦ wt10 u * e) = 10 * (∑ p : Pair4, m (Sum.inl p)) + (∑ q : Fin 4, m (Sum.inr q)) := by
    rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    simp [wt10]
  have hr_le4 (m : Var10 →₀ ℕ) (hm : m ∈ (shiftP10 Q x).support) : ∑ q : Fin 4, m (Sum.inr q) ≤ 4 :=
    calc ∑ q : Fin 4, m (Sum.inr q) ≤ ∑ _q : Fin 4, 1 := Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hm).trans (hP10_MA _)
      _ = 4 := by simp
  set d₀ : ℕ := ∑ p : Pair4, m₀ (Sum.inl p)
  set r₀ : ℕ := ∑ q : Fin 4, m₀ (Sum.inr q)
  have hD₀_eq : D₀ = 10 * d₀ + r₀ := hwt10_eq m₀
  have hr₀_pos : 1 ≤ r₀ := hP10_rpos m₀ hm₀_mem
  have hr₀_le4 : r₀ ≤ 4 := hr_le4 m₀ hm₀_mem
  -- `P₀` is bi-homogeneous of `(d₀, r₀)`!
  have hP₀_bihom (m : Var10 →₀ ℕ) (hm : m ∈ P₀.support) :
      (∑ p : Pair4, m (Sum.inl p)) = d₀ ∧ (∑ q : Fin 4, m (Sum.inr q)) = r₀ := by
    have hne := mem_support_iff.mp hm
    rw [coeff_C_mul, coeff_wHomogPart_n0] at hne
    split_ifs at hne with hD
    · have hms : m ∈ (shiftP10 Q x).support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have h1 := hwt10_eq m
      have h2 := hr_le4 m hms
      omega
    · rw [mul_zero] at hne; exact absurd rfl hne
  -- `shiftP10 Q x` vanishes on `dy = const c` (by `hP1`!), hence `d₀ ≥ 1` AND `P₀(const 1, dz) = 0`!
  have hP10_const_dy (c : K) (dz : Fin 4 → K) :
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => c | Sum.inr q => dz q) (shiftP10 Q x) = 0 := by
    rw [eval_shiftP10]
    exact hP1 (x 0) (x 1) (x 2 + c) (fun q ↦ x 3 + dz q)
  have hP₀_c1 (dz : Fin 4 → K) :
      MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) P₀ = 0 := by
    -- Extract the coefficient of `X ^ D₀` in `eval (dy := t^{10}, dz := t * dz) (shiftP10 Q x) = 0`!
    have hps0 : eval₂ PowerSeries.C (fun u : Var10 ↦
        match u with | Sum.inl _ => PowerSeries.X ^ 10 | Sum.inr q => PowerSeries.C (dz q) * PowerSeries.X) (shiftP10 Q x) = 0 := by
      -- Prove every coefficient is 0 via `Polynomial` evaluation at all `t : K`!
      ext N
      rw [map_zero]
      let gP : Var10 → Polynomial K := fun u ↦
        match u with | Sum.inl _ => Polynomial.X ^ 10 | Sum.inr q => Polynomial.C (dz q) * Polynomial.X
      have hpoly0 : eval₂ Polynomial.C gP (shiftP10 Q x) = 0 := by
        refine Polynomial.funext fun t ↦ ?_
        rw [Polynomial.eval_zero]
        have hevP : (eval₂ Polynomial.C gP (shiftP10 Q x)).eval t =
            MvPolynomial.eval (fun u ↦ (gP u).eval t) (shiftP10 Q x) := by
          change Polynomial.evalRingHom t (eval₂ Polynomial.C gP (shiftP10 Q x)) = _
          rw [MvPolynomial.hom_eval₂]
          have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
          rw [hid]; rfl
        rw [hevP]
        have hfn : (fun u : Var10 ↦ (gP u).eval t) =
            (fun u : Var10 ↦ match u with | Sum.inl _ => t ^ 10 | Sum.inr q => dz q * t) := by
          funext u; cases u <;> simp [gP]
        rw [hfn]; exact hP10_const_dy (t ^ 10) (fun q ↦ dz q * t)
      have hcoe : eval₂ PowerSeries.C (fun u : Var10 ↦ (gP u : PowerSeries K)) (shiftP10 Q x) =
          ((eval₂ Polynomial.C gP (shiftP10 Q x) : Polynomial K) : PowerSeries K) := by
        induction (shiftP10 Q x) using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.coe_add, hp, hq]
        | mul_X p u hp => simp only [eval₂_mul, eval₂_X, Polynomial.coe_mul, hp]
      have hfg : (fun u : Var10 ↦ (gP u : PowerSeries K)) =
          (fun u : Var10 ↦ match u with | Sum.inl _ => PowerSeries.X ^ 10 | Sum.inr q => PowerSeries.C (dz q) * PowerSeries.X) := by
        funext u; cases u <;> simp [gP]
      rw [← hfg, hcoe, hpoly0, Polynomial.coe_zero, map_zero]
    have hlead := coeff_eval₂_PS_of_min_wdeg_n0 wt10 D₀ (shiftP10 Q x) hm₀_min
      (fun u : Var10 ↦ match u with | Sum.inl _ => PowerSeries.X ^ 10 | Sum.inr q => PowerSeries.C (dz q) * PowerSeries.X)
      (fun u k hk ↦ by
        cases u with
        | inl p =>
          dsimp only [wt10] at hk
          rw [PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk)]
        | inr q =>
          dsimp only [wt10] at hk
          have hk0 : k = 0 := by omega
          subst hk0; simp)
    have hD0 := hlead.2
    rw [hps0, map_zero] at hD0
    have hfn : (fun u : Var10 ↦ PowerSeries.coeff (wt10 u)
        (match u with | Sum.inl _ => PowerSeries.X ^ 10 | Sum.inr q => PowerSeries.C (dz q) * PowerSeries.X)) =
        (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => dz q) := by
      funext u; cases u <;> simp [wt10]
    rw [hfn] at hD0
    dsimp only [P₀, P₀_raw]; rw [map_mul, eval_C, ← hD0, mul_zero]
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0
    have hd0 : d₀ = 0 := by omega
    -- If `d₀ = 0`, `P₀` does not depend on `Sum.inl p`, so `hP₀_c1` implies `P₀ = 0`, contradicting `hP₀_ne`!
    apply hP₀_ne; refine MvPolynomial.funext fun f ↦ ?_
    rw [map_zero]
    have heq : MvPolynomial.eval f P₀ =
        MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl _ => (1 : K) | Sum.inr q => f (Sum.inr q)) P₀ := by
      conv_lhs => rw [P₀.as_sum]
      conv_rhs => rw [P₀.as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun u hu ↦ ?_
      cases u with
      | inl p =>
        have hsum0 := (hP₀_bihom m hm).1; rw [hd0] at hsum0
        have hp0 : m (Sum.inl p) = 0 := Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans hsum0.le)
        exact absurd hp0 (Finsupp.mem_support_iff.mp hu)
      | inr q => rfl
    rw [heq]; exact hP₀_c1 (fun q ↦ f (Sum.inr q))
  -- Now prove `shiftF14 Q x = 0` by contradiction: take minimal weighted degree `D` of `shiftF14 Q x`!
  by_contra hF14_ne
  let wt14 : Var14 → ℕ := fun u ↦
    match u with
    | Sum.inl _ => 10
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => D₀
  have hF14_supp : (shiftF14 Q x).support.Nonempty := MvPolynomial.support_nonempty.mpr hF14_ne
  obtain ⟨n₀, hn₀_mem, hn₀_min⟩ :=
    Finset.exists_min_image (shiftF14 Q x).support (fun m ↦ m.sum (fun u e ↦ wt14 u * e)) hF14_supp
  set D : ℕ := n₀.sum (fun u e ↦ wt14 u * e)
  set F : MvPolynomial Var14 K := wHomogPart wt14 D (shiftF14 Q x)
  have hF_MA : IsMA F := isMA_wHomogPart_n0 wt14 D (isMA_shiftF14 hMA x)
  have hF_ne : F ≠ 0 := by
    intro h0; have hc0 : F.coeff n₀ = 0 := by simp [h0]
    rw [coeff_wHomogPart_n0, ite_eq_left rfl] at hc0
    exact mem_support_iff.mp hn₀_mem hc0
  -- `(P1)` kills every pure-`Z` monomial of `shiftF14 Q x`, hence of `F`!
  have hF_P1 : ∀ m ∈ F.support, (∀ q, m (Sum.inl q) = 0) → (∀ p, m (Sum.inr (Sum.inl p)) = 0) → False := by
    intro m hm hs0 hu0
    have hms : m ∈ (shiftF14 Q x).support := by
      have hne := mem_support_iff.mp hm; rw [coeff_wHomogPart_n0] at hne
      split_ifs at hne with hD
      · exact mem_support_iff.mpr hne
      · exact absurd rfl hne
    -- Restrict `shiftF14 Q x` to `star_dy = 0, up_dz = 0`: it equals `0` by `hP1`!
    let R : MvPolynomial (Fin 4) K :=
      eval₂ C (fun u : Var14 ↦ match u with | Sum.inr (Sum.inr q) => X q | _ => 0) (shiftF14 Q x)
    have hR0 : R = 0 := by
      refine MvPolynomial.funext fun w₃ ↦ ?_
      dsimp only [R]; rw [map_zero, eval_eval₂]
      have hid : (MvPolynomial.eval w₃).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ (shiftF14 Q x) = 0
      have hfn : (fun u : Var14 ↦ MvPolynomial.eval w₃
          (match u with | Sum.inr (Sum.inr q) => (X q : MvPolynomial (Fin 4) K) | _ => 0)) =
          (fun u : Var14 ↦ match u with | Sum.inr (Sum.inr q) => w₃ q | _ => 0) := by
        funext u; rcases u with q | p | q <;> simp
      rw [hfn, eval_shiftF14]
      have hprof : prof0w1w2w3 (x 1) (fun _ ↦ x 2 + 0) (fun _ ↦ x 3 + 0) w₃ = prof012w (x 1) (x 2) (x 3) w₃ := by
        funext v; unfold prof0w1w2w3 prof012w prof01w2w3; split_ifs <;> simp
      rw [hprof]; exact hP1 (x 1) (x 2) (x 3) w₃
    -- Compute `R.coeff m_Z = (shiftF14 Q x).coeff m ≠ 0`, contradiction!
    let mZ : Fin 4 →₀ ℕ := m.comapDomain (fun q ↦ Sum.inr (Sum.inr q))
      (Set.injOn_of_injective fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))
    have hcoeffR : R.coeff mZ = (shiftF14 Q x).coeff m := by
      dsimp only [R]; conv_lhs => rw [(shiftF14 Q x).as_sum]
      rw [eval₂_sum, coeff_sum, Finset.sum_eq_single m]
      · rw [eval₂_monomial]
        have hpr : (m.prod fun u e ↦ (match u with | Sum.inr (Sum.inr q) => (X q : MvPolynomial (Fin 4) K) | _ => 0) ^ e) =
            monomial mZ 1 := by
          rw [monomial_eq, map_one, one_mul]
          have hm_map : Finsupp.mapDomain (fun q ↦ (Sum.inr (Sum.inr q) : Var14)) mZ = m := by
            ext u; rcases u with q | p | q
            · rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range mZ _ (by rintro ⟨_, h⟩; cases h)
            · rw [hu0 p]; exact Finsupp.mapDomain_of_notMem_range mZ _ (by rintro ⟨_, h⟩; cases h)
            · simp [mZ, Finsupp.mapDomain_apply_of_injective (show Function.Injective (fun q : Fin 4 ↦ (Sum.inr (Sum.inr q) : Var14)) by intro _ _ h; exact Sum.inr.inj (Sum.inr.inj h))]
          conv_lhs => rw [← hm_map]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
      · intro s _ hsm
        rw [eval₂_monomial]
        by_cases hzero : (∃ q, s (Sum.inl q) ≠ 0) ∨ (∃ p, s (Sum.inr (Sum.inl p)) ≠ 0)
        · have hpr0 : (s.prod fun u e ↦ (match u with | Sum.inr (Sum.inr q) => (X q : MvPolynomial (Fin 4) K) | _ => 0) ^ e) = 0 := by
            rw [Finsupp.prod]
            rcases hzero with ⟨q, hq⟩ | ⟨p, hp⟩
            · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
            · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp) (by simp [zero_pow hp])
          rw [hpr0, mul_zero]; rfl
        · push Not at hzero
          let sZ : Fin 4 →₀ ℕ := s.comapDomain (fun q ↦ Sum.inr (Sum.inr q))
            (Set.injOn_of_injective fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))
          have hs_map : Finsupp.mapDomain (fun q ↦ (Sum.inr (Sum.inr q) : Var14)) sZ = s := by
            ext u; rcases u with q | p | q
            · rw [hzero.1 q]; exact Finsupp.mapDomain_of_notMem_range sZ _ (by rintro ⟨_, h⟩; cases h)
            · rw [hzero.2 p]; exact Finsupp.mapDomain_of_notMem_range sZ _ (by rintro ⟨_, h⟩; cases h)
            · simp [sZ, Finsupp.mapDomain_apply_of_injective (show Function.Injective (fun q : Fin 4 ↦ (Sum.inr (Sum.inr q) : Var14)) by intro _ _ h; exact Sum.inr.inj (Sum.inr.inj h))]
          have hpr : (s.prod fun u e ↦ (match u with | Sum.inr (Sum.inr q) => (X q : MvPolynomial (Fin 4) K) | _ => 0) ^ e) =
              monomial sZ 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_map]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_map, heq]
          ext u; rcases u with q | p | q
          · rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range mZ _ (by rintro ⟨_, h⟩; cases h)
          · rw [hu0 p]; exact Finsupp.mapDomain_of_notMem_range mZ _ (by rintro ⟨_, h⟩; cases h)
          · simp [mZ, Finsupp.mapDomain_apply_of_injective (show Function.Injective (fun q : Fin 4 ↦ (Sum.inr (Sum.inr q) : Var14)) by intro _ _ h; exact Sum.inr.inj (Sum.inr.inj h))]
      · intro h; exact absurd hms h
    rw [hR0, AddMonoidAlgebra.coeff_zero] at hcoeffR
    exact mem_support_iff.mp hms hcoeffR.symm
  -- Extract `upperPoly P₀ F i = upperPoly P₀ F 0` for all `i : Fin 5`!
  have hinv (i : Fin 5) : upperPoly P₀ F i = upperPoly P₀ F 0 := by
    refine MvPolynomial.funext fun e ↦ ?_
    have hlow (j : Fin 5) :=
      coeff_genLowerZ_edge23Curve hMA hAx (by omega : 1 ≤ 10) (by omega : 1 ≤ 1) D₀ hm₀_min e j
    have hup_lead (j : Fin 5) :=
      coeff_eval₂_PS_of_min_wdeg_n0 wt14 D (shiftF14 Q x) hn₀_min
        (fun u : Var14 ↦ match u with
          | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 j q))) * PowerSeries.X ^ 10
          | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 j p))) * PowerSeries.X ^ 1
          | Sum.inr (Sum.inr q) => genLowerZ Q x (edge23Curve 10 1 e) (j.succAbove q))
        (fun u k hk ↦ by
          rcases u with q | p | q
          · dsimp only [wt14] at hk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero]
          · dsimp only [wt14] at hk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero]
          · exact (hlow (j.succAbove q)).1 k hk)
    have hlt_all (j : Fin 5) (k : ℕ) (hk : k < D) :
        PowerSeries.coeff k (genUpBSer Q x (edge23Curve 10 1 e) j 0) = 0 := by
      rw [eval₂_genUpBSer_edge23Curve]; exact (hup_lead j).1 k hk
    have hDeq := coeff_genUpBSer_eq_of_lt_zero_n0 hMA hc hΔ hβ hαx hAx hAy
      (coeff_zero_edge23Curve (by omega : 1 ≤ 10) (by omega : 1 ≤ 1) e) D hlt_all i
    rw [eval₂_genUpBSer_edge23Curve, eval₂_genUpBSer_edge23Curve, (hup_lead i).2, (hup_lead 0).2] at hDeq
    have hev_up (j : Fin 5) :
        MvPolynomial.eval e (upperPoly P₀ F j) =
          MvPolynomial.eval (fun u : Var14 ↦ PowerSeries.coeff (wt14 u)
            (match u with
              | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 j q))) * PowerSeries.X ^ 10
              | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 j p))) * PowerSeries.X ^ 1
              | Sum.inr (Sum.inr q) => genLowerZ Q x (edge23Curve 10 1 e) (j.succAbove q))) F := by
      unfold upperPoly; rw [eval_eval₂]
      have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ F = _
      refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
      rcases u with q | p | q
      · simp [upperEvalMap, wt14]
      · simp [upperEvalMap, wt14]
      · dsimp only [upperEvalMap, wt14]
        rw [(hlow (j.succAbove q)).2]
        unfold zPoly zEvalMap P₀ P₀_raw cA
        rw [eval_eval₂, hid]; change MvPolynomial.eval _ (C _ * _) = _
        rw [map_mul, eval_C]
        congr 1; refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        cases v <;> simp
    rw [hev_up i, hev_up 0]; exact hDeq
  -- Discharge `hF_noPureStar` by setting `dz = 0` in `hinv` (which kills `up_dz` AND `Z` since `r₀ ≥ 1`!)!
  have hF_noPureStar : ∀ m ∈ F.support, zDeg14 m = 0 → ∃ p : Pair4, m (Sum.inr (Sum.inl p)) ≠ 0 := by
    let Fstar : MvPolynomial (Fin 4) K :=
      eval₂ C (fun u : Var14 ↦ match u with | Sum.inl q => X q | _ => 0) F
    have hFstar0 : Fstar.coeff 0 = 0 := by
      rw [← eval_zero_eq_coeff_zero]; dsimp only [Fstar]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval (0 : Fin 4 → K)).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ F = 0
      have hfn : (fun u : Var14 ↦ MvPolynomial.eval (0 : Fin 4 → K)
          (match u with | Sum.inl q => (X q : MvPolynomial (Fin 4) K) | _ => 0)) = 0 := by
        funext u; rcases u with q | p | q <;> simp
      rw [hfn, eval_zero_eq_coeff_zero]
      by_contra hne; exact hF_P1 0 (mem_support_iff.mpr hne) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hP0_dz0 (dy : Pair4 → K) :
        MvPolynomial.eval (fun u : Var10 ↦ match u with | Sum.inl p => dy p | Sum.inr _ => 0) P₀ = 0 := by
      conv_lhs => rw [P₀.as_sum]; rw [map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [eval_monomial]
      have hsum := (hP₀_bihom m hm).2
      have hex : ∃ q : Fin 4, m (Sum.inr q) ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ q : Fin 4, m (Sum.inr q) = 0 := Finset.sum_eq_zero fun q _ ↦ hall q
        omega
      obtain ⟨q, hq⟩ := hex
      have hpr0 : (m.prod fun u e ↦ (match u with | Sum.inl p => dy p | Sum.inr _ => (0 : K)) ^ e) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
      rw [hpr0, mul_zero]
    have hFstar_inv (i : Fin 5) :
        eval₂ C (fun q : Fin 4 ↦ (X (starEdge5 i q) : MvPolynomial Edge5 K)) Fstar =
        eval₂ C (fun q : Fin 4 ↦ (X (starEdge5 0 q) : MvPolynomial Edge5 K)) Fstar := by
      refine MvPolynomial.funext fun dy ↦ ?_
      have he := congrArg (MvPolynomial.eval (fun v : Var20 ↦ match v with | Sum.inl ed => dy ed | Sum.inr _ => 0)) (hinv i)
      have hev (j : Fin 5) :
          MvPolynomial.eval dy (eval₂ C (fun q : Fin 4 ↦ (X (starEdge5 j q) : MvPolynomial Edge5 K)) Fstar) =
          MvPolynomial.eval (fun v : Var20 ↦ match v with | Sum.inl ed => dy ed | Sum.inr _ => 0) (upperPoly P₀ F j) := by
        dsimp only [Fstar]; unfold upperPoly
        rw [eval_eval₂, eval_eval₂]
        have hid1 : (MvPolynomial.eval dy).comp C = RingHom.id K := by ext c; simp
        have hid2 : (MvPolynomial.eval (fun v : Var20 ↦ match v with | Sum.inl ed => dy ed | Sum.inr _ => 0)).comp C =
            RingHom.id K := by ext c; simp
        rw [hid1, hid2]; change MvPolynomial.eval _ (eval₂ C _ F) = MvPolynomial.eval _ F
        rw [eval_eval₂]
        have hid3 : (MvPolynomial.eval (fun q : Fin 4 ↦ dy (starEdge5 j q))).comp C = RingHom.id K := by ext c; simp
        have hfn1 : (fun q : Fin 4 ↦ MvPolynomial.eval dy (X (starEdge5 j q) : MvPolynomial Edge5 K)) =
            (fun q ↦ dy (starEdge5 j q)) := by funext q; simp
        rw [hfn1, hid3]; change MvPolynomial.eval _ F = MvPolynomial.eval _ F
        refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
        rcases u with q | p | q
        · simp [upperEvalMap]
        · simp [upperEvalMap]
        · simp only [map_zero, upperEvalMap]
          unfold zPoly zEvalMap; rw [eval_eval₂, hid2]; symm
          refine (congrArg (fun g ↦ MvPolynomial.eval g P₀) (funext fun s ↦ ?_)).trans
            (hP0_dz0 (fun p ↦ dy (upEdge5 (j.succAbove q) p)))
          cases s <;> simp
      rw [hev i, hev 0]; exact he
    have hFstar_eq0 : Fstar = 0 := pure_star_invariant_eq_zero hFstar0 hFstar_inv
    intro m hm hz0
    by_contra hall; push Not at hall
    have hmZ (q : Fin 4) : m (Sum.inr (Sum.inr q)) = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hz0.le)
    let mS : Fin 4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    have hcm : Fstar.coeff mS = F.coeff m := by
      dsimp only [Fstar]; conv_lhs => rw [F.as_sum]
      rw [eval₂_sum, coeff_sum, Finset.sum_eq_single m]
      · rw [eval₂_monomial]
        have hm_map : Finsupp.mapDomain (Sum.inl : Fin 4 → Var14) mS = m := by
          ext u; rcases u with q | p | q
          · simp [mS, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
          · rw [hall p]; exact Finsupp.mapDomain_of_notMem_range mS _ (by rintro ⟨_, h⟩; cases h)
          · rw [hmZ q]; exact Finsupp.mapDomain_of_notMem_range mS _ (by rintro ⟨_, h⟩; cases h)
        have hpr : (m.prod fun u e ↦ (match u with | Sum.inl q => (X q : MvPolynomial (Fin 4) K) | _ => 0) ^ e) =
            monomial mS 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_map]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
      · intro s _ hsm
        rw [eval₂_monomial]
        by_cases hzero : (∃ p, s (Sum.inr (Sum.inl p)) ≠ 0) ∨ (∃ q, s (Sum.inr (Sum.inr q)) ≠ 0)
        · have hpr0 : (s.prod fun u e ↦ (match u with | Sum.inl q => (X q : MvPolynomial (Fin 4) K) | _ => 0) ^ e) = 0 := by
            rw [Finsupp.prod]
            rcases hzero with ⟨p, hp⟩ | ⟨q, hq⟩
            · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp) (by simp [zero_pow hp])
            · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
          rw [hpr0, mul_zero]; rfl
        · push Not at hzero
          let sS : Fin 4 →₀ ℕ := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hs_map : Finsupp.mapDomain (Sum.inl : Fin 4 → Var14) sS = s := by
            ext u; rcases u with q | p | q
            · simp [sS, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            · rw [hzero.1 p]; exact Finsupp.mapDomain_of_notMem_range sS _ (by rintro ⟨_, h⟩; cases h)
            · rw [hzero.2 q]; exact Finsupp.mapDomain_of_notMem_range sS _ (by rintro ⟨_, h⟩; cases h)
          have hpr : (s.prod fun u e ↦ (match u with | Sum.inl q => (X q : MvPolynomial (Fin 4) K) | _ => 0) ^ e) =
              monomial sS 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_map]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_map, heq]
          ext u; rcases u with q | p | q
          · simp [mS, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
          · rw [hall p]; exact Finsupp.mapDomain_of_notMem_range mS _ (by rintro ⟨_, h⟩; cases h)
          · rw [hmZ q]; exact Finsupp.mapDomain_of_notMem_range mS _ (by rintro ⟨_, h⟩; cases h)
      · intro h; exact absurd hm h
    rw [hFstar_eq0, AddMonoidAlgebra.coeff_zero] at hcm
    exact mem_support_iff.mp hm hcm.symm
  -- Apply `World2N0StepA.pure_scalar_dy_dz_eq_zero` to get `F = 0`, contradicting `hF_ne`!
  exact hF_ne (pure_scalar_dy_dz_eq_zero hd₀_pos hr₀_pos hP₀_ne hP₀_MA
    (fun m hm ↦ (hP₀_bihom m hm).1) (fun m hm ↦ (hP₀_bihom m hm).2)
    hP₀_c1 hF_MA hF_noPureStar hF_P1 hinv)

/-- **Immediate contradiction when `killVarBT top4V Q = 0` and `FullSupport Q`** (`Q = X top4V * pderiv top4V Q`). -/
theorem false_of_killVarBT_top4V_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hIrr : Irreducible Q) (hFS : FullSupport Q)
    (hkill : killVarBT top4V Q = 0) : False := by
  have hQ_eq : Q = X top4V * pderiv top4V Q := by
    have hsplit := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
    rw [hkill, zero_add] at hsplit
    exact hsplit
  have hnot_uX : ¬ IsUnit (X top4V : MvPolynomial (Vertex 4) K) := by
    intro hu
    obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
    have h0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hu'
    simp at h0
  have hnot_upd : ¬ IsUnit (pderiv top4V Q) := by
    intro hu
    obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
    have hdeg_bot : (pderiv top4V Q).degreeOf bot4V ≠ 0 := by
      intro h0
      have hQ_deg0 : Q.degreeOf bot4V = 0 := by
        rw [hQ_eq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le bot4V _ _).trans ?_)
        rw [h0, add_zero, degreeOf_X, ite_eq_right (by decide : (bot4V : Vertex 4) ≠ top4V)]
      have hmem := hFS bot4V
      rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
      obtain ⟨m, hm, hmpos⟩ := hmem
      have hle := monomial_le_degreeOf bot4V hm
      rw [hQ_deg0] at hle
      exact Finsupp.mem_support_iff.mp hmpos (Nat.eq_zero_of_le_zero hle)
    have hMA_pd : (pderiv top4V Q).degreeOf bot4V ≤ 1 := by
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
      have hle := monomial_le_degreeOf bot4V (mem_support_iff.mpr (left_ne_zero_of_mul hne))
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (bot4V : Vertex 4) ≠ top4V), add_zero] at hle
      exact hle.trans (hMA bot4V)
    have hpd_bot_ne : pderiv bot4V (pderiv top4V Q) ≠ 0 := by
      intro h0
      have hsplit := eq_killVarBT_add_X_mul_pderiv hMA_pd
      rw [h0, mul_zero, add_zero] at hsplit
      exact hdeg_bot (by rw [hsplit, degreeOf_killVarBT_self])
    obtain ⟨f, hf⟩ : ∃ f : Vertex 4 → K, MvPolynomial.eval f (pderiv bot4V (pderiv top4V Q)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hpd_bot_ne (MvPolynomial.funext fun f ↦ by rw [map_zero]; exact hall f)
    let a : K := MvPolynomial.eval f (pderiv bot4V (pderiv top4V Q))
    let b : K := MvPolynomial.eval (Function.update f bot4V 0) (pderiv top4V Q)
    have ha : a ≠ 0 := hf
    have hroot : MvPolynomial.eval (Function.update f bot4V (-(b / a))) (pderiv top4V Q) = 0 := by
      have hlin := eval_update_of_degreeOf_le_one hMA_pd f (-(b / a))
      rw [hlin]; change -(b / a) * a + b = 0
      rw [neg_mul, div_mul_cancel₀ b ha, neg_add_cancel]
    have h1 := congrArg (MvPolynomial.eval (Function.update f bot4V (-(b / a)))) hu'
    rw [map_mul, map_one, hroot, zero_mul] at h1
    exact zero_ne_one h1
  rcases hIrr.isUnit_or_isUnit hQ_eq with h1 | h2
  · exact hnot_uX h1
  · exact hnot_upd h2

/-- **Subcase 1 of `H1`:** if `B_top(x₀, x₁, w₂, x₃) = 0` for all `x₀, x₁, w₂, x₃`,
then `B_top(x₀, x₁, w₂, w₃) = 0` for all `x₀, x₁, w₂, w₃`! -/
theorem layer2_peel_H1_of_Btop3_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hIrr : Irreducible Q) (hFS : FullSupport Q)
    (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    (hB3 : ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (x₃ : K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ (fun _ ↦ x₃)) (killVarBT top4V Q) = 0) :
    ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ w₃) (killVarBT top4V Q) = 0 := by
  classical
  have hP1 := layer3_peel_P1 hMA hc hΔ hreg hβ hnt
  by_contra hnot
  push Not at hnot
  obtain ⟨a₀, a₁, w₂₀, w₃₀, hne0⟩ := hnot
  -- Show `killVarBT top4V Q = 0` by evaluating at generic `x` where `splitRegPoly Q ≠ 0` AND `shiftP10 Q x ≠ 0`!
  -- First, construct the polynomial `H_P10(x)` = `eval (w₂₀ - x₂, w₃₀ - x₃) (shiftP10 Q x)` which is nonzero!
  let HP : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then X 1
      else if weight v = 2 then C (w₂₀ (vertexToPair4 v))
      else if weight v = 3 then C (w₃₀ (missCoord4 v))
      else 0) (killVarBT top4V Q)
  have hHP_ev (y : Fin 4 → K) : MvPolynomial.eval y HP =
      MvPolynomial.eval (prof01w2w3 (y 0) (y 1) w₂₀ w₃₀) (killVarBT top4V Q) := by
    dsimp only [HP]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof01w2w3; split_ifs <;> simp
  have hHP_ne : HP ≠ 0 := by
    intro h0; have := congrArg (MvPolynomial.eval ![a₀, a₁, 0, 0]) h0
    rw [hHP_ev, map_zero] at this; exact hne0 this
  -- For EVERY `x` with `splitRegPoly Q * HP ≠ 0` at `x`, `shiftF14 Q x = 0`!
  have hkill : killVarBT top4V Q = 0 := by
    refine MvPolynomial.funext fun f ↦ ?_
    rw [map_zero]
    let HF : MvPolynomial (Fin 4) K :=
      eval₂ C (fun v ↦
        if weight v = 0 then X 1
        else if weight v = 1 then C (f v)
        else if weight v = 2 then C (f v)
        else if weight v = 3 then C (f v)
        else 0) (killVarBT top4V Q)
    have hHF_ev (y : Fin 4 → K) : MvPolynomial.eval y HF =
        MvPolynomial.eval (prof0w1w2w3 (y 1) (fun q ↦ f (singV q)) (fun p ↦ f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)))
          (killVarBT top4V Q) := by
      dsimp only [HF]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
      refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
      unfold prof0w1w2w3; split_ifs with h0 h1 h2 h3
      · simp
      · simp [singV_singCoord4 h1]
      · simp [pair4ToVertex_vertexToPair4 h2]
      · simp [lagW3_missCoord4 h3]
      · rfl
    have hmul : splitRegPoly Q * HP * HF = 0 := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [map_mul, map_mul, map_zero]
      by_cases hy : MvPolynomial.eval y (splitRegPoly Q) = 0 ∨ MvPolynomial.eval y HP = 0
      · rcases hy with h1 | h2
        · rw [h1, zero_mul, zero_mul]
        · rw [h2, mul_zero, zero_mul]
      · push Not at hy
        have hsry := (eval_splitRegPoly_ne_zero_iff Q y).mp hy.1
        have hP10_ne : shiftP10 Q y ≠ 0 := by
          intro h0
          have he := congrArg (MvPolynomial.eval (fun u : Var10 ↦
            match u with | Sum.inl p => w₂₀ (pair4Comp p) - y 2 | Sum.inr q => w₃₀ q - y 3)) h0
          rw [map_zero, eval_shiftP10] at he
          have hprof : prof01w2w3 (y 0) (y 1) (fun p ↦ y 2 + (w₂₀ (pair4Comp (pair4Comp p)) - y 2)) (fun q ↦ y 3 + (w₃₀ q - y 3)) =
              prof01w2w3 (y 0) (y 1) w₂₀ w₃₀ := by
            funext v; unfold prof01w2w3; split_ifs <;> simp [pair4Comp_involutive]
          rw [hprof, ← hHP_ev y] at he; exact hy.2 he
        have hP10_rpos : ∀ m ∈ (shiftP10 Q y).support, 1 ≤ ∑ q : Fin 4, m (Sum.inr q) := by
          intro m hm
          by_contra hlt
          have h0q (q : Fin 4) : m (Sum.inr q) = 0 := by
            have hsum0 : ∑ r : Fin 4, m (Sum.inr r) = 0 := by omega
            exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hsum0.le)
          let R : MvPolynomial Pair4 K :=
            eval₂ C (fun u : Var10 ↦ match u with | Sum.inl p => X p | Sum.inr _ => 0) (shiftP10 Q y)
          have hR0 : R = 0 := by
            refine MvPolynomial.funext fun dy ↦ ?_
            dsimp only [R]; rw [map_zero, eval_eval₂]
            have hid : (MvPolynomial.eval dy).comp C = RingHom.id K := by ext c; simp
            rw [hid]; change MvPolynomial.eval _ (shiftP10 Q y) = 0
            have hfn : (fun u : Var10 ↦ MvPolynomial.eval dy
                (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0)) =
                (fun u : Var10 ↦ match u with | Sum.inl p => dy p | Sum.inr _ => 0) := by
              funext u; cases u <;> simp
            rw [hfn, eval_shiftP10]
            have hprof : prof01w2w3 (y 0) (y 1) (fun p ↦ y 2 + dy (pair4Comp p)) (fun _ ↦ y 3 + 0) =
                prof01w2w3 (y 0) (y 1) (fun p ↦ y 2 + dy (pair4Comp p)) (fun _ ↦ y 3) := by
              funext v; unfold prof01w2w3; split_ifs <;> simp
            rw [hprof]; exact hB3 (y 0) (y 1) (fun p ↦ y 2 + dy (pair4Comp p)) (y 3)
          let mY : Pair4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hcR : R.coeff mY = (shiftP10 Q y).coeff m := by
            dsimp only [R]; conv_lhs => rw [(shiftP10 Q y).as_sum]
            rw [eval₂_sum, coeff_sum, Finset.sum_eq_single m]
            · rw [eval₂_monomial]
              have hm_map : Finsupp.mapDomain (Sum.inl : Pair4 → Var10) mY = m := by
                ext u; cases u with
                | inl p => simp [mY, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range mY _ (by rintro ⟨_, h⟩; cases h)
              have hpr : (m.prod fun u e ↦ (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0) ^ e) =
                  monomial mY 1 := by
                rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_map]
                rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
            · intro s _ hsm
              rw [eval₂_monomial]
              by_cases hz : ∃ q : Fin 4, s (Sum.inr q) ≠ 0
              · obtain ⟨q, hq⟩ := hz
                have hpr0 : (s.prod fun u e ↦ (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0) ^ e) = 0 := by
                  rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
                rw [hpr0, mul_zero]; rfl
              · push Not at hz
                let sY : Pair4 →₀ ℕ := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
                have hs_map : Finsupp.mapDomain (Sum.inl : Pair4 → Var10) sY = s := by
                  ext u; cases u with
                  | inl p => simp [sY, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                  | inr q => rw [hz q]; exact Finsupp.mapDomain_of_notMem_range sY _ (by rintro ⟨_, h⟩; cases h)
                have hpr : (s.prod fun u e ↦ (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0) ^ e) =
                    monomial sY 1 := by
                  rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_map]
                  rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
                rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
                intro heq; apply hsm; rw [← hs_map, heq]
                ext u; cases u with
                | inl p => simp [mY, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range mY _ (by rintro ⟨_, h⟩; cases h)
            · intro h; exact absurd hm h
          rw [hR0, AddMonoidAlgebra.coeff_zero] at hcR
          exact mem_support_iff.mp hm hcR.symm
        have hF14_0 := shiftF14_eq_zero_of_shiftP10_r0_pos hMA hc hΔ hβ hP1 hsry.1 hsry.2.2.1 hsry.2.2.2 hP10_ne hP10_rpos
        have he := congrArg (MvPolynomial.eval (fun u : Var14 ↦
          match u with
          | Sum.inl q => f (singV q) - y 2
          | Sum.inr (Sum.inl p) => f (pair4ToVertex p) - y 3
          | Sum.inr (Sum.inr q) => f (lagW3 q))) hF14_0
        rw [map_zero, eval_shiftF14] at he
        have hprof : prof0w1w2w3 (y 1) (fun q ↦ y 2 + (f (singV q) - y 2))
            (fun p ↦ y 3 + (f (pair4ToVertex p) - y 3)) (fun q ↦ f (lagW3 q)) =
            prof0w1w2w3 (y 1) (fun q ↦ f (singV q)) (fun p ↦ f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)) := by
          funext v; unfold prof0w1w2w3; split_ifs <;> simp
        rw [hprof, ← hHF_ev y] at he; rw [he, mul_zero]
    have hHF0 : HF = 0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hreg hHP_ne)
    have h0 := congrArg (MvPolynomial.eval ![0, f bot4V, 0, 0]) hHF0
    rw [hHF_ev, map_zero] at h0
    have hprof_eq : MvPolynomial.eval f (killVarBT top4V Q) =
        MvPolynomial.eval (prof0w1w2w3 (f bot4V) (fun q ↦ f (singV q)) (fun p ↦ f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)))
          (killVarBT top4V Q) := by
      rw [eval_killVarBT, eval_killVarBT]
      refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [Function.update_of_ne hv, Function.update_of_ne hv]
        have hle := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        have hc : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 := by omega
        unfold prof0w1w2w3
        rcases hc with h0' | h1' | h2' | h3'
        · have hvb : v = bot4V := (by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0'
          subst hvb; simp [h0']
        · simp [h1', singV_singCoord4 h1']
        · simp [h2', pair4ToVertex_vertexToPair4 h2']
        · simp [h3', lagW3_missCoord4 h3']
    rw [hprof_eq]; exact h0
  exact false_of_killVarBT_top4V_eq_zero hMA hIrr hFS hkill

/-- **Subcase 2a of `H1`:** if `∃ x₁ x₂, eval ![x₁, x₂, 0, 0] (allDegA Q) ≠ 0`,
then `B_top(x₀, x₁, w₂, w₃) = 0` for all `x₀, x₁, w₂, w₃`! -/
theorem layer2_peel_H1_of_Atop0_ne [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hIrr : Irreducible Q) (hFS : FullSupport Q)
    (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    (hAtop0 : ∃ x₁ x₂ : K, MvPolynomial.eval ![x₁, x₂, 0, 0] (allDegA Q) ≠ 0) :
    ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ w₃) (killVarBT top4V Q) = 0 := by
  classical
  have hP1 := layer3_peel_P1 hMA hc hΔ hreg hβ hnt
  have hP2 := layer3_peel_P2 hMA hc hΔ hreg hβ hnt
  by_contra hnot; push Not at hnot
  obtain ⟨a₀, a₁, w₂₀, w₃₀, hne0⟩ := hnot
  -- Construct the 3-variable regularity product `R3(x₀, x₁, x₂)` = `α(x₁, x₂, 0) * A(x₀, x₁, x₂, 0) * A(x₁, x₂, 0, 0) * HP3(x₀, x₁, x₂)`!
  let pα3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun q : Fin 3 ↦ match q with | 0 => X 1 | 1 => X 2 | 2 => 0) (allDegAlpha Q)
  let pAb3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun q : Fin 4 ↦ match q with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0) (allDegA Q)
  let pAt3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun q : Fin 4 ↦ match q with | 0 => X 1 | 1 => X 2 | 2 => 0 | 3 => 0) (allDegA Q)
  let HP3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then X 1
      else if weight v = 2 then C (w₂₀ (vertexToPair4 v))
      else if weight v = 3 then C (w₃₀ (missCoord4 v))
      else 0) (killVarBT top4V Q)
  have h_eval_pα3 (y : Fin 3 → K) : MvPolynomial.eval y pα3 =
      MvPolynomial.eval (midTriple ![y 0, y 1, y 2, 0]) (allDegAlpha Q) := by
    dsimp only [pα3]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (allDegAlpha Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegAlpha Q)) (funext fun q ↦ ?_)
    fin_cases q <;> simp [midTriple]
  have h_eval_pAb3 (y : Fin 3 → K) : MvPolynomial.eval y pAb3 =
      MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) := by
    dsimp only [pAb3]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (allDegA Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegA Q)) (funext fun q ↦ ?_)
    fin_cases q <;> simp
  have h_eval_pAt3 (y : Fin 3 → K) : MvPolynomial.eval y pAt3 =
      MvPolynomial.eval (shift4Val Q ![y 0, y 1, y 2, 0]) (allDegA Q) := by
    dsimp only [pAt3]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (allDegA Q) = _
    have hx4 : x4Val Q ![y 0, y 1, y 2, 0] = 0 := by unfold x4Val; simp [hβ]
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegA Q)) (funext fun q ↦ ?_)
    fin_cases q <;> simp [shift4Val, hx4]
  have h_eval_HP3 (y : Fin 3 → K) : MvPolynomial.eval y HP3 =
      MvPolynomial.eval (prof01w2w3 (y 0) (y 1) w₂₀ w₃₀) (killVarBT top4V Q) := by
    dsimp only [HP3]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof01w2w3; split_ifs <;> simp
  -- Show all four factors are nonzero!
  have hα_ne : pα3 ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hαy := hsrz.2.1
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![0, z 2, z 3]) h0
    rw [h_eval_pα3, map_zero] at he
    have hmt : midTriple ![(![0, z 2, z 3] : Fin 3 → K) 0, (![0, z 2, z 3] : Fin 3 → K) 1,
        (![0, z 2, z 3] : Fin 3 → K) 2, 0] = midTriple (shift4Val Q z) := by
      funext q; fin_cases q <;> simp [midTriple, shift4Val, hx4]
    rw [hmt] at he; exact hαy he
  have hAb_ne : pAb3 ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hAy := hsrz.2.2.2
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![z 1, z 2, z 3]) h0
    rw [h_eval_pAb3, map_zero] at he
    have hs4 : ![(![z 1, z 2, z 3] : Fin 3 → K) 0, (![z 1, z 2, z 3] : Fin 3 → K) 1,
        (![z 1, z 2, z 3] : Fin 3 → K) 2, 0] = shift4Val Q z := by
      funext q; fin_cases q <;> simp [shift4Val, hx4]
    rw [hs4] at he; exact hAy he
  have hAt_ne : pAt3 ≠ 0 := by
    obtain ⟨x₁, x₂, hx12⟩ := hAtop0
    intro h0
    have he := congrArg (MvPolynomial.eval ![0, x₁, x₂]) h0
    rw [h_eval_pAt3, map_zero] at he
    have hx4 : x4Val Q ![0, x₁, x₂, 0] = 0 := by unfold x4Val; simp [hβ]
    have hs4 : shift4Val Q ![(![0, x₁, x₂] : Fin 3 → K) 0, (![0, x₁, x₂] : Fin 3 → K) 1,
        (![0, x₁, x₂] : Fin 3 → K) 2, 0] = ![x₁, x₂, 0, 0] := by
      funext q; fin_cases q <;> simp [shift4Val, hx4]
    rw [hs4] at he; exact hx12 he
  have hHP3_ne : HP3 ≠ 0 := by
    intro h0; have := congrArg (MvPolynomial.eval ![a₀, a₁, 0]) h0
    rw [h_eval_HP3, map_zero] at this; exact hne0 this
  set R3 : MvPolynomial (Fin 3) K := pα3 * pAb3 * pAt3 * HP3
  have hR3_ne : R3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hα_ne hAb_ne) hAt_ne) hHP3_ne
  -- Now prove `killVarBT top4V Q = 0`!
  have hkill : killVarBT top4V Q = 0 := by
    refine MvPolynomial.funext fun f ↦ ?_
    rw [map_zero]
    let HF3 : MvPolynomial (Fin 3) K :=
      eval₂ C (fun v ↦
        if weight v = 0 then X 1
        else if weight v = 1 then C (f v)
        else if weight v = 2 then C (f v)
        else if weight v = 3 then C (f v)
        else 0) (killVarBT top4V Q)
    have hHF3_ev (y : Fin 3 → K) : MvPolynomial.eval y HF3 =
        MvPolynomial.eval (prof0w1w2w3 (y 1) (fun q ↦ f (singV q)) (fun p ↦ f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)))
          (killVarBT top4V Q) := by
      dsimp only [HF3]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
      refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
      unfold prof0w1w2w3; split_ifs with h0 h1 h2 h3
      · simp
      · simp [singV_singCoord4 h1]
      · simp [pair4ToVertex_vertexToPair4 h2]
      · simp [lagW3_missCoord4 h3]
      · rfl
    have hmul : R3 * HF3 = 0 := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [map_mul, map_zero]
      by_cases hy : MvPolynomial.eval y R3 = 0
      · rw [hy, zero_mul]
      · dsimp only [R3] at hy
        rw [map_mul, map_mul, map_mul] at hy
        have hαy : MvPolynomial.eval (midTriple ![y 0, y 1, y 2, 0]) (allDegAlpha Q) ≠ 0 := by
          rw [← h_eval_pα3 y]; exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
        have hAby : MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) ≠ 0 := by
          rw [← h_eval_pAb3 y]; exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
        have hAty : MvPolynomial.eval (shift4Val Q ![y 0, y 1, y 2, 0]) (allDegA Q) ≠ 0 := by
          rw [← h_eval_pAt3 y]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hy)
        have hHPy : MvPolynomial.eval y HP3 ≠ 0 := right_ne_zero_of_mul hy
        have hP10_ne : shiftP10 Q ![y 0, y 1, y 2, 0] ≠ 0 := by
          intro h0
          have he := congrArg (MvPolynomial.eval (fun u : Var10 ↦
            match u with | Sum.inl p => w₂₀ (pair4Comp p) - y 2 | Sum.inr q => w₃₀ q)) h0
          rw [map_zero, eval_shiftP10] at he
          have hprof : prof01w2w3 (y 0) (y 1) (fun p ↦ y 2 + (w₂₀ (pair4Comp (pair4Comp p)) - y 2)) (fun q ↦ 0 + w₃₀ q) =
              prof01w2w3 (y 0) (y 1) w₂₀ w₃₀ := by
            funext v; unfold prof01w2w3; split_ifs <;> simp [pair4Comp_involutive]
          rw [show prof01w2w3 ((![y 0, y 1, y 2, 0] : Fin 4 → K) 0) ((![y 0, y 1, y 2, 0] : Fin 4 → K) 1)
                (fun p ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 2 + (w₂₀ (pair4Comp (pair4Comp p)) - y 2))
                (fun q ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 3 + w₃₀ q) =
              prof01w2w3 (y 0) (y 1) w₂₀ w₃₀ from by simpa using hprof, ← h_eval_HP3 y] at he
          exact hHPy he
        have hP10_rpos : ∀ m ∈ (shiftP10 Q ![y 0, y 1, y 2, 0]).support, 1 ≤ ∑ q : Fin 4, m (Sum.inr q) := by
          intro m hm; by_contra hlt
          have h0q (q : Fin 4) : m (Sum.inr q) = 0 := by
            have hsum0 : ∑ r : Fin 4, m (Sum.inr r) = 0 := by omega
            exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hsum0.le)
          let R : MvPolynomial Pair4 K :=
            eval₂ C (fun u : Var10 ↦ match u with | Sum.inl p => X p | Sum.inr _ => 0) (shiftP10 Q ![y 0, y 1, y 2, 0])
          have hR0 : R = 0 := by
            refine MvPolynomial.funext fun dy ↦ ?_
            dsimp only [R]; rw [map_zero, eval_eval₂]
            have hid : (MvPolynomial.eval dy).comp C = RingHom.id K := by ext c; simp
            rw [hid]; change MvPolynomial.eval _ (shiftP10 Q ![y 0, y 1, y 2, 0]) = 0
            have hfn : (fun u : Var10 ↦ MvPolynomial.eval dy
                (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0)) =
                (fun u : Var10 ↦ match u with | Sum.inl p => dy p | Sum.inr _ => 0) := by
              funext u; cases u <;> simp
            rw [hfn, eval_shiftP10]
            have hprof : prof01w2w3 ((![y 0, y 1, y 2, 0] : Fin 4 → K) 0) ((![y 0, y 1, y 2, 0] : Fin 4 → K) 1)
                (fun p ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 2 + dy (pair4Comp p))
                (fun _ ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 3 + 0) =
                prof01w2 (y 0) (y 1) (fun p ↦ y 2 + dy (pair4Comp p)) := by
              funext v; unfold prof01w2 prof01w2w3; split_ifs <;> simp
            rw [hprof]; exact hP2 (y 0) (y 1) (fun p ↦ y 2 + dy (pair4Comp p))
          let mY : Pair4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hcR : R.coeff mY = (shiftP10 Q ![y 0, y 1, y 2, 0]).coeff m := by
            dsimp only [R]; conv_lhs => rw [(shiftP10 Q ![y 0, y 1, y 2, 0]).as_sum]
            rw [eval₂_sum, coeff_sum, Finset.sum_eq_single m]
            · rw [eval₂_monomial]
              have hm_map : Finsupp.mapDomain (Sum.inl : Pair4 → Var10) mY = m := by
                ext u; cases u with
                | inl p => simp [mY, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range mY _ (by rintro ⟨_, h⟩; cases h)
              have hpr : (m.prod fun u e ↦ (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0) ^ e) =
                  monomial mY 1 := by
                rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_map]
                rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
            · intro s _ hsm
              rw [eval₂_monomial]
              by_cases hz : ∃ q : Fin 4, s (Sum.inr q) ≠ 0
              · obtain ⟨q, hq⟩ := hz
                have hpr0 : (s.prod fun u e ↦ (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0) ^ e) = 0 := by
                  rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp [zero_pow hq])
                rw [hpr0, mul_zero]; rfl
              · push Not at hz
                let sY : Pair4 →₀ ℕ := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
                have hs_map : Finsupp.mapDomain (Sum.inl : Pair4 → Var10) sY = s := by
                  ext u; cases u with
                  | inl p => simp [sY, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                  | inr q => rw [hz q]; exact Finsupp.mapDomain_of_notMem_range sY _ (by rintro ⟨_, h⟩; cases h)
                have hpr : (s.prod fun u e ↦ (match u with | Sum.inl p => (X p : MvPolynomial Pair4 K) | Sum.inr _ => 0) ^ e) =
                    monomial sY 1 := by
                  rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_map]
                  rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
                rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
                intro heq; apply hsm; rw [← hs_map, heq]
                ext u; cases u with
                | inl p => simp [mY, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range mY _ (by rintro ⟨_, h⟩; cases h)
            · intro h; exact absurd hm h
          rw [hR0, AddMonoidAlgebra.coeff_zero] at hcR
          exact mem_support_iff.mp hm hcR.symm
        have hF14_0 := shiftF14_eq_zero_of_shiftP10_r0_pos hMA hc hΔ hβ hP1 hαy hAby hAty hP10_ne hP10_rpos
        have he := congrArg (MvPolynomial.eval (fun u : Var14 ↦
          match u with
          | Sum.inl q => f (singV q) - y 2
          | Sum.inr (Sum.inl p) => f (pair4ToVertex p)
          | Sum.inr (Sum.inr q) => f (lagW3 q))) hF14_0
        rw [map_zero, eval_shiftF14] at he
        have hprof : prof0w1w2w3 ((![y 0, y 1, y 2, 0] : Fin 4 → K) 1)
            (fun q ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 2 + (f (singV q) - y 2))
            (fun p ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 3 + f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)) =
            prof0w1w2w3 (y 1) (fun q ↦ f (singV q)) (fun p ↦ f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)) := by
          funext v; unfold prof0w1w2w3; split_ifs <;> simp
        rw [hprof, ← hHF3_ev y] at he; rw [he, mul_zero]
    have hHF0 : HF3 = 0 := (mul_eq_zero.mp hmul).resolve_left hR3_ne
    have h0 := congrArg (MvPolynomial.eval ![0, f bot4V, 0]) hHF0
    rw [hHF3_ev, map_zero] at h0
    have hprof_eq : MvPolynomial.eval f (killVarBT top4V Q) =
        MvPolynomial.eval (prof0w1w2w3 (f bot4V) (fun q ↦ f (singV q)) (fun p ↦ f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)))
          (killVarBT top4V Q) := by
      rw [eval_killVarBT, eval_killVarBT]
      refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [Function.update_of_ne hv, Function.update_of_ne hv]
        have hle := Cube.CountingCompletion.weight_lt_of_ne_top v hv
        have hc : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 := by omega
        unfold prof0w1w2w3
        rcases hc with h0' | h1' | h2' | h3'
        · have hvb : v = bot4V := (by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0'
          subst hvb; simp [h0']
        · simp [h1', singV_singCoord4 h1']
        · simp [h2', pair4ToVertex_vertexToPair4 h2']
        · simp [h3', lagW3_missCoord4 h3']
    rw [hprof_eq]; exact h0
  exact false_of_killVarBT_top4V_eq_zero hMA hIrr hFS hkill

end Layer2PeelH1

/-! ## 3. Layer-1 Peel `(H2)`: `H1 ⇒ B_top(x₀, w₁, w₂, 0) = 0` -/

section Layer1PeelH2

variable {K : Type*} [Field K]

/-- **Layer-1 Peel `(H2)` (`H1 ⇒ B_top(x₀, w₁, w₂, 0) = 0`):**
once `H1` (`B_top(x₀, x₁, w₂, w₃) = 0`) holds, `shiftP10 Q x = 0`, so `genLowerZ = 0` on
`edge23Curve 1 1`, and `B_top(x₁, x₂ + star_dy(i), x₃ + up_dz(i), 0)` is independent of `i`,
forcing `B_top(x₀, w₁, w₂, 0) = 0` identically! -/
theorem layer1_peel_H2 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hH1 : ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ w₃) (killVarBT top4V Q) = 0) :
    ∀ (x₀ : K) (w₁ : Fin 4 → K) (w₂ : Pair4 → K),
      MvPolynomial.eval (prof0w1w2w3 x₀ w₁ w₂ (fun _ ↦ 0)) (killVarBT top4V Q) = 0 := by
  classical
  -- For EVERY split-regular `x`, `F0 := shiftF14 Q x` at `Z = 0` vanishes!
  have hF0_zero (x : Fin 4 → K) (hsr : IsSplitRegular Q x) :
      eval₂ C (fun u : Var14 ↦ match u with
        | Sum.inl q => (X (Sum.inl q) : MvPolynomial Var14 K)
        | Sum.inr (Sum.inl p) => X (Sum.inr (Sum.inl p))
        | Sum.inr (Sum.inr _) => 0) (shiftF14 Q x) = 0 := by
    let F0 : MvPolynomial Var14 K :=
      eval₂ C (fun u : Var14 ↦ match u with
        | Sum.inl q => X (Sum.inl q)
        | Sum.inr (Sum.inl p) => X (Sum.inr (Sum.inl p))
        | Sum.inr (Sum.inr _) => 0) (shiftF14 Q x)
    have hP10_0 : shiftP10 Q x = 0 := MvPolynomial.funext fun f ↦ by
      rw [eval_shiftP10, map_zero]
      exact hH1 (x 0) (x 1) (fun p ↦ x 2 + f (Sum.inl (pair4Comp p))) (fun q ↦ x 3 + f (Sum.inr q))
    have hZ0 (e : Var20 → K) (j : Fin 5) : genLowerZ Q x (edge23Curve 1 1 e) j = 0 := by
      unfold genLowerZ
      rw [eval₂_lowerB4_edge23Curve hMA x 1 1 e j, hP10_0, eval₂_zero, neg_zero, zero_mul]
    have hup_eq (e : Var20 → K) (i : Fin 5) :
        genUpBSer Q x (edge23Curve 1 1 e) i 0 =
          eval₂ PowerSeries.C (fun u : Var14 ↦ match u with
            | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 i q))) * PowerSeries.X
            | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 i p))) * PowerSeries.X
            | Sum.inr (Sum.inr _) => 0) F0 := by
      rw [eval₂_genUpBSer_edge23Curve]
      dsimp only [F0]; rw [eval₂_PS_eval₂_C_n0]
      congr 1; funext u; rcases u with q | p | q
      · simp
      · simp
      · simp [hZ0 e (i.succAbove q)]
    have hF0_noZ (q : Fin 4) : F0.degreeOf (Sum.inr (Sum.inr q)) = 0 := by
      dsimp only [F0]; rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hmne := mem_support_iff.mp hm
      rw [(shiftF14 Q x).as_sum, eval₂_sum, coeff_sum] at hmne
      obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
      rw [eval₂_monomial] at hs
      by_cases hhas : ∃ r : Fin 4, s (Sum.inr (Sum.inr r)) ≠ 0
      · obtain ⟨r, hr⟩ := hhas
        have hpr0 : (s.prod fun u d ↦ (match u with
            | Sum.inl q' => (X (Sum.inl q') : MvPolynomial Var14 K)
            | Sum.inr (Sum.inl p') => X (Sum.inr (Sum.inl p'))
            | Sum.inr (Sum.inr _) => 0) ^ d) = 0 := by
          rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hr) (by simp [zero_pow hr])
        rw [hpr0, mul_zero, AddMonoidAlgebra.coeff_zero] at hs; exact absurd rfl hs
      · push Not at hhas
        have hpr : (s.prod fun u d ↦ (match u with
            | Sum.inl q' => (X (Sum.inl q') : MvPolynomial Var14 K)
            | Sum.inr (Sum.inl p') => X (Sum.inr (Sum.inl p'))
            | Sum.inr (Sum.inr _) => 0) ^ d) = monomial s 1 := by
          rw [monomial_eq, map_one, one_mul]
          refine Finsupp.prod_congr fun u hu ↦ ?_
          rcases u with q' | p' | r
          · rfl
          · rfl
          · exact absurd (hhas r) (Finsupp.mem_support_iff.mp hu)
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial] at hs
        split_ifs at hs with hsm
        · rw [← hsm, hhas q]
        · exact absurd rfl hs
    have hF0_0 : F0.coeff 0 = 0 := by
      rw [← eval_zero_eq_coeff_zero]; dsimp only [F0]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval (0 : Var14 → K)).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ (shiftF14 Q x) = 0
      have hfn : (fun u : Var14 ↦ MvPolynomial.eval (0 : Var14 → K)
          (match u with | Sum.inl q => X (Sum.inl q) | Sum.inr (Sum.inl p) => X (Sum.inr (Sum.inl p)) | Sum.inr (Sum.inr _) => 0)) = 0 := by
        funext u; rcases u with q | p | q <;> simp
      rw [hfn, eval_shiftF14]
      have hprof : prof0w1w2w3 (x 1) (fun q ↦ x 2 + (0 : Var14 → K) (Sum.inl q))
          (fun p ↦ x 3 + (0 : Var14 → K) (Sum.inr (Sum.inl p))) (fun q ↦ (0 : Var14 → K) (Sum.inr (Sum.inr q))) =
          prof01w2w3 (x 1) (x 2) (fun _ ↦ x 3) (fun _ ↦ 0) := by
        funext v; unfold prof0w1w2w3 prof01w2w3; split_ifs <;> simp
      rw [hprof]; exact hH1 (x 1) (x 2) (fun _ ↦ x 3) (fun _ ↦ 0)
    by_contra hF0_ne
    have hsupp : F0.support.Nonempty := MvPolynomial.support_nonempty.mpr hF0_ne
    obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image F0.support (fun m ↦ m.sum (fun _ d ↦ d)) hsupp
    set D : ℕ := m₀.sum (fun _ d ↦ d)
    set FD : MvPolynomial Var14 K := wHomogPart (fun _ ↦ 1) D F0
    have hFD_noZ (q : Fin 4) : FD.degreeOf (Sum.inr (Sum.inr q)) = 0 := by
      rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hne := mem_support_iff.mp hm; rw [coeff_wHomogPart_n0] at hne
      split_ifs at hne with hD
      · exact (monomial_le_degreeOf _ (mem_support_iff.mpr hne)).trans (hF0_noZ q).le
      · exact absurd rfl hne
    have hFD_0 : FD.coeff 0 = 0 := by rw [coeff_wHomogPart_n0]; split_ifs <;> simp [hF0_0]
    -- `FD` satisfies `upperPoly 0 FD i = upperPoly 0 FD 0` for all `i : Fin 5`!
    have hFD_inv (i : Fin 5) :
        eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl q => (X (Sum.inl (starEdge5 i q)) : MvPolynomial Var20 K)
          | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
          | Sum.inr (Sum.inr _) => 0) FD =
        eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl q => (X (Sum.inl (starEdge5 0 q)) : MvPolynomial Var20 K)
          | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 0 p))
          | Sum.inr (Sum.inr _) => 0) FD := by
      refine MvPolynomial.funext fun e ↦ ?_
      have hmin' : ∀ m ∈ F0.support, D ≤ m.sum (fun _ d ↦ 1 * d) := fun m hm ↦ by simpa using hm₀_min m hm
      have hlead (j : Fin 5) := coeff_eval₂_PS_of_min_wdeg_n0 (fun _ : Var14 ↦ 1) D F0 hmin'
        (fun u : Var14 ↦ match u with
          | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 j q))) * PowerSeries.X
          | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 j p))) * PowerSeries.X
          | Sum.inr (Sum.inr _) => 0)
        (fun u k hk ↦ by
          have hk0 : k = 0 := Nat.lt_one_iff.mp hk
          subst hk0; rcases u with q | p | q <;> simp)
      have hlt_all (j : Fin 5) (k : ℕ) (hk : k < D) :
          PowerSeries.coeff k (genUpBSer Q x (edge23Curve 1 1 e) j 0) = 0 := by
        rw [hup_eq e j]; exact (hlead j).1 k hk
      have hDeq := coeff_genUpBSer_eq_of_lt_zero_n0 hMA hc hΔ hβ hsr.1 hsr.2.2.1 hsr.2.2.2
        (coeff_zero_edge23Curve (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) e) D hlt_all i
      rw [hup_eq e i, hup_eq e 0, (hlead i).2, (hlead 0).2] at hDeq
      have hev (j : Fin 5) :
          MvPolynomial.eval e (eval₂ C (fun u : Var14 ↦ match u with
            | Sum.inl q => (X (Sum.inl (starEdge5 j q)) : MvPolynomial Var20 K)
            | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 j p))
            | Sum.inr (Sum.inr _) => 0) FD) =
          MvPolynomial.eval (fun u : Var14 ↦ PowerSeries.coeff 1 (match u with
            | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 j q))) * PowerSeries.X
            | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 j p))) * PowerSeries.X
            | Sum.inr (Sum.inr _) => 0)) FD := by
        rw [eval_eval₂]; have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval _ FD = _
        refine congrArg (fun g ↦ MvPolynomial.eval g FD) (funext fun u ↦ ?_)
        rcases u with q | p | q <;> simp
      rw [hev i, hev 0]; exact hDeq
    -- Kill pure-`star_dy` (`dz = 0`), then `up_dz` + `star_dy` via `pure_scalar_kmax0`!
    -- Even simpler: every `q : Fin 4` (`star_dy`) has `FD.degreeOf (inl q) = 0` AND every `p : Pair4` (`up_dz`) has `FD.degreeOf (inr (inl p)) = 0`!
    have hFD_noStar (q : Fin 4) : FD.degreeOf (Sum.inl q) = 0 := by
      obtain ⟨i, hi0, hiq⟩ : ∃ i : Fin 5, i ≠ 0 ∧ i ≠ (0 : Fin 5).succAbove q := by revert q; decide
      have hnot : ∀ r : Fin 4, starEdge5 i r ≠ starEdge5 0 q := by revert q i hi0 hiq; decide
      have hdeg0 : (eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
          | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
          | Sum.inr (Sum.inr _) => 0) FD).degreeOf (Sum.inl (starEdge5 0 q)) = 0 := by
        conv_lhs => rw [FD.as_sum, eval₂_sum]
        rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
        have hmne := mem_support_iff.mp hm; rw [coeff_sum] at hmne
        obtain ⟨s, _, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
        refine (monomial_le_degreeOf _ (mem_support_iff.mpr hcs)).trans ?_
        rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        have hpr : ∀ t : Finset Var14, (∏ u ∈ t, (match u with
            | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
            | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
            | Sum.inr (Sum.inr _) => 0) ^ s u).degreeOf (Sum.inl (starEdge5 0 q)) = 0 := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | insert a w ha ih =>
            rw [Finset.prod_insert ha]
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
            have hbase : (match a with
                | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
                | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
                | Sum.inr (Sum.inr _) => 0).degreeOf (Sum.inl (starEdge5 0 q)) = 0 := by
              rcases a with r | p | r
              · rw [degreeOf_X, ite_eq_right (fun h ↦ hnot r (Sum.inl.inj h).symm)]
              · simp [degreeOf_X]
              · simp
            have hp0 : ∀ n : ℕ, ((match a with
                | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
                | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
                | Sum.inr (Sum.inr _) => 0) ^ n).degreeOf (Sum.inl (starEdge5 0 q)) = 0 := by
              intro n; induction n with
              | zero => simp
              | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hbase]))
            rw [hp0 (s a), ih]
        exact (hpr s.support).le
      rw [hFD_inv i] at hdeg0
      -- `starEdge5 0` and `upEdge5 0` are injective into `Sum.inl` and `Sum.inr` respectively!
      let emb0 : Fin 4 ⊕ Pair4 → Var20 := Sum.elim (fun r ↦ Sum.inl (starEdge5 0 r)) (fun p ↦ Sum.inr (upEdge5 0 p))
      have hemb0_inj : Function.Injective emb0 := by
        rintro (r₁ | p₁) (r₂ | p₂) h
        · exact congrArg Sum.inl ((by decide : Function.Injective (starEdge5 (0 : Fin 5))) (Sum.inl.inj h))
        · exact absurd h (by simp [emb0])
        · exact absurd h (by simp [emb0])
        · exact congrArg Sum.inr ((by decide : Function.Injective (upEdge5 (0 : Fin 5))) (Sum.inr.inj h))
      let gBase : Var14 → MvPolynomial (Fin 4 ⊕ Pair4) K := fun u ↦
        match u with | Sum.inl r => X (Sum.inl r) | Sum.inr (Sum.inl p) => X (Sum.inr p) | Sum.inr (Sum.inr _) => 0
      let FD_base : MvPolynomial (Fin 4 ⊕ Pair4) K := eval₂ C gBase FD
      have hren : eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl r => (X (Sum.inl (starEdge5 0 r)) : MvPolynomial Var20 K)
          | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 0 p))
          | Sum.inr (Sum.inr _) => 0) FD = rename emb0 FD_base := by
        dsimp only [FD_base]
        have hcomp : ∀ P : MvPolynomial Var14 K,
            eval₂ C (fun u : Var14 ↦ match u with
              | Sum.inl r => (X (Sum.inl (starEdge5 0 r)) : MvPolynomial Var20 K)
              | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 0 p))
              | Sum.inr (Sum.inr _) => 0) P =
            rename emb0 (eval₂ C gBase P) := by
          intro P; induction P using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
          | mul_X p u hp =>
            simp only [eval₂_mul, eval₂_X, map_mul, hp]
            rcases u with r | p' | r <;> simp [gBase, emb0]
        exact hcomp FD
      rw [hren] at hdeg0
      rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hmZ (r : Fin 4) : m (Sum.inr (Sum.inr r)) = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hFD_noZ r).le)
      let emb14 : Fin 4 ⊕ Pair4 → Var14 := Sum.elim Sum.inl (fun p ↦ Sum.inr (Sum.inl p))
      have hemb14_inj : Function.Injective emb14 := by rintro (r₁ | p₁) (r₂ | p₂) h <;> cases h <;> rfl
      let mB : (Fin 4 ⊕ Pair4) →₀ ℕ := m.comapDomain emb14 (Set.injOn_of_injective hemb14_inj)
      have hcmB : FD_base.coeff mB = FD.coeff m := by
        dsimp only [FD_base]; conv_lhs => rw [FD.as_sum]
        rw [eval₂_sum, coeff_sum, Finset.sum_eq_single m]
        · rw [eval₂_monomial]
          have hm_map : Finsupp.mapDomain emb14 mB = m := by
            ext u; rcases u with r | p | r
            · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inl r)) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inr p)) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · rw [hmZ r]; exact Finsupp.mapDomain_of_notMem_range mB _ (by rintro ⟨a | p, h⟩ <;> cases h)
          have hpr : (m.prod fun u d ↦ (gBase u) ^ d) = monomial mB 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_map]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
        · intro s hs hsm
          rw [eval₂_monomial]
          have hsZ (r : Fin 4) : s (Sum.inr (Sum.inr r)) = 0 :=
            Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs).trans (hFD_noZ r).le)
          let sB : (Fin 4 ⊕ Pair4) →₀ ℕ := s.comapDomain emb14 (Set.injOn_of_injective hemb14_inj)
          have hs_map : Finsupp.mapDomain emb14 sB = s := by
            ext u; rcases u with r | p | r
            · change (Finsupp.mapDomain emb14 sB) (emb14 (Sum.inl r)) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · change (Finsupp.mapDomain emb14 sB) (emb14 (Sum.inr p)) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · rw [hsZ r]; exact Finsupp.mapDomain_of_notMem_range sB _ (by rintro ⟨a | p, h⟩ <;> cases h)
          have hpr : (s.prod fun u d ↦ (gBase u) ^ d) = monomial sB 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_map]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_map, heq]
          ext u; rcases u with r | p | r
          · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inl r)) = _
            rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
          · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inr p)) = _
            rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
          · rw [hmZ r]; exact Finsupp.mapDomain_of_notMem_range mB _ (by rintro ⟨a | p, h⟩ <;> cases h)
        · intro h; exact absurd hm h
      have hmem : Finsupp.mapDomain emb0 mB ∈ (rename emb0 FD_base).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ hemb0_inj, hcmB]; exact mem_support_iff.mp hm
      have hle := (monomial_le_degreeOf (emb0 (Sum.inl q)) hmem).trans hdeg0.le
      rw [Finsupp.mapDomain_apply_of_injective hemb0_inj] at hle; simpa [mB, emb14] using hle
    -- Similarly every `p : Pair4` (`up_dz`) has `FD.degreeOf (inr (inl p)) = 0`!
    have hFD_noUp (p : Pair4) : FD.degreeOf (Sum.inr (Sum.inl p)) = 0 := by
      -- On face `0`, `upEdge5 0 p = (a, b)` with `a ≠ 0`; on face `a`, `upEdge5 a` does NOT contain `upEdge5 0 p`!
      obtain ⟨i, hi_not⟩ : ∃ i : Fin 5, ∀ p' : Pair4, upEdge5 i p' ≠ upEdge5 0 p := by
        revert p; decide
      have hdeg0 : (eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
          | Sum.inr (Sum.inl p') => X (Sum.inr (upEdge5 i p'))
          | Sum.inr (Sum.inr _) => 0) FD).degreeOf (Sum.inr (upEdge5 0 p)) = 0 := by
        conv_lhs => rw [FD.as_sum, eval₂_sum]
        rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
        have hmne := mem_support_iff.mp hm; rw [coeff_sum] at hmne
        obtain ⟨s, _, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
        refine (monomial_le_degreeOf _ (mem_support_iff.mpr hcs)).trans ?_
        rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        have hpr : ∀ t : Finset Var14, (∏ u ∈ t, (match u with
            | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
            | Sum.inr (Sum.inl p') => X (Sum.inr (upEdge5 i p'))
            | Sum.inr (Sum.inr _) => 0) ^ s u).degreeOf (Sum.inr (upEdge5 0 p)) = 0 := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | insert a w ha ih =>
            rw [Finset.prod_insert ha]
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
            have hbase : (match a with
                | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
                | Sum.inr (Sum.inl p') => X (Sum.inr (upEdge5 i p'))
                | Sum.inr (Sum.inr _) => 0).degreeOf (Sum.inr (upEdge5 0 p)) = 0 := by
              rcases a with r | p' | r
              · simp [degreeOf_X]
              · rw [degreeOf_X, ite_eq_right (fun h ↦ hi_not p' (Sum.inr.inj h).symm)]
              · simp
            have hp0 : ∀ n : ℕ, ((match a with
                | Sum.inl r => (X (Sum.inl (starEdge5 i r)) : MvPolynomial Var20 K)
                | Sum.inr (Sum.inl p') => X (Sum.inr (upEdge5 i p'))
                | Sum.inr (Sum.inr _) => 0) ^ n).degreeOf (Sum.inr (upEdge5 0 p)) = 0 := by
              intro n; induction n with
              | zero => simp
              | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hbase]))
            rw [hp0 (s a), ih]
        exact (hpr s.support).le
      rw [hFD_inv i] at hdeg0
      let emb0 : Fin 4 ⊕ Pair4 → Var20 := Sum.elim (fun r ↦ Sum.inl (starEdge5 0 r)) (fun p' ↦ Sum.inr (upEdge5 0 p'))
      have hemb0_inj : Function.Injective emb0 := by
        rintro (r₁ | p₁) (r₂ | p₂) h
        · exact congrArg Sum.inl ((by decide : Function.Injective (starEdge5 (0 : Fin 5))) (Sum.inl.inj h))
        · exact absurd h (by simp [emb0])
        · exact absurd h (by simp [emb0])
        · exact congrArg Sum.inr ((by decide : Function.Injective (upEdge5 (0 : Fin 5))) (Sum.inr.inj h))
      let gBase : Var14 → MvPolynomial (Fin 4 ⊕ Pair4) K := fun u ↦
        match u with | Sum.inl r => X (Sum.inl r) | Sum.inr (Sum.inl p') => X (Sum.inr p') | Sum.inr (Sum.inr _) => 0
      let FD_base : MvPolynomial (Fin 4 ⊕ Pair4) K := eval₂ C gBase FD
      have hren : eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl r => (X (Sum.inl (starEdge5 0 r)) : MvPolynomial Var20 K)
          | Sum.inr (Sum.inl p') => X (Sum.inr (upEdge5 0 p'))
          | Sum.inr (Sum.inr _) => 0) FD = rename emb0 FD_base := by
        dsimp only [FD_base]
        have hcomp : ∀ P : MvPolynomial Var14 K,
            eval₂ C (fun u : Var14 ↦ match u with
              | Sum.inl r => (X (Sum.inl (starEdge5 0 r)) : MvPolynomial Var20 K)
              | Sum.inr (Sum.inl p') => X (Sum.inr (upEdge5 0 p'))
              | Sum.inr (Sum.inr _) => 0) P =
            rename emb0 (eval₂ C gBase P) := by
          intro P; induction P using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
          | mul_X p u hp =>
            simp only [eval₂_mul, eval₂_X, map_mul, hp]
            rcases u with r | p' | r <;> simp [gBase, emb0]
        exact hcomp FD
      rw [hren] at hdeg0
      rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hmZ (r : Fin 4) : m (Sum.inr (Sum.inr r)) = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans (hFD_noZ r).le)
      let emb14 : Fin 4 ⊕ Pair4 → Var14 := Sum.elim Sum.inl (fun p' ↦ Sum.inr (Sum.inl p'))
      have hemb14_inj : Function.Injective emb14 := by rintro (r₁ | p₁) (r₂ | p₂) h <;> cases h <;> rfl
      let mB : (Fin 4 ⊕ Pair4) →₀ ℕ := m.comapDomain emb14 (Set.injOn_of_injective hemb14_inj)
      have hcmB : FD_base.coeff mB = FD.coeff m := by
        dsimp only [FD_base]; conv_lhs => rw [FD.as_sum]
        rw [eval₂_sum, coeff_sum, Finset.sum_eq_single m]
        · rw [eval₂_monomial]
          have hm_map : Finsupp.mapDomain emb14 mB = m := by
            ext u; rcases u with r | p' | r
            · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inl r)) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inr p')) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · rw [hmZ r]; exact Finsupp.mapDomain_of_notMem_range mB _ (by rintro ⟨a | p', h⟩ <;> cases h)
          have hpr : (m.prod fun u d ↦ (gBase u) ^ d) = monomial mB 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_map]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
        · intro s hs hsm
          rw [eval₂_monomial]
          have hsZ (r : Fin 4) : s (Sum.inr (Sum.inr r)) = 0 :=
            Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hs).trans (hFD_noZ r).le)
          let sB : (Fin 4 ⊕ Pair4) →₀ ℕ := s.comapDomain emb14 (Set.injOn_of_injective hemb14_inj)
          have hs_map : Finsupp.mapDomain emb14 sB = s := by
            ext u; rcases u with r | p' | r
            · change (Finsupp.mapDomain emb14 sB) (emb14 (Sum.inl r)) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · change (Finsupp.mapDomain emb14 sB) (emb14 (Sum.inr p')) = _
              rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
            · rw [hsZ r]; exact Finsupp.mapDomain_of_notMem_range sB _ (by rintro ⟨a | p', h⟩ <;> cases h)
          have hpr : (s.prod fun u d ↦ (gBase u) ^ d) = monomial sB 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_map]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            refine Finsupp.prod_congr fun u _ ↦ ?_; cases u <;> rfl
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_map, heq]
          ext u; rcases u with r | p' | r
          · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inl r)) = _
            rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
          · change (Finsupp.mapDomain emb14 mB) (emb14 (Sum.inr p')) = _
            rw [Finsupp.mapDomain_apply_of_injective hemb14_inj]; rfl
          · rw [hmZ r]; exact Finsupp.mapDomain_of_notMem_range mB _ (by rintro ⟨a | p', h⟩ <;> cases h)
        · intro h; exact absurd hm h
      have hmem : Finsupp.mapDomain emb0 mB ∈ (rename emb0 FD_base).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ hemb0_inj, hcmB]; exact mem_support_iff.mp hm
      have hle := (monomial_le_degreeOf (emb0 (Sum.inr p)) hmem).trans hdeg0.le
      rw [Finsupp.mapDomain_apply_of_injective hemb0_inj] at hle; simpa [mB, emb14] using hle
    -- Hence `FD = 0`, contradicting `m₀ ∈ F0.support`!
    have hFD_eq0 : FD = 0 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simpa using hFD_0
      · rw [AddMonoidAlgebra.coeff_zero]
        have hex : ∃ u : Var14, m u ≠ 0 := by by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
        obtain ⟨u, hu⟩ := hex
        by_contra hne
        have hle := monomial_le_degreeOf u (mem_support_iff.mpr hne)
        rcases u with q | p | q
        · rw [hFD_noStar q] at hle; omega
        · rw [hFD_noUp p] at hle; omega
        · rw [hFD_noZ q] at hle; omega
    have hcm0 : FD.coeff m₀ = 0 := by simp [hFD_eq0]
    rw [coeff_wHomogPart_n0, ite_eq_left (by simp [D])] at hcm0
    exact mem_support_iff.mp hm₀_mem hcm0
  -- Propagate from `splitRegPoly Q ≠ 0` to ALL `(x₀, w₁, w₂)`!
  intro x₀ w₁ w₂
  let H : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 1
      else if weight v = 1 then C (w₁ (singCoord4 v))
      else if weight v = 2 then C (w₂ (vertexToPair4 v))
      else 0) (killVarBT top4V Q)
  have hHev (y : Fin 4 → K) : MvPolynomial.eval y H =
      MvPolynomial.eval (prof0w1w2w3 (y 1) w₁ w₂ (fun _ ↦ 0)) (killVarBT top4V Q) := by
    dsimp only [H]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof0w1w2w3; split_ifs <;> simp
  have hmul : splitRegPoly Q * H = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_mul, map_zero]
    by_cases hy : MvPolynomial.eval y (splitRegPoly Q) = 0
    · rw [hy, zero_mul]
    · have hsry := (eval_splitRegPoly_ne_zero_iff Q y).mp hy
      have he := congrArg (MvPolynomial.eval (fun u : Var14 ↦ match u with
        | Sum.inl q => w₁ q - y 2
        | Sum.inr (Sum.inl p) => w₂ p - y 3
        | Sum.inr (Sum.inr _) => 0)) (hF0_zero y hsry)
      rw [map_zero, eval_eval₂] at he
      have hid : (MvPolynomial.eval (fun u : Var14 ↦ match u with
        | Sum.inl q => w₁ q - y 2 | Sum.inr (Sum.inl p) => w₂ p - y 3 | Sum.inr (Sum.inr _) => 0)).comp C =
          RingHom.id K := by ext c; simp
      rw [hid] at he; change MvPolynomial.eval _ (shiftF14 Q y) = 0 at he
      have hfn : (fun u : Var14 ↦ MvPolynomial.eval (fun u' : Var14 ↦ match u' with
            | Sum.inl q => w₁ q - y 2 | Sum.inr (Sum.inl p) => w₂ p - y 3 | Sum.inr (Sum.inr _) => 0)
            (match u with | Sum.inl q => X (Sum.inl q) | Sum.inr (Sum.inl p) => X (Sum.inr (Sum.inl p)) | Sum.inr (Sum.inr _) => 0)) =
          (fun u : Var14 ↦ match u with
            | Sum.inl q => w₁ q - y 2 | Sum.inr (Sum.inl p) => w₂ p - y 3 | Sum.inr (Sum.inr _) => 0) := by
        funext u; rcases u with q | p | q <;> simp
      rw [hfn, eval_shiftF14] at he
      have hprof : prof0w1w2w3 (y 1) (fun q ↦ y 2 + (w₁ q - y 2)) (fun p ↦ y 3 + (w₂ p - y 3)) (fun _ ↦ 0) =
          prof0w1w2w3 (y 1) w₁ w₂ (fun _ ↦ 0) := by
        funext v; unfold prof0w1w2w3; split_ifs <;> simp
      rw [hprof, ← hHev y] at he; rw [he, mul_zero]
  have hH0 : H = 0 := (mul_eq_zero.mp hmul).resolve_left hreg
  have := congrArg (MvPolynomial.eval ![0, x₀, 0, 0]) hH0
  rw [hHev, map_zero] at this; exact this

end Layer1PeelH2

/-! ## 4. Layer-1 Peel `(H3)`: `H1 + H2 ⇒ B_top(x₀, w₁, x₂, w₃) = 0` -/

section Layer1PeelH3

variable {K : Type*} [Field K]

private theorem eq_bot4V_of_weight_zero_w2 (v : Vertex 4) (h : weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem weight_insertNth_true_w2 (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by
  revert i v; decide

private def predSlot5 (j a : Fin 5) : Fin 4 :=
  if h : a.val < j.val then ⟨a.val, by omega⟩
  else if h2 : a.val = 0 then 0
  else ⟨a.val - 1, by omega⟩

/-- 8-variable lower-face variable type for `H3`: `Fin 4` (`dx`) ⊕ `Fin 4` (`dz`). -/
abbrev Var8H3 := Fin 4 ⊕ Fin 4

/-- 15-variable upper-face variable type for `H3`: `((Unit ⊕ Pair4) ⊕ Fin 4)` (`dx_i`, `up_dz`, `Z`) + `Fin 4` (`star_dy`). -/
abbrev Var11H3 := (Unit ⊕ Pair4) ⊕ Fin 4

/-- 15-variable 5-cube `(dx, dz)` type: `Fin 5 ⊕ Edge5`. -/
abbrev Var15H3 := Fin 5 ⊕ Edge5

/-- 25-variable 5-cube `(dx, dy, dz)` type: `(Fin 5 ⊕ Edge5) ⊕ Edge5`. -/
abbrev Var25H3 := Var15H3 ⊕ Edge5

/-- 3-layer power-series perturbation curve on `Q_5`: `wt 1 → X^a`, `wt 2 → X^b`, `wt 3 → X^c`. -/
def edge123Curve (a b c : ℕ) (e : Var25H3 → K) (M : Cube.InitialVertex 4) : PowerSeries K :=
  if weight M.val = 1 then PowerSeries.C (e (Sum.inl (Sum.inl (init1ToFin5 M)))) * PowerSeries.X ^ a
  else if weight M.val = 2 then PowerSeries.C (e (Sum.inr (init2ToEdge5 M))) * PowerSeries.X ^ b
  else if weight M.val = 3 then PowerSeries.C (e (Sum.inl (Sum.inr (initToEdge5 M)))) * PowerSeries.X ^ c
  else 0

theorem coeff_zero_edge123Curve {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (e : Var25H3 → K) (M : Cube.InitialVertex 4) :
    PowerSeries.coeff 0 (edge123Curve a b c e M) = 0 := by
  unfold edge123Curve
  split_ifs
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp [Nat.ne_of_lt ha]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp [Nat.ne_of_lt hb]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp [Nat.ne_of_lt hc]
  · simp

/-- `edge123Curve` at `e` with `dy = 0` (`e_dzdx` only) agrees with `edge123Curve` at `e` on all `coeff k` for `k < b`. -/
private theorem coeff_lt_edge123Curve_dy_zero {a b c : ℕ} (e : Var25H3 → K)
    (M : Cube.InitialVertex 4) {k : ℕ} (hk : k < b) :
    PowerSeries.coeff k (edge123Curve a b c e M) =
      PowerSeries.coeff k (edge123Curve a b c (Sum.elim (fun u ↦ e (Sum.inl u)) (fun _ ↦ 0)) M) := by
  unfold edge123Curve
  split_ifs with h1 h2 h3
  · rfl
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt hk)]; simp
  · rfl
  · rfl

/-- 8-variable lower-face shifted polynomial `B_top(x 0, x 1 + dx, x 2, x 3 + dz)` in `Var8H3`. -/
def shiftP8H3 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial Var8H3 K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 0)
    else if weight v = 1 then C (x 1) + X (Sum.inl (singCoord4 v))
    else if weight v = 2 then C (x 2)
    else if weight v = 3 then C (x 3) + X (Sum.inr (missCoord4 v))
    else 0) (killVarBT top4V Q)

/-- 15-variable upper-face shifted polynomial `B_top(x 1 + dx, x 2 + star_dy, x 3 + up_dz, Z)` in `Var11H3 ⊕ Fin 4`
where `Sum.inl` = `(dx₀, up_dz, Z)` and `Sum.inr` = `star_dy`. -/
def shiftF15H3 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Var11H3 ⊕ Fin 4) K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 1) + X (Sum.inl (Sum.inl (Sum.inl ())))
    else if weight v = 1 then C (x 2) + X (Sum.inr (singCoord4 v))
    else if weight v = 2 then C (x 3) + X (Sum.inl (Sum.inl (Sum.inr (vertexToPair4 v))))
    else if weight v = 3 then X (Sum.inl (Sum.inr (missCoord4 v)))
    else 0) (killVarBT top4V Q)

private theorem eval_shiftP8H3 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Var8H3 → K) :
    MvPolynomial.eval f (shiftP8H3 Q x) =
      MvPolynomial.eval (prof0w1w2w3 (x 0) (fun q ↦ x 1 + f (Sum.inl q)) (fun _ ↦ x 2) (fun q ↦ x 3 + f (Sum.inr q)))
        (killVarBT top4V Q) := by
  unfold shiftP8H3; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof0w1w2w3; split_ifs <;> simp

private theorem eval_shiftF15H3 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Var11H3 ⊕ Fin 4 → K) :
    MvPolynomial.eval f (shiftF15H3 Q x) =
      MvPolynomial.eval
        (prof0w1w2w3 (x 1 + f (Sum.inl (Sum.inl (Sum.inl ()))))
          (fun q ↦ x 2 + f (Sum.inr q))
          (fun p ↦ x 3 + f (Sum.inl (Sum.inl (Sum.inr p))))
          (fun q ↦ f (Sum.inl (Sum.inr q))))
        (killVarBT top4V Q) := by
  unfold shiftF15H3; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof0w1w2w3; split_ifs <;> simp

private theorem isMA_shiftP8H3 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftP8H3 Q x) := by
  refine isMA_eval₂_disj (isMA_killVarBT_top4V_n0 hMA) _ (fun v u ↦ ?_) (fun v₁ v₂ u hne h1 ↦ ?_)
  · by_cases h0 : weight v = 0; · simp [h0]
    by_cases h1 : weight v = 1
    · simp only [h0, h1, ↓reduceIte]; refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
      rw [degreeOf_X]; split_ifs <;> omega
    by_cases h2 : weight v = 2; · simp [h0, h1, h2]
    by_cases h3 : weight v = 3
    · simp only [h0, h1, h2, h3, ↓reduceIte]; refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
      rw [degreeOf_X]; split_ifs <;> omega
    simp [h0, h1, h2, h3]
  · cases u with
    | inl q =>
      have hv1 : v₁ = singV q := by
        by_contra hne1; apply h1; split_ifs with hw0 hw1 hw2 hw3
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inl (singCoord4 v₁) : Var8H3) ≠ Sum.inl q := fun h ↦
            hne1 (by rw [← singV_singCoord4 hw1, Sum.inl.inj h])
          simp [degreeOf_X, hne'.symm]
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · simp
      have hv2 : v₂ ≠ singV q := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inl (singCoord4 v₂) : Var8H3) ≠ Sum.inl q := fun h ↦
          hv2 (by rw [← singV_singCoord4 hw1, Sum.inl.inj h])
        simp [degreeOf_X, hne'.symm]
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · simp
    | inr q =>
      have hv1 : v₁ = lagW3 q := by
        by_contra hne1; apply h1; split_ifs with hw0 hw1 hw2 hw3
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          simp [degreeOf_X]
        · simp
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inr (missCoord4 v₁) : Var8H3) ≠ Sum.inr q := fun h ↦
            hne1 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj h])
          simp [degreeOf_X, hne'.symm]
        · simp
      have hv2 : v₂ ≠ lagW3 q := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        simp [degreeOf_X]
      · simp
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inr (missCoord4 v₂) : Var8H3) ≠ Sum.inr q := fun h ↦
          hv2 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj h])
        simp [degreeOf_X, hne'.symm]
      · simp

private theorem isMA_shiftF15H3 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftF15H3 Q x) := by
  refine isMA_eval₂_disj (isMA_killVarBT_top4V_n0 hMA) _ (fun v u ↦ ?_) (fun v₁ v₂ u hne h1 ↦ ?_)
  · by_cases h0 : weight v = 0
    · simp only [h0, ↓reduceIte]; refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
      rw [degreeOf_X]; split_ifs <;> omega
    by_cases h1 : weight v = 1
    · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
      rw [degreeOf_X]; split_ifs <;> omega
    by_cases h2 : weight v = 2
    · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
      rw [degreeOf_X]; split_ifs <;> omega
    by_cases h3 : weight v = 3
    · simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [degreeOf_X]; split_ifs <;> omega
    simp [h0, h1, h2, h3]
  · rcases u with ((⟨⟩ | p) | q) | q
    · have hv1 : v₁ = bot4V := by
        by_contra hne1; apply h1; split_ifs with hw0 hw1 hw2 hw3
        · exact absurd (eq_bot4V_of_weight_zero_w2 v₁ hw0) hne1
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · simp [degreeOf_X]
        · simp
      have hv2 : v₂ ≠ bot4V := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · exact absurd (eq_bot4V_of_weight_zero_w2 v₂ hw0) hv2
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · simp [degreeOf_X]
      · simp
    · have hv1 : v₁ = pair4ToVertex p := by
        by_contra hne1; apply h1; split_ifs with hw0 hw1 hw2 hw3
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inl (Sum.inl (Sum.inr (vertexToPair4 v₁))) : Var11H3 ⊕ Fin 4) ≠ Sum.inl (Sum.inl (Sum.inr p)) := fun h ↦
            hne1 (by rw [← pair4ToVertex_vertexToPair4 hw2, Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))])
          simp [degreeOf_X, hne'.symm]
        · simp [degreeOf_X]
        · simp
      have hv2 : v₂ ≠ pair4ToVertex p := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inl (Sum.inl (Sum.inr (vertexToPair4 v₂))) : Var11H3 ⊕ Fin 4) ≠ Sum.inl (Sum.inl (Sum.inr p)) := fun h ↦
          hv2 (by rw [← pair4ToVertex_vertexToPair4 hw2, Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))])
        simp [degreeOf_X, hne'.symm]
      · simp [degreeOf_X]
      · simp
    · have hv1 : v₁ = lagW3 q := by
        by_contra hne1; apply h1; split_ifs with hw0 hw1 hw2 hw3
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · have hne' : (Sum.inl (Sum.inr (missCoord4 v₁)) : Var11H3 ⊕ Fin 4) ≠ Sum.inl (Sum.inr q) := fun h ↦
            hne1 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj (Sum.inl.inj h)])
          simp [degreeOf_X, hne'.symm]
        · simp
      have hv2 : v₂ ≠ lagW3 q := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · have hne' : (Sum.inl (Sum.inr (missCoord4 v₂)) : Var11H3 ⊕ Fin 4) ≠ Sum.inl (Sum.inr q) := fun h ↦
          hv2 (by rw [← lagW3_missCoord4 hw3, Sum.inr.inj (Sum.inl.inj h)])
        simp [degreeOf_X, hne'.symm]
      · simp
    · have hv1 : v₁ = singV q := by
        by_contra hne1; apply h1; split_ifs with hw0 hw1 hw2 hw3
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
          have hne' : (Sum.inr (singCoord4 v₁) : Var11H3 ⊕ Fin 4) ≠ Sum.inr q := fun h ↦
            hne1 (by rw [← singV_singCoord4 hw1, Sum.inr.inj h])
          simp [degreeOf_X, hne'.symm]
        · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
        · simp [degreeOf_X]
        · simp
      have hv2 : v₂ ≠ singV q := fun h ↦ hne (hv1.trans h.symm)
      split_ifs with hw0 hw1 hw2 hw3
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_))
        have hne' : (Sum.inr (singCoord4 v₂) : Var11H3 ⊕ Fin 4) ≠ Sum.inr q := fun h ↦
          hv2 (by rw [← singV_singCoord4 hw1, Sum.inr.inj h])
        simp [degreeOf_X, hne'.symm]
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (by simp) (by simp [degreeOf_X])))
      · simp [degreeOf_X]
      · simp

/-- Lower-face `H3` polynomial `z_j = P₀(lower_dx(j), lower_dz(j))` in `MvPolynomial Var15H3 K`. -/
private def zPolyH3 (P₀ : MvPolynomial Var8H3 K) (j : Fin 5) : MvPolynomial Var15H3 K :=
  eval₂ C (fun u : Var8H3 ↦ match u with
    | Sum.inl q => X (Sum.inl (j.succAbove q))
    | Sum.inr q => X (Sum.inr (starEdge5 j q))) P₀

/-- Face `i` bijection decomposing `Var15H3 = Fin 5 ⊕ Edge5` into
`τ = Unit ⊕ Pair4` (`dx_i`, `up_dz(i)`) and `σ = Fin 4 ⊕ Fin 4` (`dx_{i.succAbove q}`, `dz_{i, i.succAbove q}`). -/
private def faceSplitH3 (i : Fin 5) : (Unit ⊕ Pair4) ⊕ (Fin 4 ⊕ Fin 4) → Var15H3
  | Sum.inl (Sum.inl ()) => Sum.inl i
  | Sum.inl (Sum.inr p) => Sum.inr (upEdge5 i p)
  | Sum.inr (Sum.inl q) => Sum.inl (i.succAbove q)
  | Sum.inr (Sum.inr q) => Sum.inr (starEdge5 i q)

private theorem faceSplitH3_bijective (i : Fin 5) : Function.Bijective (faceSplitH3 i) := by
  have hinj : Function.Injective (faceSplitH3 i) := by revert i; decide
  have hsurj : Function.Surjective (faceSplitH3 i) := by revert i; decide
  exact ⟨hinj, hsurj⟩

/-- **4×4 Triangular `dz`-Jacobian Independence for `H3`:**
if `P₀ ∈ K[Var8H3]` is nonzero multiaffine with `r₀ ≥ 1` (`∃ q, pderiv (inr q) P₀ ≠ 0`) and
`P₀(const c, dz) = 0` for all `c, dz`, and `G ∈ K[Var11H3]` vanishes when evaluated on ALL 5 faces
`i : Fin 5` via `(dx_i, up_dz(i), zPolyH3 P₀ (i.succAbove q))`, then **`G = 0`**! -/
private theorem eq_zero_of_eval_H3_all_faces [CharZero K]
    {P₀ : MvPolynomial Var8H3 K} (hP₀_ne : P₀ ≠ 0) (hP₀_MA : IsMA P₀)
    (hP₀_rpos : ∃ q : Fin 4, pderiv (Sum.inr q) P₀ ≠ 0)
    (hP₀_c1 : ∀ (c : K) (dz : Fin 4 → K),
      MvPolynomial.eval (fun u : Var8H3 ↦ match u with | Sum.inl _ => c | Sum.inr q => dz q) P₀ = 0)
    (G : MvPolynomial Var11H3 K)
    (hG : ∀ i : Fin 5,
      eval₂ C (fun u : Var11H3 ↦ match u with
        | Sum.inl (Sum.inl ()) => X (Sum.inl i)
        | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 i p))
        | Sum.inr q => zPolyH3 P₀ (i.succAbove q)) G = 0) :
    G = 0 := by
  classical
  -- Helper: given a face `i` and 4 private variables `v : Fin 4 → Fin 4 ⊕ Fin 4`, pull back via `faceSplitH3 i`
  -- and invoke `eq_zero_of_eval₂_eq_zero_of_jacobian_det_ne_zero`!
  have hkill_at (i : Fin 5) (v : Fin 4 → Fin 4 ⊕ Fin 4)
      (hdet : (Matrix.of fun k q : Fin 4 ↦
        pderiv (faceSplitH3 i (Sum.inr (v k))) (zPolyH3 P₀ (i.succAbove q))).det ≠ 0) :
      G = 0 := by
    let e := Equiv.ofBijective (faceSplitH3 i) (faceSplitH3_bijective i)
    let z' : Fin 4 → MvPolynomial ((Unit ⊕ Pair4) ⊕ (Fin 4 ⊕ Fin 4)) K :=
      fun q ↦ rename e.symm (zPolyH3 P₀ (i.succAbove q))
    have hG' : eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z') G = 0 := by
      have hren := congrArg (rename e.symm) (hG i)
      rw [map_zero] at hren
      have hcomp : ∀ H : MvPolynomial Var11H3 K,
          rename e.symm (eval₂ C (fun u : Var11H3 ↦ match u with
            | Sum.inl (Sum.inl ()) => X (Sum.inl i)
            | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 i p))
            | Sum.inr q => zPolyH3 P₀ (i.succAbove q)) H) =
          eval₂ C (Sum.elim (fun t ↦ X (Sum.inl t)) z') H := by
        intro H; induction H using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p u hp =>
          simp only [eval₂_mul, eval₂_X, map_mul, hp]
          rcases u with (⟨⟩ | pr) | q
          · have h1 : e.symm (Sum.inl i) = Sum.inl (Sum.inl ()) :=
              e.symm_apply_eq.mpr rfl
            simp [h1]
          · have h1 : e.symm (Sum.inr (upEdge5 i pr)) = Sum.inl (Sum.inr pr) :=
              e.symm_apply_eq.mpr rfl
            simp [h1]
          · rfl
      rw [hcomp G] at hren; exact hren
    have hpd_ren (k q : Fin 4) :
        pderiv (Sum.inr (v k)) (z' q) =
          rename e.symm (pderiv (faceSplitH3 i (Sum.inr (v k))) (zPolyH3 P₀ (i.succAbove q))) := by
      dsimp only [z']
      have hgen : ∀ R : MvPolynomial Var15H3 K,
          pderiv (Sum.inr (v k)) (rename e.symm R) = rename e.symm (pderiv (e (Sum.inr (v k))) R) := by
        intro R; induction R using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p w hp =>
          simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, hp]
          have hiff : e.symm w = Sum.inr (v k) ↔ w = e (Sum.inr (v k)) := e.symm_apply_eq
          by_cases hw : w = e (Sum.inr (v k))
          · subst hw; simp [e.symm_apply_apply]
          · have hw' : e.symm w ≠ Sum.inr (v k) := fun h ↦ hw (hiff.mp h)
            simp [Pi.single_apply, hw, hw']
      exact hgen _
    have hdet' : (Matrix.of fun k q : Fin 4 ↦ pderiv (Sum.inr (v k)) (z' q)).det ≠ 0 := by
      have hM : (Matrix.of fun k q : Fin 4 ↦ pderiv (Sum.inr (v k)) (z' q)) =
          RingHom.mapMatrix (rename e.symm).toRingHom
            (Matrix.of fun k q : Fin 4 ↦ pderiv (faceSplitH3 i (Sum.inr (v k))) (zPolyH3 P₀ (i.succAbove q))) := by
        ext k q; simp [hpd_ren]
      rw [hM, ← RingHom.map_det]
      intro h0
      exact hdet ((MvPolynomial.rename_injective e.symm e.symm.injective) (by rw [map_zero]; exact h0))
    exact eq_zero_of_eval₂_eq_zero_of_jacobian_det_ne_zero hdet' G hG'
  -- Helper: `pderiv` of `zPolyH3 P₀ j` w.r.t. `Sum.inl a` (`dx_a`) or `Sum.inr ed` (`dz_ed`)!
  have hpd_z_dx (j : Fin 5) (a : Fin 5) :
      pderiv (Sum.inl a : Var15H3) (zPolyH3 P₀ j) =
        if h : a = j then 0
        else zPolyH3 (pderiv (Sum.inl (predSlot5 j a)) P₀) j := by
    unfold zPolyH3; rw [pderiv_eval₂_C_n0]
    by_cases haj : a = j
    · subst haj; rw [dif_pos rfl]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      cases u with
      | inl r =>
        have hne : (Sum.inl (a.succAbove r) : Var15H3) ≠ Sum.inl a :=
          fun h ↦ Fin.succAbove_ne a r (Sum.inl.inj h)
        simp [pderiv_X, Pi.single_apply, hne]
      | inr r => simp [pderiv_X, Pi.single_apply]
    · rw [dif_neg haj]
      let r₀ : Fin 4 := predSlot5 j a
      have hr₀ : j.succAbove r₀ = a := by
        revert j a haj; decide
      rw [Finset.sum_eq_single (Sum.inl r₀)]
      · simp [hr₀, pderiv_X]; rfl
      · intro u _ hur
        cases u with
        | inl r =>
          have hne : (Sum.inl (j.succAbove r) : Var15H3) ≠ Sum.inl a := fun h ↦
            hur (congrArg Sum.inl (j.succAbove_right_injective ((Sum.inl.inj h).trans hr₀.symm)))
          simp [pderiv_X, Pi.single_apply, hne]
        | inr r => simp [pderiv_X, Pi.single_apply]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hpd_z_dz (j : Fin 5) (ed : Edge5) :
      pderiv (Sum.inr ed : Var15H3) (zPolyH3 P₀ j) =
        ∑ r : Fin 4, if starEdge5 j r = ed then zPolyH3 (pderiv (Sum.inr r) P₀) j else 0 := by
    unfold zPolyH3; rw [pderiv_eval₂_C_n0, Fintype.sum_sum_type]
    have hL : (∑ r : Fin 4, eval₂ C (fun u : Var8H3 ↦ match u with
        | Sum.inl q => (X (Sum.inl (j.succAbove q)) : MvPolynomial Var15H3 K)
        | Sum.inr q => X (Sum.inr (starEdge5 j q))) (pderiv (Sum.inl r) P₀) *
        pderiv (Sum.inr ed) (X (Sum.inl (j.succAbove r)))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [pderiv_X, Pi.single_apply]
    rw [hL, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hst : starEdge5 j r = ed
    · subst hst; simp [pderiv_X]
    · have hne : (Sum.inr (starEdge5 j r) : Var15H3) ≠ Sum.inr ed := fun h ↦ hst (Sum.inr.inj h)
      simp [pderiv_X, Pi.single_apply, hne, hst]
  have hz_ne (R : MvPolynomial Var8H3 K) (hR : R ≠ 0) (j : Fin 5) : zPolyH3 R j ≠ 0 := by
    let emb : Var8H3 → Var15H3 := fun u ↦ match u with
      | Sum.inl q => Sum.inl (j.succAbove q)
      | Sum.inr q => Sum.inr (starEdge5 j q)
    have hstar_inj : Function.Injective (starEdge5 j) :=
      (by decide : ∀ j' : Fin 5, Function.Injective (starEdge5 j')) j
    have hemb : Function.Injective emb := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (j.succAbove_right_injective (Sum.inl.inj h))
      · cases h
      · cases h
      · exact congrArg Sum.inr (hstar_inj (Sum.inr.inj h))
    have hren : ∀ S : MvPolynomial Var8H3 K, zPolyH3 S j = rename emb S := by
      intro S; induction S using MvPolynomial.induction_on with
      | C c => simp [zPolyH3]
      | add p q hp hq => simp only [zPolyH3, eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p u hp =>
        simp only [zPolyH3, eval₂_mul, eval₂_X, map_mul, rename_X] at hp ⊢
        rw [hp]; cases u <;> rfl
    rw [hren R]; intro h0; exact hR ((MvPolynomial.rename_injective emb hemb) (by rw [map_zero]; exact h0))
  -- Now split on the 4 possible `q : Fin 4` with `pderiv (inr q) P₀ ≠ 0`!
  by_cases hq0 : pderiv (Sum.inr 0) P₀ ≠ 0
  · -- Case `q = 0`: face `i = 0`, diagonal `dz_{0, 1..4}`!
    refine hkill_at 0 (fun k ↦ Sum.inr k) ?_
    have hdiag : ∀ k q : Fin 4,
        pderiv (faceSplitH3 0 (Sum.inr (Sum.inr k))) (zPolyH3 P₀ ((0 : Fin 5).succAbove q)) =
          if k = q then zPolyH3 (pderiv (Sum.inr 0) P₀) ((0 : Fin 5).succAbove q) else 0 := by
      intro k q
      change pderiv (Sum.inr (starEdge5 0 k) : Var15H3) (zPolyH3 P₀ ((0 : Fin 5).succAbove q)) = _
      rw [hpd_z_dz]
      by_cases hkq : k = q
      · subst hkq; rw [if_pos rfl, Finset.sum_eq_single (0 : Fin 4)]
        · have hst : starEdge5 ((0 : Fin 5).succAbove k) 0 = starEdge5 0 k := by revert k; decide
          rw [if_pos hst]
        · intro r _ hr0
          have hst : starEdge5 ((0 : Fin 5).succAbove k) r ≠ starEdge5 0 k := by revert k r hr0; decide
          rw [if_neg hst]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hkq]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hst : starEdge5 ((0 : Fin 5).succAbove q) r ≠ starEdge5 0 k := by revert k q r hkq; decide
        rw [if_neg hst]
    have hM : (Matrix.of fun k q : Fin 4 ↦ pderiv (faceSplitH3 0 (Sum.inr (Sum.inr k))) (zPolyH3 P₀ ((0 : Fin 5).succAbove q))) =
        Matrix.diagonal (fun q : Fin 4 ↦ zPolyH3 (pderiv (Sum.inr 0) P₀) ((0 : Fin 5).succAbove q)) := by
      ext k q; rw [Matrix.of_apply, Matrix.diagonal_apply, hdiag]
      by_cases hkq : k = q <;> simp [hkq]
    rw [hM, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ hz_ne _ hq0 _
  · push Not at hq0
    by_cases hq3 : pderiv (Sum.inr 3) P₀ ≠ 0
    · -- Case `q = 3`: face `i = 4`, diagonal `dz_{0..3, 4}`!
      refine hkill_at 4 (fun k ↦ Sum.inr k) ?_
      have hdiag : ∀ k q : Fin 4,
          pderiv (faceSplitH3 4 (Sum.inr (Sum.inr k))) (zPolyH3 P₀ ((4 : Fin 5).succAbove q)) =
            if k = q then zPolyH3 (pderiv (Sum.inr 3) P₀) ((4 : Fin 5).succAbove q) else 0 := by
        intro k q
        change pderiv (Sum.inr (starEdge5 4 k) : Var15H3) (zPolyH3 P₀ ((4 : Fin 5).succAbove q)) = _
        rw [hpd_z_dz]
        by_cases hkq : k = q
        · subst hkq; rw [if_pos rfl, Finset.sum_eq_single (3 : Fin 4)]
          · have hst : starEdge5 ((4 : Fin 5).succAbove k) 3 = starEdge5 4 k := by revert k; decide
            rw [if_pos hst]
          · intro r _ hr3
            have hst : starEdge5 ((4 : Fin 5).succAbove k) r ≠ starEdge5 4 k := by revert k r hr3; decide
            rw [if_neg hst]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hkq]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hst : starEdge5 ((4 : Fin 5).succAbove q) r ≠ starEdge5 4 k := by revert k q r hkq; decide
          rw [if_neg hst]
      have hM : (Matrix.of fun k q : Fin 4 ↦ pderiv (faceSplitH3 4 (Sum.inr (Sum.inr k))) (zPolyH3 P₀ ((4 : Fin 5).succAbove q))) =
          Matrix.diagonal (fun q : Fin 4 ↦ zPolyH3 (pderiv (Sum.inr 3) P₀) ((4 : Fin 5).succAbove q)) := by
        ext k q; rw [Matrix.of_apply, Matrix.diagonal_apply, hdiag]
        by_cases hkq : k = q <;> simp [hkq]
      rw [hM, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ hz_ne _ hq3 _
    · push Not at hq3
      -- Now `pderiv (inr 1) P₀ ≠ 0 ∨ pderiv (inr 2) P₀ ≠ 0`!
      have hq12 : pderiv (Sum.inr 1) P₀ ≠ 0 ∨ pderiv (Sum.inr 2) P₀ ≠ 0 := by
        obtain ⟨q, hq⟩ := hP₀_rpos
        fin_cases q
        · exact absurd hq0 hq
        · exact Or.inl hq
        · exact Or.inr hq
        · exact absurd hq3 hq
      rcases hq12 with hq1 | hq2
      · -- Case `q = 1`: face `i = 1`, `v = ![Sum.inl r, Sum.inr 1, Sum.inr 2, Sum.inr 3]` (upper triangular!)
        -- First find `r ∈ {1, 2, 3}` (`r ≠ 0`) with `pderiv (inl r) P₀ ≠ 0` (from `P₀ ≠ 0` and `hP₀_c1`)!
        have hex_r : ∃ r : Fin 4, r ≠ 0 ∧ pderiv (Sum.inl r) P₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have hdeg0 (r : Fin 4) (hr : r ≠ 0) : P₀.degreeOf (Sum.inl r) = 0 := by
            have hsp := eq_killVarBT_add_X_mul_pderiv (hP₀_MA (Sum.inl r))
            rw [hall r hr, mul_zero, add_zero] at hsp
            rw [hsp, degreeOf_killVarBT_self]
          have hlin : P₀ = killVarBT (Sum.inl 0) P₀ + X (Sum.inl 0) * pderiv (Sum.inl 0) P₀ :=
            eq_killVarBT_add_X_mul_pderiv (hP₀_MA (Sum.inl 0))
          have hno_dx (R : MvPolynomial Var8H3 K) (hR0 : ∀ r : Fin 4, R.degreeOf (Sum.inl r) = 0)
              (f₁ f₂ : Var8H3 → K) (hdz : ∀ q, f₁ (Sum.inr q) = f₂ (Sum.inr q)) :
              MvPolynomial.eval f₁ R = MvPolynomial.eval f₂ R := by
            conv_lhs => rw [R.as_sum]
            conv_rhs => rw [R.as_sum]
            rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
            simp only [eval_monomial]; congr 1
            refine Finsupp.prod_congr fun u hu ↦ ?_
            cases u with
            | inl r =>
              have hle := (monomial_le_degreeOf (Sum.inl r) hm).trans (hR0 r).le
              exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)
            | inr q => rw [hdz q]
          have hK0_deg (r : Fin 4) : (killVarBT (Sum.inl 0) P₀).degreeOf (Sum.inl r) = 0 := by
            by_cases hr : r = 0
            · subst hr; exact degreeOf_killVarBT_self _ _
            · exact Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le _ _ _).trans (hdeg0 r hr).le)
          have hP0_deg (r : Fin 4) : (pderiv (Sum.inl 0) P₀).degreeOf (Sum.inl r) = 0 := by
            by_cases hr : r = 0
            · subst hr; exact degreeOf_pderiv_self_eq_zero_bt (hP₀_MA (Sum.inl 0))
            · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (hdeg0 r hr).le)
          have hK0_eq : killVarBT (Sum.inl 0) P₀ = 0 := by
            refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
            have h0 := hP₀_c1 0 (fun q ↦ f (Sum.inr q))
            rw [hlin, map_add, map_mul, eval_X] at h0; simp at h0
            rw [hno_dx _ hK0_deg f (fun u ↦ match u with | Sum.inl _ => 0 | Sum.inr q => f (Sum.inr q)) (fun _ ↦ rfl)]
            exact h0
          have hP0_eq : pderiv (Sum.inl 0) P₀ = 0 := by
            refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
            have h1 := hP₀_c1 1 (fun q ↦ f (Sum.inr q))
            rw [hlin, hK0_eq, zero_add, map_mul, eval_X, one_mul] at h1
            rw [hno_dx _ hP0_deg f (fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr q => f (Sum.inr q)) (fun _ ↦ rfl)]
            exact h1
          rw [hK0_eq, hP0_eq, mul_zero, add_zero] at hlin
          exact hP₀_ne hlin
        obtain ⟨r, hr0, hr_ne⟩ := hex_r
        -- On face `i = 1`, `v = ![Sum.inl r, Sum.inr 1, Sum.inr 2, Sum.inr 3]` gives an UPPER-TRIANGULAR matrix!
        -- Wait: row `k = 0` (`dx_{1.succAbove r}`) has `dx_{r+1}` in col `0` (`z_0`) = `(∂_{dx_r} P₀)(lower_0) ≠ 0`,
        -- and rows `k = 1, 2, 3` (`dz_{1, k+1}`) are DIAGONAL (`0` in cols `q ≠ k`, and `(∂_{dz_1} P₀)(lower_{k+1}) ≠ 0` in col `k`)!
        refine hkill_at 1 ![Sum.inl r, Sum.inr 1, Sum.inr 2, Sum.inr 3] ?_
        let M : Matrix (Fin 4) (Fin 4) (MvPolynomial Var15H3 K) :=
          Matrix.of fun k q : Fin 4 ↦
            pderiv (faceSplitH3 1 (Sum.inr (![Sum.inl r, Sum.inr 1, Sum.inr 2, Sum.inr 3] k)))
              (zPolyH3 P₀ ((1 : Fin 5).succAbove q))
        have hM_rows : ∀ (k : Fin 4) (q : Fin 4), k ≠ 0 →
            M k q = if k = q then zPolyH3 (pderiv (Sum.inr 1) P₀) ((1 : Fin 5).succAbove q) else 0 := by
          intro k q hk0
          have hk_eq : (![Sum.inl r, Sum.inr 1, Sum.inr 2, Sum.inr 3] : Fin 4 → Fin 4 ⊕ Fin 4) k = Sum.inr k := by
            fin_cases k <;> simp at hk0 ⊢
          change pderiv (faceSplitH3 1 (Sum.inr ((![Sum.inl r, Sum.inr 1, Sum.inr 2, Sum.inr 3] : Fin 4 → Fin 4 ⊕ Fin 4) k)))
            (zPolyH3 P₀ ((1 : Fin 5).succAbove q)) = _
          rw [hk_eq]
          change pderiv (Sum.inr (starEdge5 1 k) : Var15H3) (zPolyH3 P₀ ((1 : Fin 5).succAbove q)) = _
          rw [hpd_z_dz]
          by_cases hkq : k = q
          · subst hkq; rw [ite_eq_left rfl, Finset.sum_eq_single (1 : Fin 4)]
            · have hst : starEdge5 ((1 : Fin 5).succAbove k) 1 = starEdge5 1 k :=
                (by decide : ∀ k' : Fin 4, k' ≠ 0 → starEdge5 ((1 : Fin 5).succAbove k') 1 = starEdge5 1 k') k hk0
              rw [ite_eq_left hst]
            · intro s _ hs1
              have hst : starEdge5 ((1 : Fin 5).succAbove k) s ≠ starEdge5 1 k :=
                (by decide : ∀ k' : Fin 4, k' ≠ 0 → ∀ s' : Fin 4, s' ≠ 1 → starEdge5 ((1 : Fin 5).succAbove k') s' ≠ starEdge5 1 k') k hk0 s hs1
              rw [ite_eq_right hst]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hkq]; refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hst : starEdge5 ((1 : Fin 5).succAbove q) s ≠ starEdge5 1 k :=
              (by decide : ∀ k' : Fin 4, k' ≠ 0 → ∀ q' s' : Fin 4, k' ≠ q' → starEdge5 ((1 : Fin 5).succAbove q') s' ≠ starEdge5 1 k') k hk0 q s hkq
            rw [ite_eq_right hst]
        have hM_upper : M.BlockTriangular id := by
          intro k q hlt
          have hlt' : q < k := hlt
          have hk0 : k ≠ 0 := by intro h0; subst h0; exact absurd hlt' (by omega)
          rw [hM_rows k q hk0, ite_eq_right (ne_of_gt hlt')]
        rw [show (Matrix.of fun k q : Fin 4 ↦
            pderiv (faceSplitH3 1 (Sum.inr (![Sum.inl r, Sum.inr 1, Sum.inr 2, Sum.inr 3] k)))
              (zPolyH3 P₀ ((1 : Fin 5).succAbove q))) = M from rfl]
        rw [Matrix.det_of_upperTriangular hM_upper]
        refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
        by_cases hk0 : k = 0
        · subst hk0
          change pderiv (Sum.inl ((1 : Fin 5).succAbove r) : Var15H3) (zPolyH3 P₀ 0) ≠ 0
          rw [hpd_z_dx]
          have hne : (1 : Fin 5).succAbove r ≠ 0 :=
            (by decide : ∀ r' : Fin 4, r' ≠ 0 → (1 : Fin 5).succAbove r' ≠ 0) r hr0
          rw [dite_eq_right hne]
          have hpr : predSlot5 (0 : Fin 5) ((1 : Fin 5).succAbove r) = r :=
            (by decide : ∀ r' : Fin 4, r' ≠ 0 → predSlot5 (0 : Fin 5) ((1 : Fin 5).succAbove r') = r') r hr0
          rw [hpr]; exact hz_ne _ hr_ne 0
        · rw [hM_rows k k hk0, ite_eq_left rfl]; exact hz_ne _ hq1 _
      · -- Case `q = 2`: mirror on face `i = 3`, `v = ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl r]` (lower triangular!)
        have hex_r : ∃ r : Fin 4, r ≠ 3 ∧ pderiv (Sum.inl r) P₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have hdeg0 (r : Fin 4) (hr : r ≠ 3) : P₀.degreeOf (Sum.inl r) = 0 := by
            have hsp := eq_killVarBT_add_X_mul_pderiv (hP₀_MA (Sum.inl r))
            rw [hall r hr, mul_zero, add_zero] at hsp
            rw [hsp, degreeOf_killVarBT_self]
          have hlin : P₀ = killVarBT (Sum.inl 3) P₀ + X (Sum.inl 3) * pderiv (Sum.inl 3) P₀ :=
            eq_killVarBT_add_X_mul_pderiv (hP₀_MA (Sum.inl 3))
          have hno_dx (R : MvPolynomial Var8H3 K) (hR0 : ∀ r : Fin 4, R.degreeOf (Sum.inl r) = 0)
              (f₁ f₂ : Var8H3 → K) (hdz : ∀ q, f₁ (Sum.inr q) = f₂ (Sum.inr q)) :
              MvPolynomial.eval f₁ R = MvPolynomial.eval f₂ R := by
            conv_lhs => rw [R.as_sum]
            conv_rhs => rw [R.as_sum]
            rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
            simp only [eval_monomial]; congr 1
            refine Finsupp.prod_congr fun u hu ↦ ?_
            cases u with
            | inl r =>
              have hle := (monomial_le_degreeOf (Sum.inl r) hm).trans (hR0 r).le
              exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hu)
            | inr q => rw [hdz q]
          have hK0_deg (r : Fin 4) : (killVarBT (Sum.inl 3) P₀).degreeOf (Sum.inl r) = 0 := by
            by_cases hr : r = 3
            · subst hr; exact degreeOf_killVarBT_self _ _
            · exact Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le _ _ _).trans (hdeg0 r hr).le)
          have hP0_deg (r : Fin 4) : (pderiv (Sum.inl 3) P₀).degreeOf (Sum.inl r) = 0 := by
            by_cases hr : r = 3
            · subst hr; exact degreeOf_pderiv_self_eq_zero_bt (hP₀_MA (Sum.inl 3))
            · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans (hdeg0 r hr).le)
          have hK0_eq : killVarBT (Sum.inl 3) P₀ = 0 := by
            refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
            have h0 := hP₀_c1 0 (fun q ↦ f (Sum.inr q))
            rw [hlin, map_add, map_mul, eval_X] at h0; simp at h0
            rw [hno_dx _ hK0_deg f (fun u ↦ match u with | Sum.inl _ => 0 | Sum.inr q => f (Sum.inr q)) (fun _ ↦ rfl)]
            exact h0
          have hP0_eq : pderiv (Sum.inl 3) P₀ = 0 := by
            refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
            have h1 := hP₀_c1 1 (fun q ↦ f (Sum.inr q))
            rw [hlin, hK0_eq, zero_add, map_mul, eval_X, one_mul] at h1
            rw [hno_dx _ hP0_deg f (fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr q => f (Sum.inr q)) (fun _ ↦ rfl)]
            exact h1
          rw [hK0_eq, hP0_eq, mul_zero, add_zero] at hlin
          exact hP₀_ne hlin
        obtain ⟨r, hr3, hr_ne⟩ := hex_r
        refine hkill_at 3 ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl r] ?_
        let M : Matrix (Fin 4) (Fin 4) (MvPolynomial Var15H3 K) :=
          Matrix.of fun k q : Fin 4 ↦
            pderiv (faceSplitH3 3 (Sum.inr (![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl r] k)))
              (zPolyH3 P₀ ((3 : Fin 5).succAbove q))
        have hM_rows : ∀ (k : Fin 4) (q : Fin 4), k ≠ 3 →
            M k q = if k = q then zPolyH3 (pderiv (Sum.inr 2) P₀) ((3 : Fin 5).succAbove q) else 0 := by
          intro k q hk3
          have hk_eq : (![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl r] : Fin 4 → Fin 4 ⊕ Fin 4) k = Sum.inr k := by
            fin_cases k <;> simp at hk3 ⊢
          change pderiv (faceSplitH3 3 (Sum.inr ((![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl r] : Fin 4 → Fin 4 ⊕ Fin 4) k)))
            (zPolyH3 P₀ ((3 : Fin 5).succAbove q)) = _
          rw [hk_eq]
          change pderiv (Sum.inr (starEdge5 3 k) : Var15H3) (zPolyH3 P₀ ((3 : Fin 5).succAbove q)) = _
          rw [hpd_z_dz]
          by_cases hkq : k = q
          · subst hkq; rw [ite_eq_left rfl, Finset.sum_eq_single (2 : Fin 4)]
            · have hst : starEdge5 ((3 : Fin 5).succAbove k) 2 = starEdge5 3 k :=
                (by decide : ∀ k' : Fin 4, k' ≠ 3 → starEdge5 ((3 : Fin 5).succAbove k') 2 = starEdge5 3 k') k hk3
              rw [ite_eq_left hst]
            · intro s _ hs2
              have hst : starEdge5 ((3 : Fin 5).succAbove k) s ≠ starEdge5 3 k :=
                (by decide : ∀ k' : Fin 4, k' ≠ 3 → ∀ s' : Fin 4, s' ≠ 2 → starEdge5 ((3 : Fin 5).succAbove k') s' ≠ starEdge5 3 k') k hk3 s hs2
              rw [ite_eq_right hst]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hkq]; refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hst : starEdge5 ((3 : Fin 5).succAbove q) s ≠ starEdge5 3 k :=
              (by decide : ∀ k' : Fin 4, k' ≠ 3 → ∀ q' s' : Fin 4, k' ≠ q' → starEdge5 ((3 : Fin 5).succAbove q') s' ≠ starEdge5 3 k') k hk3 q s hkq
            rw [ite_eq_right hst]
        have hM_lower : M.BlockTriangular OrderDual.toDual := by
          intro k q hlt
          have hlt' : k < q := hlt
          have hk3 : k ≠ 3 := by intro h3; subst h3; exact absurd hlt' (by omega)
          rw [hM_rows k q hk3, ite_eq_right (ne_of_lt hlt')]
        rw [show (Matrix.of fun k q : Fin 4 ↦
            pderiv (faceSplitH3 3 (Sum.inr (![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl r] k)))
              (zPolyH3 P₀ ((3 : Fin 5).succAbove q))) = M from rfl]
        rw [Matrix.det_of_lowerTriangular M hM_lower]
        refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
        by_cases hk3 : k = 3
        · subst hk3
          change pderiv (Sum.inl ((3 : Fin 5).succAbove r) : Var15H3) (zPolyH3 P₀ 4) ≠ 0
          rw [hpd_z_dx]
          have hne : (3 : Fin 5).succAbove r ≠ 4 :=
            (by decide : ∀ r' : Fin 4, r' ≠ 3 → (3 : Fin 5).succAbove r' ≠ 4) r hr3
          rw [dite_eq_right hne]
          have hpr : predSlot5 (4 : Fin 5) ((3 : Fin 5).succAbove r) = r :=
            (by decide : ∀ r' : Fin 4, r' ≠ 3 → predSlot5 (4 : Fin 5) ((3 : Fin 5).succAbove r') = r') r hr3
          rw [hpr]; exact hz_ne _ hr_ne 4
        · rw [hM_rows k k hk3, ite_eq_left rfl]; exact hz_ne _ hq2 _

set_option maxHeartbeats 1600000 in
/-- **Layer-1 Peel `(H3)` (`H1 + H2 ⇒ B_top(x₀, w₁, x₂, w₃) = 0`, works for ALL `Q`,
WITHOUT needing `A(x₁, x₂, 0, 0) ≠ 0`!):** -/
theorem layer1_peel_H3 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hIrr : Irreducible Q) (hFS : FullSupport Q)
    (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hH1 : ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ w₃) (killVarBT top4V Q) = 0)
    (hH2 : ∀ (x₀ : K) (w₁ : Fin 4 → K) (w₂ : Pair4 → K),
      MvPolynomial.eval (prof0w1w2w3 x₀ w₁ w₂ (fun _ ↦ 0)) (killVarBT top4V Q) = 0) :
    ∀ (x₀ : K) (w₁ : Fin 4 → K) (x₂ : K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof0w1w2w3 x₀ w₁ (fun _ ↦ x₂) w₃) (killVarBT top4V Q) = 0 := by
  classical
  by_contra hnot; push Not at hnot
  obtain ⟨a₀, w₁₀, a₂, w₃₀, hne0⟩ := hnot
  -- Step 1: Extract the lowest `t`-order `mA ≤ 6` of `A(y 1, y 2, t, 0)`!
  let A_t : MvPolynomial (Fin 3) K :=
    eval₂ C (fun i : Fin 4 ↦ match i with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0) (allDegA Q)
  have hA_t_ev (y : Fin 3 → K) : MvPolynomial.eval y A_t = MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) := by
    dsimp only [A_t]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (allDegA Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegA Q)) (funext fun q ↦ ?_)
    fin_cases q <;> simp
  have hA_t_ne : A_t ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![z 1, z 2, z 3]) h0
    rw [hA_t_ev, map_zero] at he
    have hs4 : ![(![z 1, z 2, z 3] : Fin 3 → K) 0, (![z 1, z 2, z 3] : Fin 3 → K) 1,
        (![z 1, z 2, z 3] : Fin 3 → K) 2, 0] = shift4Val Q z := by
      funext q; fin_cases q <;> simp [shift4Val, hx4]
    rw [hs4] at he; exact hsrz.2.2.2 he
  -- Also note `A_t.degreeOf 2 ≤ 6` (since `allDegA Q` comes from `pderiv top4V Q`, multiaffine on 6 wt-2 vertices)!
  have hA_t_deg2 : A_t.degreeOf 2 ≤ 6 := by
    -- Express `A_t` directly via `pderiv top4V Q` on `prof0123 (X 0) (X 1) (X 2) 0`!
    have hA_eq : A_t = eval₂ C (fun v : Vertex 4 ↦
        if weight v = 0 then X 0
        else if weight v = 1 then X 1
        else if weight v = 2 then X 2
        else 0) (pderiv top4V Q) := by
      refine MvPolynomial.funext fun y ↦ ?_
      rw [hA_t_ev, eval_eval₂]
      have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
      rw [hid]; change MvPolynomial.eval _ (allDegA Q) = MvPolynomial.eval _ (pderiv top4V Q)
      rw [← eval_pderiv_top4V_splitProfX hMA]
      refine congrArg (fun g ↦ MvPolynomial.eval g (pderiv top4V Q)) (funext fun v ↦ ?_)
      have hx4 : x4Val Q ![y 0, y 1, y 2, 0] = 0 := by unfold x4Val; simp [hβ]
      have hsp := congrFun (splitProfX_eq_weightFin5 Q ![y 0, y 1, y 2, 0]) v
      rw [hsp]; have hle := Cube.CountingCompletion.weight_le v
      have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
      rcases hc4 with h | h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 1 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 2 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 3 := Fin.ext h; simp [h, hw]
      · have hw : weightFin5 v = 4 := Fin.ext h; simp [h, hw, hx4]
    rw [hA_eq, degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hmne := mem_support_iff.mp hm
    rw [(pderiv top4V Q).as_sum, eval₂_sum, coeff_sum] at hmne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
    refine (monomial_le_degreeOf (2 : Fin 3) (mem_support_iff.mpr hcs)).trans ?_
    rw [eval₂_monomial]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hdeg_X_pow (q : Fin 3) (n : ℕ) :
        ((X q : MvPolynomial (Fin 3) K) ^ n).degreeOf 2 ≤ if q = 2 then n else 0 := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]; refine (degreeOf_mul_le _ _ _).trans ?_
        have h1 : (X q : MvPolynomial (Fin 3) K).degreeOf 2 ≤ if q = 2 then 1 else 0 := by
          by_cases hq : q = 2
          · subst hq; simp [degreeOf_X]
          · simp [degreeOf_X, hq, Ne.symm hq]
        have h2 := add_le_add ih h1
        split_ifs at h2 ⊢ <;> omega
    have hsum_le : ∀ t : Finset (Vertex 4),
        (∏ v ∈ t, (if weight v = 0 then (X 0 : MvPolynomial (Fin 3) K)
          else if weight v = 1 then X 1
          else if weight v = 2 then X 2
          else 0) ^ s v).degreeOf 2 ≤ ∑ v ∈ t, if weight v = 2 then s v else 0 := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le _ _ _).trans (add_le_add ?_ ih)
        by_cases h0 : weight a = 0
        · simp only [h0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide]
          exact (hdeg_X_pow 0 (s a)).trans (by simp)
        by_cases h1 : weight a = 1
        · simp only [h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
          exact (hdeg_X_pow 1 (s a)).trans (by simp)
        by_cases h2 : weight a = 2
        · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          exact (hdeg_X_pow 2 (s a)).trans (by simp)
        · simp only [h0, h1, h2, ↓reduceIte]; cases s a <;> simp
    refine (hsum_le s.support).trans ?_
    have hsMA : ∀ v, s v ≤ 1 := fun v ↦
      (monomial_le_degreeOf v hs).trans (pderiv_degreeOf_le_bt top4V v Q |>.trans (hMA v))
    calc ∑ v ∈ s.support, (if weight v = 2 then s v else 0)
        ≤ ∑ v ∈ s.support, (if weight v = 2 then (1 : ℕ) else 0) :=
          Finset.sum_le_sum fun v _ ↦ by split_ifs <;> [exact hsMA v; exact le_rfl]
      _ ≤ ∑ v : Vertex 4, (if weight v = 2 then (1 : ℕ) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 6 := by decide
  have hex_mA : ∃ d : ℕ, ∃ m ∈ A_t.support, m 2 = d := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hA_t_ne
    exact ⟨m 2, m, hm, rfl⟩
  let mA : ℕ := Nat.find hex_mA
  have hmA_spec := Nat.find_spec hex_mA
  have hmA_le6 : mA ≤ 6 := by
    obtain ⟨m, hm, hmeq⟩ := hmA_spec
    dsimp only [mA]; rw [← hmeq]; exact (monomial_le_degreeOf (2 : Fin 3) hm).trans hA_t_deg2
  -- Polynomial `pA_lead(y 1, y 2)` = coefficient of `(X 2)^mA` in `A_t(y 1, y 2, X 2)` (nonzero!).
  let pA_lead : MvPolynomial (Fin 3) K :=
    ∑ m ∈ A_t.support.filter (fun m ↦ m 2 = mA),
      monomial (Finsupp.single 1 (m 0) + Finsupp.single 2 (m 1)) (A_t.coeff m)
  have hpA_lead_ne : pA_lead ≠ 0 := by
    obtain ⟨m₀, hm₀, hm₀2⟩ := hmA_spec
    intro h0
    let k₀ : Fin 3 →₀ ℕ := Finsupp.single 1 (m₀ 0) + Finsupp.single 2 (m₀ 1)
    have hc0 := congrArg (fun R : MvPolynomial (Fin 3) K ↦ R.coeff k₀) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_sum] at hc0
    rw [Finset.sum_eq_single m₀] at hc0
    · rw [coeff_monomial, ite_eq_left rfl] at hc0; exact mem_support_iff.mp hm₀ hc0
    · intro s hs hsm
      rw [coeff_monomial, ite_eq_right]
      intro heq; apply hsm
      have hs2 : s 2 = mA := (Finset.mem_filter.mp hs).2
      ext q; fin_cases q
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq; simpa [k₀] using this
      · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq; simpa [k₀] using this
      · exact hs2.trans hm₀2.symm
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm₀, hm₀2⟩) h
  -- Construct the 4-factor nonzero locus polynomial `R3 : MvPolynomial (Fin 3) K`!
  let pα3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun q : Fin 3 ↦ match q with | 0 => X 1 | 1 => X 2 | 2 => 0) (allDegAlpha Q)
  let pAb3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun q : Fin 4 ↦ match q with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0) (allDegA Q)
  let HP3 : MvPolynomial (Fin 3) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then C (w₁₀ (singCoord4 v))
      else if weight v = 2 then X 2
      else if weight v = 3 then C (w₃₀ (missCoord4 v))
      else 0) (killVarBT top4V Q)
  have h_eval_pα3 (y : Fin 3 → K) : MvPolynomial.eval y pα3 =
      MvPolynomial.eval (midTriple ![y 0, y 1, y 2, 0]) (allDegAlpha Q) := by
    dsimp only [pα3]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (allDegAlpha Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegAlpha Q)) (funext fun q ↦ ?_)
    fin_cases q <;> simp [midTriple]
  have h_eval_pAb3 (y : Fin 3 → K) : MvPolynomial.eval y pAb3 =
      MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) := by
    dsimp only [pAb3]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (allDegA Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegA Q)) (funext fun q ↦ ?_)
    fin_cases q <;> simp
  have h_eval_HP3 (y : Fin 3 → K) : MvPolynomial.eval y HP3 =
      MvPolynomial.eval (prof0w1w2w3 (y 0) w₁₀ (fun _ ↦ y 2) w₃₀) (killVarBT top4V Q) := by
    dsimp only [HP3]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof0w1w2w3; split_ifs <;> simp
  have hα_ne : pα3 ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![0, z 2, z 3]) h0
    rw [h_eval_pα3, map_zero] at he
    have hmt : midTriple ![(![0, z 2, z 3] : Fin 3 → K) 0, (![0, z 2, z 3] : Fin 3 → K) 1,
        (![0, z 2, z 3] : Fin 3 → K) 2, 0] = midTriple (shift4Val Q z) := by
      funext q; fin_cases q <;> simp [midTriple, shift4Val, hx4]
    rw [hmt] at he; exact hsrz.2.1 he
  have hAb_ne : pAb3 ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![z 1, z 2, z 3]) h0
    rw [h_eval_pAb3, map_zero] at he
    have hs4 : ![(![z 1, z 2, z 3] : Fin 3 → K) 0, (![z 1, z 2, z 3] : Fin 3 → K) 1,
        (![z 1, z 2, z 3] : Fin 3 → K) 2, 0] = shift4Val Q z := by
      funext q; fin_cases q <;> simp [shift4Val, hx4]
    rw [hs4] at he; exact hsrz.2.2.2 he
  have hHP3_ne : HP3 ≠ 0 := by
    intro h0; have := congrArg (MvPolynomial.eval ![a₀, 0, a₂]) h0
    rw [h_eval_HP3, map_zero] at this; exact hne0 this
  set R3 : MvPolynomial (Fin 3) K := pα3 * pAb3 * pA_lead * HP3
  have hR3_ne : R3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hα_ne hAb_ne) hpA_lead_ne) hHP3_ne
  -- Core step: at ANY `y : Fin 3 → K` where `eval y R3 ≠ 0`, show `shiftF15H3 Q ![y 0, y 1, y 2, 0] = 0`!
  have hF15_zero (y : Fin 3 → K) (hy : MvPolynomial.eval y R3 ≠ 0) :
      shiftF15H3 Q ![y 0, y 1, y 2, 0] = 0 := by
    dsimp only [R3] at hy; simp only [map_mul] at hy
    let x : Fin 4 → K := ![y 0, y 1, y 2, 0]
    have hαx : MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
      rw [← h_eval_pα3 y]; exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have hAx : MvPolynomial.eval x (allDegA Q) ≠ 0 := by
      rw [← h_eval_pAb3 y]; exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have hAleady : MvPolynomial.eval y pA_lead ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have hHPy : MvPolynomial.eval (prof0w1w2w3 (y 0) w₁₀ (fun _ ↦ y 2) w₃₀) (killVarBT top4V Q) ≠ 0 := by
      rw [← h_eval_HP3 y]; exact right_ne_zero_of_mul hy
    have hP8_ne : shiftP8H3 Q x ≠ 0 := by
      intro h0
      have he := congrArg (MvPolynomial.eval (fun u : Var8H3 ↦ match u with
        | Sum.inl q => w₁₀ q - y 1 | Sum.inr q => w₃₀ q)) h0
      rw [map_zero, eval_shiftP8H3] at he
      have hprof : prof0w1w2w3 (x 0) (fun q ↦ x 1 + (w₁₀ q - y 1)) (fun _ ↦ x 2) (fun q ↦ x 3 + w₃₀ q) =
          prof0w1w2w3 (y 0) w₁₀ (fun _ ↦ y 2) w₃₀ := by
        funext v; unfold prof0w1w2w3; split_ifs <;> simp [x]
      rw [hprof] at he; exact hHPy he
    have hP8_MA : IsMA (shiftP8H3 Q x) := isMA_shiftP8H3 hMA x
    -- Every monomial of `shiftP8H3 Q x` has `dx`-deg ≥ 1 (by `hH1`) and `dz`-deg ≥ 1 (by `hH2`), so total deg `∈ [2, 8]`!
    have hP8_c1 (c : K) (dz : Fin 4 → K) :
        MvPolynomial.eval (fun u : Var8H3 ↦ match u with | Sum.inl _ => c | Sum.inr q => dz q) (shiftP8H3 Q x) = 0 := by
      rw [eval_shiftP8H3]
      change MvPolynomial.eval (prof0w1w2w3 (x 0) (fun _ ↦ x 1 + c) (fun _ ↦ x 2) (fun q ↦ x 3 + dz q)) (killVarBT top4V Q) = 0
      rw [prof0w1w2w3_const_w1]; exact hH1 _ _ _ _
    have hP8_dz0 (dx : Fin 4 → K) :
        MvPolynomial.eval (fun u : Var8H3 ↦ match u with | Sum.inl q => dx q | Sum.inr _ => 0) (shiftP8H3 Q x) = 0 := by
      rw [eval_shiftP8H3]; simpa [x] using hH2 (y 0) (fun q ↦ y 1 + dx q) (fun _ ↦ y 2)
    have hP8_rpos (m : Var8H3 →₀ ℕ) (hm : m ∈ (shiftP8H3 Q x).support) : 1 ≤ ∑ q : Fin 4, m (Sum.inr q) := by
      by_contra hlt
      have h0q (q : Fin 4) : m (Sum.inr q) = 0 := by
        have hsum0 : ∑ r : Fin 4, m (Sum.inr r) = 0 := by omega
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hsum0.le)
      let R : MvPolynomial (Fin 4) K :=
        eval₂ C (fun u : Var8H3 ↦ match u with | Sum.inl q => X q | Sum.inr _ => 0) (shiftP8H3 Q x)
      have hR0 : R = 0 := by
        refine MvPolynomial.funext fun dx ↦ ?_; rw [map_zero]; dsimp only [R]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval dx).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval _ (shiftP8H3 Q x) = 0
        have hfn : (fun u : Var8H3 ↦ MvPolynomial.eval dx (match u with | Sum.inl q => X q | Sum.inr _ => 0)) =
            (fun u : Var8H3 ↦ match u with | Sum.inl q => dx q | Sum.inr _ => 0) := by
          funext u; cases u <;> simp
        rw [hfn]; exact hP8_dz0 dx
      let mX : Fin 4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
      have hm_eq : Finsupp.mapDomain Sum.inl mX = m := by
        ext u; cases u with
        | inl q => simp [mX, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range mX _ (by rintro ⟨_, h⟩; cases h)
      have hc0 := congrArg (fun S : MvPolynomial (Fin 4) K ↦ S.coeff mX) hR0
      rw [AddMonoidAlgebra.coeff_zero] at hc0; dsimp only [R] at hc0
      rw [(shiftP8H3 Q x).as_sum, eval₂_sum, coeff_sum, Finset.sum_eq_single m] at hc0
      · rw [eval₂_monomial] at hc0
        have hpr : (m.prod fun u d ↦ (match u with | Sum.inl q => (X q : MvPolynomial (Fin 4) K) | Sum.inr _ => 0) ^ d) =
            monomial mX 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc0
        exact mem_support_iff.mp hm hc0
      · intro s _ hsm; rw [eval₂_monomial]
        by_cases hs0 : ∀ q : Fin 4, s (Sum.inr q) = 0
        · let sX : Fin 4 →₀ ℕ := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hs_eq : Finsupp.mapDomain Sum.inl sX = s := by
            ext u; cases u with
            | inl q => simp [sX, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            | inr q => rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range sX _ (by rintro ⟨_, h⟩; cases h)
          have hpr : (s.prod fun u d ↦ (match u with | Sum.inl q => (X q : MvPolynomial (Fin 4) K) | Sum.inr _ => 0) ^ d) =
              monomial sX 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_eq]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_eq, heq, hm_eq]
        · push Not at hs0; obtain ⟨q, hq⟩ := hs0
          have hzero : (s.prod fun u d ↦ (match u with | Sum.inl q' => (X q' : MvPolynomial (Fin 4) K) | Sum.inr _ => 0) ^ d) = 0 := by
            rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) ?_
            exact zero_pow hq
          rw [hzero, mul_zero]; rfl
      · intro h; exact absurd hm h
    have hP8_epos (m : Var8H3 →₀ ℕ) (hm : m ∈ (shiftP8H3 Q x).support) : 1 ≤ ∑ q : Fin 4, m (Sum.inl q) := by
      by_contra hlt
      have h0q (q : Fin 4) : m (Sum.inl q) = 0 := by
        have hsum0 : ∑ r : Fin 4, m (Sum.inl r) = 0 := by omega
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hsum0.le)
      let R : MvPolynomial (Fin 4) K :=
        eval₂ C (fun u : Var8H3 ↦ match u with | Sum.inl _ => 0 | Sum.inr q => X q) (shiftP8H3 Q x)
      have hR0 : R = 0 := by
        refine MvPolynomial.funext fun dz ↦ ?_; rw [map_zero]; dsimp only [R]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval dz).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval _ (shiftP8H3 Q x) = 0
        have hfn : (fun u : Var8H3 ↦ MvPolynomial.eval dz (match u with | Sum.inl _ => 0 | Sum.inr q => X q)) =
            (fun u : Var8H3 ↦ match u with | Sum.inl _ => 0 | Sum.inr q => dz q) := by
          funext u; cases u <;> simp
        rw [hfn]; exact hP8_c1 0 dz
      let mZ : Fin 4 →₀ ℕ := m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
      have hm_eq : Finsupp.mapDomain Sum.inr mZ = m := by
        ext u; cases u with
        | inl q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range mZ _ (by rintro ⟨_, h⟩; cases h)
        | inr q => simp [mZ, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      have hc0 := congrArg (fun S : MvPolynomial (Fin 4) K ↦ S.coeff mZ) hR0
      rw [AddMonoidAlgebra.coeff_zero] at hc0; dsimp only [R] at hc0
      rw [(shiftP8H3 Q x).as_sum, eval₂_sum, coeff_sum, Finset.sum_eq_single m] at hc0
      · rw [eval₂_monomial] at hc0
        have hpr : (m.prod fun u d ↦ (match u with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr q => X q) ^ d) =
            monomial mZ 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc0
        exact mem_support_iff.mp hm hc0
      · intro s _ hsm; rw [eval₂_monomial]
        by_cases hs0 : ∀ q : Fin 4, s (Sum.inl q) = 0
        · let sZ : Fin 4 →₀ ℕ := s.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
          have hs_eq : Finsupp.mapDomain Sum.inr sZ = s := by
            ext u; cases u with
            | inl q => rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range sZ _ (by rintro ⟨_, h⟩; cases h)
            | inr q => simp [sZ, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
          have hpr : (s.prod fun u d ↦ (match u with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr q => X q) ^ d) =
              monomial sZ 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_eq]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_eq, heq, hm_eq]
        · push Not at hs0; obtain ⟨q, hq⟩ := hs0
          have hzero : (s.prod fun u d ↦ (match u with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr q' => X q') ^ d) = 0 := by
            rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) ?_
            exact zero_pow hq
          rw [hzero, mul_zero]; rfl
      · intro h; exact absurd hm h
    -- Extract the lowest `(10*dx + dz)`-weighted part `P₀` of `shiftP8H3 Q x` (`11 ≤ D_low ≤ 44`)!
    let wtP8 : Var8H3 → ℕ := fun u ↦ match u with | Sum.inl _ => 10 | Sum.inr _ => 1
    have hex_D : ∃ D : ℕ, ∃ m ∈ (shiftP8H3 Q x).support, m.sum (fun u e ↦ wtP8 u * e) = D := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP8_ne
      exact ⟨m.sum (fun u e ↦ wtP8 u * e), m, hm, rfl⟩
    let D_low : ℕ := Nat.find hex_D
    have hD_spec := Nat.find_spec hex_D
    have hD_min (m : Var8H3 →₀ ℕ) (hm : m ∈ (shiftP8H3 Q x).support) :
        D_low ≤ m.sum (fun u e ↦ wtP8 u * e) :=
      Nat.find_min' hex_D ⟨m, hm, rfl⟩
    have hD_bounds : 11 ≤ D_low ∧ D_low ≤ 44 := by
      obtain ⟨m, hm, hmeq⟩ := hD_spec
      have he1 := hP8_epos m hm; have hr1 := hP8_rpos m hm
      have htot : m.sum (fun u e ↦ wtP8 u * e) =
          10 * (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr q)) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ by simp [wtP8]
      have hle4a : ∑ q : Fin 4, m (Sum.inl q) ≤ 4 :=
        (Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hm).trans (hP8_MA _)).trans (by simp)
      have hle4b : ∑ q : Fin 4, m (Sum.inr q) ≤ 4 :=
        (Finset.sum_le_sum fun q _ ↦ (monomial_le_degreeOf _ hm).trans (hP8_MA _)).trans (by simp)
      omega
    let P₀ : MvPolynomial Var8H3 K := wHomogPart wtP8 D_low (shiftP8H3 Q x)
    have hP₀_ne : P₀ ≠ 0 := by
      obtain ⟨m, hm, hmeq⟩ := hD_spec; intro h0
      have hc0 := congrArg (fun R : MvPolynomial Var8H3 K ↦ R.coeff m) h0
      rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, ite_eq_left hmeq] at hc0
      exact mem_support_iff.mp hm hc0
    have hP₀_MA : IsMA P₀ := isMA_wHomogPart_n0 _ _ hP8_MA
    have hP₀_rpos : ∃ q : Fin 4, pderiv (Sum.inr q) P₀ ≠ 0 := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP₀_ne
      have hm_in : m ∈ (shiftP8H3 Q x).support := by
        have hne := mem_support_iff.mp hm; rw [coeff_wHomogPart_n0] at hne
        split_ifs at hne with h; exact mem_support_iff.mpr hne; exact absurd rfl hne
      have hr1 := hP8_rpos m hm_in
      have hexq : ∃ q : Fin 4, m (Sum.inr q) ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ q : Fin 4, m (Sum.inr q) = 0 := Finset.sum_eq_zero fun q _ ↦ hall q
        omega
      obtain ⟨q, hq⟩ := hexq
      refine ⟨q, fun h0 ↦ ?_⟩
      have hdeg0 : P₀.degreeOf (Sum.inr q) = 0 := by
        have hsp := eq_killVarBT_add_X_mul_pderiv (hP₀_MA (Sum.inr q))
        rw [h0, mul_zero, add_zero] at hsp; rw [hsp, degreeOf_killVarBT_self]
      have hle := (monomial_le_degreeOf (Sum.inr q) hm).trans hdeg0.le
      omega
    have hP₀_c1 (c : K) (dz : Fin 4 → K) :
        MvPolynomial.eval (fun u : Var8H3 ↦ match u with | Sum.inl _ => c | Sum.inr q => dz q) P₀ = 0 := by
      let qP : Polynomial K :=
        eval₂ Polynomial.C (fun u : Var8H3 ↦ match u with
          | Sum.inl _ => Polynomial.C c * Polynomial.X ^ 10
          | Sum.inr q => Polynomial.C (dz q) * Polynomial.X) (shiftP8H3 Q x)
      have hqP0 : qP = 0 := by
        refine Polynomial.funext fun t ↦ ?_; rw [Polynomial.eval_zero]; dsimp only [qP]
        change Polynomial.evalRingHom t _ = 0
        rw [MvPolynomial.hom_eval₂]
        have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
        rw [hcomp]
        have hfn : (fun u : Var8H3 ↦ Polynomial.evalRingHom t (match u with
            | Sum.inl _ => Polynomial.C c * Polynomial.X ^ 10
            | Sum.inr q => Polynomial.C (dz q) * Polynomial.X)) =
            (fun u : Var8H3 ↦ match u with | Sum.inl _ => c * t ^ 10 | Sum.inr q => dz q * t) := by
          funext u; cases u <;> simp
        rw [hfn]; exact hP8_c1 (c * t ^ 10) (fun q ↦ dz q * t)
      have hc := congrArg (fun p : Polynomial K ↦ p.coeff D_low) hqP0
      rw [Polynomial.coeff_zero] at hc
      have hcoeff_eq : qP.coeff D_low =
          MvPolynomial.eval (fun u : Var8H3 ↦ match u with | Sum.inl _ => c | Sum.inr q => dz q) P₀ := by
        dsimp only [qP, P₀, wHomogPart]
        conv_lhs => rw [(shiftP8H3 Q x).as_sum]
        rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [eval₂_monomial, eval_monomial]
        have hpr : (m.prod fun u d ↦ (match u with
            | Sum.inl _ => Polynomial.C c * Polynomial.X ^ 10
            | Sum.inr q => Polynomial.C (dz q) * Polynomial.X) ^ d) =
            Polynomial.C (m.prod fun u d ↦ (match u with | Sum.inl _ => c | Sum.inr q => dz q) ^ d) *
              Polynomial.X ^ (m.sum fun u d ↦ wtP8 u * d) := by
          rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
          induction m.support using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
            cases a with
            | inl q => simp only [wtP8, mul_pow, ← pow_mul, ← Polynomial.C_pow, map_mul]; ring
            | inr q => simp only [wtP8, one_mul, mul_pow, ← Polynomial.C_pow, map_mul]; ring
        rw [hpr, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : m.sum (fun u d ↦ wtP8 u * d) = D_low
        · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
      rw [hcoeff_eq] at hc; exact hc
    -- Now prove `shiftF15H3 Q x = 0` by contradiction!
    by_contra hF15_ne
    have hF15_MA : IsMA (shiftF15H3 Q x) := isMA_shiftF15H3 hMA x
    have hF15_star_pos (m : (Var11H3 ⊕ Fin 4) →₀ ℕ) (hm : m ∈ (shiftF15H3 Q x).support) :
        1 ≤ ∑ q : Fin 4, m (Sum.inr q) := by
      by_contra hlt
      have h0q (q : Fin 4) : m (Sum.inr q) = 0 := by
        have hsum0 : ∑ r : Fin 4, m (Sum.inr r) = 0 := by omega
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hsum0.le)
      let R : MvPolynomial Var11H3 K :=
        eval₂ C (fun u : Var11H3 ⊕ Fin 4 ↦ match u with | Sum.inl v => X v | Sum.inr _ => 0) (shiftF15H3 Q x)
      have hR0 : R = 0 := by
        refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]; dsimp only [R]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval _ (shiftF15H3 Q x) = 0
        have hfn : (fun u : Var11H3 ⊕ Fin 4 ↦ MvPolynomial.eval f (match u with | Sum.inl v => X v | Sum.inr _ => 0)) =
            (fun u : Var11H3 ⊕ Fin 4 ↦ match u with | Sum.inl v => f v | Sum.inr _ => 0) := by
          funext u; cases u <;> simp
        rw [hfn, eval_shiftF15H3]
        have hprof : prof0w1w2w3 (x 1 + f (Sum.inl (Sum.inl ()))) (fun _ ↦ x 2 + 0)
            (fun p ↦ x 3 + f (Sum.inl (Sum.inr p))) (fun q ↦ f (Sum.inr q)) =
            prof01w2w3 (x 1 + f (Sum.inl (Sum.inl ()))) (x 2)
            (fun p ↦ x 3 + f (Sum.inl (Sum.inr p))) (fun q ↦ f (Sum.inr q)) := by
          funext v; unfold prof0w1w2w3 prof01w2w3; split_ifs <;> simp
        rw [hprof]; exact hH1 _ _ _ _
      let mL : Var11H3 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
      have hm_eq : Finsupp.mapDomain Sum.inl mL = m := by
        ext u; cases u with
        | inl v => simp [mL, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        | inr q => rw [h0q q]; exact Finsupp.mapDomain_of_notMem_range mL _ (by rintro ⟨_, h⟩; cases h)
      have hc0 := congrArg (fun S : MvPolynomial Var11H3 K ↦ S.coeff mL) hR0
      rw [AddMonoidAlgebra.coeff_zero] at hc0; dsimp only [R] at hc0
      rw [(shiftF15H3 Q x).as_sum, eval₂_sum, coeff_sum, Finset.sum_eq_single m] at hc0
      · rw [eval₂_monomial] at hc0
        have hpr : (m.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial Var11H3 K) | Sum.inr _ => 0) ^ d) =
            monomial mL 1 := by
          rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hm_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl] at hc0
        exact mem_support_iff.mp hm hc0
      · intro s _ hsm; rw [eval₂_monomial]
        by_cases hs0 : ∀ q : Fin 4, s (Sum.inr q) = 0
        · let sL : Var11H3 →₀ ℕ := s.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hs_eq : Finsupp.mapDomain Sum.inl sL = s := by
            ext u; cases u with
            | inl v => simp [sL, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            | inr q => rw [hs0 q]; exact Finsupp.mapDomain_of_notMem_range sL _ (by rintro ⟨_, h⟩; cases h)
          have hpr : (s.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial Var11H3 K) | Sum.inr _ => 0) ^ d) =
              monomial sL 1 := by
            rw [monomial_eq, map_one, one_mul]; conv_lhs => rw [← hs_eq]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [hpr, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro heq; apply hsm; rw [← hs_eq, heq, hm_eq]
        · push Not at hs0; obtain ⟨q, hq⟩ := hs0
          have hzero : (s.prod fun u d ↦ (match u with | Sum.inl v => (X v : MvPolynomial Var11H3 K) | Sum.inr _ => 0) ^ d) = 0 := by
            rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) ?_
            exact zero_pow hq
          rw [hzero, mul_zero]; rfl
      · intro h; exact absurd hm h
    -- Weight on `Var11H3 ⊕ Fin 4`: `dx₀ ↦ 10`, `up_dz ↦ 1`, `Z ↦ D_low`, `star_dy ↦ 1000`!
    let wt15 : Var11H3 ⊕ Fin 4 → ℕ := fun u ↦ match u with
      | Sum.inl (Sum.inl (Sum.inl ())) => 10
      | Sum.inl (Sum.inl (Sum.inr _)) => 1
      | Sum.inl (Sum.inr _) => D_low
      | Sum.inr _ => 1000
    have hex_N0 : ∃ N : ℕ, ∃ m ∈ (shiftF15H3 Q x).support, m.sum (fun u e ↦ wt15 u * e) = N := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hF15_ne
      exact ⟨m.sum (fun u e ↦ wt15 u * e), m, hm, rfl⟩
    let N₀ : ℕ := Nat.find hex_N0
    have hN0_spec := Nat.find_spec hex_N0
    have hN0_min (m : (Var11H3 ⊕ Fin 4) →₀ ℕ) (hm : m ∈ (shiftF15H3 Q x).support) :
        N₀ ≤ m.sum (fun u e ↦ wt15 u * e) :=
      Nat.find_min' hex_N0 ⟨m, hm, rfl⟩
    let F₀ : MvPolynomial (Var11H3 ⊕ Fin 4) K := wHomogPart wt15 N₀ (shiftF15H3 Q x)
    have hF₀_ne : F₀ ≠ 0 := by
      obtain ⟨m, hm, hmeq⟩ := hN0_spec; intro h0
      have hc0 := congrArg (fun R : MvPolynomial (Var11H3 ⊕ Fin 4) K ↦ R.coeff m) h0
      rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, ite_eq_left hmeq] at hc0
      exact mem_support_iff.mp hm hc0
    -- Compute `coeff k (genLowerZ)` for `k ≤ D_low` on `edge123Curve 10 1000 1 e` (`D_low ≤ 44 < 1000`)!
    have hZ_coeff (e : Var25H3 → K) (j : Fin 5) :
        (∀ k < D_low, PowerSeries.coeff k (genLowerZ Q x (edge123Curve 10 1000 1 e) j) = 0) ∧
        PowerSeries.coeff D_low (genLowerZ Q x (edge123Curve 10 1000 1 e) j) =
          -(MvPolynomial.eval x (allDegA Q))⁻¹ *
            MvPolynomial.eval (fun u ↦ e (Sum.inl u)) (zPolyH3 P₀ j) := by
      have hu0 := coeff_zero_edge123Curve (a := 10) (b := 1000) (c := 1) (by omega) (by omega) le_rfl e
      let e0 : Var25H3 → K := Sum.elim (fun u ↦ e (Sum.inl u)) (fun _ ↦ 0)
      have hlowB_e0 : eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e0 M) (lowerB4 (polyFn Q) j) =
          eval₂ PowerSeries.C (fun u : Var8H3 ↦ match u with
            | Sum.inl q => PowerSeries.C (e (Sum.inl (Sum.inl (j.succAbove q)))) * PowerSeries.X ^ 10
            | Sum.inr q => PowerSeries.C (e (Sum.inl (Sum.inr (starEdge5 j q)))) * PowerSeries.X) (shiftP8H3 Q x) := by
        have hlowB : lowerB4 (polyFn Q) j =
            eval₂ C (fun v : Vertex 4 ↦
              if hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 then
                X ⟨Fin.insertNth j false v, hlt⟩
              else 0) (killVarBT top4V Q) := by
          refine MvPolynomial.funext fun f ↦ ?_
          rw [eval_lowerB4 (multiAffine4_polyFn hMA), eval_eval₂]
          have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
          rw [hid]; change MvPolynomial.eval (lower4 f j) Q = MvPolynomial.eval _ (killVarBT top4V Q)
          rw [eval_killVarBT]; refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
          by_cases hv : v = top4V
          · subst hv; have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
              (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
            simp [lower4, ext0, hw4]
          · rw [Function.update_of_ne hv]
            have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by
              have h1 : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
                (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
              have h2 := Cube.CountingCompletion.weight_lt_of_ne_top v hv; omega
            simp [lower4, ext0, hlt]
        rw [hlowB, eval₂_PS_eval₂_C_n0]; unfold shiftP8H3; rw [eval₂_PS_eval₂_C_n0]
        congr 1; funext v
        have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
          (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
        have hle := Cube.CountingCompletion.weight_le v
        have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
        rcases hcases with h0 | h1 | h2 | h3 | h4
        · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
          simp [hlt, h0, oneStepBg5, edge123Curve, hwt]
        · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
          have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) = singInit5 (j.succAbove (singCoord4 v)) := by
            apply Subtype.ext; rw [← insertNth_false_singV_eq_singInit5, singV_singCoord4 h1]
          simp only [hlt, ↓reduceDIte, eval₂_X, h1, ↓reduceIte, eval₂_add, eval₂_C,
            show (1 : ℕ) ≠ 0 by decide]
          rw [hM_eq]
          have hw1 : weight (singInit5 (j.succAbove (singCoord4 v))).val = 1 := by
            rw [← insertNth_false_singV_eq_singInit5, singV_singCoord4 h1]; omega
          simp [oneStepBg5, edge123Curve, hw1, init1ToFin5_singInit5, e0]
        · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
          simp [hlt, h2, oneStepBg5, edge123Curve, hwt, e0]
        · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
          have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit (starEdge5 j (missCoord4 v)) := by
            apply Subtype.ext; rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]
          simp only [hlt, ↓reduceDIte, eval₂_X, h3, ↓reduceIte, eval₂_add, eval₂_C,
            show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          rw [hM_eq]
          have hw3 : weight (edge5ToInit (starEdge5 j (missCoord4 v))).val = 3 := by
            rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]; omega
          simp [oneStepBg5, edge123Curve, hw3, initToEdge5_edge5ToInit, e0]
        · have hlt : ¬ (weight (Fin.insertNth j false v : Vertex 5) < 4) := by omega
          simp [hlt, h4]
      have hlowB_agree (k : ℕ) (hk : k ≤ D_low) :
          PowerSeries.coeff k (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerB4 (polyFn Q) j)) =
          PowerSeries.coeff k (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e0 M) (lowerB4 (polyFn Q) j)) := by
        have hgen : ∀ (R : MvPolynomial (Cube.InitialVertex 4) K) (n : ℕ), n < 1000 →
            PowerSeries.coeff n (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) R) =
            PowerSeries.coeff n (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e0 M) R) := by
          intro R; induction R using MvPolynomial.induction_on with
          | C a => intro n _; simp
          | add p q hp hq => intro n hn; simp only [eval₂_add, map_add, hp n hn, hq n hn]
          | mul_X p M hp =>
            intro n hn
            simp only [eval₂_mul, eval₂_X, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun ab hab ↦ ?_
            have hsum := Finset.mem_antidiagonal.mp hab
            rw [hp ab.1 (by omega), map_add, map_add, coeff_lt_edge123Curve_dy_zero e M (by omega)]
        exact hgen _ k (by omega)
      have hB_e0 := coeff_eval₂_PS_of_min_wdeg_n0 wtP8 D_low (shiftP8H3 Q x) hD_min
        (fun u : Var8H3 ↦ match u with
          | Sum.inl q => PowerSeries.C (e (Sum.inl (Sum.inl (j.succAbove q)))) * PowerSeries.X ^ 10
          | Sum.inr q => PowerSeries.C (e (Sum.inl (Sum.inr (starEdge5 j q)))) * PowerSeries.X)
        (fun u k hk ↦ by
          cases u with
          | inl q =>
            dsimp [wtP8] at hk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero]
          | inr q =>
            have hk0 : k = 0 := by dsimp [wtP8] at hk; omega
            subst hk0; simp)
      have hB_lt : ∀ k < D_low,
          PowerSeries.coeff k (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerB4 (polyFn Q) j)) = 0 := by
        intro k hk; rw [hlowB_agree k (le_of_lt hk), hlowB_e0]; exact hB_e0.1 k hk
      have hB_eq : PowerSeries.coeff D_low (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerB4 (polyFn Q) j)) =
          MvPolynomial.eval (fun u ↦ e (Sum.inl u)) (zPolyH3 P₀ j) := by
        rw [hlowB_agree D_low le_rfl, hlowB_e0, hB_e0.2]
        unfold zPolyH3; rw [eval_eval₂]
        have hid : (MvPolynomial.eval (fun u ↦ e (Sum.inl u))).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval _ P₀ = MvPolynomial.eval _ P₀
        refine congrArg (fun g ↦ MvPolynomial.eval g P₀) (funext fun u ↦ ?_)
        cases u <;> simp [wtP8, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      have hA0 : PowerSeries.coeff 0
          (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerA4 (polyFn Q) j)) =
          MvPolynomial.eval x (allDegA Q) := by
        have hf0 : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M)) = oneStepBg5 Q x := by
          funext M; rw [map_add, PowerSeries.coeff_zero_C, hu0 M, add_zero]
        have hev0 : ∀ (P : MvPolynomial (Cube.InitialVertex 4) K) (g : Cube.InitialVertex 4 → PowerSeries K),
            PowerSeries.coeff 0 (eval₂ PowerSeries.C g P) = MvPolynomial.eval (fun M ↦ PowerSeries.coeff 0 (g M)) P := by
          intro P g; induction P using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
          | mul_X p M hp =>
            rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
              ← PowerSeries.coeff_zero_eq_constantCoeff, hp]; simp
        rw [hev0, hf0]
        have hlow4 : lower4 (oneStepBg5 Q x) j = Function.update (splitProfX Q x) top4V 0 := by
          funext v
          by_cases hv : v = top4V
          · subst hv
            have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
              (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
            simp [lower4, ext0, hw4]
          · rw [Function.update_of_ne hv]
            have hlt : weight v < 4 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
            have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
              (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
            have hlt5 : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
            simp only [lower4, ext0, hlt5, ↓reduceDIte, oneStepBg5]
            rw [congrFun (splitProfX_eq_weightFin5 Q x) v]
            have hwf : (⟨weight (Fin.insertNth j false v : Vertex 5), by omega⟩ : Fin 5) = weightFin5 v := Fin.ext hwt
            rw [hwf]
        rw [eval_lowerA4 (multiAffine4_polyFn hMA), hlow4]
        have hs : slope4 (polyFn Q) (Function.update (splitProfX Q x) top4V 0) =
            MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) := by
          have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX Q x) 1
          have h3 : Function.update (Function.update (splitProfX Q x) top4V 0) top4V 1 = Function.update (splitProfX Q x) top4V 1 := by simp
          have h4 : Function.update (Function.update (splitProfX Q x) top4V 0) top4V 0 = Function.update (splitProfX Q x) top4V 0 := by simp
          unfold slope4 polyFn; rw [h3, h4]; linear_combination h1
        rw [hs, eval_pderiv_top4V_splitProfX hMA]
      have hAZ : eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerA4 (polyFn Q) j) *
          genLowerZ Q x (edge123Curve 10 1000 1 e) j =
          - eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerB4 (polyFn Q) j) := by
        unfold genLowerZ
        have hneA : PowerSeries.constantCoeff
            (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerA4 (polyFn Q) j)) ≠ 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA0]; exact hAx
        have hinv := PowerSeries.mul_inv_cancel _ hneA
        calc _ = (- eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerB4 (polyFn Q) j)) *
              (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerA4 (polyFn Q) j) *
                (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerA4 (polyFn Q) j))⁻¹) := by ring
          _ = _ := by rw [hinv, mul_one]
      have hZ_lt : ∀ k < D_low, PowerSeries.coeff k (genLowerZ Q x (edge123Curve 10 1000 1 e) j) = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          have hck := congrArg (PowerSeries.coeff k) hAZ
          rw [PowerSeries.coeff_mul, map_neg, hB_lt k hk, neg_zero,
            ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (zero_add k) : (0, k) ∈ Finset.antidiagonal k)] at hck
          have hrest : ∑ ab ∈ (Finset.antidiagonal k).erase (0, k),
              PowerSeries.coeff ab.1 (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerA4 (polyFn Q) j)) *
              PowerSeries.coeff ab.2 (genLowerZ Q x (edge123Curve 10 1000 1 e) j) = 0 := by
            refine Finset.sum_eq_zero fun ab hab ↦ ?_
            have hne := Finset.ne_of_mem_erase hab
            have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
            have hab2 : ab.2 < k := by
              rcases ab with ⟨a1, a2⟩; dsimp at hne hsum ⊢; by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [ih ab.2 hab2 (by omega), mul_zero]
          rw [hrest, add_zero, hA0] at hck
          exact (mul_eq_zero.mp hck).resolve_left hAx
      refine ⟨hZ_lt, ?_⟩
      have hck := congrArg (PowerSeries.coeff D_low) hAZ
      rw [PowerSeries.coeff_mul, map_neg, hB_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (zero_add D_low) : (0, D_low) ∈ Finset.antidiagonal D_low)] at hck
      have hrest : ∑ ab ∈ (Finset.antidiagonal D_low).erase (0, D_low),
          PowerSeries.coeff ab.1 (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge123Curve 10 1000 1 e M) (lowerA4 (polyFn Q) j)) *
          PowerSeries.coeff ab.2 (genLowerZ Q x (edge123Curve 10 1000 1 e) j) = 0 := by
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hne := Finset.ne_of_mem_erase hab
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
        have hab2 : ab.2 < D_low := by
          rcases ab with ⟨a1, a2⟩; dsimp at hne hsum ⊢; by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [hZ_lt ab.2 hab2, mul_zero]
      rw [hrest, add_zero, hA0] at hck
      have hmul : MvPolynomial.eval x (allDegA Q) * PowerSeries.coeff D_low (genLowerZ Q x (edge123Curve 10 1000 1 e) j) =
          -MvPolynomial.eval (fun u ↦ e (Sum.inl u)) (zPolyH3 P₀ j) := hck
      calc PowerSeries.coeff D_low (genLowerZ Q x (edge123Curve 10 1000 1 e) j)
          = (MvPolynomial.eval x (allDegA Q))⁻¹ * (MvPolynomial.eval x (allDegA Q) *
              PowerSeries.coeff D_low (genLowerZ Q x (edge123Curve 10 1000 1 e) j)) := by
            rw [inv_mul_cancel_left₀ hAx]
        _ = _ := by rw [hmul]; ring
    -- Compute `genUpBSer` on `edge123Curve 10 1000 1 e` via `shiftF15H3 Q x`!
    have hUpB_eq (e : Var25H3 → K) (i : Fin 5) :
        genUpBSer Q x (edge123Curve 10 1000 1 e) i 0 =
        eval₂ PowerSeries.C (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
          | Sum.inl (Sum.inl (Sum.inl ())) => PowerSeries.C (e (Sum.inl (Sum.inl i))) * PowerSeries.X ^ 10
          | Sum.inl (Sum.inl (Sum.inr p)) => PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X
          | Sum.inl (Sum.inr q) => genLowerZ Q x (edge123Curve 10 1000 1 e) (i.succAbove q)
          | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 i q))) * PowerSeries.X ^ 1000) (shiftF15H3 Q x) := by
      have hB_kill : genUpBSer Q x (edge123Curve 10 1000 1 e) i 0 =
          eval₂ PowerSeries.C (genUpSer Q x (edge123Curve 10 1000 1 e) i 0) (killVarBT top4V Q) := by
        unfold genUpBSer
        have hsp := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
        conv_lhs => arg 3; rw [hsp]
        rw [eval₂_add, eval₂_mul, eval₂_X]
        have htop0 : genUpSer Q x (edge123Curve 10 1000 1 e) i 0 top4V = 0 := by
          unfold genUpSer
          have hw5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 :=
            (by decide : ∀ i' : Fin 5, weight (Fin.insertNth i' true top4V : Vertex 5) = 5) i
          simp [hw5]
        rw [htop0, zero_mul, add_zero]
      rw [hB_kill]; unfold shiftF15H3; rw [eval₂_PS_eval₂_C_n0]
      congr 1; funext v
      have hwt : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := weight_insertNth_true_w2 i v
      have hle := Cube.CountingCompletion.weight_le v
      have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
      rcases hcases with h0 | h1 | h2 | h3 | h4
      · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hv0 : v = bot4V := eq_bot4V_of_weight_zero_w2 v h0
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = singInit5 i := by
          apply Subtype.ext; change (Fin.insertNth i true v : Vertex 5) = (singInit5 i).val
          rw [hv0, insertNth_true_bot4V_eq_singInit5]
        unfold genUpSer; simp only [hlt, ↓reduceDIte, h0, ↓reduceIte, eval₂_add, eval₂_C, eval₂_X]
        rw [hM_eq]
        have hw1 : weight (singInit5 i).val = 1 :=
          (by decide : ∀ i' : Fin 5, weight (singInit5 i').val = 1) i
        simp [oneStepBg5, edge123Curve, hw1, init1ToFin5_singInit5]
      · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit2 (starEdge5 i (singCoord4 v)) := by
          apply Subtype.ext; rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]
        unfold genUpSer; simp only [hlt, ↓reduceDIte, h1, ↓reduceIte, eval₂_add, eval₂_C, eval₂_X,
          show (1 : ℕ) ≠ 0 by decide]
        rw [hM_eq]
        have hw2 : weight (edge5ToInit2 (starEdge5 i (singCoord4 v))).val = 2 := by
          rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]; omega
        simp [oneStepBg5, edge123Curve, hw2, init2ToEdge5_edge5ToInit2]
      · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit (upEdge5 i (vertexToPair4 v)) := by
          apply Subtype.ext; rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]
        unfold genUpSer; simp only [hlt, ↓reduceDIte, h2, ↓reduceIte, eval₂_add, eval₂_C, eval₂_X,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
        rw [hM_eq]
        have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
          rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
        simp [oneStepBg5, edge123Curve, hw3, initToEdge5_edge5ToInit]
      · have hlt : ¬ (weight (Fin.insertNth i true v : Vertex 5) < 4) := by omega
        have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
        have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (missCoord4 v) := by
          conv_lhs => rw [← lagW3_missCoord4 h3]
          exact (by decide : ∀ (i' : Fin 5) (q' : Fin 4),
            missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q') i (missCoord4 v)
        unfold genUpSer; simp [heq4, h3, hmiss]
      · have hlt : ¬ (weight (Fin.insertNth i true v : Vertex 5) < 4) := by omega
        have hne4 : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
        unfold genUpSer; simp [hlt, hne4, h4]
    have hUpB_coeff (e : Var25H3 → K) (i : Fin 5) :
        (∀ k < N₀, PowerSeries.coeff k (genUpBSer Q x (edge123Curve 10 1000 1 e) i 0) = 0) ∧
        PowerSeries.coeff N₀ (genUpBSer Q x (edge123Curve 10 1000 1 e) i 0) =
          MvPolynomial.eval (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
            | Sum.inl (Sum.inl (Sum.inl ())) => e (Sum.inl (Sum.inl i))
            | Sum.inl (Sum.inl (Sum.inr p)) => e (Sum.inl (Sum.inr (upEdge5 i p)))
            | Sum.inl (Sum.inr q) => -(MvPolynomial.eval x (allDegA Q))⁻¹ *
                MvPolynomial.eval (fun u' ↦ e (Sum.inl u')) (zPolyH3 P₀ (i.succAbove q))
            | Sum.inr q => e (Sum.inr (starEdge5 i q))) F₀ := by
      rw [hUpB_eq e i]
      have hres := coeff_eval₂_PS_of_min_wdeg_n0 wt15 N₀ (shiftF15H3 Q x) hN0_min
        (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
          | Sum.inl (Sum.inl (Sum.inl ())) => PowerSeries.C (e (Sum.inl (Sum.inl i))) * PowerSeries.X ^ 10
          | Sum.inl (Sum.inl (Sum.inr p)) => PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X
          | Sum.inl (Sum.inr q) => genLowerZ Q x (edge123Curve 10 1000 1 e) (i.succAbove q)
          | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 i q))) * PowerSeries.X ^ 1000)
        (fun u k hk ↦ by
          rcases u with ((⟨⟩ | p) | q) | q
          · dsimp [wt15] at hk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero]
          · have hk0 : k = 0 := by dsimp [wt15] at hk; omega
            subst hk0; simp
          · exact (hZ_coeff e (i.succAbove q)).1 k hk
          · dsimp [wt15] at hk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), mul_zero])
      refine ⟨hres.1, ?_⟩
      rw [hres.2]
      refine congrArg (fun g ↦ MvPolynomial.eval g F₀) (funext fun u ↦ ?_)
      rcases u with ((⟨⟩ | p) | q) | q
      · simp [wt15, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      · simp [wt15, PowerSeries.coeff_C_mul]
      · exact (hZ_coeff e (i.succAbove q)).2
      · simp [wt15, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    -- Now compute `genUpASer` up to order `kA ≤ mA ≤ 6 < 10` on `edge123Curve 10 1000 1 e`!
    -- Since `dx` has `t^{10}`, `dy` has `t^{1000}`, and `Z` has `t^{D_low ≥ 11}`, ONLY `up_dz(i)` (`t^1`) enters!
    let A_up : MvPolynomial Pair4 K :=
      eval₂ C (fun v : Vertex 4 ↦
        if weight v = 0 then C (y 1)
        else if weight v = 1 then C (y 2)
        else if weight v = 2 then X (vertexToPair4 v)
        else 0) (pderiv top4V Q)
    have hA_up_ne : A_up ≠ 0 := by
      intro h0
      let qA : Polynomial K := eval₂ Polynomial.C (fun _ : Pair4 ↦ Polynomial.X) A_up
      have hqA0 : qA = 0 := by dsimp only [qA]; rw [h0, eval₂_zero]
      have hqA_eq : qA = eval₂ Polynomial.C (fun q : Fin 3 ↦ match q with
          | 0 => Polynomial.C (y 1) | 1 => Polynomial.C (y 2) | 2 => Polynomial.X) A_t := by
        refine Polynomial.funext fun t ↦ ?_
        change Polynomial.evalRingHom t (eval₂ Polynomial.C (fun _ : Pair4 ↦ Polynomial.X) A_up) =
          Polynomial.evalRingHom t (eval₂ Polynomial.C (fun q : Fin 3 ↦ match q with
            | 0 => Polynomial.C (y 1) | 1 => Polynomial.C (y 2) | 2 => Polynomial.X) A_t)
        rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
        have hc' : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
        rw [hc']
        have hfn2 : (fun q : Fin 3 ↦ Polynomial.evalRingHom t (match q with
            | (0 : Fin 3) => Polynomial.C (y 1) | 1 => Polynomial.C (y 2) | 2 => Polynomial.X)) = ![y 1, y 2, t] := by
          funext q; fin_cases q <;> simp
        change MvPolynomial.eval _ A_up = MvPolynomial.eval _ A_t
        rw [hfn2, hA_t_ev]
        dsimp only [A_up]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval (fun _ : Pair4 ↦ Polynomial.evalRingHom t Polynomial.X)).comp C = RingHom.id K := by
          ext a; simp
        rw [hid, ← eval_pderiv_top4V_splitProfX hMA]
        change MvPolynomial.eval _ (pderiv top4V Q) = MvPolynomial.eval _ (pderiv top4V Q)
        refine congrArg (fun g ↦ MvPolynomial.eval g (pderiv top4V Q)) (funext fun v ↦ ?_)
        have hx4 : x4Val Q ![y 1, y 2, t, 0] = 0 := by unfold x4Val; simp [hβ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hsp := congrFun (splitProfX_eq_weightFin5 Q ![y 1, y 2, t, 0]) v
        rw [hsp]; have hle := Cube.CountingCompletion.weight_le v
        have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
        rcases hc4 with h | h | h | h | h
        · have hw : weightFin5 v = 0 := Fin.ext h; simp [h, hw]
        · have hw : weightFin5 v = 1 := Fin.ext h; simp [h, hw]
        · have hw : weightFin5 v = 2 := Fin.ext h; simp [h, hw]
        · have hw : weightFin5 v = 3 := Fin.ext h; simp [h, hw]
        · have hw : weightFin5 v = 4 := Fin.ext h; simp [h, hw, hx4]
      have hcoeff : qA.coeff mA = MvPolynomial.eval y pA_lead := by
        rw [hqA_eq]; dsimp only [pA_lead]
        conv_lhs => rw [A_t.as_sum]
        rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [eval₂_monomial]
        have hpr : (m.prod fun q d ↦ (match q with
            | (0 : Fin 3) => Polynomial.C (y 1)
            | 1 => Polynomial.C (y 2)
            | 2 => Polynomial.X) ^ d) =
            Polynomial.C ((y 1) ^ m 0 * (y 2) ^ m 1) * Polynomial.X ^ m 2 := by
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp only [← Polynomial.C_pow, ← map_mul]
        rw [hpr, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : m 2 = mA
        · rw [ite_eq_left h.symm, ite_eq_left h, mul_one, eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
      rw [hqA0, Polynomial.coeff_zero] at hcoeff
      exact hAleady hcoeff.symm
    have hex_kA : ∃ d : ℕ, ∃ m ∈ A_up.support, m.sum (fun _ e ↦ e) = d := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hA_up_ne
      exact ⟨m.sum (fun _ e ↦ e), m, hm, rfl⟩
    let kA : ℕ := Nat.find hex_kA
    have hkA_spec := Nat.find_spec hex_kA
    have hkA_min (m : Pair4 →₀ ℕ) (hm : m ∈ A_up.support) : kA ≤ m.sum (fun _ e ↦ e) :=
      Nat.find_min' hex_kA ⟨m, hm, rfl⟩
    have hkA_le6 : kA ≤ 6 := by
      have hA_up_MA : IsMA A_up := by
        have hpdMA : IsMA (pderiv top4V Q) := fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)
        refine isMA_eval₂_disj hpdMA _ (fun v p ↦ ?_) (fun v₁ v₂ p hne h1 ↦ ?_)
        · split_ifs with h0 h1 h2
          · simp
          · simp
          · rw [degreeOf_X]; split_ifs <;> omega
          · simp
        · have hv1 : v₁ = pair4ToVertex p := by
            by_contra hne1; apply h1; split_ifs with hw0 hw1 hw2
            · simp
            · simp
            · have hne' : vertexToPair4 v₁ ≠ p := fun h ↦ hne1 (by rw [← pair4ToVertex_vertexToPair4 hw2, h])
              simp [degreeOf_X, hne'.symm]
            · simp
          have hv2 : v₂ ≠ pair4ToVertex p := fun h ↦ hne (hv1.trans h.symm)
          split_ifs with hw0 hw1 hw2
          · simp
          · simp
          · have hne' : vertexToPair4 v₂ ≠ p := fun h ↦ hv2 (by rw [← pair4ToVertex_vertexToPair4 hw2, h])
            simp [degreeOf_X, hne'.symm]
          · simp
      obtain ⟨m, hm, hmeq⟩ := hkA_spec
      dsimp only [kA]; rw [← hmeq, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact (Finset.sum_le_sum fun p _ ↦ (monomial_le_degreeOf p hm).trans (hA_up_MA p)).trans (by decide)
    let A₀ : MvPolynomial Pair4 K := wHomogPart (fun _ ↦ 1) kA A_up
    have hA₀_ne : A₀ ≠ 0 := by
      obtain ⟨m, hm, hmeq⟩ := hkA_spec; intro h0
      have hc0 := congrArg (fun R : MvPolynomial Pair4 K ↦ R.coeff m) h0
      have hmeq' : m.sum (fun _ e ↦ 1 * e) = kA := by dsimp only [kA]; simpa using hmeq
      rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, ite_eq_left hmeq'] at hc0
      exact mem_support_iff.mp hm hc0
    -- Compute `coeff k (genUpASer Q x (edge123Curve 10 1000 1 e) i)` for `k ≤ kA` (`kA ≤ 6 < 10`)!
    have hUpA_coeff (e : Var25H3 → K) (i : Fin 5) :
        (∀ k < kA, PowerSeries.coeff k (genUpASer Q x (edge123Curve 10 1000 1 e) i) = 0) ∧
        PowerSeries.coeff kA (genUpASer Q x (edge123Curve 10 1000 1 e) i) =
          MvPolynomial.eval (fun p : Pair4 ↦ e (Sum.inl (Sum.inr (upEdge5 i p)))) A₀ := by
      -- For `n < 10`, `genUpSer` agrees with `(y 1, y 2, up_dz(i) * X, 0, 0)` on all coeffs `≤ n`!
      let g_up0 : Vertex 4 → PowerSeries K := fun v ↦
        if weight v = 0 then PowerSeries.C (y 1)
        else if weight v = 1 then PowerSeries.C (y 2)
        else if weight v = 2 then PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i (vertexToPair4 v))))) * PowerSeries.X
        else 0
      have hser_agree (v : Vertex 4) (n : ℕ) (hn : n < 10) :
          PowerSeries.coeff n (genUpSer Q x (edge123Curve 10 1000 1 e) i 0 v) =
          PowerSeries.coeff n (g_up0 v) := by
        have hwt : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := weight_insertNth_true_w2 i v
        have hle := Cube.CountingCompletion.weight_le v
        have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
        rcases hcases with h0 | h1 | h2 | h3 | h4
        · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
          have hv0 : v = bot4V := eq_bot4V_of_weight_zero_w2 v h0
          have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = singInit5 i := by
            apply Subtype.ext; change (Fin.insertNth i true v : Vertex 5) = (singInit5 i).val
            rw [hv0, insertNth_true_bot4V_eq_singInit5]
          have hw1 : weight (singInit5 i).val = 1 :=
            (by decide : ∀ i' : Fin 5, weight (singInit5 i').val = 1) i
          unfold genUpSer; dsimp only [g_up0]; simp only [hlt, ↓reduceDIte, h0, ↓reduceIte, map_add]
          rw [hM_eq]; simp only [oneStepBg5, edge123Curve, hw1, ↓reduceIte, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hn), mul_zero, add_zero, x]
          rfl
        · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
          have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit2 (starEdge5 i (singCoord4 v)) := by
            apply Subtype.ext; rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]
          have hw2 : weight (edge5ToInit2 (starEdge5 i (singCoord4 v))).val = 2 := by
            rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]; omega
          unfold genUpSer; dsimp only [g_up0]
          simp only [hlt, ↓reduceDIte, h1, ↓reduceIte, map_add, show (1 : ℕ) ≠ 0 by decide]
          rw [hM_eq]; simp only [oneStepBg5, edge123Curve, hw2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega : n ≠ 1000), mul_zero, add_zero, x]
          rfl
        · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
          have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = edge5ToInit (upEdge5 i (vertexToPair4 v)) := by
            apply Subtype.ext; rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]
          have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
            rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
          unfold genUpSer; dsimp only [g_up0]
          simp only [hlt, ↓reduceDIte, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          rw [hM_eq]; simp [oneStepBg5, edge123Curve, hw3, initToEdge5_edge5ToInit, x]
        · have hlt : ¬ (weight (Fin.insertNth i true v : Vertex 5) < 4) := by omega
          have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
          have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (missCoord4 v) := by
            conv_lhs => rw [← lagW3_missCoord4 h3]
            exact (by decide : ∀ (i' : Fin 5) (q' : Fin 4),
              missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q') i (missCoord4 v)
          unfold genUpSer; dsimp only [g_up0]
          simp only [dite_eq_right hlt, ite_eq_left heq4, hmiss, h3,
            show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, map_zero]
          exact (hZ_coeff e (i.succAbove (missCoord4 v))).1 n (by omega)
        · have hlt : ¬ (weight (Fin.insertNth i true v : Vertex 5) < 4) := by omega
          have hne4 : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
          unfold genUpSer; dsimp only [g_up0]
          simp [hlt, hne4, h4]
      have hA_agree (n : ℕ) (hn : n < 10) :
          PowerSeries.coeff n (genUpASer Q x (edge123Curve 10 1000 1 e) i) =
          PowerSeries.coeff n (eval₂ PowerSeries.C (fun p : Pair4 ↦
            PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X) A_up) := by
        have hcomp : eval₂ PowerSeries.C g_up0 (pderiv top4V Q) =
            eval₂ PowerSeries.C (fun p : Pair4 ↦
              PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X) A_up := by
          dsimp only [A_up]; rw [eval₂_PS_eval₂_C_n0]
          congr 1; funext v; dsimp only [g_up0]; split_ifs <;> simp
        rw [← hcomp]; unfold genUpASer
        have hgen : ∀ (R : MvPolynomial (Vertex 4) K) (m : ℕ), m < 10 →
            PowerSeries.coeff m (eval₂ PowerSeries.C (genUpSer Q x (edge123Curve 10 1000 1 e) i 0) R) =
            PowerSeries.coeff m (eval₂ PowerSeries.C g_up0 R) := by
          intro R; induction R using MvPolynomial.induction_on with
          | C a => intro m _; simp
          | add p q hp hq => intro m hm; simp only [eval₂_add, map_add, hp m hm, hq m hm]
          | mul_X p v hp =>
            intro m hm
            simp only [eval₂_mul, eval₂_X, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun ab hab ↦ ?_
            have hsum := Finset.mem_antidiagonal.mp hab
            rw [hp ab.1 (by omega), hser_agree v ab.2 (by omega)]
        exact hgen _ n hn
      have hA_ex := coeff_eval₂_PS_of_min_wdeg_n0 (fun _ : Pair4 ↦ 1) kA A_up
        (fun m hm ↦ by simpa using hkA_min m hm)
        (fun p : Pair4 ↦ PowerSeries.C (e (Sum.inl (Sum.inr (upEdge5 i p)))) * PowerSeries.X)
        (fun p k hk ↦ by have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0; simp)
      refine ⟨fun k hk ↦ by rw [hA_agree k (by omega)]; exact hA_ex.1 k hk, ?_⟩
      rw [hA_agree kA (by omega), hA_ex.2]
      refine congrArg (fun g ↦ MvPolynomial.eval g A₀) (funext fun p ↦ ?_)
      simp
    -- Extract `coeff (kA + N₀)` of `genUpBSer i * genUpASer j = genUpBSer j * genUpASer i`!
    -- Gives `A₀(up_dz(j)) * B₀(i) = A₀(up_dz(i)) * B₀(j)` for ALL `i, j : Fin 5` and ALL `e : Var25H3 → K`!
    have hcross_AB (e : Var25H3 → K) (i j : Fin 5) :
        MvPolynomial.eval (fun p : Pair4 ↦ e (Sum.inl (Sum.inr (upEdge5 j p)))) A₀ *
          MvPolynomial.eval (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
            | Sum.inl (Sum.inl (Sum.inl ())) => e (Sum.inl (Sum.inl i))
            | Sum.inl (Sum.inl (Sum.inr p)) => e (Sum.inl (Sum.inr (upEdge5 i p)))
            | Sum.inl (Sum.inr q) => -(MvPolynomial.eval x (allDegA Q))⁻¹ *
                MvPolynomial.eval (fun u' ↦ e (Sum.inl u')) (zPolyH3 P₀ (i.succAbove q))
            | Sum.inr q => e (Sum.inr (starEdge5 i q))) F₀ =
        MvPolynomial.eval (fun p : Pair4 ↦ e (Sum.inl (Sum.inr (upEdge5 i p)))) A₀ *
          MvPolynomial.eval (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
            | Sum.inl (Sum.inl (Sum.inl ())) => e (Sum.inl (Sum.inl j))
            | Sum.inl (Sum.inl (Sum.inr p)) => e (Sum.inl (Sum.inr (upEdge5 j p)))
            | Sum.inl (Sum.inr q) => -(MvPolynomial.eval x (allDegA Q))⁻¹ *
                MvPolynomial.eval (fun u' ↦ e (Sum.inl u')) (zPolyH3 P₀ (j.succAbove q))
            | Sum.inr q => e (Sum.inr (starEdge5 j q))) F₀ := by
      have hu0 := coeff_zero_edge123Curve (a := 10) (b := 1000) (c := 1) (by omega) (by omega) le_rfl e
      have hcr := congrArg (PowerSeries.coeff (kA + N₀))
        (allDeg_oneStep_general_series_cross_eq hMA hc hAx (edge123Curve 10 1000 1 e) hu0 i j 0)
      have hmul_lead (a b : Fin 5) :
          PowerSeries.coeff (kA + N₀) (genUpBSer Q x (edge123Curve 10 1000 1 e) a 0 *
            genUpASer Q x (edge123Curve 10 1000 1 e) b) =
          PowerSeries.coeff N₀ (genUpBSer Q x (edge123Curve 10 1000 1 e) a 0) *
            PowerSeries.coeff kA (genUpASer Q x (edge123Curve 10 1000 1 e) b) := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (N₀, kA)]
        · intro pq hpq hne
          have hsum := Finset.mem_antidiagonal.mp hpq
          rcases pq with ⟨p1, p2⟩; dsimp at hsum hne ⊢
          by_cases hp1 : p1 < N₀
          · rw [(hUpB_coeff e a).1 p1 hp1, zero_mul]
          · have hp2 : p2 < kA := by
              by_contra hge; exact hne (Prod.ext (by omega) (by omega))
            rw [(hUpA_coeff e b).1 p2 hp2, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_comm N₀ kA)) h
      rw [hmul_lead i j, hmul_lead j i, (hUpB_coeff e i).2, (hUpB_coeff e j).2,
        (hUpA_coeff e j).2, (hUpA_coeff e i).2] at hcr
      linear_combination hcr
    -- Pick a monomial `m₀ ∈ F₀.support` and let `μ₀ : Fin 4 →₀ ℕ` be its `star_dy` part (`∑ q, μ₀ q ≥ 1`)!
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hF₀_ne
    have hm₀_in : m₀ ∈ (shiftF15H3 Q x).support := by
      have hne := mem_support_iff.mp hm₀; rw [coeff_wHomogPart_n0] at hne
      split_ifs at hne with h; exact mem_support_iff.mpr hne; exact absurd rfl hne
    have hμ₀_pos : ∃ q₀ : Fin 4, m₀ (Sum.inr q₀) ≠ 0 := by
      have h1 := hF15_star_pos m₀ hm₀_in
      by_contra hall; push Not at hall
      have : ∑ q : Fin 4, m₀ (Sum.inr q) = 0 := Finset.sum_eq_zero fun q _ ↦ hall q
      omega
    obtain ⟨q₀, hq₀⟩ := hμ₀_pos
    let μ₀ : Fin 4 →₀ ℕ := m₀.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    -- Define `G_μ₀ ∈ MvPolynomial Var11H3 K` = coefficient of `μ₀` in `F₀`!
    let Gμ : MvPolynomial Var11H3 K :=
      ∑ m ∈ F₀.support.filter (fun m ↦ ∀ q : Fin 4, m (Sum.inr q) = μ₀ q),
        monomial (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) (F₀.coeff m)
    have hGμ_ne : Gμ ≠ 0 := by
      intro h0
      let mL₀ : Var11H3 →₀ ℕ := m₀.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
      have hc0 := congrArg (fun R : MvPolynomial Var11H3 K ↦ R.coeff mL₀) h0
      rw [AddMonoidAlgebra.coeff_zero, coeff_sum, Finset.sum_eq_single m₀] at hc0
      · rw [coeff_monomial, ite_eq_left rfl] at hc0; exact mem_support_iff.mp hm₀ hc0
      · intro s hs hsm
        rw [coeff_monomial, ite_eq_right]
        intro heq; apply hsm
        have hsr := (Finset.mem_filter.mp hs).2
        ext u; cases u with
        | inl v => exact congrArg (fun f : Var11H3 →₀ ℕ ↦ f v) heq
        | inr q => exact hsr q
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm₀, fun _ ↦ rfl⟩) h
    -- Show that for EVERY face `i : Fin 5`, `Gμ` vanishes when evaluated at `(dx_i, up_dz(i), -(eval x allDegA Q)⁻¹ * zPolyH3 P₀ (i.succAbove q))`!
    let cZ : K := -(MvPolynomial.eval x (allDegA Q))⁻¹
    have hcZ_ne : cZ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hAx)
    have hGμ_vanish (i : Fin 5) :
        eval₂ C (fun u : Var11H3 ↦ match u with
          | Sum.inl (Sum.inl ()) => X (Sum.inl i)
          | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 i p))
          | Sum.inr q => zPolyH3 (C cZ * P₀) (i.succAbove q)) Gμ = 0 := by
      -- Pick `j : Fin 5` with `j ≠ i` AND `j ≠ i.succAbove q₀`, so `starEdge5 i q₀` is NOT in `starEdge5 j`!
      obtain ⟨j, hji, hnot_st⟩ : ∃ j : Fin 5, j ≠ i ∧ ∀ q : Fin 4, starEdge5 j q ≠ starEdge5 i q₀ :=
        (by decide : ∀ (i' : Fin 5) (q' : Fin 4), ∃ j' : Fin 5, j' ≠ i' ∧ ∀ q : Fin 4, starEdge5 j' q ≠ starEdge5 i' q') i q₀
      -- Define `A_j ∈ MvPolynomial Var15H3 K` = `A₀(up_dz(j))` (nonzero!).
      let embA : Pair4 → Var15H3 := fun p ↦ Sum.inr (upEdge5 j p)
      have hembA : Function.Injective embA := fun p₁ p₂ h ↦
        (by decide : ∀ j' : Fin 5, Function.Injective (upEdge5 j')) j (Sum.inr.inj h)
      let Aj : MvPolynomial Var15H3 K := rename embA A₀
      have hAj_ne : Aj ≠ 0 := fun h0 ↦
        hA₀_ne ((MvPolynomial.rename_injective embA hembA) (by rw [map_zero]; exact h0))
      -- Show `Aj * eval_i(Gμ) = 0` by evaluating at every `e15 : Var15H3 → K` and comparing `Edge5`-monomials in `dy`!
      have hprod0 : Aj * eval₂ C (fun u : Var11H3 ↦ match u with
          | Sum.inl (Sum.inl ()) => X (Sum.inl i)
          | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 i p))
          | Sum.inr q => zPolyH3 (C cZ * P₀) (i.succAbove q)) Gμ = 0 := by
        refine MvPolynomial.funext fun e15 ↦ ?_
        rw [map_mul, map_zero]
        -- Build the `MvPolynomial Edge5 K` polynomials `Bi_dy` and `Bj_dy` for fixed `e15`!
        let f_val (a : Fin 5) : Var11H3 → K := fun u ↦ match u with
          | Sum.inl (Sum.inl ()) => e15 (Sum.inl a)
          | Sum.inl (Sum.inr p) => e15 (Sum.inr (upEdge5 a p))
          | Sum.inr q => cZ * MvPolynomial.eval e15 (zPolyH3 P₀ (a.succAbove q))
        let B_dy (a : Fin 5) : MvPolynomial Edge5 K :=
          eval₂ C (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
            | Sum.inl v => C (f_val a v)
            | Sum.inr q => X (starEdge5 a q)) F₀
        let cAj : K := MvPolynomial.eval (fun p : Pair4 ↦ e15 (Sum.inr (upEdge5 j p))) A₀
        let cAi : K := MvPolynomial.eval (fun p : Pair4 ↦ e15 (Sum.inr (upEdge5 i p))) A₀
        have hdy_eq : C cAj * B_dy i = C cAi * B_dy j := by
          refine MvPolynomial.funext fun dy ↦ ?_
          rw [map_mul, map_mul, eval_C, eval_C]
          have hB_ev (a : Fin 5) : MvPolynomial.eval dy (B_dy a) =
              MvPolynomial.eval (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
                | Sum.inl v => f_val a v
                | Sum.inr q => dy (starEdge5 a q)) F₀ := by
            dsimp only [B_dy]; rw [eval_eval₂]
            have hid : (MvPolynomial.eval dy).comp C = RingHom.id K := by ext c; simp
            rw [hid]; change MvPolynomial.eval _ F₀ = _
            refine congrArg (fun g ↦ MvPolynomial.eval g F₀) (funext fun u ↦ ?_)
            cases u <;> simp
          rw [hB_ev i, hB_ev j]
          have hcr := hcross_AB (Sum.elim e15 dy) i j
          have hfi : (fun u : Var11H3 ⊕ Fin 4 ↦ match u with | Sum.inl v => f_val i v | Sum.inr q => dy (starEdge5 i q)) =
              (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
                | Sum.inl (Sum.inl (Sum.inl ())) => Sum.elim e15 dy (Sum.inl (Sum.inl i))
                | Sum.inl (Sum.inl (Sum.inr p)) => Sum.elim e15 dy (Sum.inl (Sum.inr (upEdge5 i p)))
                | Sum.inl (Sum.inr q) => -(MvPolynomial.eval x (allDegA Q))⁻¹ *
                    MvPolynomial.eval (fun u' ↦ Sum.elim e15 dy (Sum.inl u')) (zPolyH3 P₀ (i.succAbove q))
                | Sum.inr q => Sum.elim e15 dy (Sum.inr (starEdge5 i q))) := by
            funext u; rcases u with ((⟨⟩ | p) | q) | q <;> rfl
          have hfj : (fun u : Var11H3 ⊕ Fin 4 ↦ match u with | Sum.inl v => f_val j v | Sum.inr q => dy (starEdge5 j q)) =
              (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
                | Sum.inl (Sum.inl (Sum.inl ())) => Sum.elim e15 dy (Sum.inl (Sum.inl j))
                | Sum.inl (Sum.inl (Sum.inr p)) => Sum.elim e15 dy (Sum.inl (Sum.inr (upEdge5 j p)))
                | Sum.inl (Sum.inr q) => -(MvPolynomial.eval x (allDegA Q))⁻¹ *
                    MvPolynomial.eval (fun u' ↦ Sum.elim e15 dy (Sum.inl u')) (zPolyH3 P₀ (j.succAbove q))
                | Sum.inr q => Sum.elim e15 dy (Sum.inr (starEdge5 j q))) := by
            funext u; rcases u with ((⟨⟩ | p) | q) | q <;> rfl
          rw [hfi, hfj]; exact hcr
        -- Extract `coeff` of `μ_edge := Finsupp.mapDomain (starEdge5 i) μ₀` on both sides!
        let μ_edge : Edge5 →₀ ℕ := Finsupp.mapDomain (starEdge5 i) μ₀
        have hst_inj : Function.Injective (starEdge5 i) :=
          (by decide : ∀ i' : Fin 5, Function.Injective (starEdge5 i')) i
        have hc_eq := congrArg (fun R : MvPolynomial Edge5 K ↦ R.coeff μ_edge) hdy_eq
        rw [coeff_C_mul, coeff_C_mul] at hc_eq
        -- RHS coeff is `0` because `μ_edge (starEdge5 i q₀) = μ₀ q₀ ≠ 0`, while `B_dy j` has `degreeOf (starEdge5 i q₀) = 0`!
        have hRHS0 : (B_dy j).coeff μ_edge = 0 := by
          dsimp only [B_dy]; rw [F₀.as_sum, eval₂_sum, coeff_sum]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [eval₂_monomial]
          have hdeg0 : (C (F₀.coeff m) * m.prod fun u d ↦ (match u with
              | Sum.inl v => (C (f_val j v) : MvPolynomial Edge5 K)
              | Sum.inr q => X (starEdge5 j q)) ^ d).degreeOf (starEdge5 i q₀) = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
            rw [degreeOf_C, zero_add, Finsupp.prod]
            have hpr : ∀ t : Finset (Var11H3 ⊕ Fin 4),
                (∏ u ∈ t, (match u with
                  | Sum.inl v => (C (f_val j v) : MvPolynomial Edge5 K)
                  | Sum.inr q => X (starEdge5 j q)) ^ m u).degreeOf (starEdge5 i q₀) = 0 := by
              intro t; induction t using Finset.induction_on with
              | empty => simp
              | insert a w ha ih =>
                rw [Finset.prod_insert ha]
                refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
                have hb0 : (match a with
                    | Sum.inl v => (C (f_val j v) : MvPolynomial Edge5 K)
                    | Sum.inr q => X (starEdge5 j q)).degreeOf (starEdge5 i q₀) = 0 := by
                  cases a with
                  | inl v => simp
                  | inr q => rw [degreeOf_X, ite_eq_right (hnot_st q).symm]
                have hp0 : ∀ n : ℕ, ((match a with
                    | Sum.inl v => (C (f_val j v) : MvPolynomial Edge5 K)
                    | Sum.inr q => X (starEdge5 j q)) ^ n).degreeOf (starEdge5 i q₀) = 0 := by
                  intro n; induction n with
                  | zero => simp
                  | succ k ihk => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ihk, hb0]))
                rw [hp0 (m a), ih]
            exact (hpr m.support).le
          by_contra hne
          have hle := (monomial_le_degreeOf (starEdge5 i q₀) (mem_support_iff.mpr hne)).trans hdeg0.le
          have hpos : μ_edge (starEdge5 i q₀) = m₀ (Sum.inr q₀) := by
            dsimp only [μ_edge, μ₀]; rw [Finsupp.mapDomain_apply_of_injective hst_inj]; rfl
          rw [hpos] at hle; exact hq₀ (Nat.eq_zero_of_le_zero hle)
        -- LHS coeff is `eval (f_val i) Gμ`!
        have hLHS_eq : (B_dy i).coeff μ_edge = MvPolynomial.eval (f_val i) Gμ := by
          dsimp only [B_dy, Gμ]
          conv_lhs => rw [F₀.as_sum]
          rw [eval₂_sum, coeff_sum, map_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [eval₂_monomial]
          -- Separate `m` into its `Sum.inl` scalar product and its `Sum.inr` `Edge5` monomial!
          let mL : Var11H3 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          let mR : Fin 4 →₀ ℕ := m.comapDomain Sum.inr (Set.injOn_of_injective Sum.inr_injective)
          have hprod_split : (m.prod fun u d ↦ (match u with
              | Sum.inl v => (C (f_val i v) : MvPolynomial Edge5 K)
              | Sum.inr q => X (starEdge5 i q)) ^ d) =
              C (mL.prod fun v d ↦ f_val i v ^ d) * monomial (Finsupp.mapDomain (starEdge5 i) mR) 1 := by
            rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun v _ ↦ by simp [mL]
          rw [hprod_split, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
          by_cases hR : ∀ q : Fin 4, m (Sum.inr q) = μ₀ q
          · have hmR_eq : mR = μ₀ := by ext q; exact hR q
            rw [if_pos hR, if_pos (by simp [μ_edge, hmR_eq]), eval_monomial]
          · have hmR_ne : Finsupp.mapDomain (starEdge5 i) mR ≠ μ_edge := by
              intro heq; apply hR; intro q
              have := congrArg (fun f : Edge5 →₀ ℕ ↦ f (starEdge5 i q)) heq
              dsimp only [μ_edge] at this
              rw [Finsupp.mapDomain_apply_of_injective hst_inj, Finsupp.mapDomain_apply_of_injective hst_inj] at this
              exact this
            rw [if_neg hR, if_neg hmR_ne]
        rw [hRHS0, mul_zero, hLHS_eq] at hc_eq
        -- Connect `eval e15 Aj = cAj` and `eval e15 (eval₂ C ... Gμ) = eval (f_val i) Gμ`!
        have hAj_ev : MvPolynomial.eval e15 Aj = cAj := by
          dsimp only [Aj, cAj, embA]; rw [eval_rename]; rfl
        have hG_ev : MvPolynomial.eval e15 (eval₂ C (fun u : Var11H3 ↦ match u with
            | Sum.inl (Sum.inl ()) => X (Sum.inl i)
            | Sum.inl (Sum.inr p) => X (Sum.inr (upEdge5 i p))
            | Sum.inr q => zPolyH3 (C cZ * P₀) (i.succAbove q)) Gμ) = MvPolynomial.eval (f_val i) Gμ := by
          rw [eval_eval₂]
          have hid : (MvPolynomial.eval e15).comp C = RingHom.id K := by ext c; simp
          rw [hid]; change MvPolynomial.eval _ Gμ = _
          refine congrArg (fun g ↦ MvPolynomial.eval g Gμ) (funext fun u ↦ ?_)
          rcases u with (⟨⟩ | p) | q
          · simp [f_val]
          · simp [f_val]
          · dsimp only [f_val, zPolyH3]; rw [eval₂_mul, eval₂_C, map_mul, eval_C]
        rw [hAj_ev, hG_ev]; exact hc_eq
      exact (mul_eq_zero.mp hprod0).resolve_left hAj_ne
    -- Apply `eq_zero_of_eval_H3_all_faces` to `C cZ * P₀` and `Gμ`!
    have hP₀'_ne : C cZ * P₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hcZ_ne) hP₀_ne
    have hP₀'_MA : IsMA (C cZ * P₀) := fun u ↦
      (degreeOf_mul_le u _ _).trans (by rw [degreeOf_C, zero_add]; exact hP₀_MA u)
    have hP₀'_rpos : ∃ q : Fin 4, pderiv (Sum.inr q) (C cZ * P₀) ≠ 0 := by
      obtain ⟨q, hq⟩ := hP₀_rpos
      refine ⟨q, ?_⟩
      rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      exact mul_ne_zero (C_ne_zero.mpr hcZ_ne) hq
    have hP₀'_c1 (c : K) (dz : Fin 4 → K) :
        MvPolynomial.eval (fun u : Var8H3 ↦ match u with | Sum.inl _ => c | Sum.inr q => dz q) (C cZ * P₀) = 0 := by
      rw [map_mul, eval_C, hP₀_c1, mul_zero]
    exact hGμ_ne (eq_zero_of_eval_H3_all_faces hP₀'_ne hP₀'_MA hP₀'_rpos hP₀'_c1 Gμ hGμ_vanish)
  -- Propagate `shiftF15H3 Q ![y 0, y 1, y 2, 0] = 0` from `R3 ≠ 0` to `killVarBT top4V Q = 0`!
  have hkill : killVarBT top4V Q = 0 := by
    refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero]
    obtain ⟨y, hy⟩ : ∃ y : Fin 3 → K, MvPolynomial.eval y R3 ≠ 0 := by
      by_contra hall; push Not at hall; exact hR3_ne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
    have he := congrArg (MvPolynomial.eval (fun u : Var11H3 ⊕ Fin 4 ↦ match u with
      | Sum.inl (Sum.inl (Sum.inl ())) => f bot4V - y 1
      | Sum.inl (Sum.inl (Sum.inr p)) => f (pair4ToVertex p)
      | Sum.inl (Sum.inr q) => f (lagW3 q)
      | Sum.inr q => f (singV q) - y 2)) (hF15_zero y hy)
    rw [map_zero, eval_shiftF15H3] at he
    have hprof : prof0w1w2w3 ((![y 0, y 1, y 2, 0] : Fin 4 → K) 1 + (f bot4V - y 1))
        (fun q ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 2 + (f (singV q) - y 2))
        (fun p ↦ (![y 0, y 1, y 2, 0] : Fin 4 → K) 3 + f (pair4ToVertex p)) (fun q ↦ f (lagW3 q)) =
        Function.update f top4V 0 := by
      funext v; unfold prof0w1w2w3
      by_cases htop : v = top4V
      · subst htop
        have hw4 : weight (top4V : Vertex 4) = 4 := by decide
        simp [hw4]
      · rw [Function.update_of_ne htop]
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v htop
        have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 := by omega
        rcases hc4 with h0 | h1 | h2 | h3
        · have hv0 := eq_bot4V_of_weight_zero_w2 v h0; subst hv0; simp [h0]
        · simp [h1, singV_singCoord4 h1]
        · simp [h2, pair4ToVertex_vertexToPair4 h2]
        · simp [h3, lagW3_missCoord4 h3]
    have hkill_eq : MvPolynomial.eval (Function.update f top4V 0) (killVarBT top4V Q) =
        MvPolynomial.eval f (killVarBT top4V Q) := by
      rw [eval_killVarBT, eval_killVarBT]; simp
    dsimp only at he
    rw [hprof, hkill_eq] at he; exact he
  exact false_of_killVarBT_top4V_eq_zero hMA hIrr hFS hkill

end Layer1PeelH3

end IntegrableSystems.BHCC.GlobalO1Branch2W2
