module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroDual
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2BoundaryGlobal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthGlobal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Defect
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoBase
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# World II, Subcase S2, `DoublePoleVanish`: Unified `r ≥ 2` Across ALL Nonempty `W₃`-Supports (`World2S2FlatBotRevS2PartialW3R1Uniform`)

100% pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
proof of the single uniform `r = 1` exclusion theorem (**Theorem 1** of
`docs/conjectures/o1-s2-dpv-partialw3-uniform.md`):

- **`layeredGradG_w2_zero_of_nonempty_W3`**: for EVERY `DoublePoleVanishData Q` with
  `∃ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0`, the pole `W₂`-gradient
  `layeredGradG (complementPoly Q)` vanishes identically on `GenericPoleTriple`!
- **`two_le_globalMinOrderBT_of_nonempty_W3`**: consequently,
  `2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1`
  holds unconditionally for EVERY nonempty `W₃`-support (all 15 nonempty subsets of `Fin 4`,
  simultaneously closing ALL 8/8 `r = 1` orbits of `DoublePoleVanishPartialW3Cover` — including
  `{0, 1}`, `{0}`, `{1}` — and by `Q ↔ complementPoly Q` duality yielding `2 ≤ globalMinOrderBT`
  on BOTH sides `Q` and `R`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function (update update_self update_of_ne update_eq_self update_apply)
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV revVertex revDirPoly revVertex_lagW3)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- Internal 6-field pole-vanishing package on a single polynomial `Q` (strictly private helper,
NOT a new public wrapper `Prop`). Obtained immediately for `complementPoly Q` from
`DoublePoleVanishData Q` and closed under `revDirPoly`. -/
private structure PoleR1Data (Q : MvPolynomial (Vertex 4) K) : Prop where
  hQ : IsBHCCPoly Q
  hα : allDegAlpha Q ≠ 0
  hΔ : allDegDisc Q = 0
  hW0 : wronskian0 Q = 0
  hW0R : wronskian0 (complementPoly Q) = 0
  hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
    topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0

private theorem poleR1Data_revDirPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) :
    PoleR1Data (revDirPoly Q) :=
  { hQ := isBHCCPoly_revDirPoly h.hQ
    hα := by rw [allDegAlpha_revDirPoly]; exact h.hα
    hΔ := by rw [allDegDisc_revDirPoly, h.hΔ]
    hW0 := by rw [wronskian0_revDirPoly, h.hW0]
    hW0R := by rw [wronskian0_complementPoly_revDirPoly, h.hW0R]
    hvanQ := fun x₀ x₁ x₂ hg ↦ by
      rw [genericPoleTriple_revDirPoly_iff] at hg
      have hv := h.hvanQ x₀ x₁ x₂ hg
      simp only [topA_revDirPoly, topB_revDirPoly, hv.1, hv.2, map_zero, and_self] }

private theorem poleR1Data_of_dpv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) :
    PoleR1Data (complementPoly Q) :=
  { hQ := isBHCCPoly_complementPoly_iff.mpr h.hQ
    hα := fun h0 ↦ h.hα (by
      rw [allDegAlpha_complementPoly] at h0
      exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
    hΔ := by
      unfold allDegDisc
      rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
        allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
      have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
        have hΔ := h.hΔ; unfold allDegDisc at hΔ; linear_combination hΔ
      rw [hc, map_zero]
    hW0 := h.hW0R
    hW0R := by rw [complementPoly_involutive]; exact h.hW0
    hvanQ := h.hvanR }

private theorem eval_w2MidPolyQ_eq_layeredGradG_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (m : Fin 3 → K) (hm : eval m (allDegAlpha Q) ≠ 0) (r : Fin 6) :
    eval m (w2MidPolyQ Q r) =
      layeredGradG Q (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) (m 0) (m 1) (m 2) (w2V r) := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  set x₀_star := -eval m (allDegGamma Q) / eval m (allDegAlpha Q)
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple Q x₀_star (m 0) (m 1) := by
    refine ⟨m 2, by rw [hm']; exact hm, ?_⟩
    rw [hm']; dsimp only [x₀_star]; field_simp [hm]; ring
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanQ x₀_star (m 0) (m 1) hgen
  have hA0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) (pderiv top4V Q) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0) Q = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCQ.multiAffine x₀_star (m 0) (m 1) (m 2)
    hA0 hB0 (w2V r), ← eval_w2MidPolyQ Q r ![m 0, m 1, m 2], hm']

/-! ### Section 1: `r = 1` `polePath` Engine & Diagonal `botTopDisc` Derivative Kill -/

private theorem topA_degreeOf_le {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (m : Fin 4) : (topA P x₀ x₁ x₂).degreeOf m ≤ 1 :=
  isMultiAffine_topA hMA x₀ x₁ x₂ m

private theorem topB_degreeOf_le {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (m : Fin 4) : (topB P x₀ x₁ x₂).degreeOf m ≤ 1 :=
  isMultiAffine_topB hMA x₀ x₁ x₂ m

private theorem pderiv_killVarBT_of_ne {σ : Type*} [DecidableEq σ] {v w : σ} (hne : v ≠ w)
    (P : MvPolynomial σ K) :
    pderiv v (killVarBT w P) = killVarBT w (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [killVarBT]
  | add p q hp hq =>
    unfold killVarBT at hp hq ⊢
    rw [eval₂_add, map_add, map_add, eval₂_add, hp, hq]
  | mul_X p u ih =>
    unfold killVarBT at ih ⊢
    by_cases huw : u = w
    · subst huw
      rw [eval₂_mul, eval₂_X, update_self, mul_zero, map_zero,
        pderiv_mul, pderiv_X, Pi.single_eq_of_ne hne.symm, eval₂_add, eval₂_mul, eval₂_mul,
        eval₂_X, update_self, eval₂_zero, mul_zero, mul_zero, add_zero]
    · rw [eval₂_mul, eval₂_X, update_of_ne huw, pderiv_mul, pderiv_mul,
        eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, update_of_ne huw, ih, pderiv_X]
      by_cases huv : u = v
      · subst huv; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne huv]

private theorem pderiv_eq_zero_of_degreeOf_zero {σ : Type*} [DecidableEq σ] {v : σ}
    {P : MvPolynomial σ K} (h0 : P.degreeOf v = 0) : pderiv v P = 0 := by
  ext (m : σ →₀ ℕ)
  have hlt : P.degreeOf v < (m + Finsupp.single v (1 : ℕ)) v := by
    rw [h0, Finsupp.add_apply, Finsupp.single_eq_same]; omega
  have hmem : m + Finsupp.single v (1 : ℕ) ∉ P.support := fun hm ↦
    not_le.mpr hlt (MvPolynomial.le_degreeOf_of_mem_support v hm)
  simp [coeff_pderiv, Finsupp.notMem_support_iff.mp hmem]

private theorem eval_revDirPoly_wc (P : MvPolynomial (Vertex 4) K) (x : Vertex 4 → K) :
    eval x (revDirPoly P) = eval (x ∘ revVertex) P :=
  eval_rename revVertex x P

private theorem pderiv_revDirPoly_wc (v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    pderiv v (revDirPoly P) = revDirPoly (pderiv (revVertex v) P) := by
  have hinv : Function.Involutive (revVertex : Vertex 4 → Vertex 4) := fun u ↦ by revert u; decide
  have hinj : Function.Injective (revVertex : Vertex 4 → Vertex 4) :=
    Function.LeftInverse.injective hinv
  have h1 := pderiv_rename (f := revVertex) hinj (revVertex v) P
  rwa [hinv] at h1

private theorem det_fin_four_wc (M : Matrix (Fin 4) (Fin 4) K) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  have hsucc : (Fin.succ (0 : Fin 3) = (1 : Fin 4)) ∧ (Fin.succ (1 : Fin 3) = (2 : Fin 4)) ∧
      (Fin.succ (2 : Fin 3) = (3 : Fin 4)) := by decide
  have hsa :
      ((0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3) ∧
      ((1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3) ∧
      ((2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3) ∧
      ((3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2) := by decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hsucc.1, hsucc.2.1, hsucc.2.2,
    hsa.1.1, hsa.1.2.1, hsa.1.2.2, hsa.2.1.1, hsa.2.1.2.1, hsa.2.1.2.2,
    hsa.2.2.1.1, hsa.2.2.1.2.1, hsa.2.2.1.2.2, hsa.2.2.2.1, hsa.2.2.2.2.1, hsa.2.2.2.2.2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl]
  ring

private theorem castSucc_two_wc : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl

private theorem add_eq_zero_wc {a b : K} (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  rw [ha, hb, add_zero]

private theorem v5_eq_iff (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool) :
    (![a0, a1, a2, a3, a4] : Vertex 5) = ![b0, b1, b2, b3, b4] ↔
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem vec3_mk0_wc {α : Type*} (a b c : α) (h : 0 < 3) : (![a, b, c] : Fin 3 → α) ⟨0, h⟩ = a := rfl
private theorem vec3_mk1_wc {α : Type*} (a b c : α) (h : 1 < 3) : (![a, b, c] : Fin 3 → α) ⟨1, h⟩ = b := rfl
private theorem vec3_mk2_wc {α : Type*} (a b c : α) (h : 2 < 3) : (![a, b, c] : Fin 3 → α) ⟨2, h⟩ = c := rfl
private theorem vec4_3_wc {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
private theorem vec4_mk0_wc {α : Type*} (a b c d : α) (h : 0 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨0, h⟩ = a := rfl
private theorem vec4_mk1_wc {α : Type*} (a b c d : α) (h : 1 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨1, h⟩ = b := rfl
private theorem vec4_mk2_wc {α : Type*} (a b c d : α) (h : 2 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨2, h⟩ = c := rfl
private theorem vec4_mk3_wc {α : Type*} (a b c d : α) (h : 3 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨3, h⟩ = d := rfl

private theorem ins_w2V_eq_vec (m : Fin 5) (r : Fin 6) :
    (Fin.insertNth m false (w2V r) : Vertex 5) =
      match m, r with
      | 0, 0 => ![false, false, false, true, true]
      | 0, 1 => ![false, false, true, false, true]
      | 0, 2 => ![false, false, true, true, false]
      | 0, 3 => ![false, true, false, false, true]
      | 0, 4 => ![false, true, false, true, false]
      | 0, 5 => ![false, true, true, false, false]
      | 1, 0 => ![false, false, false, true, true]
      | 1, 1 => ![false, false, true, false, true]
      | 1, 2 => ![false, false, true, true, false]
      | 1, 3 => ![true, false, false, false, true]
      | 1, 4 => ![true, false, false, true, false]
      | 1, 5 => ![true, false, true, false, false]
      | 2, 0 => ![false, false, false, true, true]
      | 2, 1 => ![false, true, false, false, true]
      | 2, 2 => ![false, true, false, true, false]
      | 2, 3 => ![true, false, false, false, true]
      | 2, 4 => ![true, false, false, true, false]
      | 2, 5 => ![true, true, false, false, false]
      | 3, 0 => ![false, false, true, false, true]
      | 3, 1 => ![false, true, false, false, true]
      | 3, 2 => ![false, true, true, false, false]
      | 3, 3 => ![true, false, false, false, true]
      | 3, 4 => ![true, false, true, false, false]
      | 3, 5 => ![true, true, false, false, false]
      | 4, 0 => ![false, false, true, true, false]
      | 4, 1 => ![false, true, false, true, false]
      | 4, 2 => ![false, true, true, false, false]
      | 4, 3 => ![true, false, false, true, false]
      | 4, 4 => ![true, false, true, false, false]
      | 4, 5 => ![true, true, false, false, false] := by
  revert m r; decide

private theorem ins_singV_eq_vec (m : Fin 5) (p : Fin 4) :
    (Fin.insertNth m false (singV p) : Vertex 5) =
      match m, p with
      | 0, 0 => ![false, true, false, false, false]
      | 0, 1 => ![false, false, true, false, false]
      | 0, 2 => ![false, false, false, true, false]
      | 0, 3 => ![false, false, false, false, true]
      | 1, 0 => ![true, false, false, false, false]
      | 1, 1 => ![false, false, true, false, false]
      | 1, 2 => ![false, false, false, true, false]
      | 1, 3 => ![false, false, false, false, true]
      | 2, 0 => ![true, false, false, false, false]
      | 2, 1 => ![false, true, false, false, false]
      | 2, 2 => ![false, false, false, true, false]
      | 2, 3 => ![false, false, false, false, true]
      | 3, 0 => ![true, false, false, false, false]
      | 3, 1 => ![false, true, false, false, false]
      | 3, 2 => ![false, false, true, false, false]
      | 3, 3 => ![false, false, false, false, true]
      | 4, 0 => ![true, false, false, false, false]
      | 4, 1 => ![false, true, false, false, false]
      | 4, 2 => ![false, false, true, false, false]
      | 4, 3 => ![false, false, false, true, false] := by
  revert m p; decide

private theorem wt_w2V_wc (r : Fin 6) : Cube.weight (w2V r) = 2 := by revert r; decide
private theorem w2V_ne_top4V_wc (r : Fin 6) : w2V r ≠ top4V := by revert r; decide
private theorem wt_lagW3_wc (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide
private theorem lagW3_ne_top4V_wc (q : Fin 4) : lagW3 q ≠ top4V := by revert q; decide
private theorem lagW3Idx_lagW3_wc (q : Fin 4) : lagW3Idx (lagW3 q) = q := by revert q; decide
private theorem lagW3_lagW3Idx_wc (v : Vertex 4) (h3 : Cube.weight v = 3) :
    v = lagW3 (lagW3Idx v) := by revert v h3; decide
private theorem wt_revVertex_wc (u : Vertex 4) :
    Cube.weight (revVertex u) = Cube.weight u := by revert u; decide
private theorem succAbove_two_eq_three_wc (j : Fin 4) (hj3 : j ≠ 3) :
    j.succAbove (2 : Fin 3) = 3 := by revert j hj3; decide

private theorem coeff_mul_zero_wc (f g : PowerSeries K) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp [PowerSeries.coeff_mul]

private theorem coeff_mul_one_wc (f g : PowerSeries K) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private theorem eval_aeval_wc {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f P) = eval (fun i ↦ eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval₂_aeval_wc {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (g : τ → PowerSeries K) :
    eval₂ PowerSeries.C g (aeval f P) = eval₂ PowerSeries.C (fun i ↦ eval₂ PowerSeries.C g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, eval₂_mul, aeval_X, eval₂_X, ih]

private theorem coeff_zero_eval₂_wc (P : MvPolynomial (Vertex 4) K) (s : Vertex 4 → PowerSeries K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C s P) = eval (fun v ↦ PowerSeries.coeff 0 (s v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v ih => simp [map_mul, coeff_mul_zero_wc, ih]

private theorem coeff_one_eval₂_wc (P : MvPolynomial (Vertex 4) K) (s : Vertex 4 → PowerSeries K) :
    PowerSeries.coeff 1 (eval₂ PowerSeries.C s P) =
      ∑ v : Vertex 4,
        eval (fun w ↦ PowerSeries.coeff 0 (s w)) (pderiv v P) * PowerSeries.coeff 1 (s v) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by simp only [map_add]; ring
  | mul_X p v ih =>
    rw [eval₂_mul, eval₂_X, coeff_mul_one_wc, coeff_zero_eval₂_wc, ih, Finset.sum_mul]
    have hterm (w : Vertex 4) :
        eval (fun u ↦ PowerSeries.coeff 0 (s u)) (pderiv w (p * X v)) * PowerSeries.coeff 1 (s w) =
          eval (fun u ↦ PowerSeries.coeff 0 (s u)) (pderiv w p) * PowerSeries.coeff 1 (s w) *
            PowerSeries.coeff 0 (s v) +
          if w = v then eval (fun u ↦ PowerSeries.coeff 0 (s u)) p * PowerSeries.coeff 1 (s v) else 0 := by
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, eval_X]
      by_cases hwv : w = v
      · subst hwv; simp [Pi.single_eq_same]; ring
      · simp [hwv]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private theorem wt_ins_false_wc (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
  revert m v; decide

private theorem wt_ins_true_wc (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by
  revert m v; decide

private theorem wt5_eq_wc (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

private theorem miss_ins_true_wc (j : Fin 5) (v : Vertex 4) (h : Cube.weight v = 3) :
    missCoord (Fin.insertNth j true v) = j.succAbove (PoleJetGood.lagIdx v) := by
  revert j v; decide

private theorem lagIdx_eq_lagW3Idx_wc (v : Vertex 4) (h : Cube.weight v = 3) :
    PoleJetGood.lagIdx v = lagW3Idx v := by
  revert v h; decide

private theorem eq_bot4V_of_wt0_wc (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_wc (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem bot4V_ne_top4V_wc : (bot4V : Vertex 4) ≠ top4V := by decide

private theorem bot5_eq_ins_false_wc (m : Fin 5) :
    (Fin.insertNth m false bot4V : Vertex 5) = (fun _ ↦ false) := by
  revert m; decide

private def bot5W : Vertex 5 := fun _ ↦ false

private theorem polePath_lowSub_wc (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) :
    (fun v ↦ eval₂ PowerSeries.C (polePath Q x η) (lowSub m v)) =
      linSer (poleZ x) (lowEta η m) := by
  funext v
  unfold lowSub linSer lowEta
  by_cases hv : v = top4V
  · subst hv; simp [poleZ, weightFin5_top4V]
  · simp only [hv, dite_false, ite_false, eval₂_X, polePath]
    congr 2
    unfold oneStepBg5 poleZ
    have h4 : (weightFin5 v : ℕ) ≠ 4 := fun h ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h))
    have hw : (⟨Cube.weight (Fin.insertNth m false v : Vertex 5),
        by have := lower4_of_ne_top m hv; omega⟩ : Fin 5) = weightFin5 v := by
      ext; simp [wt_ins_false_wc, wt5_eq_wc]
    simp only [hw]
    generalize weightFin5 v = k at h4
    fin_cases k <;> first | rfl | exact absurd rfl h4

private theorem eval_lowSub_wc (b : InitialData 4 K) (m : Fin 5) :
    (fun v ↦ eval b (lowSub m v)) = lower4 b m := by
  funext v
  unfold lowSub lower4 ext0
  by_cases hv : v = top4V
  · subst hv
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [this]
  · simp [hv, lower4_of_ne_top m hv]

private theorem lowerA4_eq_aeval_wc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerA4 (polyFn Q) m = aeval (lowSub m) (pderiv top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_wc, eval_lowSub_wc, eval_lowerA4 (multiAffine4_polyFn hMA)]
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b m) 1
  linear_combination h1

private theorem lowerB4_eq_aeval_wc [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerB4 (polyFn Q) m = aeval (lowSub m) (killVarBT top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_wc, eval_lowSub_wc, eval_lowerB4 (multiAffine4_polyFn hMA), eval_killVarBT]
  have htop : lower4 b m top4V = 0 := by
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [lower4, ext0, this]
  rw [← htop, update_eq_self]
  rfl

private theorem botTopC11_mul_B_sub_C10_mul_A_wc {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) :
    botTopC11 Q * killVarBT top4V Q - botTopC10 Q * pderiv top4V Q = botTopDisc Q := by
  rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA]
  unfold botTopDisc; ring

/-- Pure power-series extraction of the `O(ε⁰)` lower solve at a layered pole point when `D(0) = 0`. -/
private theorem pole_r1_lower_alg {A B u w D E : PowerSeries K} {τ : K}
    (hid : u * B - w * A = D) (hE : E = u * PowerSeries.C τ + w)
    (hA0 : PowerSeries.coeff 0 A = 0) (hA1 : PowerSeries.coeff 1 A ≠ 0)
    (hu0 : PowerSeries.coeff 0 u ≠ 0) (hE0 : PowerSeries.coeff 0 E = 0)
    (hD0 : PowerSeries.coeff 0 D = 0) :
    PowerSeries.coeff 0 B = 0 ∧
    PowerSeries.coeff 0 (-divX B * (divX A)⁻¹) =
      τ - PowerSeries.coeff 1 D / (PowerSeries.coeff 0 u * PowerSeries.coeff 1 A) := by
  have c0 := congrArg (PowerSeries.coeff 0) hid
  have c1 := congrArg (PowerSeries.coeff 1) hid
  have e0 := congrArg (PowerSeries.coeff 0) hE
  simp only [map_sub, map_add, PowerSeries.coeff_mul_C, coeff_mul_zero_wc, coeff_mul_one_wc] at c0 c1 e0
  rw [hA0, hD0, mul_zero, sub_zero] at c0
  have hB0 : PowerSeries.coeff 0 B = 0 := (mul_eq_zero.mp c0).resolve_left hu0
  rw [hE0] at e0
  have hw0 : PowerSeries.coeff 0 w = -PowerSeries.coeff 0 u * τ := by linear_combination -e0
  rw [hA0, hB0, mul_zero, add_zero, mul_zero, add_zero, hw0] at c1
  have hB1 : PowerSeries.coeff 1 B =
      (PowerSeries.coeff 1 D - PowerSeries.coeff 0 u * τ * PowerSeries.coeff 1 A) /
        PowerSeries.coeff 0 u := by
    rw [eq_div_iff hu0]; linear_combination c1
  have hqA0 : PowerSeries.constantCoeff (divX A) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divX]; exact hA1
  have hinv0 : PowerSeries.coeff 0 (divX A)⁻¹ = (PowerSeries.coeff 1 A)⁻¹ := by
    have h1 := congrArg (PowerSeries.coeff 0) (PowerSeries.mul_inv_cancel (divX A) hqA0)
    rw [coeff_mul_zero_wc, coeff_divX, PowerSeries.coeff_zero_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  refine ⟨hB0, ?_⟩
  rw [coeff_mul_zero_wc, map_neg, coeff_divX, hinv0, hB1]
  field_simp [hu0, hA1]; ring

/-- Weight-1 and weight-2 `∇A` linear form on lower face `m` of `polePath Q x η`. -/
private def poleCW (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) (η : Vertex 5 → K) : K :=
  ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2),
    eval (poleZ x) (pderiv v (pderiv top4V Q)) * η (Fin.insertNth m false v)

/-- Weight-2 `∇(botTopDisc Q)` linear form on lower face `m` of `polePath Q x η`. -/
private def poleDW (Q : MvPolynomial (Vertex 4) K) (m3 : Fin 3 → K) (m : Fin 5) (η : Vertex 5 → K) : K :=
  ∑ r : Fin 6, eval m3 (w2MidPolyQ Q r) * η (Fin.insertNth m false (w2V r))

private theorem poleCW_add (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η₁ η₂ : Vertex 5 → K) :
    poleCW Q x m (fun M ↦ η₁ M + η₂ M) = poleCW Q x m η₁ + poleCW Q x m η₂ := by
  unfold poleCW; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

private theorem poleCW_smul (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (c : K) (η : Vertex 5 → K) :
    poleCW Q x m (fun M ↦ c * η M) = c * poleCW Q x m η := by
  unfold poleCW; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

private theorem poleCW_sum {ι : Type*} (s : Finset ι) (Q : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (m : Fin 5) (f : ι → Vertex 5 → K) :
    poleCW Q x m (fun M ↦ ∑ i ∈ s, f i M) = ∑ i ∈ s, poleCW Q x m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poleCW]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [poleCW_add, ih]

private theorem poleDW_add (Q : MvPolynomial (Vertex 4) K) (m3 : Fin 3 → K) (m : Fin 5)
    (η₁ η₂ : Vertex 5 → K) :
    poleDW Q m3 m (fun M ↦ η₁ M + η₂ M) = poleDW Q m3 m η₁ + poleDW Q m3 m η₂ := by
  unfold poleDW; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private theorem poleDW_smul (Q : MvPolynomial (Vertex 4) K) (m3 : Fin 3 → K) (m : Fin 5)
    (c : K) (η : Vertex 5 → K) :
    poleDW Q m3 m (fun M ↦ c * η M) = c * poleDW Q m3 m η := by
  unfold poleDW; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private theorem poleDW_sum {ι : Type*} (s : Finset ι) (Q : MvPolynomial (Vertex 4) K)
    (m3 : Fin 3 → K) (m : Fin 5) (f : ι → Vertex 5 → K) :
    poleDW Q m3 m (fun M ↦ ∑ i ∈ s, f i M) = ∑ i ∈ s, poleDW Q m3 m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poleDW]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [poleDW_add, ih]

private theorem eval_poleZ_pderiv_lagW3_eq_zero_wc {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0) (v : Vertex 4) (hv3 : Cube.weight v = 3) :
    let x₀_star := -eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)
    let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
    eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 ∧
    eval (poleZ x) (pderiv v (killVarBT top4V Q)) = 0 := by
  intro x₀_star x
  have hm' : (![m3 0, m3 1, m3 2] : Fin 3 → K) = m3 := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple Q x₀_star (m3 0) (m3 1) := by
    refine ⟨m3 2, by rw [hm']; exact hα, ?_⟩
    rw [hm']; dsimp only [x₀_star]; field_simp [hα]; ring
  obtain ⟨hA0, hB0⟩ := hvanQ x₀_star (m3 0) (m3 1) hgen
  have hv_eq : v = lagW3 (lagW3Idx v) := by revert v hv3; decide
  rw [hv_eq]
  have hprof : poleZ x = topProfile x₀_star (m3 0) (m3 1) (fun _ ↦ m3 2) 0 := by
    funext w; unfold poleZ topProfile
    have hle := Cube.CountingCompletion.weight_le w
    have h5 := wt5_eq_wc w
    rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
        Cube.weight w = 4 by omega) with h | h | h | h | h
    · have hf : weightFin5 w = 0 := Fin.ext (by omega); simp [h, hf, x]
    · have hf : weightFin5 w = 1 := Fin.ext (by omega); simp [h, hf, x]
    · have hf : weightFin5 w = 2 := Fin.ext (by omega); simp [h, hf, x]
    · have hf : weightFin5 w = 3 := Fin.ext (by omega); simp [h, hf, x]
    · have hf : weightFin5 w = 4 := Fin.ext (by omega); simp [h, hf, x]
  constructor
  · rw [hprof]
    have h1 := layeredGradA_lagW3 hMA x₀_star (m3 0) (m3 1) (m3 2) (lagW3Idx v)
    unfold layeredGradA at h1
    rw [h1, hA0]; simp [diagTaylor1Vec]
  · rw [hprof]
    have h1 := layeredGradB_lagW3 hMA x₀_star (m3 0) (m3 1) (m3 2) (lagW3Idx v)
    unfold layeredGradB at h1
    have hkill : eval (topProfile x₀_star (m3 0) (m3 1) (fun _ ↦ m3 2) 0)
        (pderiv (lagW3 (lagW3Idx v)) (killVarBT top4V Q)) =
        eval (topProfile x₀_star (m3 0) (m3 1) (fun _ ↦ m3 2) 0)
        (pderiv (lagW3 (lagW3Idx v)) Q) := by
      have hcomm : pderiv (lagW3 (lagW3Idx v)) (killVarBT top4V Q) =
          killVarBT top4V (pderiv (lagW3 (lagW3Idx v)) Q) :=
        pderiv_killVarBT_of_ne (lagW3_ne_top4V_wc _) Q
      rw [hcomm, eval_killVarBT, topProfile_update_top4V]
    rw [hkill, h1, hB0]; simp [diagTaylor1Vec]

/-- Exact `O(ε⁰)` lower-face solve on `polePath Q x η` inside `PoleR1Data Q`. -/
private theorem pole_r1_lower [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (η : Vertex 5 → K) (hbot : η bot5W = 1) (m : Fin 5)
    (hreg : eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] m η ≠ 0) :
    let α := eval m3 (allDegAlpha Q)
    let x₀_star := -eval m3 (allDegGamma Q) / α
    let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
    let τ := -eval m3 (allDegBeta Q) / α
    let A := eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (pderiv top4V Q)
    let B := eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (killVarBT top4V Q)
    PowerSeries.coeff 0 A = 0 ∧
    PowerSeries.coeff 0 B = 0 ∧
    PowerSeries.coeff 1 A = α + poleCW Q x m η ∧
    PowerSeries.coeff 0 (-divX B * (divX A)⁻¹) =
      τ - poleDW Q m3 m η / (α * (α + poleCW Q x m η)) := by
  intro α x₀_star x τ A B
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hCQ.multiAffine
  have hm' : (![m3 0, m3 1, m3 2] : Fin 3 → K) = m3 := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple Q x₀_star (m3 0) (m3 1) := by
    refine ⟨m3 2, by rw [hm']; exact hα, ?_⟩
    rw [hm']; dsimp only [x₀_star, α]; field_simp [hα]; ring
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanQ x₀_star (m3 0) (m3 1) hgen
  have hprof : poleZ x = topProfile x₀_star (m3 0) (m3 1) (fun _ ↦ m3 2) 0 := by
    funext w; unfold poleZ topProfile
    have hle := Cube.CountingCompletion.weight_le w
    have h5 := wt5_eq_wc w
    rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
        Cube.weight w = 4 by omega) with hw | hw | hw | hw | hw
    · have hf : weightFin5 w = 0 := Fin.ext (by omega); simp [hw, hf, x]
    · have hf : weightFin5 w = 1 := Fin.ext (by omega); simp [hw, hf, x]
    · have hf : weightFin5 w = 2 := Fin.ext (by omega); simp [hw, hf, x]
    · have hf : weightFin5 w = 3 := Fin.ext (by omega); simp [hw, hf, x]
    · have hf : weightFin5 w = 4 := Fin.ext (by omega); simp [hw, hf, x]
  have hlin0 (v : Vertex 4) : PowerSeries.coeff 0 (linSer (poleZ x) (lowEta η m) v) = poleZ x v := by
    simp [linSer]
  have hlin1 (v : Vertex 4) : PowerSeries.coeff 1 (linSer (poleZ x) (lowEta η m) v) = lowEta η m v := by
    simp [linSer]
  have hA0 : PowerSeries.coeff 0 A = 0 := by
    rw [coeff_zero_eval₂_wc]
    simp_rw [hlin0]
    rw [hprof, ← eval_topA, hA0_top, map_zero]
  have hB0_pt : eval (poleZ x) (killVarBT top4V Q) = 0 := by
    rw [hprof, eval_killVarBT, topProfile_update_top4V, ← eval_topB, hB0_top, map_zero]
  have hA0_pt : eval (poleZ x) (pderiv top4V Q) = 0 := by
    rw [hprof, ← eval_topA, hA0_top, map_zero]
  have hDA_bot : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) = α := by
    rw [hprof]
    have h1 := layeredGrad_bot_eq_of_genericPoleTriple hMA h.hΔ h.hW0R hgen (m3 2)
    unfold layeredGradA at h1
    rw [h1.1, hm']
  have hDB_bot : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) = eval m3 (allDegBeta Q) := by
    rw [hprof]
    have hcomm : pderiv bot4V (killVarBT top4V Q) = killVarBT top4V (pderiv bot4V Q) :=
      pderiv_killVarBT_of_ne bot4V_ne_top4V_wc Q
    rw [hcomm, eval_killVarBT, topProfile_update_top4V]
    have h1 := layeredGrad_bot_eq_of_genericPoleTriple hMA h.hΔ h.hW0R hgen (m3 2)
    unfold layeredGradB at h1
    rw [h1.2, hm']
  have hA1 : PowerSeries.coeff 1 A = α + poleCW Q x m η := by
    rw [coeff_one_eval₂_wc]
    simp_rw [hlin0, hlin1]
    have hsplit : (Finset.univ : Finset (Vertex 4)) =
        insert bot4V (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) ∪
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3 ∨ Cube.weight v = 4)) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      have hle := Cube.CountingCompletion.weight_le v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
          Cube.weight v = 4 by omega) with hw | hw | hw | hw | hw
      · exact Or.inl (eq_bot4V_of_wt0_wc v hw)
      · exact Or.inr (Or.inl (Or.inl hw))
      · exact Or.inr (Or.inl (Or.inr hw))
      · exact Or.inr (Or.inr (Or.inl hw))
      · exact Or.inr (Or.inr (Or.inr hw))
    rw [hsplit, Finset.sum_insert (by simp [(show Cube.weight (bot4V : Vertex 4) = 0 by decide)]),
      Finset.sum_union (by
        rw [Finset.disjoint_filter]; intro v _ h1 h2; omega)]
    have hbot_term : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) * lowEta η m bot4V = α := by
      rw [hDA_bot]; unfold lowEta
      rw [ite_eq_right bot4V_ne_top4V_wc, bot5_eq_ins_false_wc, show (fun _ : Fin 5 ↦ false) = bot5W from rfl,
        hbot, mul_one]
    have h12_term : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2),
        eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta η m v = poleCW Q x m η := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hne : v ≠ top4V := by rintro rfl; simp [(show Cube.weight (top4V : Vertex 4) = 4 by decide)] at hv
      unfold lowEta; rw [ite_eq_right hne]
    have h34_term : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3 ∨ Cube.weight v = 4),
        eval (poleZ x) (pderiv v (pderiv top4V Q)) * lowEta η m v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with h3 | h4
      · rw [(eval_poleZ_pderiv_lagW3_eq_zero_wc hMA h.hvanQ hα v h3).1, zero_mul]
      · rw [eq_top4V_of_wt4_wc v h4]; unfold lowEta; simp
    rw [hbot_term, h12_term, h34_term, add_zero]
  set u := eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (botTopC11 Q)
  set w := eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (botTopC10 Q)
  set D := eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (botTopDisc Q)
  set E := u * PowerSeries.C τ + w
  have hid : u * B - w * A = D := by
    dsimp only [u, w, A, B, D]
    rw [← eval₂_mul, ← eval₂_mul, ← eval₂_sub, botTopC11_mul_B_sub_C10_mul_A_wc hMA]
  have hu0 : PowerSeries.coeff 0 u = α := by
    rw [coeff_zero_eval₂_wc]; simp_rw [hlin0]
    unfold botTopC11; exact hDA_bot
  have hw0 : PowerSeries.coeff 0 w = eval m3 (allDegBeta Q) := by
    rw [coeff_zero_eval₂_wc]; simp_rw [hlin0]
    unfold botTopC10; exact hDB_bot
  have hE0 : PowerSeries.coeff 0 E = 0 := by
    simp only [E, map_add, PowerSeries.coeff_mul_C, hu0, hw0, τ]
    have hα' : α ≠ 0 := hα
    field_simp [hα']; ring
  have hD0 : PowerSeries.coeff 0 D = 0 := by
    rw [coeff_zero_eval₂_wc]; simp_rw [hlin0]
    have hmp : eval (poleZ x) (botTopDisc Q) = eval (midProf m3) (botTopDisc Q) := by
      exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (botTopDisc_deg_bot_top hMA).1 fun v hv ↦ by
        unfold poleZ midProf
        have h0 : Cube.weight v ≠ 0 := fun h0 ↦ hv (eq_bot4V_of_wt0_wc v h0)
        have hle := Cube.CountingCompletion.weight_le v
        have h5 := wt5_eq_wc v
        rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
            Cube.weight v = 4 by omega) with hw | hw | hw | hw
        · have hf : weightFin5 v = 1 := Fin.ext (by omega); simp [hf, x]
        · have hf : weightFin5 v = 2 := Fin.ext (by omega); simp [hf, x]
        · have hf : weightFin5 v = 3 := Fin.ext (by omega); simp [hf, x]
        · have hf : weightFin5 v = 4 := Fin.ext (by omega); simp [hf, x]
    rw [hmp]
    exact eval_midProf_botTopDisc_eq_zero hMA h.hα h.hΔ m3
  have hD1 : PowerSeries.coeff 1 D = poleDW Q m3 m η := by
    rw [coeff_one_eval₂_wc]; simp_rw [hlin0, hlin1]
    have hB0_Q : eval (topProfile x₀_star (m3 0) (m3 1) (fun _ ↦ m3 2) 0) Q = 0 := by
      rw [← eval_topB, hB0_top, map_zero]
    have hpd_mp (v : Vertex 4) :
        eval (poleZ x) (pderiv v (botTopDisc Q)) = eval (midProf m3) (pderiv v (botTopDisc Q)) := by
      refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
        (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq
          (botTopDisc_deg_bot_top hMA).1)) fun w hw ↦ ?_
      unfold poleZ midProf
      have h0 : Cube.weight w ≠ 0 := fun h0 ↦ hw (eq_bot4V_of_wt0_wc w h0)
      have hle := Cube.CountingCompletion.weight_le w
      have h5 := wt5_eq_wc w
      rcases (show Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
          Cube.weight w = 4 by omega) with hwt | hwt | hwt | hwt
      · have hf : weightFin5 w = 1 := Fin.ext (by omega); simp [hf, x]
      · have hf : weightFin5 w = 2 := Fin.ext (by omega); simp [hf, x]
      · have hf : weightFin5 w = 3 := Fin.ext (by omega); simp [hf, x]
      · have hf : weightFin5 w = 4 := Fin.ext (by omega); simp [hf, x]
    have hzero_ne2 (v : Vertex 4) (hv2 : Cube.weight v ≠ 2) :
        eval (poleZ x) (pderiv v (botTopDisc Q)) * lowEta η m v = 0 := by
      have hle := Cube.CountingCompletion.weight_le v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 3 ∨
          Cube.weight v = 4 by omega) with hw | hw | hw | hw
      · rw [eq_bot4V_of_wt0_wc v hw, pderiv_eq_zero_of_degreeOf_zero (botTopDisc_deg_bot_top hMA).1,
          map_zero, zero_mul]
      · have hv_eq : ∃ p : Fin 4, v = singV p := by revert v hw; decide
        obtain ⟨p, rfl⟩ := hv_eq
        rw [hpd_mp, ← hm', ← layeredGradG_eq_eval_pderiv_botTopDisc_midProf hMA
          x₀_star (m3 0) (m3 1) (m3 2) (by rw [← hprof]; exact hA0_pt) hB0_Q (singV p)]
        have hDA_ne : layeredGradA Q x₀_star (m3 0) (m3 1) (m3 2) bot4V ≠ 0 := by
          unfold layeredGradA; rw [← hprof, hDA_bot]; exact hα
        have hw1 := weight1_fact_of_rev hCQ h.hΔ h.hW0 h.hW0R hgen (m3 2) hDA_ne p
        unfold layeredGradG; rw [hw1, zero_mul]
      · have hv_eq : ∃ q : Fin 4, v = lagW3 q := by revert v hw; decide
        obtain ⟨q, rfl⟩ := hv_eq
        rw [hpd_mp, ← hm', ← layeredGradG_eq_eval_pderiv_botTopDisc_midProf hMA
          x₀_star (m3 0) (m3 1) (m3 2) (by rw [← hprof]; exact hA0_pt) hB0_Q (lagW3 q)]
        have h3z := eval_poleZ_pderiv_lagW3_eq_zero_wc hMA h.hvanQ hα (lagW3 q) hw
        unfold layeredGradG layeredGradA layeredGradB
        rw [← hprof, h3z.1]
        have hB3 : eval (poleZ x) (pderiv (lagW3 q) Q) = 0 := by
          have hc : pderiv (lagW3 q) (killVarBT top4V Q) = killVarBT top4V (pderiv (lagW3 q) Q) :=
            pderiv_killVarBT_of_ne (lagW3_ne_top4V_wc q) Q
          have h2 := h3z.2
          rw [hc, eval_killVarBT, hprof, topProfile_update_top4V, ← hprof] at h2
          exact h2
        rw [hB3]; ring
      · rw [eq_top4V_of_wt4_wc v hw]; unfold lowEta; simp
    have hsum_w2 : ∑ v : Vertex 4, eval (poleZ x) (pderiv v (botTopDisc Q)) * lowEta η m v =
        ∑ r : Fin 6, eval (poleZ x) (pderiv (w2V r) (botTopDisc Q)) * lowEta η m (w2V r) := by
      have himg : (Finset.univ.image w2V : Finset (Vertex 4)) =
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by decide
      have hinj : Function.Injective (w2V : Fin 6 → Vertex 4) := by decide
      rw [← Finset.sum_image (f := fun v ↦ eval (poleZ x) (pderiv v (botTopDisc Q)) * lowEta η m v)
        (fun a _ b _ hab ↦ hinj hab), himg]
      exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hvn ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvn
        exact hzero_ne2 v hvn).symm
    rw [hsum_w2]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hpd_mp, ← eval_w2MidPolyQ]
    unfold lowEta
    have hne : w2V r ≠ top4V := by revert r; decide
    rw [ite_eq_right hne]
  have halg := pole_r1_lower_alg hid rfl hA0 (by rw [hA1]; exact hreg) (by rw [hu0]; exact hα) hE0 hD0
  refine ⟨hA0, halg.1, hA1, ?_⟩
  rw [halg.2, hu0, hA1, hD1]

/-- **`O(ε⁰)` 5-face cross identity on `topA, topB` along `z`:** for every `η` with `η bot5W = 1`
and `∀ m, α + poleCW Q x m η ≠ 0`, `z(m) = τ - poleDW / (α (α + poleCW))` satisfies the 5-face
cross identity at `(m3 0, m3 1, m3 2)`! -/
private theorem pole_r1_cross_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (η : Vertex 5 → K) (hbot : η bot5W = 1)
    (hreg : ∀ m : Fin 5,
      eval m3 (allDegAlpha Q) +
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] m η ≠ 0)
    (i j : Fin 5) :
    let α := eval m3 (allDegAlpha Q)
    let x₀_star := -eval m3 (allDegGamma Q) / α
    let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
    let τ := -eval m3 (allDegBeta Q) / α
    let z : Fin 5 → K := fun m ↦ τ - poleDW Q m3 m η / (α * (α + poleCW Q x m η))
    eval (fun q ↦ z (i.succAbove q)) (topB Q (m3 0) (m3 1) (m3 2)) *
      eval (fun q ↦ z (j.succAbove q)) (topA Q (m3 0) (m3 1) (m3 2)) =
    eval (fun q ↦ z (j.succAbove q)) (topB Q (m3 0) (m3 1) (m3 2)) *
      eval (fun q ↦ z (i.succAbove q)) (topA Q (m3 0) (m3 1) (m3 2)) := by
  intro α x₀_star x τ z
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hCQ.multiAffine
  set a := polePath Q x η
  let qA : Fin 5 → PowerSeries K := fun m ↦
    divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (pderiv top4V Q))
  let qB : Fin 5 → PowerSeries K := fun m ↦
    divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η m)) (killVarBT top4V Q))
  have hlow (m : Fin 5) := pole_r1_lower h hα η hbot m (hreg m)
  have hAm (m : Fin 5) : eval₂ PowerSeries.C a (lowerA4 (polyFn Q) m) = PowerSeries.X ^ 1 * qA m := by
    rw [lowerA4_eq_aeval_wc hMA, eval₂_aeval_wc, polePath_lowSub_wc, pow_one, X_mul_divX (hlow m).1]
  have hBm (m : Fin 5) : eval₂ PowerSeries.C a (lowerB4 (polyFn Q) m) = PowerSeries.X ^ 1 * qB m := by
    rw [lowerB4_eq_aeval_wc hMA, eval₂_aeval_wc, polePath_lowSub_wc, pow_one, X_mul_divX (hlow m).2.1]
  have hqA (m : Fin 5) : PowerSeries.constantCoeff (qA m) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divX, (hlow m).2.2.1]; exact hreg m
  have hcr := congrArg (PowerSeries.coeff 0)
    (poleSeries_cross_of_consistent5 hMA hCQ.consistent a (fun _ ↦ 1) qA qB hAm hBm hqA i j)
  simp only [coeff_mul_zero_wc, coeff_zero_eval₂_wc] at hcr
  have hup0 (k : Fin 5) : (fun v ↦ PowerSeries.coeff 0 (poleUpSer a qA qB k v)) =
      topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (k.succAbove q)) 0 := by
    funext v
    unfold poleUpSer topProfile
    have hw := wt_ins_true_wc k v
    have hle := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
        Cube.weight v = 4 by omega) with hwt | hwt | hwt | hwt | hwt
    · rw [dite_eq_left (by omega)]; simp [a, polePath, oneStepBg5, hw, hwt, x]
    · rw [dite_eq_left (by omega)]; simp [a, polePath, oneStepBg5, hw, hwt, x]
    · rw [dite_eq_left (by omega)]; simp [a, polePath, oneStepBg5, hw, hwt, x]
    · rw [dite_eq_right (by omega), ite_eq_left (by omega), miss_ins_true_wc k v hwt,
        lagIdx_eq_lagW3Idx_wc v hwt]
      simp only [hwt, (show (3 : ℕ) ≠ 0 by decide), (show (3 : ℕ) ≠ 1 by decide),
        (show (3 : ℕ) ≠ 2 by decide), ite_false, ite_true]
      exact (hlow _).2.2.2
    · rw [dite_eq_right (by omega), ite_eq_right (by omega)]
      simp [hwt]
  rw [hup0 i, hup0 j] at hcr
  have hB_ev (k : Fin 5) :
      eval (topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (k.succAbove q)) 0) (killVarBT top4V Q) =
        eval (fun q ↦ z (k.succAbove q)) (topB Q (m3 0) (m3 1) (m3 2)) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
  have hA_ev (k : Fin 5) :
      eval (topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (k.succAbove q)) 0) (pderiv top4V Q) =
        eval (fun q ↦ z (k.succAbove q)) (topA Q (m3 0) (m3 1) (m3 2)) := by
    rw [← eval_topA]
  rwa [hB_ev i, hA_ev j, hB_ev j, hA_ev i] at hcr

/-- **`O(ε¹)` weight-2 derivative kill under `S_diff`-invariance:**
given `hPi : ∀ u u', (∀ q ∉ S_diff, u q = u' q) → B(u) A(u') = B(u') A(u)` at `(m3 0, m3 1, m3 2)`,
for any `v : Vertex 4` (`wt v = 2`) and any faces `i, j` agreeing on all `q ∉ S_diff`
(`∀ q ∉ S_diff, i.succAbove q = j.succAbove q`) with `(Fin.insertNth i true v) j = false`,
perturbing `η` by the weight-3 vertex `M = Fin.insertNth i true v` kills `(A · ∂_v B - B · ∂_v A)`
at `topProfile (m3 0) (m3 1) (m3 2) (z ∘ i.succAbove) 0`!
(Applies BOTH to adjacent pairs with `S_diff = {s}` using a single `TopSlotPropAt s`, AND to
`PiFacetSlot n₀` with `S_diff = univ.erase n₀`!) -/
private theorem pole_r1_cross_one_w2_deriv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (S_diff : Finset (Fin 4))
    (hPi : ∀ u u' : Fin 4 → K, (∀ q : Fin 4, q ∉ S_diff → u q = u' q) →
      eval u (topB Q (m3 0) (m3 1) (m3 2)) * eval u' (topA Q (m3 0) (m3 1) (m3 2)) =
      eval u' (topB Q (m3 0) (m3 1) (m3 2)) * eval u (topA Q (m3 0) (m3 1) (m3 2)))
    (η : Vertex 5 → K) (hbot : η bot5W = 1)
    (hreg : ∀ m : Fin 5,
      eval m3 (allDegAlpha Q) +
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] m η ≠ 0)
    (v : Vertex 4) (hv2 : Cube.weight v = 2) (i j : Fin 5)
    (hsame : ∀ q : Fin 4, q ∉ S_diff → i.succAbove q = j.succAbove q)
    (hMj : (Fin.insertNth i true v : Vertex 5) j = false)
    (hAj_ne : let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let τ := -eval m3 (allDegBeta Q) / α
      let z : Fin 5 → K := fun m ↦ τ - poleDW Q m3 m η / (α * (α + poleCW Q x m η))
      eval (fun q ↦ z (j.succAbove q)) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0) :
    let α := eval m3 (allDegAlpha Q)
    let x₀_star := -eval m3 (allDegGamma Q) / α
    let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
    let τ := -eval m3 (allDegBeta Q) / α
    let z : Fin 5 → K := fun m ↦ τ - poleDW Q m3 m η / (α * (α + poleCW Q x m η))
    let Y := topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (i.succAbove q)) 0
    eval Y (pderiv top4V Q) * eval Y (pderiv v (killVarBT top4V Q)) -
      eval Y (killVarBT top4V Q) * eval Y (pderiv v (pderiv top4V Q)) = 0 := by
  intro α x₀_star x τ z Y
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hCQ.multiAffine
  set M0 : Vertex 5 := Fin.insertNth i true v
  have hM0_wt : Cube.weight M0 = 3 := by rw [wt_ins_true_wc, hv2]
  -- Evaluate `poleSeries_cross` for `η_t := fun M ↦ η M + if M = M0 then t else 0` at `t = 0` and `t = 1`!
  -- Because `Cube.weight M0 = 3`, `poleCW`, `poleDW`, and `η_t bot5W` are IDENTICAL for `t = 0` and `t = 1`!
  let δ : Vertex 5 → K := fun M ↦ if M = M0 then 1 else 0
  have hδ_bot : δ bot5W = 0 := by
    dsimp only [δ]; rw [ite_eq_right]; intro heq
    have := congrArg Cube.weight heq; rw [hM0_wt] at this
    exact absurd this (by decide)
  have hδ_C (m : Fin 5) : poleCW Q x m δ = 0 := by
    unfold poleCW
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    dsimp only [δ]
    have hne : (Fin.insertNth m false w : Vertex 5) ≠ M0 := by
      intro heq; have := congrArg Cube.weight heq; rw [wt_ins_false_wc, hM0_wt] at this; omega
    rw [ite_eq_right hne, mul_zero]
  have hδ_D (m : Fin 5) : poleDW Q m3 m δ = 0 := by
    unfold poleDW
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp only [δ]
    have hne : (Fin.insertNth m false (w2V r) : Vertex 5) ≠ M0 := by
      intro heq; have := congrArg Cube.weight heq; rw [wt_ins_false_wc, hM0_wt] at this
      have hw2 : Cube.weight (w2V r) = 2 := wt_w2V_wc r
      omega
    rw [ite_eq_right hne, mul_zero]
  -- Extract `O(ε¹)` cross identity for ANY `η'` with the same `poleCW`, `poleDW`, `η' bot5W = 1`:
  have hcross1 (η' : Vertex 5 → K) (hbot' : η' bot5W = 1)
      (hC' : ∀ m, poleCW Q x m η' = poleCW Q x m η)
      (hD' : ∀ m, poleDW Q m3 m η' = poleDW Q m3 m η) :
      let a' := polePath Q x η'
      let qA' : Fin 5 → PowerSeries K := fun m ↦
        divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η' m)) (pderiv top4V Q))
      let qB' : Fin 5 → PowerSeries K := fun m ↦
        divX (eval₂ PowerSeries.C (linSer (poleZ x) (lowEta η' m)) (killVarBT top4V Q))
      let z1' : Fin 5 → K := fun m ↦ PowerSeries.coeff 1 (-qB' m * (qA' m)⁻¹)
      let Yi := topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (i.succAbove q)) 0
      let Yj := topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (j.succAbove q)) 0
      (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
        (eval Yj (pderiv top4V Q) * eval Yi (pderiv w (killVarBT top4V Q)) -
          eval Yj (killVarBT top4V Q) * eval Yi (pderiv w (pderiv top4V Q))) *
            η' (Fin.insertNth i true w)) -
      (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
        (eval Yi (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
          eval Yi (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
            η' (Fin.insertNth j true w)) = 0 := by
    intro a' qA' qB' z1' Yi Yj
    have hreg' (m : Fin 5) : α + poleCW Q x m η' ≠ 0 := by rw [hC' m]; exact hreg m
    have hlow' (m : Fin 5) := pole_r1_lower h hα η' hbot' m (hreg' m)
    have hAm' (m : Fin 5) : eval₂ PowerSeries.C a' (lowerA4 (polyFn Q) m) = PowerSeries.X ^ 1 * qA' m := by
      rw [lowerA4_eq_aeval_wc hMA, eval₂_aeval_wc, polePath_lowSub_wc, pow_one, X_mul_divX (hlow' m).1]
    have hBm' (m : Fin 5) : eval₂ PowerSeries.C a' (lowerB4 (polyFn Q) m) = PowerSeries.X ^ 1 * qB' m := by
      rw [lowerB4_eq_aeval_wc hMA, eval₂_aeval_wc, polePath_lowSub_wc, pow_one, X_mul_divX (hlow' m).2.1]
    have hqA' (m : Fin 5) : PowerSeries.constantCoeff (qA' m) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divX, (hlow' m).2.2.1]; exact hreg' m
    have hcr1 := congrArg (PowerSeries.coeff 1)
      (poleSeries_cross_of_consistent5 hMA hCQ.consistent a' (fun _ ↦ 1) qA' qB' hAm' hBm' hqA' i j)
    simp only [coeff_mul_one_wc, coeff_zero_eval₂_wc, coeff_one_eval₂_wc] at hcr1
    have hup0' (k : Fin 5) : (fun w ↦ PowerSeries.coeff 0 (poleUpSer a' qA' qB' k w)) =
        topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (k.succAbove q)) 0 := by
      funext w; unfold poleUpSer topProfile
      have hw := wt_ins_true_wc k w; have hle := Cube.CountingCompletion.weight_le w
      rcases (show Cube.weight w = 0 ∨ Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
          Cube.weight w = 4 by omega) with hwt | hwt | hwt | hwt | hwt
      · rw [dite_eq_left (by omega)]; simp [a', polePath, oneStepBg5, hw, hwt, x]
      · rw [dite_eq_left (by omega)]; simp [a', polePath, oneStepBg5, hw, hwt, x]
      · rw [dite_eq_left (by omega)]; simp [a', polePath, oneStepBg5, hw, hwt, x]
      · rw [dite_eq_right (by omega), ite_eq_left (by omega), miss_ins_true_wc k w hwt,
          lagIdx_eq_lagW3Idx_wc w hwt]
        simp only [hwt, (show (3 : ℕ) ≠ 0 by decide), (show (3 : ℕ) ≠ 1 by decide),
          (show (3 : ℕ) ≠ 2 by decide), ite_false, ite_true]
        have hz' := (hlow' (k.succAbove (lagW3Idx w))).2.2.2
        rw [hC', hD'] at hz'; exact hz'
      · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [hwt]
    have hup1' (k : Fin 5) (w : Vertex 4) :
        PowerSeries.coeff 1 (poleUpSer a' qA' qB' k w) =
          if Cube.weight w ≤ 2 then η' (Fin.insertNth k true w)
          else if Cube.weight w = 3 then z1' (k.succAbove (lagW3Idx w))
          else 0 := by
      unfold poleUpSer
      have hw := wt_ins_true_wc k w; have hle := Cube.CountingCompletion.weight_le w
      by_cases hle2 : Cube.weight w ≤ 2
      · rw [ite_eq_left hle2, dite_eq_left (by omega)]
        simp [a', polePath]
      · rw [ite_eq_right hle2, dite_eq_right (by omega)]
        by_cases h3 : Cube.weight w = 3
        · rw [ite_eq_left h3, ite_eq_left (by omega), miss_ins_true_wc k w h3,
            lagIdx_eq_lagW3Idx_wc w h3]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]; simp
    rw [hup0' i, hup0' j] at hcr1
    -- Key cancellation: on weight-3 vertices `lagW3 q`, `PiFacetSlotAt` makes `(Aj * ∂_q Bi - Bj * ∂_q Ai) = 0` for `q ≠ n₀`,
    -- AND for `q = n₀` we have `z1'(i.succAbove n₀) = z1'(j.succAbove n₀)` AND `Ai*∂_{n0}Bj - Bi*∂_{n0}Aj = Aj*∂_{n0}Bi - Bj*∂_{n0}Ai`!
    -- Specifically, differentiate `B(u) * A(u') - B(u') * A(u) = 0` (at `u n₀ = u' n₀`)!
    have hPi_deriv_ne (q : Fin 4) (hq : q ∈ S_diff) (u u' : Fin 4 → K)
        (hu : ∀ p : Fin 4, p ∉ S_diff → u p = u' p) :
        eval u' (topA Q (m3 0) (m3 1) (m3 2)) *
          eval u (pderiv q (topB Q (m3 0) (m3 1) (m3 2))) -
        eval u' (topB Q (m3 0) (m3 1) (m3 2)) *
          eval u (pderiv q (topA Q (m3 0) (m3 1) (m3 2))) = 0 := by
      have h1 := hPi (update u q (u q + 1)) u' (fun p hp ↦ by
        have hne : p ≠ q := fun heq ↦ hp (heq ▸ hq)
        rw [update_of_ne hne]; exact hu p hp)
      have h0 := hPi u u' hu
      have hdegB : (topB Q (m3 0) (m3 1) (m3 2)).degreeOf q ≤ 1 := topB_degreeOf_le hMA _ _ _ q
      have hdegA : (topA Q (m3 0) (m3 1) (m3 2)).degreeOf q ≤ 1 := topA_degreeOf_le hMA _ _ _ q
      have hB1 := eval_update_of_degreeOf_le_one hdegB u (u q + 1)
      have hB0 := eval_update_of_degreeOf_le_one hdegB u (u q)
      rw [update_eq_self] at hB0
      have hA1 := eval_update_of_degreeOf_le_one hdegA u (u q + 1)
      have hA0 := eval_update_of_degreeOf_le_one hdegA u (u q)
      rw [update_eq_self] at hA0
      linear_combination h1 - h0 - (hB1 - hB0) * eval u' (topA Q (m3 0) (m3 1) (m3 2)) +
        (hA1 - hA0) * eval u' (topB Q (m3 0) (m3 1) (m3 2))
    have hPi_deriv_eq (q : Fin 4) (hq : q ∉ S_diff) (u u' : Fin 4 → K)
        (hu : ∀ p : Fin 4, p ∉ S_diff → u p = u' p) :
        (eval u' (topA Q (m3 0) (m3 1) (m3 2)) * eval u (pderiv q (topB Q (m3 0) (m3 1) (m3 2))) -
         eval u' (topB Q (m3 0) (m3 1) (m3 2)) * eval u (pderiv q (topA Q (m3 0) (m3 1) (m3 2)))) -
        (eval u (topA Q (m3 0) (m3 1) (m3 2)) * eval u' (pderiv q (topB Q (m3 0) (m3 1) (m3 2))) -
         eval u (topB Q (m3 0) (m3 1) (m3 2)) * eval u' (pderiv q (topA Q (m3 0) (m3 1) (m3 2)))) = 0 := by
      have hdegB : (topB Q (m3 0) (m3 1) (m3 2)).degreeOf q ≤ 1 := topB_degreeOf_le hMA _ _ _ q
      have hdegA : (topA Q (m3 0) (m3 1) (m3 2)).degreeOf q ≤ 1 := topA_degreeOf_le hMA _ _ _ q
      have hpoly (t : K) :
          eval (update u q t) (topB Q (m3 0) (m3 1) (m3 2)) *
            eval (update u' q t) (topA Q (m3 0) (m3 1) (m3 2)) =
          eval (update u' q t) (topB Q (m3 0) (m3 1) (m3 2)) *
            eval (update u q t) (topA Q (m3 0) (m3 1) (m3 2)) :=
        hPi (update u q t) (update u' q t) (fun p hp ↦ by
          by_cases hpq : p = q
          · subst hpq; simp
          · rw [update_of_ne hpq, update_of_ne hpq]; exact hu p hp)
      have hlin (F : MvPolynomial (Fin 4) K) (hF : F.degreeOf q ≤ 1) (w : Fin 4 → K) (t : K) :
          eval (update w q (w q + t)) F = eval w F + t * eval w (pderiv q F) := by
        have h1 := eval_update_of_degreeOf_le_one hF w (w q + t)
        have h0 := eval_update_of_degreeOf_le_one hF w (w q)
        rw [update_eq_self] at h0; linear_combination h1 - h0
      have huq : u q = u' q := hu q hq
      have hp1 := hpoly (u q + 1); have hpm1 := hpoly (u q - 1)
      have hp1' : (eval u (topB Q (m3 0) (m3 1) (m3 2)) + 1 * eval u (pderiv q (topB Q (m3 0) (m3 1) (m3 2)))) *
          (eval u' (topA Q (m3 0) (m3 1) (m3 2)) + 1 * eval u' (pderiv q (topA Q (m3 0) (m3 1) (m3 2)))) =
          (eval u' (topB Q (m3 0) (m3 1) (m3 2)) + 1 * eval u' (pderiv q (topB Q (m3 0) (m3 1) (m3 2)))) *
          (eval u (topA Q (m3 0) (m3 1) (m3 2)) + 1 * eval u (pderiv q (topA Q (m3 0) (m3 1) (m3 2)))) := by
        rw [← hlin _ hdegB u 1, ← hlin _ hdegA u' 1, ← hlin _ hdegB u' 1, ← hlin _ hdegA u 1, ← huq]
        exact hp1
      have hpm1' : (eval u (topB Q (m3 0) (m3 1) (m3 2)) + (-1) * eval u (pderiv q (topB Q (m3 0) (m3 1) (m3 2)))) *
          (eval u' (topA Q (m3 0) (m3 1) (m3 2)) + (-1) * eval u' (pderiv q (topA Q (m3 0) (m3 1) (m3 2)))) =
          (eval u' (topB Q (m3 0) (m3 1) (m3 2)) + (-1) * eval u' (pderiv q (topB Q (m3 0) (m3 1) (m3 2)))) *
          (eval u (topA Q (m3 0) (m3 1) (m3 2)) + (-1) * eval u (pderiv q (topA Q (m3 0) (m3 1) (m3 2)))) := by
        rw [← hlin _ hdegB u (-1), ← hlin _ hdegA u' (-1), ← hlin _ hdegB u' (-1), ← hlin _ hdegA u (-1), ← huq]
        simpa [sub_eq_add_neg] using hpm1
      have h2 : (2 : K) * ((eval u' (topA Q (m3 0) (m3 1) (m3 2)) *
          eval u (pderiv q (topB Q (m3 0) (m3 1) (m3 2))) -
          eval u' (topB Q (m3 0) (m3 1) (m3 2)) * eval u (pderiv q (topA Q (m3 0) (m3 1) (m3 2)))) -
          (eval u (topA Q (m3 0) (m3 1) (m3 2)) * eval u' (pderiv q (topB Q (m3 0) (m3 1) (m3 2))) -
          eval u (topB Q (m3 0) (m3 1) (m3 2)) * eval u' (pderiv q (topA Q (m3 0) (m3 1) (m3 2))))) = 0 := by
        linear_combination hp1' - hpm1'
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    -- Bridge `pderiv (lagW3 q)` on `topProfile` to `pderiv q (topA/topB)`:
    have hpdA_w3 (k : Fin 5) (q : Fin 4) :
        eval (topProfile (m3 0) (m3 1) (m3 2) (fun p ↦ z (k.succAbove p)) 0)
          (pderiv (lagW3 q) (pderiv top4V Q)) =
        eval (fun p ↦ z (k.succAbove p)) (pderiv q (topA Q (m3 0) (m3 1) (m3 2))) := by
      have hdeg := (pderiv_degreeOf_le_bt top4V (lagW3 q) Q).trans (hMA (lagW3 q))
      have hA_deg := topA_degreeOf_le hMA (m3 0) (m3 1) (m3 2) q
      set uk : Fin 4 → K := fun p ↦ z (k.succAbove p)
      have h1 := eval_update_of_degreeOf_le_one hdeg
        (topProfile (m3 0) (m3 1) (m3 2) uk 0) (uk q + 1)
      have h0 := eval_update_of_degreeOf_le_one hdeg
        (topProfile (m3 0) (m3 1) (m3 2) uk 0) (uk q)
      have hself : update (topProfile (m3 0) (m3 1) (m3 2) uk 0) (lagW3 q) (uk q) =
          topProfile (m3 0) (m3 1) (m3 2) uk 0 := by
        funext w; by_cases hw : w = lagW3 q
        · subst hw; rw [update_self]; unfold topProfile
          simp [wt_lagW3_wc q, lagW3Idx_lagW3_wc q]
        · rw [update_of_ne hw]
      have hupd : update (topProfile (m3 0) (m3 1) (m3 2) uk 0) (lagW3 q) (uk q + 1) =
          topProfile (m3 0) (m3 1) (m3 2) (update uk q (uk q + 1)) 0 := by
        funext w; by_cases hw : w = lagW3 q
        · subst hw; rw [update_self]; unfold topProfile
          simp [wt_lagW3_wc q, lagW3Idx_lagW3_wc q]
        · rw [update_of_ne hw]; unfold topProfile
          split_ifs with h0' h1' h2' h3'
          · rfl
          · rfl
          · rfl
          · have hneq : lagW3Idx w ≠ q := by
              intro heq; apply hw
              rw [lagW3_lagW3Idx_wc w h3', heq]
            rw [update_of_ne hneq]
          · rfl
      rw [hself] at h0; rw [hupd] at h1
      rw [← eval_topA] at h0 h1
      have hT1 := eval_update_of_degreeOf_le_one hA_deg uk (uk q + 1)
      have hT0 := eval_update_of_degreeOf_le_one hA_deg uk (uk q)
      rw [update_eq_self] at hT0
      linear_combination -(h1 - h0) + (hT1 - hT0)
    have hpdB_w3 (k : Fin 5) (q : Fin 4) :
        eval (topProfile (m3 0) (m3 1) (m3 2) (fun p ↦ z (k.succAbove p)) 0)
          (pderiv (lagW3 q) (killVarBT top4V Q)) =
        eval (fun p ↦ z (k.succAbove p)) (pderiv q (topB Q (m3 0) (m3 1) (m3 2))) := by
      have hdeg := (degreeOf_killVarBT_le top4V (lagW3 q) Q).trans (hMA (lagW3 q))
      have hB_deg := topB_degreeOf_le hMA (m3 0) (m3 1) (m3 2) q
      set uk : Fin 4 → K := fun p ↦ z (k.succAbove p)
      have h1 := eval_update_of_degreeOf_le_one hdeg
        (topProfile (m3 0) (m3 1) (m3 2) uk 0) (uk q + 1)
      have h0 := eval_update_of_degreeOf_le_one hdeg
        (topProfile (m3 0) (m3 1) (m3 2) uk 0) (uk q)
      have hself : update (topProfile (m3 0) (m3 1) (m3 2) uk 0) (lagW3 q) (uk q) =
          topProfile (m3 0) (m3 1) (m3 2) uk 0 := by
        funext w; by_cases hw : w = lagW3 q
        · subst hw; rw [update_self]; unfold topProfile
          simp [wt_lagW3_wc q, lagW3Idx_lagW3_wc q]
        · rw [update_of_ne hw]
      have hupd : update (topProfile (m3 0) (m3 1) (m3 2) uk 0) (lagW3 q) (uk q + 1) =
          topProfile (m3 0) (m3 1) (m3 2) (update uk q (uk q + 1)) 0 := by
        funext w; by_cases hw : w = lagW3 q
        · subst hw; rw [update_self]; unfold topProfile
          simp [wt_lagW3_wc q, lagW3Idx_lagW3_wc q]
        · rw [update_of_ne hw]; unfold topProfile
          split_ifs with h0' h1' h2' h3'
          · rfl
          · rfl
          · rfl
          · have hneq : lagW3Idx w ≠ q := by
              intro heq; apply hw
              rw [lagW3_lagW3Idx_wc w h3', heq]
            rw [update_of_ne hneq]
          · rfl
      rw [hself] at h0; rw [hupd] at h1
      rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB] at h0 h1
      have hT1 := eval_update_of_degreeOf_le_one hB_deg uk (uk q + 1)
      have hT0 := eval_update_of_degreeOf_le_one hB_deg uk (uk q)
      rw [update_eq_self] at hT0
      linear_combination -(h1 - h0) + (hT1 - hT0)
    -- Rewrite `hcr1` by grouping `w` into `wt ≤ 2`, `wt = 3`, `wt = 4`!
    have hsplit : (Finset.univ : Finset (Vertex 4)) =
        Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2) ∪
          (Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) ∪ {top4V}) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      have hle := Cube.CountingCompletion.weight_le w
      rcases (show Cube.weight w ≤ 2 ∨ Cube.weight w = 3 ∨ Cube.weight w = 4 by omega) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (eq_top4V_of_wt4_wc w h))
    have hdisj1 : Disjoint (Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2))
        (Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) ∪ {top4V}) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at h1 h2
      rcases h2 with h3 | rfl
      · omega
      · exact absurd h1 (by decide)
    have hdisj2 : Disjoint (Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3)) {top4V} := by
      rw [Finset.disjoint_singleton_right]; simp [(show Cube.weight (top4V : Vertex 4) = 4 by decide)]
    have hcr1_sub :
        (∑ w : Vertex 4, (eval Yj (pderiv top4V Q) * eval Yi (pderiv w (killVarBT top4V Q)) -
            eval Yj (killVarBT top4V Q) * eval Yi (pderiv w (pderiv top4V Q))) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' i w)) -
        (∑ w : Vertex 4, (eval Yi (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
            eval Yi (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' j w)) = 0 := by
      have hL : ∑ w : Vertex 4, (eval Yj (pderiv top4V Q) * eval Yi (pderiv w (killVarBT top4V Q)) -
            eval Yj (killVarBT top4V Q) * eval Yi (pderiv w (pderiv top4V Q))) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' i w) =
          eval Yj (pderiv top4V Q) * (∑ w : Vertex 4, eval Yi (pderiv w (killVarBT top4V Q)) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' i w)) -
          eval Yj (killVarBT top4V Q) * (∑ w : Vertex 4, eval Yi (pderiv w (pderiv top4V Q)) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' i w)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      have hR : ∑ w : Vertex 4, (eval Yi (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
            eval Yi (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' j w) =
          eval Yi (pderiv top4V Q) * (∑ w : Vertex 4, eval Yj (pderiv w (killVarBT top4V Q)) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' j w)) -
          eval Yi (killVarBT top4V Q) * (∑ w : Vertex 4, eval Yj (pderiv w (pderiv top4V Q)) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' j w)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hL, hR]; linear_combination hcr1
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton] at hcr1_sub
    -- Top terms vanish (`coeff 1 (poleUpSer ... top4V) = 0`), wt ≤ 2 terms match goal, wt = 3 terms cancel!
    have htop1 (k : Fin 5) : PowerSeries.coeff 1 (poleUpSer a' qA' qB' k top4V) = 0 := by
      rw [hup1' k top4V]; simp [(show Cube.weight (top4V : Vertex 4) = 4 by decide)]
    have hw2_sum (k : Fin 5) (f : Vertex 4 → K) :
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          f w * PowerSeries.coeff 1 (poleUpSer a' qA' qB' k w) =
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          f w * η' (Fin.insertNth k true w) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hup1' k w, ite_eq_left hw]
    have hw3_img : Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) =
        Finset.univ.image lagW3 := by decide
    have hlag_inj : Function.Injective (lagW3 : Fin 4 → Vertex 4) := by decide
    have hw3_cancel :
        (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3),
          (eval Yj (pderiv top4V Q) * eval Yi (pderiv w (killVarBT top4V Q)) -
            eval Yj (killVarBT top4V Q) * eval Yi (pderiv w (pderiv top4V Q))) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' i w)) -
        (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3),
          (eval Yi (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
            eval Yi (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
            PowerSeries.coeff 1 (poleUpSer a' qA' qB' j w)) = 0 := by
      rw [hw3_img, Finset.sum_image (fun a _ b _ hab ↦ hlag_inj hab),
        Finset.sum_image (fun a _ b _ hab ↦ hlag_inj hab), ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hw3 : Cube.weight (lagW3 q) = 3 := wt_lagW3_wc q
      have hidx : lagW3Idx (lagW3 q) = q := lagW3Idx_lagW3_wc q
      rw [hup1' i (lagW3 q), ite_eq_right (by omega), ite_eq_left hw3, hidx,
        hup1' j (lagW3 q), ite_eq_right (by omega), ite_eq_left hw3, hidx,
        hpdB_w3 i q, hpdA_w3 i q, hpdB_w3 j q, hpdA_w3 j q]
      have hAi : eval Yi (pderiv top4V Q) = eval (fun p ↦ z (i.succAbove p)) (topA Q (m3 0) (m3 1) (m3 2)) := by
        rw [← eval_topA]
      have hAj : eval Yj (pderiv top4V Q) = eval (fun p ↦ z (j.succAbove p)) (topA Q (m3 0) (m3 1) (m3 2)) := by
        rw [← eval_topA]
      have hBi : eval Yi (killVarBT top4V Q) = eval (fun p ↦ z (i.succAbove p)) (topB Q (m3 0) (m3 1) (m3 2)) := by
        rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
      have hBj : eval Yj (killVarBT top4V Q) = eval (fun p ↦ z (j.succAbove p)) (topB Q (m3 0) (m3 1) (m3 2)) := by
        rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
      rw [hAi, hAj, hBi, hBj]
      by_cases hqn : q ∈ S_diff
      · rw [hPi_deriv_ne q hqn (fun p ↦ z (i.succAbove p)) (fun p ↦ z (j.succAbove p))
            (fun p hp ↦ by rw [hsame p hp]),
          hPi_deriv_ne q hqn (fun p ↦ z (j.succAbove p)) (fun p ↦ z (i.succAbove p))
            (fun p hp ↦ by rw [hsame p hp]),
          zero_mul, zero_mul, sub_self]
      · rw [hsame q hqn, ← sub_mul]
        rw [hPi_deriv_eq q hqn (fun p ↦ z (i.succAbove p)) (fun p ↦ z (j.succAbove p))
            (fun p hp ↦ by rw [hsame p hp]), zero_mul]
    rw [htop1 i, htop1 j, mul_zero, mul_zero, add_zero, add_zero, hw2_sum i, hw2_sum j] at hcr1_sub
    linear_combination hcr1_sub - hw3_cancel
  -- Subtract `hcross1 η` from `hcross1 (η + δ)`!
  have h0 := hcross1 η hbot (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h1 := hcross1 (fun M ↦ η M + δ M) (by simp [hbot, hδ_bot])
    (fun m ↦ by rw [poleCW_add, hδ_C m, add_zero])
    (fun m ↦ by rw [poleDW_add, hδ_D m, add_zero])
  set Yj := topProfile (m3 0) (m3 1) (m3 2) (fun q ↦ z (j.succAbove q)) 0
  have hdiff :
      (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
        (eval Yj (pderiv top4V Q) * eval Y (pderiv w (killVarBT top4V Q)) -
          eval Yj (killVarBT top4V Q) * eval Y (pderiv w (pderiv top4V Q))) *
            δ (Fin.insertNth i true w)) -
      (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
        (eval Y (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
          eval Y (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
            δ (Fin.insertNth j true w)) = 0 := by
    have hL : (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          (eval Yj (pderiv top4V Q) * eval Y (pderiv w (killVarBT top4V Q)) -
            eval Yj (killVarBT top4V Q) * eval Y (pderiv w (pderiv top4V Q))) *
              (η (Fin.insertNth i true w) + δ (Fin.insertNth i true w))) -
        (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          (eval Yj (pderiv top4V Q) * eval Y (pderiv w (killVarBT top4V Q)) -
            eval Yj (killVarBT top4V Q) * eval Y (pderiv w (pderiv top4V Q))) *
              η (Fin.insertNth i true w)) =
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          (eval Yj (pderiv top4V Q) * eval Y (pderiv w (killVarBT top4V Q)) -
            eval Yj (killVarBT top4V Q) * eval Y (pderiv w (pderiv top4V Q))) *
              δ (Fin.insertNth i true w) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ ↦ by ring
    have hR : (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          (eval Y (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
            eval Y (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
              (η (Fin.insertNth j true w) + δ (Fin.insertNth j true w))) -
        (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          (eval Y (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
            eval Y (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
              η (Fin.insertNth j true w)) =
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
          (eval Y (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
            eval Y (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
              δ (Fin.insertNth j true w) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ ↦ by ring
    linear_combination (h1 - h0) - hL + hR
  -- On face `j`, `δ (Fin.insertNth j true w) = 0` for all `w` since `M0 j = false`!
  have hsum_j : ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
      (eval Y (pderiv top4V Q) * eval Yj (pderiv w (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Yj (pderiv w (pderiv top4V Q))) *
          δ (Fin.insertNth j true w) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne : (Fin.insertNth j true w : Vertex 5) ≠ M0 := by
      intro heq; have := congrFun heq j; simp [hMj] at this
    simp [δ, hne]
  -- On face `i`, only `w = v` survives (`Fin.insertNth i true` is injective)!
  have hsum_i : ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w ≤ 2),
      (eval Yj (pderiv top4V Q) * eval Y (pderiv w (killVarBT top4V Q)) -
        eval Yj (killVarBT top4V Q) * eval Y (pderiv w (pderiv top4V Q))) *
          δ (Fin.insertNth i true w) =
      eval Yj (pderiv top4V Q) * eval Y (pderiv v (killVarBT top4V Q)) -
        eval Yj (killVarBT top4V Q) * eval Y (pderiv v (pderiv top4V Q)) := by
    rw [Finset.sum_eq_single v]
    · simp [δ, M0]
    · intro w _ hne
      have hne5 : (Fin.insertNth i true w : Vertex 5) ≠ M0 := by
        intro heq; apply hne; funext k
        have hk := congrFun heq (i.succAbove k); simpa [M0] using hk
      simp [δ, hne5]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩) hnot
  rw [hsum_i, hsum_j, sub_zero] at hdiff
  -- Now use `eval Yj B * eval Y A = eval Y B * eval Yj A` (from `hPi`) and `eval Yj A ≠ 0`!
  have hAj_eq : eval Yj (pderiv top4V Q) = eval (fun q ↦ z (j.succAbove q)) (topA Q (m3 0) (m3 1) (m3 2)) := by
    rw [← eval_topA]
  have hcr0 : eval Yj (killVarBT top4V Q) * eval Y (pderiv top4V Q) =
      eval Y (killVarBT top4V Q) * eval Yj (pderiv top4V Q) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB, ← eval_topA,
      eval_killVarBT, topProfile_update_top4V, ← eval_topB, ← eval_topA]
    exact hPi (fun q ↦ z (j.succAbove q)) (fun q ↦ z (i.succAbove q))
      (fun q hq ↦ by rw [hsame q hq])
  have hprod : eval Yj (pderiv top4V Q) *
      (eval Y (pderiv top4V Q) * eval Y (pderiv v (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv v (pderiv top4V Q))) = 0 := by
    linear_combination eval Y (pderiv top4V Q) * hdiff + eval Y (pderiv v (pderiv top4V Q)) * hcr0
  exact (mul_eq_zero.mp hprod).resolve_left (by rw [hAj_eq]; exact hAj_ne)

/-- **1-Line `botTopDisc` Diagonal Derivative Kill:**
for any `v : Vertex 4` (`Cube.weight v = 2`) and `(m₁, m₂, y)` with `eval ![m₁, m₂, y] (allDegAlpha Q) ≠ 0`,
if `(A · ∂_v B - B · ∂_v A)(topProfile m₀ m₁ m₂ (fun _ ↦ y) 0) = 0` for all `m₀ : K`, then
`eval (midProf ![m₁, m₂, y]) (pderiv v (botTopDisc Q)) = 0`! -/
private theorem pderiv_w2_botTopDisc_midProf_eq_zero_of_diag [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    (v : Vertex 4) (hv2 : Cube.weight v = 2) (m₁ m₂ y : K)
    (hα : eval ![m₁, m₂, y] (allDegAlpha Q) ≠ 0)
    (hcross_m0 : ∀ m₀ : K,
      let Y := topProfile m₀ m₁ m₂ (fun _ ↦ y) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv v (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv v (pderiv top4V Q)) = 0) :
    eval (midProf ![m₁, m₂, y]) (pderiv v (botTopDisc Q)) = 0 := by
  have hv_bot : v ≠ bot4V := by rintro rfl; revert hv2; decide
  set mp := midProf ![m₁, m₂, y]
  have hY_eq (m₀ : K) : topProfile m₀ m₁ m₂ (fun _ ↦ y) 0 = update mp bot4V m₀ := by
    funext w
    by_cases hwb : w = bot4V
    · subst hwb; simp [topProfile, (show Cube.weight (bot4V : Vertex 4) = 0 by decide)]
    · rw [update_of_ne hwb]; unfold topProfile mp midProf
      have h0 : Cube.weight w ≠ 0 := fun h ↦ hwb (eq_bot4V_of_wt0_wc w h)
      have hle := Cube.CountingCompletion.weight_le w
      rcases (show Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
          Cube.weight w = 4 by omega) with hc | hc | hc | hc
      · have hf : weightFin5 w = 1 := Fin.ext hc; simp [hc, hf]
      · have hf : weightFin5 w = 2 := Fin.ext hc; simp [hc, hf]
      · have hf : weightFin5 w = 3 := Fin.ext hc; simp [hc, hf]
      · have hf : weightFin5 w = 4 := Fin.ext hc; simp [hc, hf]
  set α := eval ![m₁, m₂, y] (allDegAlpha Q)
  set β := eval ![m₁, m₂, y] (allDegBeta Q)
  set γ := eval ![m₁, m₂, y] (allDegGamma Q)
  set δ := eval ![m₁, m₂, y] (allDegDelta Q)
  have hdisc : α * δ - β * γ = 0 := by
    have h := congrArg (eval ![m₁, m₂, y]) hΔ
    simp only [allDegDisc, map_sub, map_mul, map_zero] at h
    exact h
  have hA_m0 (m₀ : K) : eval (update mp bot4V m₀) (pderiv top4V Q) = α * m₀ + γ := by
    rw [← hY_eq, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA m₀ m₁ m₂ y).1]
    have hs : ((![m₀, m₁, m₂, y] : Fin 4 → K) ∘ Fin.succ) = ![m₁, m₂, y] := by
      funext i; fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
  have hB_m0 (m₀ : K) : eval (update mp bot4V m₀) (killVarBT top4V Q) = β * m₀ + δ := by
    rw [← hY_eq, eval_killVarBT, topProfile_update_top4V, ← eval_topB,
      (eval_diag_topA_topB_eq_allDeg hMA m₀ m₁ m₂ y).2]
    have hs : ((![m₀, m₁, m₂, y] : Fin 4 → K) ∘ Fin.succ) = ![m₁, m₂, y] := by
      funext i; fin_cases i <;> rfl
    simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl
  have hmp0 : mp bot4V = 0 := by simp [mp, midProf, weightFin5_bot4V]
  have hC11 : eval mp (botTopC11 Q) = α := by
    have h := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V)) mp 1
    have h0 := hA_m0 0; have h1 := hA_m0 1
    rw [h1, h0] at h; unfold botTopC11; linear_combination -h
  have hC01 : eval mp (botTopC01 Q) = γ := by
    have h := hA_m0 0
    unfold botTopC01; rw [eval_killVarBT, h]; ring
  have hC10 : eval mp (botTopC10 Q) = β := by
    have h := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V)) mp 1
    have h0 := hB_m0 0; have h1 := hB_m0 1
    rw [h1, h0] at h; unfold botTopC10; linear_combination -h
  have hC00 : eval mp (botTopC00 Q) = δ := by
    have h := hB_m0 0
    unfold botTopC00; rw [eval_killVarBT, h]; ring
  set d11 := eval mp (pderiv v (botTopC11 Q))
  set d01 := eval mp (pderiv v (botTopC01 Q))
  set d10 := eval mp (pderiv v (botTopC10 Q))
  set d00 := eval mp (pderiv v (botTopC00 Q))
  have hdA_m0 (m₀ : K) : eval (update mp bot4V m₀) (pderiv v (pderiv top4V Q)) = d11 * m₀ + d01 := by
    have hp : pderiv v (pderiv top4V Q) = X bot4V * pderiv v (botTopC11 Q) + pderiv v (botTopC01 Q) := by
      rw [pderiv_top4V_eq_botTop hMA, map_add, pderiv_mul, pderiv_X,
        Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) hv_bot.symm, zero_mul, zero_add, add_comm]
    rw [hp, map_add, map_mul, eval_X, update_self]
    have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq (botTopC11_deg_bot_top hMA).1))
      (f := update mp bot4V m₀) (g := mp) (fun w hw ↦ update_of_ne hw _ _)
    have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq (botTopC01_deg_bot_top hMA).1))
      (f := update mp bot4V m₀) (g := mp) (fun w hw ↦ update_of_ne hw _ _)
    change m₀ * eval (update mp bot4V m₀) (pderiv v (botTopC11 Q)) +
      eval (update mp bot4V m₀) (pderiv v (botTopC01 Q)) = d11 * m₀ + d01
    rw [show eval (update mp bot4V m₀) (pderiv v (botTopC11 Q)) = d11 from h1,
      show eval (update mp bot4V m₀) (pderiv v (botTopC01 Q)) = d01 from h2]; ring
  have hdB_m0 (m₀ : K) : eval (update mp bot4V m₀) (pderiv v (killVarBT top4V Q)) = d10 * m₀ + d00 := by
    have hp : pderiv v (killVarBT top4V Q) = X bot4V * pderiv v (botTopC10 Q) + pderiv v (botTopC00 Q) := by
      rw [killVarBT_top4V_eq_botTop hMA, map_add, pderiv_mul, pderiv_X,
        Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) hv_bot.symm, zero_mul, zero_add, add_comm]
    rw [hp, map_add, map_mul, eval_X, update_self]
    have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq (botTopC10_deg_bot_top hMA).1))
      (f := update mp bot4V m₀) (g := mp) (fun w hw ↦ update_of_ne hw _ _)
    have h2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq (botTopC00_deg_bot_top Q).1))
      (f := update mp bot4V m₀) (g := mp) (fun w hw ↦ update_of_ne hw _ _)
    change m₀ * eval (update mp bot4V m₀) (pderiv v (botTopC10 Q)) +
      eval (update mp bot4V m₀) (pderiv v (botTopC00 Q)) = d10 * m₀ + d00
    rw [show eval (update mp bot4V m₀) (pderiv v (botTopC10 Q)) = d10 from h1,
      show eval (update mp bot4V m₀) (pderiv v (botTopC00 Q)) = d00 from h2]; ring
  have hq (m₀ : K) : (α * m₀ + γ) * (d10 * m₀ + d00) - (β * m₀ + δ) * (d11 * m₀ + d01) = 0 := by
    have hc := hcross_m0 m₀
    dsimp only at hc
    rw [hY_eq, hA_m0, hB_m0, hdA_m0, hdB_m0] at hc; exact hc
  have hq0 := hq 0; have hq1 := hq 1; have hqm1 := hq (-1)
  have hc1 : α * d00 + γ * d10 - β * d01 - δ * d11 = 0 :=
    (mul_eq_zero.mp (show (2 : K) * (α * d00 + γ * d10 - β * d01 - δ * d11) = 0 by
      linear_combination hq1 - hqm1)).resolve_left two_ne_zero
  have hc2 : α * d10 - β * d11 = 0 :=
    (mul_eq_zero.mp (show (2 : K) * (α * d10 - β * d11) = 0 by
      linear_combination hq1 + hqm1 - 2 * hq0)).resolve_left two_ne_zero
  have hbt : eval mp (pderiv v (botTopDisc Q)) = d11 * δ + α * d00 - d10 * γ - β * d01 := by
    unfold botTopDisc
    simp only [map_sub, pderiv_mul, map_add, map_mul, hC11, hC00, hC10, hC01]
    dsimp only [d11, d00, d10, d01]; ring
  rw [hbt]
  exact (mul_eq_zero.mp (show α * (d11 * δ + α * d00 - d10 * γ - β * d01) = 0 by
    linear_combination α * hc1 - 2 * γ * hc2 + 2 * d11 * hdisc)).resolve_left hα

/-! ### Section 2: Universal Cramer Parameterization, Rank-3 Upgrade & Slot-Killing Algebra -/

/-- **Universal `n × n` Cramer Parameterization (`n = 2, 3, 4`):**
whenever `Md_{k,j} = poleDW Q m3 (idx k) (vs j)` has `Md.det ≠ 0`, there is a nonzero polynomial
`G : MvPolynomial (Fin n) K` such that every `y` with `eval y G ≠ 0` is realized by an explicit
`η = e₅(bot5W) + ∑ j, x_j • vs j` with `∀ m, α + poleCW Q x m η ≠ 0` and `∀ k, z (idx k) = y k`! -/
private theorem exists_eta_of_rank_Md {n : ℕ}
    {Q : MvPolynomial (Vertex 4) K} {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (idx : Fin n → Fin 5) (vs : Fin n → Vertex 5 → K) (hvs_bot : ∀ j : Fin n, vs j bot5W = 0)
    (hdet : (Matrix.of fun k j : Fin n ↦ poleDW Q m3 (idx k) (vs j)).det ≠ 0) :
    let α := eval m3 (allDegAlpha Q)
    let x₀_star := -eval m3 (allDegGamma Q) / α
    let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
    let τ := -eval m3 (allDegBeta Q) / α
    ∃ G : MvPolynomial (Fin n) K, G ≠ 0 ∧
      ∀ y : Fin n → K, eval y G ≠ 0 →
        ∃ xK : Fin n → K,
          let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin n, xK j * vs j M
          η bot5W = 1 ∧
          (∀ m : Fin 5, α + poleCW Q x m η ≠ 0) ∧
          (∀ k : Fin n, τ - poleDW Q m3 (idx k) η / (α * (α + poleCW Q x (idx k) η)) = y k) := by
  intro α x₀_star x τ
  let Md : Matrix (Fin n) (Fin n) K := Matrix.of fun k j ↦ poleDW Q m3 (idx k) (vs j)
  let Mp : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
    Matrix.of fun k j ↦
      C (poleDW Q m3 (idx k) (vs j)) -
        C (α * poleCW Q x (idx k) (vs j)) * (C τ - X k)
  let rhsP : Fin n → MvPolynomial (Fin n) K := fun k ↦ C (α ^ 2) * (C τ - X k)
  let Pdet : MvPolynomial (Fin n) K := Mp.det
  let xP : Fin n → MvPolynomial (Fin n) K := fun j ↦ ∑ k : Fin n, Mp.adjugate j k * rhsP k
  let Qm : Fin 5 → MvPolynomial (Fin n) K := fun m ↦
    C α * Pdet + ∑ j : Fin n, C (poleCW Q x m (vs j)) * xP j
  let G : MvPolynomial (Fin n) K := Pdet * ∏ m : Fin 5, Qm m
  have hMp_τ : Mp.map (eval (fun _ : Fin n ↦ τ)) = Md := by
    ext k j; simp [Mp, Md]
  have hPdet_τ : eval (fun _ : Fin n ↦ τ) Pdet = Md.det := by
    dsimp only [Pdet]; rw [RingHom.map_det]; change (Mp.map _).det = Md.det; rw [hMp_τ]
  have hxP_τ (j : Fin n) : eval (fun _ : Fin n ↦ τ) (xP j) = 0 := by
    simp [xP, rhsP]
  have hQm_τ (m : Fin 5) : eval (fun _ : Fin n ↦ τ) (Qm m) = α * Md.det := by
    simp [Qm, hPdet_τ, hxP_τ]
  have hG_ne : G ≠ 0 := by
    intro h0
    have hτ := congrArg (eval (fun _ : Fin n ↦ τ)) h0
    simp only [G, map_mul, map_prod, hPdet_τ, hQm_τ, map_zero] at hτ
    exact mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ mul_ne_zero hα hdet) hτ
  refine ⟨G, hG_ne, fun y hy ↦ ?_⟩
  simp only [G, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at hy
  obtain ⟨hdet_y, hQm_y⟩ := hy
  let My : Matrix (Fin n) (Fin n) K := Mp.map (eval y)
  have hPdet_ev : eval y Pdet = My.det := by dsimp only [Pdet, My]; rw [RingHom.map_det]; rfl
  have hMy_det : My.det ≠ 0 := by rwa [← hPdet_ev]
  let xK : Fin n → K := fun j ↦ eval y (xP j) / My.det
  let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin n, xK j * vs j M
  have hη_bot : η bot5W = 1 := by simp [η, hvs_bot]
  have hbotC (m : Fin 5) : poleCW Q x m (fun M ↦ if M = bot5W then (1 : K) else 0) = 0 := by
    unfold poleCW; refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hne : (Fin.insertNth m false v : Vertex 5) ≠ bot5W := by
      intro hc; have h1 := congrArg Cube.weight hc; rw [wt_ins_false_wc] at h1
      have hb0 : Cube.weight (bot5W : Vertex 5) = 0 := by decide
      omega
    dsimp only; rw [ite_eq_right hne, mul_zero]
  have hbotD (m : Fin 5) : poleDW Q m3 m (fun M ↦ if M = bot5W then (1 : K) else 0) = 0 := by
    unfold poleDW; refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (Fin.insertNth m false (w2V r) : Vertex 5) ≠ bot5W := by
      intro hc; have h1 := congrArg Cube.weight hc; rw [wt_ins_false_wc] at h1
      have hw2 : Cube.weight (w2V r) = 2 := wt_w2V_wc r
      have hb0 : Cube.weight (bot5W : Vertex 5) = 0 := by decide
      omega
    dsimp only; rw [ite_eq_right hne, mul_zero]
  have hη_C (m : Fin 5) : poleCW Q x m η = ∑ j : Fin n, xK j * poleCW Q x m (vs j) := by
    show poleCW Q x m (fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin n, xK j * vs j M) = _
    rw [poleCW_add, hbotC, zero_add, poleCW_sum]
    exact Finset.sum_congr rfl fun j _ ↦ poleCW_smul Q x m (xK j) (vs j)
  have hη_D (m : Fin 5) : poleDW Q m3 m η = ∑ j : Fin n, xK j * poleDW Q m3 m (vs j) := by
    show poleDW Q m3 m (fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin n, xK j * vs j M) = _
    rw [poleDW_add, hbotD, zero_add, poleDW_sum]
    exact Finset.sum_congr rfl fun j _ ↦ poleDW_smul Q m3 m (xK j) (vs j)
  have hreg_η (m : Fin 5) : α + poleCW Q x m η ≠ 0 := by
    have hmul : My.det * (α + poleCW Q x m η) = eval y (Qm m) := by
      rw [hη_C]
      simp only [Qm, map_add, map_mul, map_sum, eval_C, hPdet_ev, xK, mul_add, Finset.mul_sum]
      congr 1; ring
      refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hMy_det]
    intro h0; rw [h0, mul_zero] at hmul; exact hQm_y m hmul.symm
  have hsol (k : Fin n) :
      poleDW Q m3 (idx k) η - α * (τ - y k) * poleCW Q x (idx k) η = α ^ 2 * (τ - y k) := by
    have hlin : (My.mulVec xK) k = α ^ 2 * (τ - y k) := by
      have hadj : My.adjugate = Mp.adjugate.map (eval y) := (RingHom.map_adjugate (eval y) Mp).symm
      have hxK_eq : xK = (My.det)⁻¹ • (My.adjugate.mulVec (fun l ↦ α ^ 2 * (τ - y l))) := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, xK, xP,
          map_sum, map_mul, rhsP, map_sub, eval_C, eval_X, hadj, Matrix.map_apply, div_eq_inv_mul]
      rw [hxK_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hMy_det, one_smul]
    rw [hη_D, hη_C]
    have hexp : (My.mulVec xK) k =
        (∑ j : Fin n, xK j * poleDW Q m3 (idx k) (vs j)) -
          α * (τ - y k) * (∑ j : Fin n, xK j * poleCW Q x (idx k) (vs j)) := by
      simp only [Matrix.mulVec, dotProduct, My, Mp, Matrix.map_apply, Matrix.of_apply, map_sub,
        map_mul, eval_C, eval_X, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [← hexp]
  refine ⟨xK, hη_bot, hreg_η, fun k ↦ ?_⟩
  have hden : α * (α + poleCW Q x (idx k) η) ≠ 0 := mul_ne_zero hα (hreg_η (idx k))
  have hs := hsol k
  change τ - poleDW Q m3 (idx k) η / (α * (α + poleCW Q x (idx k) η)) = y k
  have hdiv : poleDW Q m3 (idx k) η / (α * (α + poleCW Q x (idx k) η)) = τ - y k :=
    (div_eq_iff hden).mpr (by linear_combination hs)
  rw [hdiv]; ring

/-- **Rank-3 Upgrade to Full 4-Face Surjectivity:**
when `Md` on 4 faces `idx : Fin 4 → Fin 5` has rank 3 (top-left `3 × 3` `M3.det ≠ 0`, `vs 3 ∈ ker(D)`
with unique linear relation `r : Fin 4 → K`, `r 3 = -1`), and `vs 3` takes two distinct `poleCW`
values on `supp(r)`, there exists nonzero `G : MvPolynomial (Fin 4) K` hitting all generic `y : Fin 4 → K`! -/
private theorem exists_eta_of_rank3_upgrade
    {Q : MvPolynomial (Vertex 4) K} {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (idx : Fin 4 → Fin 5) (vs : Fin 4 → Vertex 5 → K) (hvs_bot : ∀ j : Fin 4, vs j bot5W = 0)
    (hv3_ker : ∀ k : Fin 4, poleDW Q m3 (idx k) (vs 3) = 0)
    (hM3_det : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx k.castSucc) (vs j.castSucc)).det ≠ 0)
    (r : Fin 4 → K) (hr3 : r 3 = -1)
    (hrel : ∀ j : Fin 4, ∑ k : Fin 4, r k * poleDW Q m3 (idx k) (vs j) = 0)
    (hdistinct : ∃ i₁ i₂ : Fin 4, r i₁ ≠ 0 ∧ r i₂ ≠ 0 ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx i₁) (vs 3) ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx i₂) (vs 3)) :
    let α := eval m3 (allDegAlpha Q)
    let x₀_star := -eval m3 (allDegGamma Q) / α
    let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
    let τ := -eval m3 (allDegBeta Q) / α
    ∃ G : MvPolynomial (Fin 4) K, G ≠ 0 ∧
      ∀ y : Fin 4 → K, eval y G ≠ 0 →
        ∃ xK : Fin 4 → K,
          let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin 4, xK j * vs j M
          η bot5W = 1 ∧
          (∀ m : Fin 5, α + poleCW Q x m η ≠ 0) ∧
          (∀ k : Fin 4, τ - poleDW Q m3 (idx k) η / (α * (α + poleCW Q x (idx k) η)) = y k) := by
  intro α x₀_star x τ
  let M3 : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun k j ↦ poleDW Q m3 (idx k.castSucc) (vs j.castSucc)
  let Mp : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) :=
    Matrix.of fun k j ↦
      C (poleDW Q m3 (idx k) (vs j)) -
        C (α * poleCW Q x (idx k) (vs j)) * (C τ - X k)
  let rhsP : Fin 4 → MvPolynomial (Fin 4) K := fun k ↦ C (α ^ 2) * (C τ - X k)
  let Pdet : MvPolynomial (Fin 4) K := Mp.det
  let xP : Fin 4 → MvPolynomial (Fin 4) K := fun j ↦ ∑ k : Fin 4, Mp.adjugate j k * rhsP k
  let Qm : Fin 5 → MvPolynomial (Fin 4) K := fun m ↦
    C α * Pdet + ∑ j : Fin 4, C (poleCW Q x m (vs j)) * xP j
  let G : MvPolynomial (Fin 4) K := Pdet * ∏ m : Fin 5, Qm m
  -- Evaluate at single-coordinate perturbation `y0 = update (fun _ ↦ τ) i₀ (τ - 1)` for `r i₀ ≠ 0`!
  have hSingle (i₀ : Fin 4) (hri₀ : r i₀ ≠ 0) :
      let y0 : Fin 4 → K := update (fun _ ↦ τ) i₀ (τ - 1)
      eval y0 Pdet = α * M3.det * r i₀ * poleCW Q x (idx i₀) (vs 3) ∧
      ∀ m : Fin 5, eval y0 (Qm m) =
        α ^ 2 * M3.det * r i₀ * (poleCW Q x (idx i₀) (vs 3) - poleCW Q x m (vs 3)) := by
    intro y0
    let My : Matrix (Fin 4) (Fin 4) K := Mp.map (eval y0)
    have hMy_entry (k j : Fin 4) :
        My k j = poleDW Q m3 (idx k) (vs j) -
          (if k = i₀ then α * poleCW Q x (idx i₀) (vs j) else 0) := by
      simp only [My, Mp, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, eval_C, eval_X, y0]
      by_cases hk : k = i₀
      · subst hk; simp
      · simp [hk]
    -- Row op `L`: replace row 3 by `-∑ k, r k * row k` (`det L = -r 3 = 1`)!
    let L : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of fun a b ↦ if a = 3 then -r b else if a = b then 1 else 0
    have hL_det : L.det = 1 := by
      rw [det_fin_four_wc]; simp [L, hr3]
    have hLMy_row3 (j : Fin 4) : (L * My) 3 j = r i₀ * (α * poleCW Q x (idx i₀) (vs j)) := by
      rw [Matrix.mul_apply]
      have h1 : ∑ k : Fin 4, L 3 k * My k j =
          -(∑ k : Fin 4, r k * poleDW Q m3 (idx k) (vs j)) +
            r i₀ * (α * poleCW Q x (idx i₀) (vs j)) := by
        have hsplit (k : Fin 4) : L 3 k * My k j =
            -(r k * poleDW Q m3 (idx k) (vs j)) +
              if k = i₀ then r i₀ * (α * poleCW Q x (idx i₀) (vs j)) else 0 := by
          simp only [L, Matrix.of_apply, ite_true, hMy_entry]
          by_cases hk : k = i₀
          · subst hk; simp; ring
          · simp [hk]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      rw [h1, hrel j, neg_zero, zero_add]
    have hLMy_lt3 (a : Fin 4) (ha3 : a ≠ 3) (j : Fin 4) : (L * My) a j = My a j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [L, ha3]
      · intro k _ hka; simp [L, ha3, hka.symm]
      · intro hnot; exact absurd (Finset.mem_univ a) hnot
    -- Second row op `U`: if `i₀ ≠ 3`, add `(1 / r i₀) * row 3` to row `i₀` to restore row `i₀` to `Md`!
    let U : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of fun a b ↦
        if a = b then 1
        else if a = i₀ ∧ b = 3 ∧ i₀ ≠ 3 then (r i₀)⁻¹ else 0
    have hU_det : U.det = 1 := by
      rw [det_fin_four_wc]; fin_cases i₀ <;> simp [U]
    have hULMy (a j : Fin 4) : (U * (L * My)) a j =
        if a = 3 then r i₀ * (α * poleCW Q x (idx i₀) (vs j))
        else poleDW Q m3 (idx a) (vs j) := by
      rw [Matrix.mul_apply]
      by_cases ha3 : a = 3
      · subst ha3; rw [ite_eq_left rfl, Finset.sum_eq_single 3]
        · simp [U, hLMy_row3]
        · intro k _ hk; simp [U, hk, Ne.symm hk]
        · intro hnot; exact absurd (Finset.mem_univ 3) hnot
      · rw [ite_eq_right ha3]
        by_cases hai : a = i₀
        · subst hai
          rw [Finset.sum_eq_add a 3 ha3]
          · simp only [U, Matrix.of_apply, ite_true, one_mul, ha3, ite_false, and_self,
              ne_eq, not_false_eq_true, hLMy_lt3 a ha3, hLMy_row3, hMy_entry]
            field_simp [hri₀]; ring
          · intro k _ ⟨hk1, hk2⟩; simp [U, Ne.symm hk1, hk2]
          · intro hnot; exact absurd (Finset.mem_univ a) hnot
          · intro hnot; exact absurd (Finset.mem_univ 3) hnot
        · rw [Finset.sum_eq_single a]
          · simp [U, hai, hLMy_lt3 a ha3, hMy_entry]
          · intro k _ hk; simp [U, Ne.symm hk, hai]
          · intro hnot; exact absurd (Finset.mem_univ a) hnot
    have hs3 (x : Fin 3) : (3 : Fin 4).succAbove x = x.castSucc := by revert x; decide
    have hsub_M3 : (U * (L * My)).submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) = M3 := by
      ext a b
      have ha3 : (3 : Fin 4).succAbove a ≠ 3 := Fin.succAbove_ne 3 a
      rw [Matrix.submatrix_apply, hULMy, ite_eq_right ha3, hs3, hs3]; rfl
    -- Compute `My.det` via `det(U * (L * My))` (last column has `0` in rows `0, 1, 2`!):
    have hPdet_val : eval y0 Pdet = α * M3.det * r i₀ * poleCW Q x (idx i₀) (vs 3) := by
      have hdet_eq : My.det = (U * (L * My)).det := by
        rw [Matrix.det_mul, Matrix.det_mul, hU_det, hL_det, one_mul, one_mul]
      have hev : eval y0 Pdet = My.det := by dsimp only [Pdet, My]; rw [RingHom.map_det]; rfl
      rw [hev, hdet_eq, Matrix.det_succ_column _ (3 : Fin 4), Finset.sum_eq_single (3 : Fin 4)]
      · rw [hsub_M3, hULMy 3 3, ite_eq_left rfl]
        simp only [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        ring
      · intro a _ ha3; rw [hULMy a 3, ite_eq_right ha3, hv3_ker a, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ 3) hnot
    -- Compute `(U * L) *ᵥ rhsK` = `e₃ * (-(r i₀) * α²)`:
    have hUL_rhs (a : Fin 4) :
        ((U * L).mulVec (fun k ↦ α ^ 2 * (τ - y0 k))) a =
          if a = 3 then -(r i₀ * α ^ 2) else 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hLr (k : Fin 4) : (L.mulVec (fun l ↦ α ^ 2 * (τ - y0 l))) k =
          if k = 3 then -(r i₀ * α ^ 2) else if k = i₀ then α ^ 2 else 0 := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
        · simp only [y0, update_self, sub_sub_cancel]
          by_cases hk3 : k = 3
          · subst hk3; simp [L]
          · rw [ite_eq_right hk3]
            by_cases hki : k = i₀
            · subst hki; simp [L, hk3]
            · simp [L, hk3, hki]
        · intro l _ hl; simp [y0, update_of_ne hl]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      rw [Matrix.mulVec, dotProduct]; simp_rw [hLr]
      by_cases ha3 : a = 3
      · subst ha3; rw [ite_eq_left rfl, Finset.sum_eq_single 3]
        · simp [U]
        · intro k _ hk; simp [U, hk, Ne.symm hk]
        · intro hnot; exact absurd (Finset.mem_univ 3) hnot
      · rw [ite_eq_right ha3]
        by_cases hai : a = i₀
        · subst hai
          rw [Finset.sum_eq_add a 3 ha3]
          · simp only [U, Matrix.of_apply, ite_true, one_mul, ha3, ite_false, and_self,
              ne_eq, not_false_eq_true]
            field_simp [hri₀]; ring
          · intro k _ ⟨hk1, hk2⟩; simp [U, Ne.symm hk1, hk2]
          · intro hnot; exact absurd (Finset.mem_univ a) hnot
          · intro hnot; exact absurd (Finset.mem_univ 3) hnot
        · rw [Finset.sum_eq_single a]
          · simp [U, ha3, hai]
          · intro k _ hk; simp [U, Ne.symm hk, hai]
          · intro hnot; exact absurd (Finset.mem_univ a) hnot
    -- Compute `eval y0 (xP j)` = `if j = 3 then -(r i₀ * α² * M3.det) else 0`:
    have hxP_val (j : Fin 4) : eval y0 (xP j) = if j = 3 then -(r i₀ * α ^ 2 * M3.det) else 0 := by
      have hadj_My : My.adjugate = (U * (L * My)).adjugate * (U * L) := by
        have h1 : U * (L * My) = (U * L) * My := (Matrix.mul_assoc U L My).symm
        rw [h1, Matrix.adjugate_mul_distrib]
        have hUL_inv : (U * L).adjugate * (U * L) = 1 := by
          rw [Matrix.adjugate_mul, Matrix.det_mul, hU_det, hL_det, mul_one, one_smul]
        rw [Matrix.mul_assoc, hUL_inv, Matrix.mul_one]
      have hxP_eq : eval y0 (xP j) = (My.adjugate.mulVec (fun k ↦ α ^ 2 * (τ - y0 k))) j := by
        have hadj : My.adjugate = Mp.adjugate.map (eval y0) :=
          (RingHom.map_adjugate (eval y0) Mp).symm
        simp only [xP, Matrix.mulVec, dotProduct, map_sum, map_mul, rhsP, map_sub, eval_C, eval_X,
          hadj, Matrix.map_apply]
      rw [hxP_eq, hadj_My, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      simp_rw [hUL_rhs]
      rw [Finset.sum_eq_single 3]
      · rw [ite_eq_left rfl, Matrix.adjugate_apply]
        by_cases hj3 : j = 3
        · subst hj3; rw [ite_eq_left rfl, Matrix.det_succ_row _ (3 : Fin 4), Finset.sum_eq_single (3 : Fin 4)]
          · have hsub : ((U * (L * My)).updateRow 3 (Pi.single 3 1)).submatrix
                (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) = M3 := by
              ext a b
              have ha3 : (3 : Fin 4).succAbove a ≠ 3 := Fin.succAbove_ne 3 a
              rw [Matrix.submatrix_apply, Matrix.updateRow_ne ha3, hULMy, ite_eq_right ha3, hs3, hs3]; rfl
            rw [hsub, Matrix.updateRow_self, Pi.single_eq_same]
            simp only [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]; ring
          · intro k _ hk; rw [Matrix.updateRow_self, Pi.single_eq_of_ne hk, mul_zero, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ 3) hnot
        · rw [ite_eq_right hj3]
          have hdet0 : ((U * (L * My)).updateRow 3 (Pi.single j 1)).det = 0 := by
            refine Matrix.det_eq_zero_of_column_eq_zero (3 : Fin 4) fun a ↦ ?_
            by_cases ha3 : a = 3
            · subst ha3; rw [Matrix.updateRow_self, Pi.single_eq_of_ne (Ne.symm hj3)]
            · rw [Matrix.updateRow_ne ha3, hULMy a 3, ite_eq_right ha3]; exact hv3_ker a
          rw [hdet0, zero_mul]
      · intro k _ hk; rw [ite_eq_right hk, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ 3) hnot
    refine ⟨hPdet_val, fun m ↦ ?_⟩
    simp only [Qm, map_add, map_mul, map_sum, eval_C, hPdet_val, hxP_val]
    rw [Finset.sum_eq_single 3]
    · rw [ite_eq_left rfl]; ring
    · intro j _ hj; rw [ite_eq_right hj, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ 3) hnot
  obtain ⟨i₁, i₂, hr1, hr2, hne12⟩ := hdistinct
  have hPdet_ne : Pdet ≠ 0 := by
    by_cases hc1 : poleCW Q x (idx i₁) (vs 3) ≠ 0
    · intro h0; have h1 := (hSingle i₁ hr1).1; rw [h0, map_zero] at h1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα hM3_det) hr1) hc1 h1.symm
    · push Not at hc1
      have hc2 : poleCW Q x (idx i₂) (vs 3) ≠ 0 := fun h2 ↦ hne12 (hc1.trans h2.symm)
      intro h0; have h2 := (hSingle i₂ hr2).1; rw [h0, map_zero] at h2
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα hM3_det) hr2) hc2 h2.symm
  have hQm_ne (m : Fin 5) : Qm m ≠ 0 := by
    by_cases hc1 : poleCW Q x (idx i₁) (vs 3) ≠ poleCW Q x m (vs 3)
    · intro h0; have h1 := (hSingle i₁ hr1).2 m; rw [h0, map_zero] at h1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hM3_det) hr1)
        (sub_ne_zero.mpr hc1) h1.symm
    · push Not at hc1
      have hc2 : poleCW Q x (idx i₂) (vs 3) ≠ poleCW Q x m (vs 3) := fun h2 ↦ hne12 (hc1.trans h2.symm)
      intro h0; have h2 := (hSingle i₂ hr2).2 m; rw [h0, map_zero] at h2
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hM3_det) hr2)
        (sub_ne_zero.mpr hc2) h2.symm
  have hG_ne : G ≠ 0 :=
    mul_ne_zero hPdet_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hQm_ne m)
  refine ⟨G, hG_ne, fun y hy ↦ ?_⟩
  simp only [G, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at hy
  obtain ⟨hdet_y, hQm_y⟩ := hy
  let My : Matrix (Fin 4) (Fin 4) K := Mp.map (eval y)
  have hPdet_ev : eval y Pdet = My.det := by dsimp only [Pdet, My]; rw [RingHom.map_det]; rfl
  have hMy_det : My.det ≠ 0 := by rwa [← hPdet_ev]
  let xK : Fin 4 → K := fun j ↦ eval y (xP j) / My.det
  let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin 4, xK j * vs j M
  have hη_bot : η bot5W = 1 := by simp [η, hvs_bot]
  have hbotC (m : Fin 5) : poleCW Q x m (fun M ↦ if M = bot5W then (1 : K) else 0) = 0 := by
    unfold poleCW; refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hne : (Fin.insertNth m false v : Vertex 5) ≠ bot5W := by
      intro hc; have h1 := congrArg Cube.weight hc; rw [wt_ins_false_wc] at h1
      have hb0 : Cube.weight (bot5W : Vertex 5) = 0 := by decide
      omega
    dsimp only; rw [ite_eq_right hne, mul_zero]
  have hbotD (m : Fin 5) : poleDW Q m3 m (fun M ↦ if M = bot5W then (1 : K) else 0) = 0 := by
    unfold poleDW; refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (Fin.insertNth m false (w2V r) : Vertex 5) ≠ bot5W := by
      intro hc; have h1 := congrArg Cube.weight hc; rw [wt_ins_false_wc] at h1
      have hw2 : Cube.weight (w2V r) = 2 := wt_w2V_wc r
      have hb0 : Cube.weight (bot5W : Vertex 5) = 0 := by decide
      omega
    dsimp only; rw [ite_eq_right hne, mul_zero]
  have hη_C (m : Fin 5) : poleCW Q x m η = ∑ j : Fin 4, xK j * poleCW Q x m (vs j) := by
    show poleCW Q x m (fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin 4, xK j * vs j M) = _
    rw [poleCW_add, hbotC, zero_add, poleCW_sum]
    exact Finset.sum_congr rfl fun j _ ↦ poleCW_smul Q x m (xK j) (vs j)
  have hη_D (m : Fin 5) : poleDW Q m3 m η = ∑ j : Fin 4, xK j * poleDW Q m3 m (vs j) := by
    show poleDW Q m3 m (fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin 4, xK j * vs j M) = _
    rw [poleDW_add, hbotD, zero_add, poleDW_sum]
    exact Finset.sum_congr rfl fun j _ ↦ poleDW_smul Q m3 m (xK j) (vs j)
  have hreg_η (m : Fin 5) : α + poleCW Q x m η ≠ 0 := by
    have hmul : My.det * (α + poleCW Q x m η) = eval y (Qm m) := by
      rw [hη_C]
      simp only [Qm, map_add, map_mul, map_sum, eval_C, hPdet_ev, xK, mul_add, Finset.mul_sum]
      congr 1; ring
      refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hMy_det]
    intro h0; rw [h0, mul_zero] at hmul; exact hQm_y m hmul.symm
  have hsol (k : Fin 4) :
      poleDW Q m3 (idx k) η - α * (τ - y k) * poleCW Q x (idx k) η = α ^ 2 * (τ - y k) := by
    have hlin : (My.mulVec xK) k = α ^ 2 * (τ - y k) := by
      have hadj : My.adjugate = Mp.adjugate.map (eval y) := (RingHom.map_adjugate (eval y) Mp).symm
      have hxK_eq : xK = (My.det)⁻¹ • (My.adjugate.mulVec (fun l ↦ α ^ 2 * (τ - y l))) := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, xK, xP,
          map_sum, map_mul, rhsP, map_sub, eval_C, eval_X, hadj, Matrix.map_apply, div_eq_inv_mul]
      rw [hxK_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hMy_det, one_smul]
    rw [hη_D, hη_C]
    have hexp : (My.mulVec xK) k =
        (∑ j : Fin 4, xK j * poleDW Q m3 (idx k) (vs j)) -
          α * (τ - y k) * (∑ j : Fin 4, xK j * poleCW Q x (idx k) (vs j)) := by
      simp only [Matrix.mulVec, dotProduct, My, Mp, Matrix.map_apply, Matrix.of_apply, map_sub,
        map_mul, eval_C, eval_X, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [← hexp]
  refine ⟨xK, hη_bot, hreg_η, fun k ↦ ?_⟩
  have hden : α * (α + poleCW Q x (idx k) η) ≠ 0 := mul_ne_zero hα (hreg_η (idx k))
  have hs := hsol k
  change τ - poleDW Q m3 (idx k) η / (α * (α + poleCW Q x (idx k) η)) = y k
  have hdiv : poleDW Q m3 (idx k) η / (α * (α + poleCW Q x (idx k) η)) = τ - y k :=
    (div_eq_iff hden).mpr (by linear_combination hs)
  rw [hdiv]; ring

/-! #### Elementary Zero-Division Slot-Killing Lemmas -/

/-- If `TopSlotPropAt Q m₀ m₁ m₂ q` holds, then replacing coordinate `q` of `u` inside
`eval u B * eval v A = eval v B * eval u A` preserves the identity whenever `eval u A ≠ 0`! -/
private theorem cross_update_of_topSlotPropAt {Q : MvPolynomial (Vertex 4) K}
    {m₀ m₁ m₂ : K} {q : Fin 4} (hq : TopSlotPropAt Q m₀ m₁ m₂ q)
    {u v : Fin 4 → K} (hA : eval u (topA Q m₀ m₁ m₂) ≠ 0)
    (hcr : eval u (topB Q m₀ m₁ m₂) * eval v (topA Q m₀ m₁ m₂) =
      eval v (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂)) (t : K) :
    eval (update u q t) (topB Q m₀ m₁ m₂) * eval v (topA Q m₀ m₁ m₂) =
      eval v (topB Q m₀ m₁ m₂) * eval (update u q t) (topA Q m₀ m₁ m₂) := by
  have hs := hq u t
  have hmul : eval u (topA Q m₀ m₁ m₂) *
      (eval (update u q t) (topB Q m₀ m₁ m₂) * eval v (topA Q m₀ m₁ m₂) -
        eval v (topB Q m₀ m₁ m₂) * eval (update u q t) (topA Q m₀ m₁ m₂)) = 0 := by
    linear_combination eval v (topA Q m₀ m₁ m₂) * hs + eval (update u q t) (topA Q m₀ m₁ m₂) * hcr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA)

/-- **Zero-division affine slot kill:** if `eval u B * eval (update u s t) A = eval (update u s t) B * eval u A`
with `t ≠ u s`, then `eval u B * eval (update u s t') A = eval (update u s t') B * eval u A` for ALL `t' : K`! -/
private theorem topSlotPropAt_point_of_ne {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {m₀ m₁ m₂ : K} (s : Fin 4) {u : Fin 4 → K} {t : K} (hne : t ≠ u s)
    (hcr : eval u (topB Q m₀ m₁ m₂) * eval (update u s t) (topA Q m₀ m₁ m₂) =
      eval (update u s t) (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂)) (t' : K) :
    eval u (topB Q m₀ m₁ m₂) * eval (update u s t') (topA Q m₀ m₁ m₂) =
      eval (update u s t') (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂) := by
  have hdegB := topB_degreeOf_le hMA m₀ m₁ m₂ s
  have hdegA := topA_degreeOf_le hMA m₀ m₁ m₂ s
  have hlin (F : MvPolynomial (Fin 4) K) (hF : F.degreeOf s ≤ 1) (w : K) :
      eval (update u s w) F = eval u F + (w - u s) * eval u (pderiv s F) := by
    have h1 := eval_update_of_degreeOf_le_one hF u w
    have h0 := eval_update_of_degreeOf_le_one hF u (u s)
    rw [update_eq_self] at h0; linear_combination h1 - h0
  rw [hlin _ hdegA t, hlin _ hdegB t] at hcr
  have hdet0 : (t - u s) * (eval u (topB Q m₀ m₁ m₂) * eval u (pderiv s (topA Q m₀ m₁ m₂)) -
      eval u (pderiv s (topB Q m₀ m₁ m₂)) * eval u (topA Q m₀ m₁ m₂)) = 0 := by
    linear_combination hcr
  have hwr : eval u (topB Q m₀ m₁ m₂) * eval u (pderiv s (topA Q m₀ m₁ m₂)) -
      eval u (pderiv s (topB Q m₀ m₁ m₂)) * eval u (topA Q m₀ m₁ m₂) = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left (sub_ne_zero.mpr hne)
  rw [hlin _ hdegA t', hlin _ hdegB t']
  linear_combination (t' - u s) * hwr

/-- **Upgrading a dense `TopSlotPropAt` (at fixed `(m₀, m₁, m₂)`) to ALL `u : Fin 4 → K`:**
if `G : MvPolynomial (Fin 4) K` is nonzero and `eval u B * eval (update u s t) A = ...` holds
for all `u` with `eval u G ≠ 0` and all `t : K`, then `TopSlotPropAt Q m₀ m₁ m₂ s`! -/
private theorem topSlotPropAt_of_dense_u [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {m₀ m₁ m₂ : K} (s : Fin 4) {G : MvPolynomial (Fin 4) K} (hG : G ≠ 0)
    (hpt : ∀ u : Fin 4 → K, eval u G ≠ 0 → ∀ t : K,
      eval u (topB Q m₀ m₁ m₂) * eval (update u s t) (topA Q m₀ m₁ m₂) =
        eval (update u s t) (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂)) :
    TopSlotPropAt Q m₀ m₁ m₂ s := by
  intro u t
  let P : MvPolynomial (Fin 4) K :=
    topB Q m₀ m₁ m₂ * aeval (update X s (C t)) (topA Q m₀ m₁ m₂) -
      aeval (update X s (C t)) (topB Q m₀ m₁ m₂) * topA Q m₀ m₁ m₂
  have hP0 : P = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG fun y hy ↦ ?_
    simp only [P, map_sub, map_mul, eval_aeval_wc]
    have hupd : (fun i ↦ eval y (update X s (C t) i)) = update y s t := by
      funext i; by_cases hi : i = s
      · subst hi; simp
      · simp [update_of_ne hi]
    rw [hupd]; exact sub_eq_zero.mpr (hpt y hy t)
  have hu := congrArg (eval u) hP0
  simp only [P, map_sub, map_mul, eval_aeval_wc, map_zero] at hu
  have hupd : (fun i ↦ eval u (update X s (C t) i)) = update u s t := by
    funext i; by_cases hi : i = s
    · subst hi; simp
    · simp [update_of_ne hi]
  rw [hupd] at hu; exact (sub_eq_zero.mp hu).symm

/-- Density upgrade of `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s` over `m3 : Fin 3 → K` to ALL triples. -/
private theorem topSlotPropAt_all_of_dense_triple [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (s : Fin 4)
    {G : MvPolynomial (Fin 3) K} (hG : G ≠ 0)
    (hpt : ∀ m3 : Fin 3 → K, eval m3 G ≠ 0 → TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s) :
    ∀ p q r : K, TopSlotPropAt Q p q r s := by
  intro p q r y t
  let profA (y' : Fin 4 → K) : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then C (y' (lagW3Idx v))
    else 0
  have hprofA_ev (y' : Fin 4 → K) (m3 : Fin 3 → K) :
      (fun i ↦ eval m3 (profA y' i)) = topProfile (m3 0) (m3 1) (m3 2) y' 0 := by
    funext v; unfold profA topProfile; split_ifs <;> simp
  have hevA (y' : Fin 4 → K) (m3 : Fin 3 → K) :
      eval m3 (aeval (profA y') (pderiv top4V Q)) = eval y' (topA Q (m3 0) (m3 1) (m3 2)) := by
    rw [eval_aeval_wc, hprofA_ev, ← eval_topA]
  have hevB (y' : Fin 4 → K) (m3 : Fin 3 → K) :
      eval m3 (aeval (profA y') (killVarBT top4V Q)) = eval y' (topB Q (m3 0) (m3 1) (m3 2)) := by
    rw [eval_aeval_wc, hprofA_ev, eval_killVarBT, topProfile_update_top4V, ← eval_topB]
  let P : MvPolynomial (Fin 3) K :=
    aeval (profA y) (killVarBT top4V Q) * aeval (profA (update y s t)) (pderiv top4V Q) -
      aeval (profA (update y s t)) (killVarBT top4V Q) * aeval (profA y) (pderiv top4V Q)
  have hP0 : P = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG fun m3 hm3 ↦ ?_
    simp only [P, map_sub, map_mul, hevA, hevB]
    exact sub_eq_zero.mpr (hpt m3 hm3 y t).symm
  have h := congrArg (eval ![p, q, r]) hP0
  simp only [P, map_sub, map_mul, hevA, hevB, map_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- **General `S_killed`-invariance:** if `TopSlotPropAt Q m₀ m₁ m₂ q` holds for every `q ∈ S_killed`,
then `eval u B * eval u' A = eval u' B * eval u A` whenever `u` and `u'` agree on all `q ∉ S_killed`! -/
private theorem cross_eq_of_eq_outside_killed [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {m₀ m₁ m₂ : K} (S_killed : Finset (Fin 4))
    (hS : ∀ q ∈ S_killed, TopSlotPropAt Q m₀ m₁ m₂ q) :
    ∀ u u' : Fin 4 → K, (∀ q : Fin 4, q ∉ S_killed → u q = u' q) →
      eval u (topB Q m₀ m₁ m₂) * eval u' (topA Q m₀ m₁ m₂) =
        eval u' (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂) := by
  classical
  set A := topA Q m₀ m₁ m₂
  set B := topB Q m₀ m₁ m₂
  by_cases hA0 : A = 0
  · intro u u' _; simp [hA0]
  have hstep (k : ℕ) (hk : k ≤ 4) : ∀ u u' : Fin 4 → K,
      (∀ q : Fin 4, q ∉ S_killed → u q = u' q) →
      (∀ i : Fin 4, k ≤ i.val → u i = u' i) →
      eval u B * eval u' A = eval u' B * eval u A := by
    revert hk
    induction k with
    | zero =>
      intro _ u u' _ hall
      have heq : u = u' := funext fun i ↦ hall i (Nat.zero_le _)
      rw [heq]
    | succ k ih =>
      intro hk u u' hout hall
      let i₀ : Fin 4 := ⟨k, hk⟩
      by_cases hi : i₀ ∉ S_killed
      · refine ih (Nat.le_of_succ_le hk) u u' hout fun j hj ↦ ?_
        by_cases hjk : j.val = k
        · have hj0 : j = i₀ := Fin.ext hjk
          rw [hj0]; exact hout i₀ hi
        · exact hall j (by omega)
      · push Not at hi
        let embR (j : Fin 4) : Fin 4 ⊕ Fin 4 :=
          if j ∉ S_killed ∨ k < j.val then Sum.inl j else Sum.inr j
        let embMid (j : Fin 4) : Fin 4 ⊕ Fin 4 :=
          if j = i₀ then Sum.inr i₀ else Sum.inl j
        let Q8 : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
          rename Sum.inl B * rename embR A - rename embR B * rename Sum.inl A
        have hAmid_ne : rename embMid A ≠ 0 := by
          intro h0; apply hA0
          have hinj : Function.Injective embMid := by
            intro a b hab; dsimp only [embMid] at hab
            by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;> simp [ha, hb] at hab ⊢
            exact hab
          exact MvPolynomial.rename_injective embMid hinj (h0.trans (map_zero _).symm)
        have hQ8 : Q8 = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hAmid_ne fun z hz ↦ ?_
          rw [eval_rename] at hz
          set ul : Fin 4 → K := z ∘ Sum.inl
          set ur : Fin 4 → K := z ∘ embR
          set um : Fin 4 → K := z ∘ embMid
          have hum_eq : um = update ul i₀ (ur i₀) := by
            funext j; dsimp only [um, ul, ur, Function.comp_apply, embMid, embR]
            by_cases hji : j = i₀
            · subst hji; simp [hi, i₀]
            · simp [hji]
          have h1 : eval ul B * eval um A = eval um B * eval ul A := by
            rw [hum_eq]; exact (hS i₀ hi ul (ur i₀)).symm
          have h2 : eval um B * eval ur A = eval ur B * eval um A := by
            refine ih (Nat.le_of_succ_le hk) um ur ?_ fun j hj ↦ ?_
            · intro q hq
              have hqi : q ≠ i₀ := fun heq ↦ hq (heq ▸ hi)
              rw [hum_eq, update_of_ne hqi]
              dsimp only [ul, ur, Function.comp_apply, embR]; simp [hq]
            · rw [hum_eq]
              by_cases hji : j = i₀
              · subst hji; simp
              · rw [update_of_ne hji]
                have hgt : k < j.val := lt_of_le_of_ne hj (fun h ↦ hji (Fin.ext h.symm))
                dsimp only [ul, ur, Function.comp_apply, embR]; simp [hgt]
          have hmul : eval um A * (eval ul B * eval ur A - eval ur B * eval ul A) = 0 := by
            linear_combination eval ur A * h1 + eval ul A * h2
          simp only [Q8, map_sub, map_mul, eval_rename]
          exact (mul_eq_zero.mp hmul).resolve_left hz
        have h := congrArg (eval (Sum.elim u u')) hQ8
        simp only [Q8, map_sub, map_mul, eval_rename, map_zero] at h
        have hl : Sum.elim u u' ∘ Sum.inl = u := by funext j; rfl
        have hr : Sum.elim u u' ∘ embR = u' := by
          funext j; dsimp only [Function.comp_apply, embR]
          split_ifs with hc
          · rcases hc with hnot | hgt
            · exact hout j hnot
            · exact hall j (Nat.succ_le_of_lt hgt)
          · rfl
        rw [hl, hr] at h; exact sub_eq_zero.mp h
  intro u u' hout
  exact hstep 4 le_rfl u u' hout fun i hi ↦ absurd hi (not_le.mpr i.isLt)

/-- Combining three `TopSlotPropAt`s (all `q ≠ n₀`) gives `PiFacetSlotAt` at `(m₀, m₁, m₂)`! -/
private theorem piFacetSlotAt_of_three_slots [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {m₀ m₁ m₂ : K} (n₀ : Fin 4)
    (hslots : ∀ q : Fin 4, q ≠ n₀ → TopSlotPropAt Q m₀ m₁ m₂ q) :
    ∀ u u' : Fin 4 → K, u n₀ = u' n₀ →
      eval u (topB Q m₀ m₁ m₂) * eval u' (topA Q m₀ m₁ m₂) =
        eval u' (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂) := by
  intro u u' hn0
  refine cross_eq_of_eq_outside_killed (Finset.univ.erase n₀)
    (fun q hq ↦ hslots q (Finset.mem_erase.mp hq).1) u u' fun q hq ↦ ?_
  have hqn : q = n₀ := by
    by_contra hne; exact hq (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩)
  rw [hqn]; exact hn0

/-- **Dense `topA` nonvanishing:** if `eval ![m₀, m₁, m₂, y₀] (allDegA Q) ≠ 0`, then `topA Q m₀ m₁ m₂ ≠ 0`! -/
private theorem topA_ne_zero_of_allDegA_ne {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {m₀ m₁ m₂ y₀ : K} (hA : eval ![m₀, m₁, m₂, y₀] (allDegA Q) ≠ 0) :
    topA Q m₀ m₁ m₂ ≠ 0 := by
  intro h0
  have h1 := (eval_diag_topA_topB_eq_allDeg hMA m₀ m₁ m₂ y₀).1
  rw [h0, map_zero] at h1; exact hA h1.symm

/-- **Killing slot `s₀` from `S_killed`-invariance + a dense witness `v` with `v s₀ ≠ u s₀` and `A(v) ≠ 0`!** -/
private theorem topSlotPropAt_of_killed_slots_and_ne [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) {m₀ m₁ m₂ : K}
    (S_killed : Finset (Fin 4))
    (hS : ∀ q ∈ S_killed, TopSlotPropAt Q m₀ m₁ m₂ q) (s₀ : Fin 4)
    {G : MvPolynomial (Fin 4) K} (hG : G ≠ 0)
    (hpt : ∀ u : Fin 4 → K, eval u G ≠ 0 →
      ∃ v : Fin 4 → K, (∀ q : Fin 4, q ∉ S_killed → q ≠ s₀ → v q = u q) ∧
        v s₀ ≠ u s₀ ∧
        eval v (topA Q m₀ m₁ m₂) ≠ 0 ∧
        eval u (topB Q m₀ m₁ m₂) * eval v (topA Q m₀ m₁ m₂) =
          eval v (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂)) :
    TopSlotPropAt Q m₀ m₁ m₂ s₀ := by
  refine topSlotPropAt_of_dense_u s₀ hG fun u hu t' ↦ ?_
  obtain ⟨v, heq_out, hne, hAv, hcr⟩ := hpt u hu
  set w : Fin 4 → K := update u s₀ (v s₀)
  have hvw : eval w (topB Q m₀ m₁ m₂) * eval v (topA Q m₀ m₁ m₂) =
      eval v (topB Q m₀ m₁ m₂) * eval w (topA Q m₀ m₁ m₂) := by
    refine cross_eq_of_eq_outside_killed S_killed hS w v fun q hq ↦ ?_
    by_cases hqs : q = s₀
    · subst hqs; simp [w]
    · simp only [w, update_of_ne hqs]; exact (heq_out q hq hqs).symm
  have huw : eval u (topB Q m₀ m₁ m₂) * eval w (topA Q m₀ m₁ m₂) =
      eval w (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂) := by
    have hmul : eval v (topA Q m₀ m₁ m₂) *
        (eval u (topB Q m₀ m₁ m₂) * eval w (topA Q m₀ m₁ m₂) -
          eval w (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂)) = 0 := by
      linear_combination eval w (topA Q m₀ m₁ m₂) * hcr - eval u (topA Q m₀ m₁ m₂) * hvw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAv)
  exact topSlotPropAt_point_of_ne hMA s₀ hne huw t'

/-- **Pulling a `Fin n`-dense `G` (`n = 2, 3, 4`) back to `Fin 4` along coordinate projection `proj : Fin n → Fin 4`:**
if `proj` is injective, `rename proj G ≠ 0`! -/
private theorem rename_ne_zero_of_inj {n : ℕ} {G : MvPolynomial (Fin n) K} (hG : G ≠ 0)
    (proj : Fin n → Fin 4) (hinj : Function.Injective proj) :
    rename proj G ≠ 0 := fun h0 ↦
  hG (MvPolynomial.rename_injective proj hinj (h0.trans (map_zero _).symm))

/-- **Nonzero `topA` after projecting onto a `Fin 3` or `Fin 4` face that contains the diagonal `(y, y, y, y)`:**
if `φ : Fin 4 → MvPolynomial (Fin n) K` maps `(y, ..., y) ↦ (y, y, y, y)` and `allDegA Q (m₀, m₁, m₂, y₀) ≠ 0`,
then `aeval φ (topA Q m₀ m₁ m₂) ≠ 0`! -/
private theorem aeval_topA_ne_zero_of_diag {n : ℕ} {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {m₀ m₁ m₂ y₀ : K} (hA : eval ![m₀, m₁, m₂, y₀] (allDegA Q) ≠ 0)
    (φ : Fin 4 → MvPolynomial (Fin n) K) (hdiag : ∀ q : Fin 4, eval (fun _ ↦ y₀) (φ q) = y₀) :
    aeval φ (topA Q m₀ m₁ m₂) ≠ 0 := by
  intro h0
  have h1 := congrArg (eval (fun _ : Fin n ↦ y₀)) h0
  rw [eval_aeval_wc, map_zero] at h1
  simp_rw [hdiag] at h1
  rw [(eval_diag_topA_topB_eq_allDeg hMA m₀ m₁ m₂ y₀).1] at h1
  exact hA h1


/-! ### Section 3: Dual `topSlotPropAt` 13-Support Classification & Complete `Plane 0` Closure -/

private theorem w2V_complement_wc (r : Fin 6) :
    vertexComplement (w2V r) = w2V r.rev := by
  revert r; decide

private theorem w2V_revVertex_wc (r : Fin 6) :
    revVertex (w2V r) =
      match r with
      | 0 => w2V 5
      | 1 => w2V 4
      | 2 => w2V 2
      | 3 => w2V 3
      | 4 => w2V 1
      | 5 => w2V 0 := by
  revert r; decide

/-- `w2MidPolyQ (complementPoly Q) r = rename Fin.rev (w2MidPolyQ Q r.rev)`. -/
private theorem w2MidPolyQ_complementPoly (Q : MvPolynomial (Vertex 4) K) (r : Fin 6) :
    w2MidPolyQ (complementPoly Q) r = rename Fin.rev (w2MidPolyQ Q r.rev) := by
  have hinj : Function.Injective (vertexComplement : Vertex 4 → Vertex 4) :=
    Function.LeftInverse.injective vertexComplement_involutive
  unfold w2MidPolyQ
  rw [botTopDisc_complementPoly,
    show w2V r = vertexComplement (w2V r.rev) by rw [w2V_complement_wc, Fin.rev_rev],
    show pderiv (vertexComplement (w2V r.rev)) (rename vertexComplement (botTopDisc Q)) =
      rename vertexComplement (pderiv (w2V r.rev) (botTopDisc Q)) by
      exact pderiv_rename (f := vertexComplement) hinj (w2V r.rev) (botTopDisc Q)]
  -- Wait: use `aeval_rename` and `rename_aeval`!
  rw [aeval_rename, show (rename Fin.rev : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K)
      (aeval (fun v : Vertex 4 ↦ (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v))
        (pderiv (w2V r.rev) (botTopDisc Q))) =
      aeval (fun v : Vertex 4 ↦ rename Fin.rev ((![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 v)))
        (pderiv (w2V r.rev) (botTopDisc Q)) from
      (AlgHom.comp_apply _ _ _).symm.trans (by
        congr 1; apply MvPolynomial.algHom_ext; intro v; simp)]
  congr 2; funext v
  dsimp only [Function.comp_apply]
  have hwt : weightFin5 (vertexComplement v) = (weightFin5 v).rev := by revert v; decide
  rw [hwt]
  generalize weightFin5 v = k
  fin_cases k <;> simp [Fin.rev]

/-- `w2MidPolyQ (revDirPoly Q) r = w2MidPolyQ Q (revW2Idx r)` (swapping `0↔5, 1↔4`, fixing `2, 3`). -/
private def revW2Idx : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 4
  | 2 => 2
  | 3 => 3
  | 4 => 1
  | 5 => 0

private theorem w2V_revVertex_eq_revW2Idx (r : Fin 6) :
    revVertex (w2V r) = w2V (revW2Idx r) := by
  revert r; decide

private theorem w2MidPolyQ_revDirPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (r : Fin 6) :
    w2MidPolyQ (revDirPoly Q) r = w2MidPolyQ Q (revW2Idx r) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus h.hα fun m hm ↦ ?_)
  rw [map_sub]
  have hm_rev : eval m (allDegAlpha (revDirPoly Q)) ≠ 0 := by
    rw [allDegAlpha_revDirPoly]; exact hm
  rw [eval_w2MidPolyQ_eq_layeredGradG_r1 (poleR1Data_revDirPoly h) m hm_rev r,
    eval_w2MidPolyQ_eq_layeredGradG_r1 h m hm (revW2Idx r)]
  have hx0 : -eval m (allDegGamma (revDirPoly Q)) / eval m (allDegAlpha (revDirPoly Q)) =
      -eval m (allDegGamma Q) / eval m (allDegAlpha Q) := by
    rw [allDegGamma_revDirPoly, allDegAlpha_revDirPoly]
  rw [hx0, layeredGradG_revDirPoly, w2V_revVertex_eq_revW2Idx, sub_self]

/-- Zero-sum of `w2MidPolyQ Q r` over all `r : Fin 6`! -/
private theorem sum_w2MidPolyQ_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) :
    ∑ r : Fin 6, w2MidPolyQ Q r = 0 := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus h.hα fun m hm ↦ ?_
  rw [map_sum]
  set x₀_star := -eval m (allDegGamma Q) / eval m (allDegAlpha Q)
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple Q x₀_star (m 0) (m 1) := by
    refine ⟨m 2, by rw [hm']; exact hm, ?_⟩
    rw [hm']; dsimp only [x₀_star]; field_simp [hm]; ring
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanQ x₀_star (m 0) (m 1) hgen
  have hA0 : eval (fun _ ↦ m 2) (topA Q x₀_star (m 0) (m 1)) = 0 := by rw [hA0_top, map_zero]
  have hB0 : eval (fun _ ↦ m 2) (topB Q x₀_star (m 0) (m 1)) = 0 := by rw [hB0_top, map_zero]
  have hterm (r : Fin 6) : eval m (w2MidPolyQ Q r) =
      layeredGradG Q x₀_star (m 0) (m 1) (m 2) (w2V r) :=
    eval_w2MidPolyQ_eq_layeredGradG_r1 h m hm r
  simp_rw [hterm]
  have hsum := sum_weight2_layeredGradG_eq_zero hCQ.multiAffine h.hΔ x₀_star (m 0) (m 1) (m 2) hA0 hB0
  have himg : (Finset.univ.image w2V : Finset (Vertex 4)) =
      Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by decide
  have hinj : Function.Injective (w2V : Fin 6 → Vertex 4) := by decide
  rw [← Finset.sum_image (f := fun v ↦ layeredGradG Q x₀_star (m 0) (m 1) (m 2) v)
    (fun a _ b _ hab ↦ hinj hab), himg]
  rw [Finset.sum_filter]
  simpa using hsum

/-- Bridge from universal generic-pole vanishing of `layeredGradG Q` on a weight-2 vertex `w2V r`
to polynomial vanishing `w2MidPolyQ Q r = 0`. -/
private theorem w2MidPolyQ_eq_zero_of_genericPole [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (r : Fin 6)
    (h0 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (w2V r) = 0) :
    w2MidPolyQ Q r = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus h.hα fun m hm ↦ ?_
  rw [eval_w2MidPolyQ_eq_layeredGradG_r1 h m hm r]
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  refine h0 (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) (m 0) (m 1) (m 2) ⟨m 2, by rw [hm']; exact hm, ?_⟩
  rw [hm']; field_simp [hm]; ring

/-- Bridge from `w2MidPolyQ Q r = 0` back to generic-pole vanishing of `layeredGradG Q ... (w2V r)`. -/
private theorem layeredGradG_eq_zero_of_w2MidPolyQ [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (r : Fin 6)
    (h0 : w2MidPolyQ Q r = 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (w2V r) = 0 := by
  intro x₀ x₁ x₂ x₃ hg
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  obtain ⟨hA0_top, hB0_top⟩ := h.hvanQ x₀ x₁ x₂ hg
  have hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) = 0 := by
    rw [← eval_topA, hA0_top, map_zero]
  have hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) Q = 0 := by
    rw [← eval_topB, hB0_top, map_zero]
  rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf hCQ.multiAffine x₀ x₁ x₂ x₃ hA0 hB0 (w2V r),
    ← eval_w2MidPolyQ Q r ![x₁, x₂, x₃], h0, map_zero]

private def IsPlane0 (Q : MvPolynomial (Vertex 4) K) : Prop :=
  w2MidPolyQ Q 0 = 0 ∧ w2MidPolyQ Q 5 = 0 ∧
  w2MidPolyQ Q 1 ≠ 0 ∧ w2MidPolyQ Q 3 ≠ 0 ∧
  w2MidPolyQ Q 2 = -w2MidPolyQ Q 1 ∧ w2MidPolyQ Q 4 = -w2MidPolyQ Q 3

/-- Helper: exact 2-element support predicate on `w2MidPolyQ Q`. -/
private def IsPairW2 (Q : MvPolynomial (Vertex 4) K) (r₁ r₂ : Fin 6) : Prop :=
  w2MidPolyQ Q r₁ ≠ 0 ∧ w2MidPolyQ Q r₂ = -w2MidPolyQ Q r₁ ∧
  ∀ r : Fin 6, r ≠ r₁ → r ≠ r₂ → w2MidPolyQ Q r = 0

/-! #### Free `TopSlotPropAt` Extraction & Universal Diagonal `O(ε¹)` Kill Helpers -/

/-- Whenever `w2MidPolyQ Q` does not vanish on `star(1) = {1, 2, 5}` nor on `star(3) = {0, 1, 3}`,
`∀ p q r, TopSlotPropAt Q p q r 1` holds automatically! -/
private theorem topSlotPropAt_one_of_stars_ne [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (hs1 : w2MidPolyQ Q 1 ≠ 0 ∨ w2MidPolyQ Q 2 ≠ 0 ∨ w2MidPolyQ Q 5 ≠ 0)
    (hs3 : w2MidPolyQ Q 0 ≠ 0 ∨ w2MidPolyQ Q 1 ≠ 0 ∨ w2MidPolyQ Q 3 ≠ 0) :
    ∀ p q r : K, TopSlotPropAt Q p q r 1 := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCQ.multiAffine) hCQ.consistent i j
  rcases topSlotPropAt_one_all_or_weight2_support hCQ.multiAffine hcross h.hΔ h.hW0R with hT1 | h01 | h03
  · exact hT1
  · exfalso; rcases hs1 with hn | hn | hn
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 1 fun _ _ _ _ hg ↦ h01 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 2 fun _ _ _ _ hg ↦ h01 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 5 fun _ _ _ _ hg ↦ h01 _ _ _ _ hg _ (by decide) (by decide))
  · exfalso; rcases hs3 with hn | hn | hn
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 0 fun _ _ _ _ hg ↦ h03 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 1 fun _ _ _ _ hg ↦ h03 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 3 fun _ _ _ _ hg ↦ h03 _ _ _ _ hg _ (by decide) (by decide))

/-- Whenever `w2MidPolyQ Q` does not vanish on `star(2) = {0, 2, 4}` nor on `star(0) = {3, 4, 5}`,
`∀ p q r, TopSlotPropAt Q p q r 2` holds automatically! -/
private theorem topSlotPropAt_two_of_stars_ne [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (hs2 : w2MidPolyQ Q 0 ≠ 0 ∨ w2MidPolyQ Q 2 ≠ 0 ∨ w2MidPolyQ Q 4 ≠ 0)
    (hs0 : w2MidPolyQ Q 3 ≠ 0 ∨ w2MidPolyQ Q 4 ≠ 0 ∨ w2MidPolyQ Q 5 ≠ 0) :
    ∀ p q r : K, TopSlotPropAt Q p q r 2 := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCQ.multiAffine) hCQ.consistent i j
  rcases topSlotPropAt_two_all_or_weight2_support hCQ.multiAffine hcross h.hΔ h.hW0R with hT2 | h02 | h00
  · exact hT2
  · exfalso; rcases hs2 with hn | hn | hn
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 0 fun _ _ _ _ hg ↦ h02 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 2 fun _ _ _ _ hg ↦ h02 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 4 fun _ _ _ _ hg ↦ h02 _ _ _ _ hg _ (by decide) (by decide))
  · exfalso; rcases hs0 with hn | hn | hn
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 3 fun _ _ _ _ hg ↦ h00 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 4 fun _ _ _ _ hg ↦ h00 _ _ _ _ hg _ (by decide) (by decide))
    · exact hn (w2MidPolyQ_eq_zero_of_genericPole h 5 fun _ _ _ _ hg ↦ h00 _ _ _ _ hg _ (by decide) (by decide))

/-- **Universal `O(ε¹)` Diagonal Kill:**
if on a nonempty Zariski-open locus `eval m3 H ≠ 0` (with `H ≠ 0`), `(A · ∂_{w2V r₀} B - B · ∂_{w2V r₀} A)`
vanishes on `(topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ y) 0)` for a Zariski-dense set of `y : K`
(i.e. whenever `eval (fun _ ↦ y) G_y ≠ 0` for some nonzero `G_y : MvPolynomial (Fin 1) K`),
then `w2MidPolyQ Q r₀ = 0`! -/
private theorem w2MidPolyQ_eq_zero_of_dense_diag_deriv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (r₀ : Fin 6)
    {H : MvPolynomial (Fin 3) K} (hH : H ≠ 0)
    (hdiag : ∀ m3 : Fin 3 → K, eval m3 H ≠ 0 →
      ∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ y : K, eval (fun _ ↦ y) Gy ≠ 0 →
        let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ y) 0
        eval Y (pderiv top4V Q) * eval Y (pderiv (w2V r₀) (killVarBT top4V Q)) -
          eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V r₀) (pderiv top4V Q)) = 0) :
    w2MidPolyQ Q r₀ = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  -- Build the 4-variable polynomial `P4(m₀, m₁, m₂, y) = (A · ∂_v B - B · ∂_v A)(topProfile m₀ m₁ m₂ (fun _ ↦ y) 0)`!
  let prof4 : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then X 3
    else 0
  let P4 : MvPolynomial (Fin 4) K :=
    aeval prof4 (pderiv top4V Q) * aeval prof4 (pderiv (w2V r₀) (killVarBT top4V Q)) -
      aeval prof4 (killVarBT top4V Q) * aeval prof4 (pderiv (w2V r₀) (pderiv top4V Q))
  have hev4 (x : Fin 4 → K) : eval x P4 =
      let Y := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv (w2V r₀) (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V r₀) (pderiv top4V Q)) := by
    simp only [P4, map_sub, map_mul, eval_aeval_wc]
    have hpf : (fun v ↦ eval x (prof4 v)) = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
      funext v; unfold prof4 topProfile; split_ifs <;> simp
    rw [hpf]
  -- Show `P4 = 0` via `rename Fin.castSucc H ≠ 0`!
  have hH4 : rename (Fin.castSucc : Fin 3 → Fin 4) H ≠ 0 := fun h0 ↦
    hH (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 3) (h0.trans (map_zero _).symm))
  have hP4_zero : P4 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH4 fun x hx ↦ ?_
    rw [eval_rename] at hx
    set m3 : Fin 3 → K := x ∘ Fin.castSucc
    obtain ⟨Gy, hGy, hy⟩ := hdiag m3 hx
    -- `y ↦ eval ![m3 0, m3 1, m3 2, y] P4` is a polynomial in `Fin 1` vanishing on `Gy ≠ 0`, hence 0 everywhere!
    let P1 : MvPolynomial (Fin 1) K :=
      aeval (![C (m3 0), C (m3 1), C (m3 2), X 0] : Fin 4 → MvPolynomial (Fin 1) K) P4
    have hP1 : P1 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGy fun t ht ↦ ?_
      have ht_eq : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by fin_cases i; rfl
      rw [← ht_eq] at ht
      simp only [P1, eval_aeval_wc]
      have hvec : (fun i : Fin 4 ↦ eval t (![C (m3 0), C (m3 1), C (m3 2), X 0] i)) =
          ![m3 0, m3 1, m3 2, t 0] := by funext i; fin_cases i <;> simp
      rw [hvec, hev4]
      exact hy (t 0) ht
    have hx_eq : x = ![m3 0, m3 1, m3 2, x 3] := by funext i; fin_cases i <;> rfl
    have h1 := congrArg (eval (fun _ : Fin 1 ↦ x 3)) hP1
    simp only [P1, eval_aeval_wc, map_zero] at h1
    have hvec : (fun i : Fin 4 ↦ eval (fun _ : Fin 1 ↦ x 3) (![C (m3 0), C (m3 1), C (m3 2), X 0] i)) = x := by
      rw [hx_eq]; funext i; fin_cases i <;> simp
    rwa [hvec] at h1
  -- Conclude `w2MidPolyQ Q r₀ = 0` via `pderiv_w2_botTopDisc_midProf_eq_zero_of_diag`!
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus h.hα fun m hm ↦ ?_
  rw [eval_w2MidPolyQ]
  have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
  rw [← hm']
  refine pderiv_w2_botTopDisc_midProf_eq_zero_of_diag hMA h.hΔ (w2V r₀) (wt_w2V_wc r₀)
    (m 0) (m 1) (m 2) (by rw [hm']; exact hm) fun m₀ ↦ ?_
  have h0 := congrArg (eval ![m₀, m 0, m 1, m 2]) hP4_zero
  rw [hev4, map_zero] at h0; exact h0

/-- **Polynomial clearing of 4 rational coordinates into a multiaffine `F : MvPolynomial (Fin 4) K`:**
if `F` has `degreeOf q ≤ 1` for all `q : Fin 4`, then
`(∏ q, den q) * eval (fun q ↦ num q / den q) F = eval t (clearDen4 F num den)`! -/
private def clearDen4 {n : ℕ} (F : MvPolynomial (Fin 4) K)
    (num den : Fin 4 → MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ μ ∈ F.support, C (F.coeff μ) * ∏ q : Fin 4, if μ q = 0 then den q else num q

private theorem eval_clearDen4 {n : ℕ} {F : MvPolynomial (Fin 4) K}
    (hF : ∀ q : Fin 4, F.degreeOf q ≤ 1) (num den : Fin 4 → MvPolynomial (Fin n) K)
    (t : Fin n → K) (hden : ∀ q : Fin 4, eval t (den q) ≠ 0) :
    eval t (clearDen4 F num den) =
      (∏ q : Fin 4, eval t (den q)) * eval (fun q ↦ eval t (num q) / eval t (den q)) F := by
  classical
  conv_rhs => rw [F.as_sum]
  rw [map_sum, Finset.mul_sum]
  simp only [clearDen4, map_sum, map_mul, eval_C, map_prod]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [eval_monomial]
  have hprod_eq :
      ∏ q : Fin 4, eval t (if μ q = 0 then den q else num q) =
      (∏ q : Fin 4, eval t (den q)) * (μ.prod fun q e ↦ (eval t (num q) / eval t (den q)) ^ e) := by
    have hfp : (μ.prod fun q e ↦ (eval t (num q) / eval t (den q)) ^ e) =
        ∏ q : Fin 4, (eval t (num q) / eval t (den q)) ^ μ q := by
      rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ _) fun q _ hqn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hqn, pow_zero]
    rw [hfp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hle : μ q ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support q hμ).trans (hF q)
    rcases (show μ q = 0 ∨ μ q = 1 by omega) with h0 | h1
    · simp [h0]
    · simp only [h1, one_ne_zero, ite_false, pow_one]
      have hd := hden q; field_simp [hd]
  rw [hprod_eq]; ring

/-- **3-Parameter Rational `O(ε¹)` Diagonal Kill:**
given `num, den : Fin 5 → MvPolynomial (Fin n) K` representing `z m(t) = num m(t) / den m(t)` for
an explicit `η(t)` (`η(t) bot5W = 1`, `den m(t) = α * (α + poleCW ...)`), if:
- `i, j` satisfy `∀ q ∉ S_diff, i.succAbove q = j.succAbove q` and `(Fin.insertNth i true (w2V r₀)) j = false`,
- there is SOME `t_j : Fin n → K` with `∀ q, den (j.succAbove q) (t_j) ≠ 0` and
  `eval (z(t_j) ∘ j.succAbove) (topA Q m₀ m₁ m₂) ≠ 0`,
- and there is a nonzero `G_diag : MvPolynomial (Fin 1) K` plus a map `t_of_y : K → Fin n → K`
  hitting `z(t_of_y y) ∘ i.succAbove = fun _ ↦ y` with `∀ q, den (i.succAbove q) (t_of_y y) ≠ 0`,
then `(A · ∂_{w2V r₀} B - B · ∂_{w2V r₀} A)(topProfile m₀ m₁ m₂ (fun _ ↦ y) 0) = 0` for all `y`
with `eval (fun _ ↦ y) G_diag ≠ 0`! -/
private theorem diag_deriv_zero_of_rational_param [IsAlgClosed K] [CharZero K] {n : ℕ}
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (S_diff : Finset (Fin 4))
    (hS : ∀ q ∈ S_diff, TopSlotPropAt Q (m3 0) (m3 1) (m3 2) q)
    (r₀ : Fin 6) (i j : Fin 5)
    (hsame : ∀ q : Fin 4, q ∉ S_diff → i.succAbove q = j.succAbove q)
    (hMj : (Fin.insertNth i true (w2V r₀) : Vertex 5) j = false)
    (ηF : (Fin n → K) → Vertex 5 → K)
    (num den : Fin 5 → MvPolynomial (Fin n) K)
    (hden_ne : ∀ m : Fin 5, den m ≠ 0)
    (hη_ok : ∀ t : Fin n → K, (∀ m : Fin 5, eval t (den m) ≠ 0) →
      let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let τ := -eval m3 (allDegBeta Q) / α
      ηF t bot5W = 1 ∧
      (∀ m : Fin 5, α + poleCW Q x m (ηF t) ≠ 0) ∧
      (∀ m : Fin 5, τ - poleDW Q m3 m (ηF t) / (α * (α + poleCW Q x m (ηF t))) =
        eval t (num m) / eval t (den m)))
    (t_j : Fin n → K) (htj_den : ∀ q : Fin 4, eval t_j (den (j.succAbove q)) ≠ 0)
    (htj_A : eval (fun q ↦ eval t_j (num (j.succAbove q)) / eval t_j (den (j.succAbove q)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0)
    (Gy : MvPolynomial (Fin 1) K) (hGy : Gy ≠ 0)
    (t_of_y : K → Fin n → K)
    (hty : ∀ y : K, eval (fun _ ↦ y) Gy ≠ 0 →
      (∀ q : Fin 4, eval (t_of_y y) (den (i.succAbove q)) ≠ 0) ∧
      ∀ q : Fin 4, eval (t_of_y y) (num (i.succAbove q)) / eval (t_of_y y) (den (i.succAbove q)) = y) :
    ∀ y : K, eval (fun _ ↦ y) Gy ≠ 0 →
      let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ y) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv (w2V r₀) (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V r₀) (pderiv top4V Q)) = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hPi := cross_eq_of_eq_outside_killed S_diff hS
  -- Build the 4-variable multiaffine polynomials `A4, B4, dA4, dB4` for `topProfile (m3 0) (m3 1) (m3 2) y 0`:
  let profY : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then C (m3 0)
    else if Cube.weight v = 1 then C (m3 1)
    else if Cube.weight v = 2 then C (m3 2)
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0
  have hprofY_ev (y : Fin 4 → K) :
      (fun v ↦ eval y (profY v)) = topProfile (m3 0) (m3 1) (m3 2) y 0 := by
    funext v; unfold profY topProfile; split_ifs <;> simp
  have hdeg_aeval (F : MvPolynomial (Vertex 4) K) (hF : IsMultiAffine F) (q : Fin 4) :
      (aeval profY F).degreeOf q ≤ 1 := by
    -- Express `aeval profY F` as `eval_prof`: every variable `v` with `profY v = X q` is `v = lagW3 q`!
    have huniq : ∀ v : Vertex 4, (profY v).degreeOf q ≤ if v = lagW3 q then 1 else 0 := by
      intro v; unfold profY
      by_cases h0 : Cube.weight v = 0
      · rw [ite_eq_left h0, degreeOf_C]; exact Nat.zero_le _
      · rw [ite_eq_right h0]
        by_cases h1 : Cube.weight v = 1
        · rw [ite_eq_left h1, degreeOf_C]; exact Nat.zero_le _
        · rw [ite_eq_right h1]
          by_cases h2 : Cube.weight v = 2
          · rw [ite_eq_left h2, degreeOf_C]; exact Nat.zero_le _
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3]
              by_cases hidx : lagW3Idx v = q
              · have hv : v = lagW3 q := by rw [← hidx]; exact lagW3_lagW3Idx_wc v h3
                rw [hidx, ite_eq_left hv, degreeOf_X]; simp
              · have hv : v ≠ lagW3 q := by intro heq; subst heq; exact hidx (lagW3Idx_lagW3_wc q)
                rw [ite_eq_right hv, degreeOf_X_of_ne (Ne.symm hidx)]
            · rw [ite_eq_right h3, degreeOf_zero]; exact Nat.zero_le _
    rw [F.as_sum, map_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
    rw [aeval_monomial]
    refine (degreeOf_mul_le q _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
    have hfp : (μ.prod fun v e ↦ profY v ^ e) = ∏ v : Vertex 4, profY v ^ μ v := by
      rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ _) fun v _ hvn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hvn, pow_zero]
    rw [hfp]
    have hprod_le : ∀ s : Finset (Vertex 4),
        (∏ v ∈ s, profY v ^ μ v).degreeOf q ≤ if lagW3 q ∈ s then 1 else 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 : (profY a ^ μ a).degreeOf q ≤ if a = lagW3 q then 1 else 0 := by
          refine (degreeOf_pow_le q _ _).trans ?_
          have hle : μ a ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support a hμ).trans (hF a)
          have hu := huniq a
          by_cases hal : a = lagW3 q
          · subst hal; rw [ite_eq_left rfl] at hu ⊢; nlinarith
          · rw [ite_eq_right hal] at hu ⊢; nlinarith
        refine (degreeOf_mul_le q _ _).trans ((Nat.add_le_add h1 ih).trans ?_)
        by_cases hal : a = lagW3 q
        · subst hal; simp [ha]
        · simp [hal, Ne.symm hal]
    exact (hprod_le Finset.univ).trans (by simp)
  let A4 := aeval profY (pderiv top4V Q)
  let B4 := aeval profY (killVarBT top4V Q)
  let dA4 := aeval profY (pderiv (w2V r₀) (pderiv top4V Q))
  let dB4 := aeval profY (pderiv (w2V r₀) (killVarBT top4V Q))
  have hA4_deg : ∀ q, A4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
  have hB4_deg : ∀ q, B4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦ (degreeOf_killVarBT_le top4V v Q).trans (hMA v))
  have hdA4_deg : ∀ q, dA4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦
    (pderiv_degreeOf_le_bt (w2V r₀) v _).trans ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hdB4_deg : ∀ q, dB4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦
    (pderiv_degreeOf_le_bt (w2V r₀) v _).trans ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)))
  let P_Aj : MvPolynomial (Fin n) K :=
    clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (j.succAbove q)) (fun q ↦ den (j.succAbove q))
  have hPAj_ne : P_Aj ≠ 0 := by
    intro h0; have h1 := congrArg (eval t_j) h0
    rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t_j htj_den, map_zero] at h1
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ htj_den q) htj_A h1
  let G_t : MvPolynomial (Fin n) K := P_Aj * ∏ m : Fin 5, den m
  have hGt_ne : G_t ≠ 0 :=
    mul_ne_zero hPAj_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m)
  let W_t : MvPolynomial (Fin n) K :=
    clearDen4 A4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 dB4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) -
    clearDen4 B4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 dA4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q))
  have hWt_zero : W_t = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGt_ne fun t ht ↦ ?_
    simp only [G_t, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at ht
    obtain ⟨hPAj_t, hden_t⟩ := ht
    obtain ⟨hbot_t, hreg_t, hz_t⟩ := hη_ok t hden_t
    have hAj_t : eval (fun q ↦ eval t (num (j.succAbove q)) / eval t (den (j.succAbove q)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
      intro h0; apply hPAj_t
      rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _), h0, mul_zero]
    have hderiv := pole_r1_cross_one_w2_deriv h hα S_diff hPi (ηF t) hbot_t hreg_t
      (w2V r₀) (wt_w2V_wc r₀) i j hsame hMj (by simp_rw [hz_t]; exact hAj_t)
    simp_rw [hz_t] at hderiv
    simp only [W_t, map_sub, map_mul,
      eval_clearDen4 hA4_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hdB4_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hB4_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hdA4_deg _ _ t (fun q ↦ hden_t _),
      A4, B4, dA4, dB4, eval_aeval_wc, hprofY_ev]
    linear_combination (∏ q : Fin 4, eval t (den (i.succAbove q))) ^ 2 * hderiv
  intro y hy
  obtain ⟨hden_y, hz_y⟩ := hty y hy
  have h0 := congrArg (eval (t_of_y y)) hWt_zero
  simp only [W_t, map_sub, map_mul, map_zero,
    eval_clearDen4 hA4_deg _ _ (t_of_y y) hden_y,
    eval_clearDen4 hdB4_deg _ _ (t_of_y y) hden_y,
    eval_clearDen4 hB4_deg _ _ (t_of_y y) hden_y,
    eval_clearDen4 hdA4_deg _ _ (t_of_y y) hden_y,
    A4, B4, dA4, dB4, eval_aeval_wc, hprofY_ev] at h0
  simp_rw [hz_y] at h0
  have hfac : (∏ q : Fin 4, eval (t_of_y y) (den (i.succAbove q))) ^ 2 *
      (eval (topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ y) 0) (pderiv top4V Q) *
        eval (topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ y) 0) (pderiv (w2V r₀) (killVarBT top4V Q)) -
      eval (topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ y) 0) (killVarBT top4V Q) *
        eval (topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ y) 0) (pderiv (w2V r₀) (pderiv top4V Q))) = 0 := by
    linear_combination h0
  exact (mul_eq_zero.mp hfac).resolve_left
    (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hden_y q))

/-- **Elementary Multiaffine Factorization on `y₂ = (y₁ - y₀)/(1 + κ y₀)` (for `Plane 0b` `A(face 4) = 0`):**
if multiaffine `F : MvPolynomial (Fin 4) K` vanishes at `(a, b, (b - a)/(1 + κ a), d)` for all
`(a, b, d)` with `1 + κ a ≠ 0`, then `F` factors as `((1 + C κ * X 0) * X 2 - (X 1 - X 0)) * F₀(X 3)`! -/
private theorem multiaffine_factor_of_plane0b_face4 [CharZero K]
    {F : MvPolynomial (Fin 4) K} (hF : ∀ q : Fin 4, F.degreeOf q ≤ 1) (κ : K)
    (hvan : ∀ a b d : K, 1 + κ * a ≠ 0 → eval ![a, b, (b - a) / (1 + κ * a), d] F = 0) :
    ∃ P : MvPolynomial (Fin 1) K,
      ∀ u : Fin 4 → K, eval u F = ((1 + κ * u 0) * u 2 - (u 1 - u 0)) * eval (fun _ ↦ u 3) P := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  -- Let `Q2 := pderiv 2 F` (`deg_2 Q2 = 0`). From `hvan`, `(1 + κ a) * F(a, b, c, d) = Q2(a, b, 0, d) * ((1 + κ a) c - (b - a))`!
  set Q2 := pderiv 2 F
  have hQ2_ind2 (a b c d : K) : eval ![a, b, c, d] Q2 = eval ![a, b, 0, d] Q2 := by
    have hdeg0 : (pderiv 2 F).degreeOf 2 = 0 := by
      refine Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun (m : Fin 4 →₀ ℕ) hm ↦ ?_)
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
      have hne : F.coeff (m + Finsupp.single (2 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 ↦ by simp [h0] at hm
      have hle : (m + Finsupp.single (2 : Fin 4) (1 : ℕ)) 2 ≤ 1 :=
        (MvPolynomial.le_degreeOf_of_mem_support 2 (MvPolynomial.mem_support_iff.mpr hne)).trans (hF 2)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg0 fun i hi ↦ by
      fin_cases i <;> first | rfl | exact absurd rfl hi
  have hlin (a b c d : K) (hden : 1 + κ * a ≠ 0) :
      (1 + κ * a) * eval ![a, b, c, d] F =
        ((1 + κ * a) * c - (b - a)) * eval ![a, b, 0, d] Q2 := by
    have hA := eval_update_of_degreeOf_le_one (hF 2) ![a, b, 0, d] c
    have hB := eval_update_of_degreeOf_le_one (hF 2) ![a, b, 0, d] ((b - a) / (1 + κ * a))
    have hu (t : K) : update (![a, b, 0, d] : Fin 4 → K) 2 t = ![a, b, t, d] := by
      funext i; fin_cases i <;> simp
    rw [hu c, hu 0] at hA
    rw [hu _, hu 0, hvan a b d hden] at hB
    have hsub : eval ![a, b, c, d] F = (c - (b - a) / (1 + κ * a)) * eval ![a, b, 0, d] Q2 := by
      linear_combination hA - hB
    rw [hsub]; field_simp [hden]
  -- Now show `pderiv 1 Q2 = 0`: compare degree in `b` of LHS (`≤ 1`) vs RHS (`b` in both `b - a` and `Q2`)!
  have hQ2_ind1 (a b d : K) (hden : 1 + κ * a ≠ 0) :
      eval ![a, b, 0, d] Q2 = eval ![a, 0, 0, d] Q2 := by
    have hQ_lin (t : K) : eval ![a, t, 0, d] Q2 =
        eval ![a, 0, 0, d] Q2 + t * eval ![a, 0, 0, d] (pderiv 1 Q2) := by
      have h := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt 2 1 F).trans (hF 1)) ![a, 0, 0, d] t
      have hu (s : K) : update (![a, 0, 0, d] : Fin 4 → K) 1 s = ![a, s, 0, d] := by
        funext i; fin_cases i <;> simp
      rw [hu t, hu 0] at h; linear_combination h
    have hF_lin (t : K) : eval ![a, t, 0, d] F =
        eval ![a, 0, 0, d] F + t * eval ![a, 0, 0, d] (pderiv 1 F) := by
      have h := eval_update_of_degreeOf_le_one (hF 1) ![a, 0, 0, d] t
      have hu (s : K) : update (![a, 0, 0, d] : Fin 4 → K) 1 s = ![a, s, 0, d] := by
        funext i; fin_cases i <;> simp
      rw [hu t, hu 0] at h; linear_combination h
    have hq (t : K) : (1 + κ * a) * (eval ![a, 0, 0, d] F + t * eval ![a, 0, 0, d] (pderiv 1 F)) =
        (a - t) * (eval ![a, 0, 0, d] Q2 + t * eval ![a, 0, 0, d] (pderiv 1 Q2)) := by
      rw [← hF_lin, ← hQ_lin]; have h1 := hlin a t 0 d hden; linear_combination h1
    have h0 := hq 0; have hp1 := hq 1; have hm1 := hq (-1)
    have h2 : (2 : K) * eval ![a, 0, 0, d] (pderiv 1 Q2) = 0 := by
      linear_combination hp1 + hm1 - 2 * h0
    have hpd0 : eval ![a, 0, 0, d] (pderiv 1 Q2) = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hQ_lin b, hpd0]; ring
  -- Now show `eval ![a, 0, 0, d] Q2 = (1 + κ * a) * eval ![0, 0, 0, d] Q2`!
  have hQ2_0 (a d : K) : eval ![a, 0, 0, d] Q2 = (1 + κ * a) * eval ![0, 0, 0, d] Q2 := by
    have hQ_lin (t : K) : eval ![t, 0, 0, d] Q2 =
        eval ![0, 0, 0, d] Q2 + t * eval ![0, 0, 0, d] (pderiv 0 Q2) := by
      have h := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt 2 0 F).trans (hF 0)) ![0, 0, 0, d] t
      have hu (s : K) : update (![0, 0, 0, d] : Fin 4 → K) 0 s = ![s, 0, 0, d] := by
        funext i; fin_cases i <;> simp
      rw [hu t, hu 0] at h; linear_combination h
    have hF_lin (t : K) : eval ![t, 0, 0, d] F =
        eval ![0, 0, 0, d] F + t * eval ![0, 0, 0, d] (pderiv 0 F) := by
      have h := eval_update_of_degreeOf_le_one (hF 0) ![0, 0, 0, d] t
      have hu (s : K) : update (![0, 0, 0, d] : Fin 4 → K) 0 s = ![s, 0, 0, d] := by
        funext i; fin_cases i <;> simp
      rw [hu t, hu 0] at h; linear_combination h
    -- The polynomial `(1 + κ X) * (F₀ + X F₁) - X * (q₀ + X q₁)` vanishes for all `t` with `1 + κ t ≠ 0`!
    let P1 : MvPolynomial (Fin 1) K :=
      (1 + C κ * X 0) * (C (eval ![0, 0, 0, d] F) + X 0 * C (eval ![0, 0, 0, d] (pderiv 0 F))) -
        X 0 * (C (eval ![0, 0, 0, d] Q2) + X 0 * C (eval ![0, 0, 0, d] (pderiv 0 Q2)))
    have hden_ne : (1 + C κ * X (0 : Fin 1) : MvPolynomial (Fin 1) K) ≠ 0 := by
      intro h0; have := congrArg (eval 0) h0; simp at this
    have hP1_zero : P1 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hden_ne fun t ht ↦ ?_
      simp only [map_add, map_one, map_mul, eval_C, eval_X] at ht
      simp only [P1, map_sub, map_mul, map_add, map_one, eval_C, eval_X]
      rw [← hF_lin (t 0), ← hQ_lin (t 0)]
      have h1 := hlin (t 0) 0 0 d ht; linear_combination h1
    have h0 := congrArg (eval (fun _ : Fin 1 ↦ (0 : K))) hP1_zero
    have hp1 := congrArg (eval (fun _ : Fin 1 ↦ (1 : K))) hP1_zero
    have hm1 := congrArg (eval (fun _ : Fin 1 ↦ (-1 : K))) hP1_zero
    simp only [P1, map_sub, map_mul, map_add, map_one, eval_C, eval_X, map_zero] at h0 hp1 hm1
    have hq1_eq : eval ![0, 0, 0, d] (pderiv 0 Q2) = κ * eval ![0, 0, 0, d] Q2 := by
      have hF0 : eval ![0, 0, 0, d] F = 0 := by linear_combination h0
      have hF1 : eval ![0, 0, 0, d] (pderiv 0 F) = eval ![0, 0, 0, d] Q2 := by
        have h2 : (2 : K) * (eval ![0, 0, 0, d] (pderiv 0 F) - eval ![0, 0, 0, d] Q2) = 0 := by
          linear_combination hp1 - hm1 - 2 * κ * hF0
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
      have h2 : (2 : K) * (eval ![0, 0, 0, d] (pderiv 0 Q2) - κ * eval ![0, 0, 0, d] Q2) = 0 := by
        linear_combination -(hp1 + hm1 - 2 * h0) + 2 * κ * hF1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    rw [hQ_lin a, hq1_eq]; ring
  let P : MvPolynomial (Fin 1) K := aeval (![0, 0, 0, X 0] : Fin 4 → MvPolynomial (Fin 1) K) Q2
  refine ⟨P, fun u ↦ ?_⟩
  -- Prove polynomial identity in `Fin 4` on `1 + C κ * X 0 ≠ 0`!
  let Diff : MvPolynomial (Fin 4) K :=
    F - ((1 + C κ * X 0) * X 2 - (X 1 - X 0)) * aeval (![0, 0, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q2
  have hden4 : (1 + C κ * X (0 : Fin 4) : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp at this
  have hDiff0 : Diff = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hden4 fun v hv ↦ ?_
    simp only [map_add, map_one, map_mul, eval_C, eval_X] at hv
    simp only [Diff, map_sub, map_mul, map_add, map_one, eval_C, eval_X, eval_aeval_wc]
    have hv_eq : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    have hvec : (fun i : Fin 4 ↦ eval v (![0, 0, 0, X 3] i)) = ![0, 0, 0, v 3] := by
      funext i; fin_cases i <;> simp
    rw [hvec]
    have hl := hlin (v 0) (v 1) (v 2) (v 3) hv
    rw [← hv_eq, hQ2_ind1 (v 0) (v 1) (v 3) hv, hQ2_0 (v 0) (v 3)] at hl
    have hmul : (1 + κ * v 0) * (eval v F - ((1 + κ * v 0) * v 2 - (v 1 - v 0)) * eval ![0, 0, 0, v 3] Q2) = 0 := by
      linear_combination hl
    exact (mul_eq_zero.mp hmul).resolve_left hv
  have hu := congrArg (eval u) hDiff0
  simp only [Diff, map_sub, map_mul, map_add, map_one, eval_C, eval_X, eval_aeval_wc, map_zero] at hu
  have hP_ev : eval (fun _ : Fin 1 ↦ u 3) P = eval ![0, 0, 0, u 3] Q2 := by
    simp only [P, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  have hvec : (fun i : Fin 4 ↦ eval u (![0, 0, 0, X 3] i)) = ![0, 0, 0, u 3] := by
    funext i; fin_cases i <;> simp
  rw [hP_ev]; rw [hvec] at hu; exact sub_eq_zero.mp hu

/-- Helper: single-vertex basis vector `e5W w M = if M = w then 1 else 0`. -/
private def e5W (w : Vertex 5) : Vertex 5 → K := fun M ↦ if M = w then 1 else 0

private theorem e5W_bot_of_wt_pos {w : Vertex 5} (hw : Cube.weight w ≠ 0) : e5W (K := K) w bot5W = 0 := by
  unfold e5W; rw [ite_eq_right]; intro heq; rw [← heq] at hw; exact hw (by decide)

private theorem poleDW_e5W (Q : MvPolynomial (Vertex 4) K) (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) :
    poleDW Q m3 m (e5W w) =
      ∑ r : Fin 6, if Fin.insertNth m false (w2V r) = w then eval m3 (w2MidPolyQ Q r) else 0 := by
  unfold poleDW e5W
  refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring

private theorem poleCW_e5W (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) (w : Vertex 5) :
    poleCW Q x m (e5W w) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2),
        if Fin.insertNth m false v = w then eval (poleZ x) (pderiv v (pderiv top4V Q)) else 0 := by
  unfold poleCW e5W
  refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-! #### Universal Surjective-Face `O(ε¹)` Kill, Slot-Kill & `κ`-Curve Lift Helpers -/

/-- Helper: extract a fixed `w0 : K` with `Hw0 := aeval ![X 0, X 1, X 2, C w0] (allDegA Q) ≠ 0`. -/
private theorem exists_w0_allDegA_poly [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) :
    ∃ w0 : K, aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q) ≠ 0 := by
  obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
  refine ⟨m 2, fun h0 ↦ hm ?_⟩
  have h00 := congrArg (eval ![0, m 0, m 1]) h0
  have h10 := congrArg (eval ![1, m 0, m 1]) h0
  have hev (x₀ : K) : eval ![x₀, m 0, m 1]
      (aeval (![X 0, X 1, X 2, C (m 2)] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)) =
      eval m (allDegAlpha Q) * x₀ + eval m (allDegGamma Q) := by
    rw [eval_aeval_wc]
    have hv : (fun i : Fin 4 ↦ eval ![x₀, m 0, m 1] (![X 0, X 1, X 2, C (m 2)] i)) = ![x₀, m 0, m 1, m 2] := by
      funext i; fin_cases i <;> simp
    have hs : ((![x₀, m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by
      funext i; fin_cases i <;> rfl
    rw [hv]; simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
  rw [hev 0, map_zero] at h00
  rw [hev 1, map_zero] at h10
  linear_combination h10 - h00

/-- Helper: `bot5W` evaluates `poleCW` and `poleDW` to `0`. -/
private theorem poleCW_e5W_bot (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) :
    poleCW Q x m (fun M ↦ if M = bot5W then (1 : K) else 0) = 0 := by
  unfold poleCW; refine Finset.sum_eq_zero fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hne : (Fin.insertNth m false v : Vertex 5) ≠ bot5W := by
    intro hc; have h1 := congrArg Cube.weight hc; rw [wt_ins_false_wc] at h1
    have hb0 : Cube.weight (bot5W : Vertex 5) = 0 := by decide
    omega
  dsimp only; rw [ite_eq_right hne, mul_zero]

private theorem poleDW_e5W_bot (Q : MvPolynomial (Vertex 4) K) (m3 : Fin 3 → K) (m : Fin 5) :
    poleDW Q m3 m (fun M ↦ if M = bot5W then (1 : K) else 0) = 0 := by
  unfold poleDW; refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : (Fin.insertNth m false (w2V r) : Vertex 5) ≠ bot5W := by
    intro hc; have h1 := congrArg Cube.weight hc; rw [wt_ins_false_wc] at h1
    have hw2 : Cube.weight (w2V r) = 2 := wt_w2V_wc r
    have hb0 : Cube.weight (bot5W : Vertex 5) = 0 := by decide
    omega
  dsimp only; rw [ite_eq_right hne, mul_zero]

/-- Helper: `ηF vs t = e₅(bot5W) + ∑ j, t j • vs j` gives exact linear `num, den` rational formulas. -/
private theorem linear_param_ok {n : ℕ} (Q : MvPolynomial (Vertex 4) K) {m3 : Fin 3 → K}
    (hα : eval m3 (allDegAlpha Q) ≠ 0) (vs : Fin n → Vertex 5 → K)
    (hvs_bot : ∀ j : Fin n, vs j bot5W = 0) :
    let α := eval m3 (allDegAlpha Q)
    let x₀_star := -eval m3 (allDegGamma Q) / α
    let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
    let τ := -eval m3 (allDegBeta Q) / α
    let ηF : (Fin n → K) → Vertex 5 → K := fun t M ↦
      (if M = bot5W then 1 else 0) + ∑ j : Fin n, t j * vs j M
    let den : Fin 5 → MvPolynomial (Fin n) K := fun m ↦
      C α * (C α + ∑ j : Fin n, C (poleCW Q x m (vs j)) * X j)
    let num : Fin 5 → MvPolynomial (Fin n) K := fun m ↦
      C τ * den m - ∑ j : Fin n, C (poleDW Q m3 m (vs j)) * X j
    (∀ m : Fin 5, den m ≠ 0) ∧
    (∀ t : Fin n → K, (∀ m : Fin 5, eval t (den m) ≠ 0) ↔
      (∀ m : Fin 5, α + poleCW Q x m (ηF t) ≠ 0)) ∧
    (∀ t : Fin n → K, (∀ m : Fin 5, eval t (den m) ≠ 0) →
      ηF t bot5W = 1 ∧
      (∀ m : Fin 5, α + poleCW Q x m (ηF t) ≠ 0) ∧
      (∀ m : Fin 5, τ - poleDW Q m3 m (ηF t) / (α * (α + poleCW Q x m (ηF t))) =
        eval t (num m) / eval t (den m))) := by
  intro α x₀_star x τ ηF den num
  have hC (t : Fin n → K) (m : Fin 5) :
      poleCW Q x m (ηF t) = ∑ j : Fin n, t j * poleCW Q x m (vs j) := by
    show poleCW Q x m (fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin n, t j * vs j M) = _
    rw [poleCW_add, poleCW_e5W_bot, zero_add, poleCW_sum]
    exact Finset.sum_congr rfl fun j _ ↦ poleCW_smul Q x m (t j) (vs j)
  have hD (t : Fin n → K) (m : Fin 5) :
      poleDW Q m3 m (ηF t) = ∑ j : Fin n, t j * poleDW Q m3 m (vs j) := by
    show poleDW Q m3 m (fun M ↦ (if M = bot5W then 1 else 0) + ∑ j : Fin n, t j * vs j M) = _
    rw [poleDW_add, poleDW_e5W_bot, zero_add, poleDW_sum]
    exact Finset.sum_congr rfl fun j _ ↦ poleDW_smul Q m3 m (t j) (vs j)
  have hden_eq (t : Fin n → K) (m : Fin 5) : eval t (den m) = α * (α + poleCW Q x m (ηF t)) := by
    simp only [den, map_mul, map_add, map_sum, eval_C, eval_X, hC]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hnum_eq (t : Fin n → K) (m : Fin 5) :
      eval t (num m) = τ * eval t (den m) - poleDW Q m3 m (ηF t) := by
    simp only [num, map_sub, map_mul, map_sum, eval_C, eval_X, hD]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun m h0 ↦ ?_, fun t ↦ ?_, fun t hdt ↦ ?_⟩
  · have h := congrArg (eval 0) h0
    simp only [den, map_mul, map_add, map_sum, eval_C, eval_X, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, map_zero] at h
    exact mul_ne_zero hα hα h
  · constructor
    · intro hdt m h0; apply hdt m; rw [hden_eq, h0, mul_zero]
    · intro hreg m; rw [hden_eq]; exact mul_ne_zero hα (hreg m)
  · refine ⟨by simp [ηF, hvs_bot], fun m h0 ↦ hdt m (by rw [hden_eq, h0, mul_zero]), fun m ↦ ?_⟩
    rw [hnum_eq, ← hden_eq]; have hd := hdt m; field_simp [hd]

/-- **Universal Surjective-Face `O(ε¹)` Diagonal Kill:**
if a 4-column basis `vs : Fin 4 → Vertex 5 → K` makes `face i` Zariski-surjective onto `K⁴`
(witnessed by `G_i ≠ 0`) and `face j` has `A(face j) ≠ 0` at some regular `t_j : Fin 4 → K`,
then `(A · ∂_{w2V r₀} B - B · ∂_{w2V r₀} A)(topProfile (m3 0) (m3 1) (m3 2) y 0) = 0` for ALL `y : Fin 4 → K`
(in particular on the diagonal `y = fun _ ↦ w` for every `w : K`!)! -/
private theorem diag_deriv_zero_of_surj_face [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (S_diff : Finset (Fin 4))
    (hS : ∀ q ∈ S_diff, TopSlotPropAt Q (m3 0) (m3 1) (m3 2) q)
    (r₀ : Fin 6) (i j : Fin 5)
    (hsame : ∀ q : Fin 4, q ∉ S_diff → i.succAbove q = j.succAbove q)
    (hMj : (Fin.insertNth i true (w2V r₀) : Vertex 5) j = false)
    (vs : Fin 4 → Vertex 5 → K) (hvs_bot : ∀ k : Fin 4, vs k bot5W = 0)
    (G_i : MvPolynomial (Fin 4) K) (hG_i : G_i ≠ 0)
    (hsurj_i : ∀ y : Fin 4 → K, eval y G_i ≠ 0 →
      let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let τ := -eval m3 (allDegBeta Q) / α
      ∃ xK : Fin 4 → K,
        let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M
        (∀ m : Fin 5, α + poleCW Q x m η ≠ 0) ∧
        (∀ q : Fin 4, τ - poleDW Q m3 (i.succAbove q) η / (α * (α + poleCW Q x (i.succAbove q) η)) = y q))
    (t_j : Fin 4 → K)
    (htj_reg : let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M
      ∀ m : Fin 5, α + poleCW Q x m η ≠ 0)
    (htj_A : let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let τ := -eval m3 (allDegBeta Q) / α
      let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M
      eval (fun q ↦ τ - poleDW Q m3 (j.succAbove q) η / (α * (α + poleCW Q x (j.succAbove q) η)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0) :
    ∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
      let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv (w2V r₀) (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V r₀) (pderiv top4V Q)) = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hPi := cross_eq_of_eq_outside_killed S_diff hS
  set α := eval m3 (allDegAlpha Q)
  set x₀_star := -eval m3 (allDegGamma Q) / α
  set x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
  set τ := -eval m3 (allDegBeta Q) / α
  let ηF : (Fin 4 → K) → Vertex 5 → K := fun t M ↦
    (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t k * vs k M
  let den : Fin 5 → MvPolynomial (Fin 4) K := fun m ↦
    C α * (C α + ∑ k : Fin 4, C (poleCW Q x m (vs k)) * X k)
  let num : Fin 5 → MvPolynomial (Fin 4) K := fun m ↦
    C τ * den m - ∑ k : Fin 4, C (poleDW Q m3 m (vs k)) * X k
  obtain ⟨hden_ne, hden_iff, hη_ok⟩ := linear_param_ok Q hα vs hvs_bot
  -- Build `A4, B4, dA4, dB4 : MvPolynomial (Fin 4) K`:
  let profY : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then C (m3 0)
    else if Cube.weight v = 1 then C (m3 1)
    else if Cube.weight v = 2 then C (m3 2)
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0
  have hprofY_ev (y : Fin 4 → K) :
      (fun v ↦ eval y (profY v)) = topProfile (m3 0) (m3 1) (m3 2) y 0 := by
    funext v; unfold profY topProfile; split_ifs <;> simp
  have hdeg_aeval (F : MvPolynomial (Vertex 4) K) (hF : IsMultiAffine F) (q : Fin 4) :
      (aeval profY F).degreeOf q ≤ 1 := by
    have huniq : ∀ v : Vertex 4, (profY v).degreeOf q ≤ if v = lagW3 q then 1 else 0 := by
      intro v; unfold profY
      by_cases h0 : Cube.weight v = 0
      · rw [ite_eq_left h0, degreeOf_C]; exact Nat.zero_le _
      · rw [ite_eq_right h0]
        by_cases h1 : Cube.weight v = 1
        · rw [ite_eq_left h1, degreeOf_C]; exact Nat.zero_le _
        · rw [ite_eq_right h1]
          by_cases h2 : Cube.weight v = 2
          · rw [ite_eq_left h2, degreeOf_C]; exact Nat.zero_le _
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3]
              by_cases hidx : lagW3Idx v = q
              · have hv : v = lagW3 q := by rw [← hidx]; exact lagW3_lagW3Idx_wc v h3
                rw [hidx, ite_eq_left hv, degreeOf_X]; simp
              · have hv : v ≠ lagW3 q := by intro heq; subst heq; exact hidx (lagW3Idx_lagW3_wc q)
                rw [ite_eq_right hv, degreeOf_X_of_ne (Ne.symm hidx)]
            · rw [ite_eq_right h3, degreeOf_zero]; exact Nat.zero_le _
    rw [F.as_sum, map_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
    rw [aeval_monomial]
    refine (degreeOf_mul_le q _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
    have hfp : (μ.prod fun v e ↦ profY v ^ e) = ∏ v : Vertex 4, profY v ^ μ v := by
      rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ _) fun v _ hvn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hvn, pow_zero]
    rw [hfp]
    have hprod_le : ∀ s : Finset (Vertex 4),
        (∏ v ∈ s, profY v ^ μ v).degreeOf q ≤ if lagW3 q ∈ s then 1 else 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 : (profY a ^ μ a).degreeOf q ≤ if a = lagW3 q then 1 else 0 := by
          refine (degreeOf_pow_le q _ _).trans ?_
          have hle : μ a ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support a hμ).trans (hF a)
          have hu := huniq a
          by_cases hal : a = lagW3 q
          · subst hal; rw [ite_eq_left rfl] at hu ⊢; nlinarith
          · rw [ite_eq_right hal] at hu ⊢; nlinarith
        refine (degreeOf_mul_le q _ _).trans ((Nat.add_le_add h1 ih).trans ?_)
        by_cases hal : a = lagW3 q
        · subst hal; simp [ha]
        · simp [hal, Ne.symm hal]
    exact (hprod_le Finset.univ).trans (by simp)
  let A4 := aeval profY (pderiv top4V Q)
  let B4 := aeval profY (killVarBT top4V Q)
  let dA4 := aeval profY (pderiv (w2V r₀) (pderiv top4V Q))
  let dB4 := aeval profY (pderiv (w2V r₀) (killVarBT top4V Q))
  have hA4_deg : ∀ q, A4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
  have hB4_deg : ∀ q, B4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦ (degreeOf_killVarBT_le top4V v Q).trans (hMA v))
  have hdA4_deg : ∀ q, dA4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦
    (pderiv_degreeOf_le_bt (w2V r₀) v _).trans ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hdB4_deg : ∀ q, dB4.degreeOf q ≤ 1 := hdeg_aeval _ (fun v ↦
    (pderiv_degreeOf_le_bt (w2V r₀) v _).trans ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)))
  let P_Aj : MvPolynomial (Fin 4) K :=
    clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (j.succAbove q)) (fun q ↦ den (j.succAbove q))
  have htj_den_all : ∀ m : Fin 5, eval t_j (den m) ≠ 0 := (hden_iff t_j).mpr htj_reg
  have hPAj_ne : P_Aj ≠ 0 := by
    intro h0; have h1 := congrArg (eval t_j) h0
    rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t_j (fun q ↦ htj_den_all _), map_zero] at h1
    have hok := (hη_ok t_j htj_den_all).2.2
    have hcoord : (fun q ↦ eval t_j (num (j.succAbove q)) / eval t_j (den (j.succAbove q))) =
        (fun q ↦ τ - poleDW Q m3 (j.succAbove q) (ηF t_j) / (α * (α + poleCW Q x (j.succAbove q) (ηF t_j)))) :=
      funext fun q ↦ (hok (j.succAbove q)).symm
    rw [hcoord] at h1
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ htj_den_all _) htj_A h1
  let G_t : MvPolynomial (Fin 4) K := P_Aj * ∏ m : Fin 5, den m
  have hGt_ne : G_t ≠ 0 :=
    mul_ne_zero hPAj_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m)
  let W_t : MvPolynomial (Fin 4) K :=
    clearDen4 A4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 dB4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) -
    clearDen4 B4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 dA4 (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q))
  have hWt_zero : W_t = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGt_ne fun t ht ↦ ?_
    simp only [G_t, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at ht
    obtain ⟨hPAj_t, hden_t⟩ := ht
    obtain ⟨hbot_t, hreg_t, hz_t⟩ := hη_ok t hden_t
    have hAj_t : eval (fun q ↦ eval t (num (j.succAbove q)) / eval t (den (j.succAbove q)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
      intro h0; apply hPAj_t
      rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _), h0, mul_zero]
    have hderiv := pole_r1_cross_one_w2_deriv h hα S_diff hPi (ηF t) hbot_t hreg_t
      (w2V r₀) (wt_w2V_wc r₀) i j hsame hMj (by
        dsimp only
        have hc : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
            poleDW Q m3 (j.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
              (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
                m3 0, m3 1, m3 2] (j.succAbove q) (ηF t)))) =
            (fun q ↦ eval t (num (j.succAbove q)) / eval t (den (j.succAbove q))) :=
          funext fun q ↦ hz_t (j.succAbove q)
        rw [hc]; exact hAj_t)
    dsimp only at hderiv
    have hci : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
        poleDW Q m3 (i.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
          (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
            m3 0, m3 1, m3 2] (i.succAbove q) (ηF t)))) =
        (fun q ↦ eval t (num (i.succAbove q)) / eval t (den (i.succAbove q))) :=
      funext fun q ↦ hz_t (i.succAbove q)
    rw [hci] at hderiv
    simp only [W_t, map_sub, map_mul,
      eval_clearDen4 hA4_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hdB4_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hB4_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hdA4_deg _ _ t (fun q ↦ hden_t _),
      A4, B4, dA4, dB4, eval_aeval_wc, hprofY_ev]
    linear_combination (∏ q : Fin 4, eval t (den (i.succAbove q))) ^ 2 * hderiv
  -- Now `W_Y := A4 * dB4 - B4 * dA4 : MvPolynomial (Fin 4) K` vanishes on `G_i ≠ 0`, hence is `0` identically!
  let W_Y : MvPolynomial (Fin 4) K := A4 * dB4 - B4 * dA4
  have hWY_zero : W_Y = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_i fun y hy ↦ ?_
    obtain ⟨xK, hreg_xK, hz_xK⟩ := hsurj_i y hy
    have hden_xK : ∀ m : Fin 5, eval xK (den m) ≠ 0 := (hden_iff xK).mpr hreg_xK
    have hok_xK := (hη_ok xK hden_xK).2.2
    have h0 := congrArg (eval xK) hWt_zero
    simp only [W_t, map_sub, map_mul, map_zero,
      eval_clearDen4 hA4_deg _ _ xK (fun q ↦ hden_xK _),
      eval_clearDen4 hdB4_deg _ _ xK (fun q ↦ hden_xK _),
      eval_clearDen4 hB4_deg _ _ xK (fun q ↦ hden_xK _),
      eval_clearDen4 hdA4_deg _ _ xK (fun q ↦ hden_xK _)] at h0
    have hcoord : (fun q ↦ eval xK (num (i.succAbove q)) / eval xK (den (i.succAbove q))) = y := by
      funext q; rw [← hok_xK (i.succAbove q)]; exact hz_xK q
    rw [hcoord] at h0
    have hfac : (∏ q : Fin 4, eval xK (den (i.succAbove q))) ^ 2 * eval y W_Y = 0 := by
      simp only [W_Y, map_sub, map_mul]; linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left
      (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hden_xK _))
  refine ⟨1, one_ne_zero, fun w _ ↦ ?_⟩
  have h0 := congrArg (eval (fun _ : Fin 4 ↦ w)) hWY_zero
  simp only [W_Y, A4, B4, dA4, dB4, map_sub, map_mul, eval_aeval_wc, hprofY_ev, map_zero] at h0
  exact h0

/-- **Universal Surjective-Face Slot Killer:**
given a 4-col basis `vs` where `face i` is surjective onto `K⁴` (`G_i ≠ 0`), `face j` has
`A(face j) ≠ 0` at some regular `t_j`, `j.succAbove q = i.succAbove q` outside `insert s₀ S_killed`,
and `∃ k₀, poleDW m3 (j.succAbove s₀) (vs k₀) ≠ poleDW m3 (i.succAbove s₀) (vs k₀)`,
proves `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s₀`! -/
private theorem topSlotPropAt_of_surj_face_pair [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    (S_killed : Finset (Fin 4))
    (hS : ∀ q ∈ S_killed, TopSlotPropAt Q (m3 0) (m3 1) (m3 2) q)
    (s₀ : Fin 4) (i j : Fin 5)
    (hsame : ∀ q : Fin 4, q ∉ S_killed → q ≠ s₀ → j.succAbove q = i.succAbove q)
    (vs : Fin 4 → Vertex 5 → K) (hvs_bot : ∀ k : Fin 4, vs k bot5W = 0)
    (k₀ : Fin 4) (hD_ne : poleDW Q m3 (j.succAbove s₀) (vs k₀) ≠ poleDW Q m3 (i.succAbove s₀) (vs k₀))
    (G_i : MvPolynomial (Fin 4) K) (hG_i : G_i ≠ 0)
    (hsurj_i : ∀ y : Fin 4 → K, eval y G_i ≠ 0 →
      let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let τ := -eval m3 (allDegBeta Q) / α
      ∃ xK : Fin 4 → K,
        let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M
        (∀ m : Fin 5, α + poleCW Q x m η ≠ 0) ∧
        (∀ q : Fin 4, τ - poleDW Q m3 (i.succAbove q) η / (α * (α + poleCW Q x (i.succAbove q) η)) = y q))
    (t_j : Fin 4 → K)
    (htj_reg : let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M
      ∀ m : Fin 5, α + poleCW Q x m η ≠ 0)
    (htj_A : let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let τ := -eval m3 (allDegBeta Q) / α
      let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M
      eval (fun q ↦ τ - poleDW Q m3 (j.succAbove q) η / (α * (α + poleCW Q x (j.succAbove q) η)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0) :
    TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s₀ := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set α := eval m3 (allDegAlpha Q)
  set x₀_star := -eval m3 (allDegGamma Q) / α
  set x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
  set τ := -eval m3 (allDegBeta Q) / α
  let ηF : (Fin 4 → K) → Vertex 5 → K := fun t M ↦
    (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t k * vs k M
  let den : Fin 5 → MvPolynomial (Fin 4) K := fun m ↦
    C α * (C α + ∑ k : Fin 4, C (poleCW Q x m (vs k)) * X k)
  let num : Fin 5 → MvPolynomial (Fin 4) K := fun m ↦
    C τ * den m - ∑ k : Fin 4, C (poleDW Q m3 m (vs k)) * X k
  obtain ⟨hden_ne, hden_iff, hη_ok⟩ := linear_param_ok Q hα vs hvs_bot
  let P_Aj : MvPolynomial (Fin 4) K :=
    clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (j.succAbove q)) (fun q ↦ den (j.succAbove q))
  have htj_den_all : ∀ m : Fin 5, eval t_j (den m) ≠ 0 := (hden_iff t_j).mpr htj_reg
  have hPAj_ne : P_Aj ≠ 0 := by
    intro h0; have h1 := congrArg (eval t_j) h0
    rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t_j (fun q ↦ htj_den_all _), map_zero] at h1
    have hok := (hη_ok t_j htj_den_all).2.2
    have hcoord : (fun q ↦ eval t_j (num (j.succAbove q)) / eval t_j (den (j.succAbove q))) =
        (fun q ↦ τ - poleDW Q m3 (j.succAbove q) (ηF t_j) / (α * (α + poleCW Q x (j.succAbove q) (ηF t_j)))) :=
      funext fun q ↦ (hok (j.succAbove q)).symm
    rw [hcoord] at h1
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ htj_den_all _) htj_A h1
  let m₁ := j.succAbove s₀
  let m₂ := i.succAbove s₀
  let P_ne : MvPolynomial (Fin 4) K := num m₁ * den m₂ - num m₂ * den m₁
  have hPne_ne : P_ne ≠ 0 := by
    intro h0
    have hpd := congrArg (fun F ↦ eval 0 (pderiv k₀ F)) h0
    have hev_den (m : Fin 5) : eval 0 (den m) = α ^ 2 := by
      simp [den, Pi.zero_apply]; ring
    have hev_num (m : Fin 5) : eval 0 (num m) = τ * α ^ 2 := by
      simp only [num, map_sub, map_mul, map_sum, eval_C, eval_X, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, sub_zero, hev_den]
    have hpd_den (m : Fin 5) : eval 0 (pderiv k₀ (den m)) = α * poleCW Q x m (vs k₀) := by
      simp only [den, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sum,
        pderiv_X, map_mul, eval_C]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    have hpd_num (m : Fin 5) :
        eval 0 (pderiv k₀ (num m)) = τ * (α * poleCW Q x m (vs k₀)) - poleDW Q m3 m (vs k₀) := by
      simp only [num, map_sub, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sum,
        pderiv_X, map_mul, eval_C, hpd_den]
      congr 1
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    simp only [P_ne, map_sub, pderiv_mul, map_add, map_mul, hev_den, hev_num, hpd_den, hpd_num,
      map_zero] at hpd
    have hdiff : α ^ 2 * (poleDW Q m3 m₂ (vs k₀) - poleDW Q m3 m₁ (vs k₀)) = 0 := by
      linear_combination hpd
    exact hD_ne ((sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 2 hα))).symm)
  let G_t : MvPolynomial (Fin 4) K := P_Aj * P_ne * ∏ m : Fin 5, den m
  have hGt_ne : G_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPAj_ne hPne_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m)
  refine topSlotPropAt_of_dense_u s₀ hG_i fun u hu t' ↦ ?_
  let A_t' : MvPolynomial (Fin 4) K := aeval (update X s₀ (C t')) (topA Q (m3 0) (m3 1) (m3 2))
  let B_t' : MvPolynomial (Fin 4) K := aeval (update X s₀ (C t')) (topB Q (m3 0) (m3 1) (m3 2))
  have hdeg_upd (F : MvPolynomial (Fin 4) K) (hF : ∀ q, F.degreeOf q ≤ 1) (q : Fin 4) :
      (aeval (update X s₀ (C t')) F).degreeOf q ≤ 1 := by
    rw [F.as_sum, map_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
    rw [aeval_monomial]
    refine (degreeOf_mul_le q _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
    have hfp : (μ.prod fun r e ↦ (update X s₀ (C t') r) ^ e) =
        ∏ r : Fin 4, (update X s₀ (C t') r) ^ μ r := by
      rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ _) fun r _ hrn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hrn, pow_zero]
    rw [hfp]
    have hprod_le : ∀ s : Finset (Fin 4),
        (∏ r ∈ s, (update X s₀ (C t') r) ^ μ r).degreeOf q ≤ if q ∈ s then 1 else 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 : ((update X s₀ (C t') a) ^ μ a).degreeOf q ≤ if a = q then 1 else 0 := by
          refine (degreeOf_pow_le q _ _).trans ?_
          have hle : μ a ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support a hμ).trans (hF a)
          by_cases has : a = s₀
          · subst has; simp [degreeOf_C]
          · rw [update_of_ne has]
            by_cases haq : a = q
            · subst haq; rw [degreeOf_X, ite_eq_left rfl]; omega
            · rw [degreeOf_X_of_ne (Ne.symm haq), ite_eq_right haq]; simp
        refine (degreeOf_mul_le q _ _).trans ((Nat.add_le_add h1 ih).trans ?_)
        by_cases haq : a = q
        · subst haq; simp [ha]
        · simp [haq, Ne.symm haq]
    exact (hprod_le Finset.univ).trans (by simp)
  have hAt'_ev (y : Fin 4 → K) : eval y A_t' = eval (update y s₀ t') (topA Q (m3 0) (m3 1) (m3 2)) := by
    simp only [A_t', eval_aeval_wc]; congr 2; funext q; by_cases hq : q = s₀
    · subst hq; simp
    · simp [update_of_ne hq]
  have hBt'_ev (y : Fin 4 → K) : eval y B_t' = eval (update y s₀ t') (topB Q (m3 0) (m3 1) (m3 2)) := by
    simp only [B_t', eval_aeval_wc]; congr 2; funext q; by_cases hq : q = s₀
    · subst hq; simp
    · simp [update_of_ne hq]
  let C_t : MvPolynomial (Fin 4) K :=
    clearDen4 (topB Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 A_t' (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) -
    clearDen4 B_t' (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q))
  have hCt_zero : C_t = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGt_ne fun t ht ↦ ?_
    simp only [G_t, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at ht
    obtain ⟨⟨hPAj_t, hPne_t⟩, hden_t⟩ := ht
    obtain ⟨hbot_t, hreg_t, hz_t⟩ := hη_ok t hden_t
    set z : Fin 5 → K := fun m ↦ eval t (num m) / eval t (den m)
    have hAj_t : eval (fun q ↦ z (j.succAbove q)) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
      intro h0; apply hPAj_t
      rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _), h0, mul_zero]
    have hzne : z m₁ ≠ z m₂ := by
      intro heq; apply hPne_t
      simp only [P_ne, map_sub, map_mul]
      have h1 := hden_t m₁; have h2 := hden_t m₂
      have : eval t (num m₁) / eval t (den m₁) = eval t (num m₂) / eval t (den m₂) := heq
      rw [div_eq_div_iff h1 h2] at this; exact sub_eq_zero.mpr this
    have hcr0 := pole_r1_cross_zero h hα (ηF t) hbot_t hreg_t i j
    dsimp only at hcr0
    have hci : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
        poleDW Q m3 (i.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
          (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
            m3 0, m3 1, m3 2] (i.succAbove q) (ηF t)))) =
        (fun q ↦ eval t (num (i.succAbove q)) / eval t (den (i.succAbove q))) :=
      funext fun q ↦ hz_t (i.succAbove q)
    have hcj : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
        poleDW Q m3 (j.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
          (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
            m3 0, m3 1, m3 2] (j.succAbove q) (ηF t)))) =
        (fun q ↦ eval t (num (j.succAbove q)) / eval t (den (j.succAbove q))) :=
      funext fun q ↦ hz_t (j.succAbove q)
    rw [hci, hcj] at hcr0
    set ui : Fin 4 → K := fun q ↦ z (i.succAbove q)
    set vj : Fin 4 → K := fun q ↦ z (j.succAbove q)
    set w : Fin 4 → K := update ui s₀ (vj s₀)
    have hvw : eval w (topB Q (m3 0) (m3 1) (m3 2)) * eval vj (topA Q (m3 0) (m3 1) (m3 2)) =
        eval vj (topB Q (m3 0) (m3 1) (m3 2)) * eval w (topA Q (m3 0) (m3 1) (m3 2)) := by
      refine cross_eq_of_eq_outside_killed S_killed hS w vj fun q hq ↦ ?_
      by_cases hqs : q = s₀
      · subst hqs; simp [w]
      · simp only [w, update_of_ne hqs, ui, vj, hsame q hq hqs]
    have huw : eval ui (topB Q (m3 0) (m3 1) (m3 2)) * eval w (topA Q (m3 0) (m3 1) (m3 2)) =
        eval w (topB Q (m3 0) (m3 1) (m3 2)) * eval ui (topA Q (m3 0) (m3 1) (m3 2)) := by
      have hmul : eval vj (topA Q (m3 0) (m3 1) (m3 2)) *
          (eval ui (topB Q (m3 0) (m3 1) (m3 2)) * eval w (topA Q (m3 0) (m3 1) (m3 2)) -
            eval w (topB Q (m3 0) (m3 1) (m3 2)) * eval ui (topA Q (m3 0) (m3 1) (m3 2))) = 0 := by
        linear_combination eval w (topA Q (m3 0) (m3 1) (m3 2)) * hcr0 -
          eval ui (topA Q (m3 0) (m3 1) (m3 2)) * hvw
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAj_t)
    have hpt := topSlotPropAt_point_of_ne hMA s₀ hzne huw t'
    have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
    have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
    simp only [C_t, map_sub, map_mul,
      eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hAt'_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hBt'_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
      hAt'_ev, hBt'_ev]
    linear_combination (∏ q : Fin 4, eval t (den (i.succAbove q))) ^ 2 * hpt
  obtain ⟨xK, hreg_xK, hz_xK⟩ := hsurj_i u hu
  have hden_xK : ∀ m : Fin 5, eval xK (den m) ≠ 0 := (hden_iff xK).mpr hreg_xK
  have hok_xK := (hη_ok xK hden_xK).2.2
  have h0 := congrArg (eval xK) hCt_zero
  have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
  have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
  simp only [C_t, map_sub, map_mul, map_zero,
    eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ xK (fun q ↦ hden_xK _),
    eval_clearDen4 hAt'_deg _ _ xK (fun q ↦ hden_xK _),
    eval_clearDen4 hBt'_deg _ _ xK (fun q ↦ hden_xK _),
    eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ xK (fun q ↦ hden_xK _),
    hAt'_ev, hBt'_ev] at h0
  have hcoord : (fun q ↦ eval xK (num (i.succAbove q)) / eval xK (den (i.succAbove q))) = u := by
    funext q; rw [← hok_xK (i.succAbove q)]; exact hz_xK q
  rw [hcoord] at h0
  have hfac : (∏ q : Fin 4, eval xK (den (i.succAbove q))) ^ 2 *
      (eval u (topB Q (m3 0) (m3 1) (m3 2)) * eval (update u s₀ t') (topA Q (m3 0) (m3 1) (m3 2)) -
        eval (update u s₀ t') (topB Q (m3 0) (m3 1) (m3 2)) * eval u (topA Q (m3 0) (m3 1) (m3 2))) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hden_xK _)))

/-- **Lifting `TopSlotPropAt Q s₂` from the hyperplane `u s₁ = u s₀` to ALL of `K⁴` using `TopSlotPropAt Q s₁`!** -/
private theorem topSlotPropAt_lift_of_eq_pair [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {m₀ m₁ m₂ w0 : K} (hAw0 : eval ![m₀, m₁, m₂, w0] (allDegA Q) ≠ 0)
    (s₀ s₁ s₂ : Fin 4) (h12 : s₁ ≠ s₂)
    (hT1 : TopSlotPropAt Q m₀ m₁ m₂ s₁)
    (hslice : ∀ u : Fin 4 → K, u s₁ = u s₀ → ∀ t : K,
      eval u (topB Q m₀ m₁ m₂) * eval (update u s₂ t) (topA Q m₀ m₁ m₂) =
        eval (update u s₂ t) (topB Q m₀ m₁ m₂) * eval u (topA Q m₀ m₁ m₂)) :
    TopSlotPropAt Q m₀ m₁ m₂ s₂ := by
  set A := topA Q m₀ m₁ m₂
  set B := topB Q m₀ m₁ m₂
  let φ0 : Fin 4 → MvPolynomial (Fin 4) K := fun q ↦ if q = s₁ then X s₀ else X q
  have hAφ_ne : aeval φ0 A ≠ 0 :=
    aeval_topA_ne_zero_of_diag hMA hAw0 φ0 (fun q ↦ by dsimp only [φ0]; split_ifs <;> simp)
  intro u t
  let φt : Fin 4 → MvPolynomial (Fin 4) K := fun q ↦ if q = s₂ then C t else φ0 q
  have hAφt_ne : aeval φ0 (aeval (update X s₂ (C t)) A) ≠ 0 → True := fun _ ↦ trivial
  -- Use `P(y) := B(y) * A(update y s₂ t) - B(update y s₂ t) * A(y)` on a 5-variable polynomial `(y, t)`!
  let ψ0 : Fin 4 → MvPolynomial (Fin 5) K := fun q ↦
    if q = s₁ then X s₀.castSucc else X q.castSucc
  let ψ1 : Fin 4 → MvPolynomial (Fin 5) K := fun q ↦
    if q = s₂ then X 4 else ψ0 q
  have hAψ0 : aeval ψ0 A ≠ 0 :=
    aeval_topA_ne_zero_of_diag hMA hAw0 ψ0 (fun q ↦ by dsimp only [ψ0]; split_ifs <;> simp)
  have hAψ1 : aeval ψ1 A ≠ 0 :=
    aeval_topA_ne_zero_of_diag hMA hAw0 ψ1 (fun q ↦ by dsimp only [ψ1, ψ0]; split_ifs <;> simp)
  let P5 : MvPolynomial (Fin 5) K :=
    aeval (fun q ↦ X q.castSucc) B * aeval (fun q ↦ if q = s₂ then X 4 else X q.castSucc) A -
      aeval (fun q ↦ if q = s₂ then X 4 else X q.castSucc) B * aeval (fun q ↦ X q.castSucc) A
  have hP5 : P5 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hAψ0 hAψ1) fun z hz ↦ ?_
    simp only [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hz
    obtain ⟨hA0, hA1⟩ := hz
    set y : Fin 4 → K := fun q ↦ z q.castSucc
    set y0 : Fin 4 → K := update y s₁ (y s₀)
    set yt : Fin 4 → K := update y s₂ (z 4)
    set y0t : Fin 4 → K := update y0 s₂ (z 4)
    have hψ0_eq : (fun q ↦ eval z (ψ0 q)) = y0 := by
      funext q; dsimp only [ψ0, y0, y]
      by_cases hq : q = s₁
      · subst hq; simp
      · simp [hq]
    have hψ1_eq : (fun q ↦ eval z (ψ1 q)) = y0t := by
      funext q; dsimp only [ψ1, ψ0, y0t, y0, y]
      by_cases hq2 : q = s₂
      · subst hq2; simp
      · rw [ite_eq_right hq2, update_of_ne hq2]
        by_cases hq1 : q = s₁
        · subst hq1; simp
        · simp [hq1]
    rw [hψ0_eq] at hA0; rw [hψ1_eq] at hA1
    have h1 : eval y B * eval y0 A = eval y0 B * eval y A := (hT1 y (y s₀)).symm
    have h2 : eval y0 B * eval y0t A = eval y0t B * eval y0 A :=
      hslice y0 (by by_cases h01 : s₁ = s₀ <;> simp [y0, h01, Ne.symm]) (z 4)
    have h3 : eval yt B * eval y0t A = eval y0t B * eval yt A := by
      have hcomm : update yt s₁ (y s₀) = y0t := by
        funext q; dsimp only [y0t, yt, y0]
        by_cases hq2 : q = s₂
        · subst hq2; simp [h12.symm]
        · rw [update_of_ne hq2]
          by_cases hq1 : q = s₁
          · subst hq1; simp
          · simp [update_of_ne hq1, update_of_ne hq2]
      rw [← hcomm]; exact (hT1 yt (y s₀)).symm
    have hmul : eval y0 A * eval y0t A * (eval y B * eval yt A - eval yt B * eval y A) = 0 := by
      linear_combination eval y0t A * eval yt A * h1 + eval y A * eval yt A * h2 - eval y A * eval y0 A * h3
    have h0' := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hA0 hA1)
    simp only [P5, map_sub, map_mul, eval_aeval_wc]
    have hy_eq : (fun q : Fin 4 ↦ eval z (X q.castSucc)) = y := by funext q; simp [y]
    have hyt_eq : (fun q : Fin 4 ↦ eval z (if q = s₂ then X 4 else X q.castSucc)) = yt := by
      funext q; by_cases hq : q = s₂
      · subst hq; simp [yt]
      · simp [hq, yt, y]
    rw [hy_eq, hyt_eq]; exact h0'
  have h := congrArg (eval (Fin.snoc u t)) hP5
  simp only [P5, map_sub, map_mul, eval_aeval_wc, map_zero] at h
  have hu_eq : (fun q : Fin 4 ↦ eval (Fin.snoc u t) (X q.castSucc)) = u := by
    funext q; simp
  have hut_eq : (fun q : Fin 4 ↦ eval (Fin.snoc u t) (if q = s₂ then X 4 else X q.castSucc)) = update u s₂ t := by
    funext q; by_cases hq : q = s₂
    · subst hq; simp [Fin.snoc]
    · simp [hq]
  rw [hu_eq, hut_eq] at h; exact (sub_eq_zero.mp h).symm

/-- **Mobius Curve Non-Constant Hit:** for `f(w) = τ - u * w / (α * (α + c * w))` with `u ≠ 0, α ≠ 0`:
1. `f` hits every `y` with `u + α * c * (τ - y) ≠ 0`, and
2. for any nonzero `P : MvPolynomial (Fin 1) K` and `D_extra : MvPolynomial (Fin 1) K` (`D_extra ≠ 0`),
   `∃ w, α + c * w ≠ 0 ∧ eval (fun _ ↦ w) D_extra ≠ 0 ∧ eval (fun _ ↦ f w) P ≠ 0`! -/
private theorem mobius_hit_and_ne [Infinite K] {α τ u c : K} (hα : α ≠ 0) (hu : u ≠ 0) :
    (∀ y : K, u - α * c * (τ - y) ≠ 0 →
      let w := α ^ 2 * (τ - y) / (u - α * c * (τ - y))
      α + c * w ≠ 0 ∧ τ - u * w / (α * (α + c * w)) = y) ∧
    (∀ (P D_ex : MvPolynomial (Fin 1) K), P ≠ 0 → D_ex ≠ 0 →
      ∃ w : K, α + c * w ≠ 0 ∧ eval (fun _ ↦ w) D_ex ≠ 0 ∧
        eval (fun _ ↦ τ - u * w / (α * (α + c * w))) P ≠ 0) := by
  have hinv (y : K) (hd : u - α * c * (τ - y) ≠ 0) :
      let w := α ^ 2 * (τ - y) / (u - α * c * (τ - y))
      α + c * w ≠ 0 ∧ τ - u * w / (α * (α + c * w)) = y := by
    intro w
    have hden_val : α + c * w = α * u / (u - α * c * (τ - y)) := by
      dsimp only [w]; field_simp [hd]; ring
    have hden_ne : α + c * w ≠ 0 := by rw [hden_val]; exact div_ne_zero (mul_ne_zero hα hu) hd
    refine ⟨hden_ne, ?_⟩
    have hprod : (τ - y) * (α * (α + c * w)) = u * w := by
      rw [hden_val]; dsimp only [w]; field_simp [hd]
    have hden2 : α * (α + c * w) ≠ 0 := mul_ne_zero hα hden_ne
    have hdiv : u * w / (α * (α + c * w)) = τ - y := (div_eq_iff hden2).mpr hprod.symm
    rw [hdiv]; ring
  refine ⟨hinv, fun P D_ex hP hD ↦ ?_⟩
  let G_y : MvPolynomial (Fin 1) K := C u - C (α * c) * (C τ - X 0)
  have hGy_ne : G_y ≠ 0 := by
    intro h0; have := congrArg (eval (fun _ : Fin 1 ↦ τ)) h0
    simp only [G_y, map_sub, map_mul, eval_C, eval_X, sub_self, mul_zero, sub_zero, map_zero] at this
    exact hu this
  let deg := D_ex.totalDegree
  let numW : MvPolynomial (Fin 1) K := C (α ^ 2) * (C τ - X 0)
  let denW : MvPolynomial (Fin 1) K := G_y
  let D_y : MvPolynomial (Fin 1) K :=
    ∑ μ ∈ D_ex.support, C (D_ex.coeff μ) * numW ^ (μ 0) * denW ^ (deg - μ 0)
  have hDy_ev (y : K) (hd : eval (fun _ ↦ y) G_y ≠ 0) :
      eval (fun _ ↦ y) D_y =
        (eval (fun _ ↦ y) G_y) ^ deg * eval (fun _ ↦ α ^ 2 * (τ - y) / (u - α * c * (τ - y))) D_ex := by
    have hd' : u - α * c * (τ - y) ≠ 0 := by
      simpa [G_y] using hd
    conv_rhs => rw [D_ex.as_sum, map_sum, Finset.mul_sum]
    simp only [D_y, map_sum, map_mul, map_pow, eval_C]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [eval_monomial]
    have hfp : (μ.prod fun (_ : Fin 1) e ↦ (α ^ 2 * (τ - y) / (u - α * c * (τ - y))) ^ e) =
        (α ^ 2 * (τ - y) / (u - α * c * (τ - y))) ^ (μ 0) := by
      rw [Finsupp.prod]
      by_cases h0 : (0 : Fin 1) ∈ μ.support
      · rw [Finset.prod_eq_single 0 (fun i _ hi ↦ absurd (Fin.eq_zero i) hi) (fun h ↦ absurd h0 h)]
      · rw [Finset.prod_eq_one (fun i hi ↦ absurd (Fin.eq_zero i ▸ hi) h0),
          Finsupp.notMem_support_iff.mp h0, pow_zero]
    have hle : μ 0 ≤ deg := by
      have h1 := MvPolynomial.le_totalDegree hμ
      simpa [Finsupp.sum_fintype] using h1
    have hnum_ev : eval (fun _ : Fin 1 ↦ y) numW = α ^ 2 * (τ - y) := by simp [numW]
    have hden_ev : eval (fun _ : Fin 1 ↦ y) denW = u - α * c * (τ - y) := by simp [denW, G_y]
    rw [hfp, hnum_ev, hden_ev, div_pow]
    have hpow : (u - α * c * (τ - y)) ^ (μ 0) * (u - α * c * (τ - y)) ^ (deg - μ 0) =
        (u - α * c * (τ - y)) ^ deg := by rw [← pow_add, Nat.add_sub_of_le hle]
    have hdp : (u - α * c * (τ - y)) ^ (μ 0) ≠ 0 := pow_ne_zero _ hd'
    have hterm : (α ^ 2 * (τ - y)) ^ μ 0 / (u - α * c * (τ - y)) ^ μ 0 * (u - α * c * (τ - y)) ^ deg =
        (α ^ 2 * (τ - y)) ^ μ 0 * (u - α * c * (τ - y)) ^ (deg - μ 0) := by
      rw [← hpow, div_mul_eq_mul_div, ← mul_assoc, mul_comm ((α ^ 2 * (τ - y)) ^ μ 0), mul_assoc,
        mul_div_cancel_left₀ _ hdp]
    rw [mul_assoc, ← hterm]; ring
  have hDy_ne : D_y ≠ 0 := by
    have hlin_ne : (C α + C c * X (0 : Fin 1) : MvPolynomial (Fin 1) K) ≠ 0 := by
      intro h0; have := congrArg (eval 0) h0; simp [hα] at this
    obtain ⟨w1, hw1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hD hlin_ne)
    simp only [map_mul, map_add, eval_C, eval_X, mul_ne_zero_iff] at hw1
    obtain ⟨hDw1, hdenw1⟩ := hw1
    set y1 := τ - u * w1 0 / (α * (α + c * w1 0))
    have hval : u - α * c * (τ - y1) = α * u / (α + c * w1 0) := by
      dsimp only [y1]; field_simp [hα, hdenw1]; ring
    have hGy1 : eval (fun _ ↦ y1) G_y ≠ 0 := by
      simp only [G_y, map_sub, map_mul, eval_C, eval_X]
      rw [hval]; exact div_ne_zero (mul_ne_zero hα hu) hdenw1
    have hw_back : α ^ 2 * (τ - y1) / (u - α * c * (τ - y1)) = w1 0 := by
      have hden1 : u - α * c * (τ - y1) ≠ 0 := by simpa [G_y] using hGy1
      rw [div_eq_iff hden1, hval]
      have h1 : α * (α + c * w1 0) ≠ 0 := mul_ne_zero hα hdenw1
      have h2 : α * (α + c * w1 0) * (u * w1 0 / (α * (α + c * w1 0))) = u * w1 0 := mul_div_cancel₀ _ h1
      have h3 : (α + c * w1 0) * (α * u / (α + c * w1 0)) = α * u := mul_div_cancel₀ _ hdenw1
      have hmul : (α + c * w1 0) * (α ^ 2 * (τ - y1) - w1 0 * (α * u / (α + c * w1 0))) = 0 := by
        dsimp only [y1]; linear_combination α * h2 - w1 0 * h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdenw1)
    intro h0; have h1 := congrArg (eval (fun _ ↦ y1)) h0
    rw [hDy_ev y1 hGy1, hw_back, map_zero] at h1
    have hw1_eq : (fun _ : Fin 1 ↦ w1 0) = w1 := funext fun i ↦ by fin_cases i; rfl
    rw [hw1_eq] at h1
    exact mul_ne_zero (pow_ne_zero deg hGy1) hDw1 h1
  obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hP hGy_ne) hDy_ne)
  simp only [map_mul, mul_ne_zero_iff] at hy0
  obtain ⟨⟨hPy0, hGy0⟩, hDy0⟩ := hy0
  have hy0_eq : (fun _ : Fin 1 ↦ y0 0) = y0 := funext fun i ↦ by fin_cases i; rfl
  rw [← hy0_eq] at hPy0 hGy0 hDy0
  have hd0 : u - α * c * (τ - y0 0) ≠ 0 := by simpa [G_y] using hGy0
  obtain ⟨hden0, hf0⟩ := hinv (y0 0) hd0
  refine ⟨α ^ 2 * (τ - y0 0) / (u - α * c * (τ - y0 0)), hden0, ?_, by rw [hf0]; exact hPy0⟩
  intro h0; apply hDy0; rw [hDy_ev (y0 0) hGy0, h0, mul_zero]

/-! #### Complete Closure of `Plane 0` (BOTH `Plane 0a` AND `Plane 0b`!) -/

/-- **Subcase `Plane 0a` (`u₁ + u₃ ≠ 0`):** 4×4 Cramer on `face 2` and `face 3` + `O(ε¹)` on `(2, 3)`. -/
private theorem false_of_plane0a [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp0 : IsPlane0 Q)
    (hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2)
    (hsum_ne : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 ≠ 0) : False := by
  obtain ⟨hu0, hu5, hu1_ne, hu3_ne, hu2_eq, hu4_eq⟩ := hp0
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hD_p0 (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) :
      poleDW Q m3 m (e5W w) =
        (if Fin.insertNth m false (w2V 1) = w then eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 2) = w then -eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 3) = w then eval m3 (w2MidPolyQ Q 3) else 0) +
        (if Fin.insertNth m false (w2V 4) = w then -eval m3 (w2MidPolyQ Q 3) else 0) := by
    rw [poleDW_e5W, Fin.sum_univ_six, hu0, hu5, hu2_eq, hu4_eq]
    simp only [map_zero, map_neg, ite_self, zero_add, add_zero]
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K := aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  apply hu1_ne
  let H3 : MvPolynomial (Fin 3) K :=
    allDegAlpha Q * w2MidPolyQ Q 1 * w2MidPolyQ Q 3 * (w2MidPolyQ Q 1 + w2MidPolyQ Q 3) * Hw0
  have hH3_ne : H3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hu1_ne) hu3_ne) hsum_ne) hw0_poly
  refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 1 hH3_ne fun m3 hm3 ↦ ?_
  simp only [H3, map_mul, map_add, mul_ne_zero_iff] at hm3
  obtain ⟨⟨⟨⟨hα, ha1⟩, ha3⟩, hsum_m⟩, hA_w0⟩ := hm3
  rw [hHw0_ev] at hA_w0
  let vs : Fin 4 → Vertex 5 → K :=
    ![e5W ![true, false, true, false, false],
      e5W ![true, false, false, true, false],
      e5W ![false, true, false, true, false],
      e5W ![false, false, true, true, false]]
  have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
    fin_cases k <;> (dsimp [vs]; apply e5W_bot_of_wt_pos; decide)
  let idx2 : Fin 4 → Fin 5 := (2 : Fin 5).succAbove
  let idx3 : Fin 4 → Fin 5 := (3 : Fin 5).succAbove
  have hdet2 : (Matrix.of fun k j : Fin 4 ↦ poleDW Q m3 (idx2 k) (vs j)).det ≠ 0 := by
    set M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun k j ↦ poleDW Q m3 (idx2 k) (vs j)
    have hM_val : M.det = -(eval m3 (w2MidPolyQ Q 1) * (eval m3 (w2MidPolyQ Q 3)) ^ 2 *
        (eval m3 (w2MidPolyQ Q 1) + eval m3 (w2MidPolyQ Q 3))) := by
      rw [det_fin_four_wc]
      have hidx2 : idx2 0 = 0 ∧ idx2 1 = 1 ∧ idx2 2 = 3 ∧ idx2 3 = 4 := by decide
      simp only [M, Matrix.of_apply, hidx2.1, hidx2.2.1, hidx2.2.2.1, hidx2.2.2.2, vs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, Matrix.cons_val, hD_p0,
        ins_w2V_eq_vec]
      simp [v5_eq_iff]; ring
    rw [hM_val]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha1 (pow_ne_zero 2 ha3)) hsum_m)
  have hdet3 : (Matrix.of fun k j : Fin 4 ↦ poleDW Q m3 (idx3 k) (vs j)).det ≠ 0 := by
    set M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun k j ↦ poleDW Q m3 (idx3 k) (vs j)
    have hM_val : M.det = -(eval m3 (w2MidPolyQ Q 1) * (eval m3 (w2MidPolyQ Q 3)) ^ 2 *
        (eval m3 (w2MidPolyQ Q 1) + eval m3 (w2MidPolyQ Q 3))) := by
      rw [det_fin_four_wc]
      have hidx3 : idx3 0 = 0 ∧ idx3 1 = 1 ∧ idx3 2 = 2 ∧ idx3 3 = 4 := by decide
      simp only [M, Matrix.of_apply, hidx3.1, hidx3.2.1, hidx3.2.2.1, hidx3.2.2.2, vs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, Matrix.cons_val, hD_p0,
        ins_w2V_eq_vec]
      simp [v5_eq_iff]; ring
    rw [hM_val]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha1 (pow_ne_zero 2 ha3)) hsum_m)
  obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank_Md hα idx2 vs hvs_bot hdet2
  obtain ⟨G3, hG3, hsol3⟩ := exists_eta_of_rank_Md hα idx3 vs hvs_bot hdet3
  have hA3_ne : topA Q (m3 0) (m3 1) (m3 2) ≠ 0 := topA_ne_zero_of_allDegA_ne hMA hA_w0
  obtain ⟨y3, hy3⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG3 hA3_ne)
  rw [map_mul, mul_ne_zero_iff] at hy3
  obtain ⟨t_j, _, htj_reg, htj_z⟩ := hsol3 y3 hy3.1
  refine diag_deriv_zero_of_surj_face h hα {2} (fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]; exact hT2 _ _ _) 1 2 3
    (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 2) hq)
    (by decide) vs hvs_bot G2 hG2
    (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
    t_j htj_reg (by dsimp only; simp_rw [show ∀ q, (3 : Fin 5).succAbove q = idx3 q from fun _ ↦ rfl, htj_z]; exact hy3.2)

/-- Helper: `Plane 0b` 3-column basis `[(0,1,0,1,0), (1,0,0,1,0), (1,0,1,0,0)]` and its exact `poleDW` values. -/
private def vs3P0b : Fin 3 → Vertex 5 → K :=
  ![e5W ![false, true, false, true, false],
    e5W ![true, false, false, true, false],
    e5W ![true, false, true, false, false]]

private theorem vs3P0b_bot (j : Fin 3) : vs3P0b (K := K) j bot5W = 0 := by
  fin_cases j <;> (dsimp [vs3P0b]; apply e5W_bot_of_wt_pos; decide)

private theorem poleDW_vs3P0b {Q : MvPolynomial (Vertex 4) K} (hp0 : IsPlane0 Q)
    (hsum0 : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0) (m3 : Fin 3 → K) :
    let a := eval m3 (w2MidPolyQ Q 1)
    poleDW Q m3 0 (vs3P0b 0) = a ∧ poleDW Q m3 0 (vs3P0b 1) = 0 ∧ poleDW Q m3 0 (vs3P0b 2) = 0 ∧
    poleDW Q m3 1 (vs3P0b 0) = 0 ∧ poleDW Q m3 1 (vs3P0b 1) = a ∧ poleDW Q m3 1 (vs3P0b 2) = 0 ∧
    poleDW Q m3 2 (vs3P0b 0) = -a ∧ poleDW Q m3 2 (vs3P0b 1) = a ∧ poleDW Q m3 2 (vs3P0b 2) = 0 ∧
    poleDW Q m3 3 (vs3P0b 0) = 0 ∧ poleDW Q m3 3 (vs3P0b 1) = 0 ∧ poleDW Q m3 3 (vs3P0b 2) = a ∧
    poleDW Q m3 4 (vs3P0b 0) = a ∧ poleDW Q m3 4 (vs3P0b 1) = -a ∧ poleDW Q m3 4 (vs3P0b 2) = a := by
  obtain ⟨hu0, hu5, _, _, hu2_eq, hu4_eq⟩ := hp0
  have hu3_eq : w2MidPolyQ Q 3 = -w2MidPolyQ Q 1 := by linear_combination hsum0
  have hu4_eq' : w2MidPolyQ Q 4 = w2MidPolyQ Q 1 := by rw [hu4_eq, hu3_eq, neg_neg]
  have hD (m : Fin 5) (w : Vertex 5) :
      poleDW Q m3 m (e5W w) =
        (if Fin.insertNth m false (w2V 1) = w then eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 2) = w then -eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 3) = w then -eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 4) = w then eval m3 (w2MidPolyQ Q 1) else 0) := by
    rw [poleDW_e5W, Fin.sum_univ_six, hu0, hu5, hu2_eq, hu3_eq, hu4_eq']
    simp only [map_zero, map_neg, ite_self, zero_add, add_zero]
  dsimp [vs3P0b]
  simp only [hD, ins_w2V_eq_vec]
  simp [v5_eq_iff]

/-- Helper: on `Plane 0b`, any `v ∈ ker(D)` taking two distinct `poleCW` values on `{0, 1, 2}`
upgrades BOTH `face 3` and `face 4` to surjective onto `K⁴`, killing `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3`! -/
private theorem plane0b_topSlot3_of_ker_012 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp0 : IsPlane0 Q)
    (hsum0 : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0) (ha1 : eval m3 (w2MidPolyQ Q 1) ≠ 0)
    {w0 : K} (hA_w0 : eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0)
    (v : Vertex 5 → K) (hv_bot : v bot5W = 0) (hv_ker : ∀ m : Fin 5, poleDW Q m3 m v = 0)
    (hdist : ∃ a b : Fin 5, a ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ b ∈ ({0, 1, 2} : Finset (Fin 5)) ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] a v ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] b v) :
    TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hD := poleDW_vs3P0b hp0 hsum0 m3
  -- Build 4-col basis `vs = ![vs3P0b 0, vs3P0b 1, vs3P0b 2, v]`:
  let vs : Fin 4 → Vertex 5 → K := ![vs3P0b 0, vs3P0b 1, vs3P0b 2, v]
  have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
    fin_cases k
    · exact vs3P0b_bot 0
    · exact vs3P0b_bot 1
    · exact vs3P0b_bot 2
    · exact hv_bot
  -- Upgrade `face 4 = [0, 1, 2, 3]` (reordered as `[0, 1, 3, 2]` so `r 3 = -1`!):
  let idx4p : Fin 4 → Fin 5 := ![0, 1, 3, 2]
  have hM3_4 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx4p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, idx4p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hD]
    have : (eval m3 (w2MidPolyQ Q 1)) ^ 3 ≠ 0 := pow_ne_zero 3 ha1
    convert this using 1; ring
  let r4 : Fin 4 → K := ![-1, 1, 0, -1]
  have hrel4 (j : Fin 4) : ∑ k : Fin 4, r4 k * poleDW Q m3 (idx4p k) (vs j) = 0 := by
    rw [Fin.sum_univ_four]
    fin_cases j <;> simp [r4, idx4p, vs, hD, hv_ker] <;> ring
  have hdist4 : ∃ i₁ i₂ : Fin 4, r4 i₁ ≠ 0 ∧ r4 i₂ ≠ 0 ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx4p i₁) (vs 3) ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx4p i₂) (vs 3) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hdist
    have hmem (m : Fin 5) (hm : m ∈ ({0, 1, 2} : Finset (Fin 5))) : ∃ k : Fin 4, idx4p k = m ∧ r4 k ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨0, rfl, by simp [r4]⟩
      · exact ⟨1, rfl, by simp [r4]⟩
      · exact ⟨3, rfl, by simp [r4]⟩
    obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
    exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
  obtain ⟨G4p, hG4p, hsol4p⟩ := exists_eta_of_rank3_upgrade hα idx4p vs hvs_bot (fun k ↦ hv_ker _) hM3_4
    r4 rfl hrel4 hdist4
  -- Upgrade `face 3 = [0, 1, 2, 4]` (reordered as `[0, 1, 4, 2]` so `r 3 = -1`!):
  let idx3p : Fin 4 → Fin 5 := ![0, 1, 4, 2]
  have hM3_3 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx3p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, idx3p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hD]
    have : (eval m3 (w2MidPolyQ Q 1)) ^ 3 ≠ 0 := pow_ne_zero 3 ha1
    convert this using 1; ring
  have hrel3 (j : Fin 4) : ∑ k : Fin 4, r4 k * poleDW Q m3 (idx3p k) (vs j) = 0 := by
    rw [Fin.sum_univ_four]
    fin_cases j <;> simp [r4, idx3p, vs, hD, hv_ker] <;> ring
  have hdist3 : ∃ i₁ i₂ : Fin 4, r4 i₁ ≠ 0 ∧ r4 i₂ ≠ 0 ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx3p i₁) (vs 3) ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx3p i₂) (vs 3) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hdist
    have hmem (m : Fin 5) (hm : m ∈ ({0, 1, 2} : Finset (Fin 5))) : ∃ k : Fin 4, idx3p k = m ∧ r4 k ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨0, rfl, by simp [r4]⟩
      · exact ⟨1, rfl, by simp [r4]⟩
      · exact ⟨3, rfl, by simp [r4]⟩
    obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
    exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
  obtain ⟨G3p, hG3p, hsol3p⟩ := exists_eta_of_rank3_upgrade hα idx3p vs hvs_bot (fun k ↦ hv_ker _) hM3_3
    r4 rfl hrel3 hdist3
  -- Permute `idx4p = ![0, 1, 3, 2]` back to `4.succAbove = ![0, 1, 2, 3]` via `σ := ![0, 1, 3, 2]`:
  let σ : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  have hσ_inj : Function.Injective σ := by decide
  let G4 : MvPolynomial (Fin 4) K := rename σ G4p
  have hG4_ne : G4 ≠ 0 := rename_ne_zero_of_inj hG4p σ hσ_inj
  let G3 : MvPolynomial (Fin 4) K := rename σ G3p
  have hG3_ne : G3 ≠ 0 := rename_ne_zero_of_inj hG3p σ hσ_inj
  -- Pick `t_j` for `face 3` where `A(face 3) ≠ 0`!
  have hA_ne : topA Q (m3 0) (m3 1) (m3 2) ≠ 0 := topA_ne_zero_of_allDegA_ne hMA hA_w0
  obtain ⟨y3, hy3⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG3_ne hA_ne)
  rw [map_mul, mul_ne_zero_iff, eval_rename] at hy3
  obtain ⟨t_j, _, htj_reg, htj_z⟩ := hsol3p (y3 ∘ σ) hy3.1
  have htj_face3 : (fun q : Fin 4 ↦
      -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
        poleDW Q m3 ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M) /
          (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
              ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M)))) = y3 := by
    funext q; fin_cases q
    · exact htj_z 0
    · exact htj_z 1
    · exact htj_z 3
    · exact htj_z 2
  refine topSlotPropAt_of_surj_face_pair h hα ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) 3 4 3
    (fun q _ hq3 ↦ by fin_cases q <;> first | decide | exact absurd rfl hq3)
    vs hvs_bot 0 (by
      show poleDW Q m3 ((3 : Fin 5).succAbove 3) (vs3P0b 0) ≠ poleDW Q m3 ((4 : Fin 5).succAbove 3) (vs3P0b 0)
      have h1 : (3 : Fin 5).succAbove 3 = 4 := by decide
      have h2 : (4 : Fin 5).succAbove 3 = 3 := by decide
      rw [h1, h2, hD.2.2.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1]; exact ha1)
    G4 hG4_ne (fun y hy ↦ by
      rw [eval_rename] at hy
      obtain ⟨xK, _, hreg, hz⟩ := hsol4p (y ∘ σ) hy
      refine ⟨xK, hreg, fun q ↦ ?_⟩
      fin_cases q
      · exact hz 0
      · exact hz 1
      · exact hz 3
      · exact hz 2)
    t_j htj_reg (by dsimp only; rw [htj_face3]; exact hy3.2)

/-- Helper: on `Plane 0b`, any `v ∈ ker(D)` taking two distinct `poleCW` values on `{2, 3, 4}`
upgrades `face 0`, `face 1`, and (if also non-constant on `{0, 1, 3, 4}`) `face 2` to surjective onto `K⁴`,
killing `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0`! -/
private theorem plane0b_topSlot0_and_face0_of_ker_234 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp0 : IsPlane0 Q)
    (hsum0 : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0) (ha1 : eval m3 (w2MidPolyQ Q 1) ≠ 0)
    {w0 : K} (hA_w0 : eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0)
    (v : Vertex 5 → K) (hv_bot : v bot5W = 0) (hv_ker : ∀ m : Fin 5, poleDW Q m3 m v = 0)
    (hdist : ∃ a b : Fin 5, a ∈ ({2, 3, 4} : Finset (Fin 5)) ∧ b ∈ ({2, 3, 4} : Finset (Fin 5)) ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] a v ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] b v) :
    let vs : Fin 4 → Vertex 5 → K := ![vs3P0b 0, vs3P0b 1, vs3P0b 2, v]
    TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0 ∧
    ∃ t_j : Fin 4 → K,
      let α := eval m3 (allDegAlpha Q)
      let x₀_star := -eval m3 (allDegGamma Q) / α
      let x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
      let τ := -eval m3 (allDegBeta Q) / α
      let η : Vertex 5 → K := fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M
      (∀ m : Fin 5, α + poleCW Q x m η ≠ 0) ∧
      eval (fun q ↦ τ - poleDW Q m3 ((0 : Fin 5).succAbove q) η / (α * (α + poleCW Q x ((0 : Fin 5).succAbove q) η)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hD := poleDW_vs3P0b hp0 hsum0 m3
  let vs : Fin 4 → Vertex 5 → K := ![vs3P0b 0, vs3P0b 1, vs3P0b 2, v]
  have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
    fin_cases k
    · exact vs3P0b_bot 0
    · exact vs3P0b_bot 1
    · exact vs3P0b_bot 2
    · exact hv_bot
  let r0 : Fin 4 → K := ![0, -1, 1, -1]
  -- `face 0 = [1, 2, 3, 4]` already has `r0 3 = -1`!
  let idx0 : Fin 4 → Fin 5 := (0 : Fin 5).succAbove
  have hM3_0 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx0 k.castSucc) (vs j.castSucc)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    have hi : idx0 0 = 1 ∧ idx0 1 = 2 ∧ idx0 2 = 3 := by decide
    simp only [Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc, hi.1, hi.2.1, hi.2.2,
      vs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hD]
    have : (eval m3 (w2MidPolyQ Q 1)) ^ 3 ≠ 0 := pow_ne_zero 3 ha1
    convert this using 1; ring
  have hrel0 (j : Fin 4) : ∑ k : Fin 4, r0 k * poleDW Q m3 (idx0 k) (vs j) = 0 := by
    rw [Fin.sum_univ_four]
    have hi : idx0 0 = 1 ∧ idx0 1 = 2 ∧ idx0 2 = 3 ∧ idx0 3 = 4 := by decide
    fin_cases j <;> simp [r0, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, vs, hD, hv_ker] <;> ring
  have hdist0 : ∃ i₁ i₂ : Fin 4, r0 i₁ ≠ 0 ∧ r0 i₂ ≠ 0 ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx0 i₁) (vs 3) ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx0 i₂) (vs 3) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hdist
    have hmem (m : Fin 5) (hm : m ∈ ({2, 3, 4} : Finset (Fin 5))) : ∃ k : Fin 4, idx0 k = m ∧ r0 k ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨1, by decide, by simp [r0]⟩
      · exact ⟨2, by decide, by simp [r0]⟩
      · exact ⟨3, by decide, by simp [r0]⟩
    obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
    exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
  obtain ⟨G0, hG0, hsol0⟩ := exists_eta_of_rank3_upgrade hα idx0 vs hvs_bot (fun k ↦ hv_ker _) hM3_0
    r0 rfl hrel0 hdist0
  -- `face 1 = [0, 2, 3, 4]` also has `r0 3 = -1`!
  let idx1 : Fin 4 → Fin 5 := (1 : Fin 5).succAbove
  have hM3_1 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx1 k.castSucc) (vs j.castSucc)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    have hi : idx1 0 = 0 ∧ idx1 1 = 2 ∧ idx1 2 = 3 := by decide
    simp only [Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc, hi.1, hi.2.1, hi.2.2,
      vs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hD]
    have : (eval m3 (w2MidPolyQ Q 1)) ^ 3 ≠ 0 := pow_ne_zero 3 ha1
    convert this using 1; ring
  have hrel1 (j : Fin 4) : ∑ k : Fin 4, r0 k * poleDW Q m3 (idx1 k) (vs j) = 0 := by
    rw [Fin.sum_univ_four]
    have hi : idx1 0 = 0 ∧ idx1 1 = 2 ∧ idx1 2 = 3 ∧ idx1 3 = 4 := by decide
    fin_cases j <;> simp [r0, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, vs, hD, hv_ker] <;> ring
  have hdist1 : ∃ i₁ i₂ : Fin 4, r0 i₁ ≠ 0 ∧ r0 i₂ ≠ 0 ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx1 i₁) (vs 3) ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx1 i₂) (vs 3) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hdist
    have hmem (m : Fin 5) (hm : m ∈ ({2, 3, 4} : Finset (Fin 5))) : ∃ k : Fin 4, idx1 k = m ∧ r0 k ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨1, by decide, by simp [r0]⟩
      · exact ⟨2, by decide, by simp [r0]⟩
      · exact ⟨3, by decide, by simp [r0]⟩
    obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
    exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
  obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank3_upgrade hα idx1 vs hvs_bot (fun k ↦ hv_ker _) hM3_1
    r0 rfl hrel1 hdist1
  have hA_ne : topA Q (m3 0) (m3 1) (m3 2) ≠ 0 := topA_ne_zero_of_allDegA_ne hMA hA_w0
  obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG0 hA_ne)
  rw [map_mul, mul_ne_zero_iff] at hy0
  obtain ⟨t_j, _, htj_reg, htj_z⟩ := hsol0 y0 hy0.1
  have hT0 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0 :=
    topSlotPropAt_of_surj_face_pair h hα ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) 0 1 0
      (fun q _ hq0 ↦ by fin_cases q <;> first | decide | exact absurd rfl hq0)
      vs hvs_bot 0 (by
        show poleDW Q m3 ((0 : Fin 5).succAbove 0) (vs3P0b 0) ≠ poleDW Q m3 ((1 : Fin 5).succAbove 0) (vs3P0b 0)
        have h1 : (0 : Fin 5).succAbove 0 = 1 := by decide
        have h2 : (1 : Fin 5).succAbove 0 = 0 := by decide
        rw [h1, h2, hD.2.2.2.1, hD.1]; exact ha1.symm)
      G1 hG1 (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol1 y hy; ⟨xK, hreg, hz⟩)
      t_j htj_reg (by dsimp only; simp_rw [show ∀ q, (0 : Fin 5).succAbove q = idx0 q from fun _ ↦ rfl, htj_z]; exact hy0.2)
  exact ⟨hT0, t_j, htj_reg, by
    have h0 : ∀ q, (0 : Fin 5).succAbove q = idx0 q := fun _ ↦ rfl
    have hcoord : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
        poleDW Q m3 ((0 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M) /
          (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
              ((0 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, t_j k * vs k M)))) = y0 :=
      funext fun q ↦ by rw [h0 q]; exact htj_z q
    exact hcoord.symm ▸ hy0.2⟩

/-- Helper: on `Plane 0b`, if `v ∈ ker(D)` is non-constant on BOTH `{2, 3, 4}` AND `{0, 1, 3, 4}`,
then `face 0` kills `TopSlotPropAt Q 0` (yielding `PiFacetSlot Q 3`) and `face 2` is surjective,
giving the `O(ε¹)` diagonal kill for `w2V 1`! -/
private theorem plane0b_diag_kill_of_ker_234_0134 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp0 : IsPlane0 Q)
    (hsum0 : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0)
    (hT1 : ∀ p q r : K, TopSlotPropAt Q p q r 1) (hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0) (ha1 : eval m3 (w2MidPolyQ Q 1) ≠ 0)
    {w0 : K} (hA_w0 : eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0)
    (v : Vertex 5 → K) (hv_bot : v bot5W = 0) (hv_ker : ∀ m : Fin 5, poleDW Q m3 m v = 0)
    (hdist234 : ∃ a b : Fin 5, a ∈ ({2, 3, 4} : Finset (Fin 5)) ∧ b ∈ ({2, 3, 4} : Finset (Fin 5)) ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] a v ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] b v)
    (hdist0134 : ∃ a b : Fin 5, a ∈ ({0, 1, 3, 4} : Finset (Fin 5)) ∧ b ∈ ({0, 1, 3, 4} : Finset (Fin 5)) ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] a v ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] b v) :
    ∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
      let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv (w2V 1) (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V 1) (pderiv top4V Q)) = 0 := by
  have hD := poleDW_vs3P0b hp0 hsum0 m3
  obtain ⟨hT0, t_j, htj_reg, htj_A⟩ :=
    plane0b_topSlot0_and_face0_of_ker_234 h hp0 hsum0 hα ha1 hA_w0 v hv_bot hv_ker hdist234
  let vs : Fin 4 → Vertex 5 → K := ![vs3P0b 0, vs3P0b 1, vs3P0b 2, v]
  have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
    fin_cases k
    · exact vs3P0b_bot 0
    · exact vs3P0b_bot 1
    · exact vs3P0b_bot 2
    · exact hv_bot
  let idx2 : Fin 4 → Fin 5 := (2 : Fin 5).succAbove
  have hM3_2 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx2 k.castSucc) (vs j.castSucc)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    have hi : idx2 0 = 0 ∧ idx2 1 = 1 ∧ idx2 2 = 3 := by decide
    simp only [Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc, hi.1, hi.2.1, hi.2.2,
      vs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hD]
    have : (eval m3 (w2MidPolyQ Q 1)) ^ 3 ≠ 0 := pow_ne_zero 3 ha1
    convert this using 1; ring
  let r2 : Fin 4 → K := ![1, -1, 1, -1]
  have hrel2 (j : Fin 4) : ∑ k : Fin 4, r2 k * poleDW Q m3 (idx2 k) (vs j) = 0 := by
    rw [Fin.sum_univ_four]
    have hi : idx2 0 = 0 ∧ idx2 1 = 1 ∧ idx2 2 = 3 ∧ idx2 3 = 4 := by decide
    fin_cases j <;> simp [r2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, vs, hD, hv_ker] <;> ring
  have hdist2 : ∃ i₁ i₂ : Fin 4, r2 i₁ ≠ 0 ∧ r2 i₂ ≠ 0 ∧
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx2 i₁) (vs 3) ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx2 i₂) (vs 3) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hdist0134
    have hmem (m : Fin 5) (hm : m ∈ ({0, 1, 3, 4} : Finset (Fin 5))) : ∃ k : Fin 4, idx2 k = m ∧ r2 k ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by simp [r2]⟩
      · exact ⟨1, by decide, by simp [r2]⟩
      · exact ⟨2, by decide, by simp [r2]⟩
      · exact ⟨3, by decide, by simp [r2]⟩
    obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
    exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
  obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank3_upgrade hα idx2 vs hvs_bot (fun k ↦ hv_ker _) hM3_2
    r2 rfl hrel2 hdist2
  refine diag_deriv_zero_of_surj_face h hα {0, 1, 2} (fun q hq ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact hT0
      · exact hT1 _ _ _
      · exact hT2 _ _ _) 1 2 0
    (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (by decide) hq)
    (by decide) vs hvs_bot G2 hG2
    (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
    t_j htj_reg htj_A

/-- Helper: `Plane 0b` exact `poleCW` evaluation on all 10 weight-1/2 derivatives (`c1₀..c1₃, c2₀..c2₅`)
for the 8 explicit kernel witnesses! -/
private theorem plane0b_ker_witnesses {Q : MvPolynomial (Vertex 4) K} (hp0 : IsPlane0 Q)
    (hsum0 : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0) (m3 : Fin 3 → K) (x : Fin 4 → K) :
    -- (A) 5 witnesses for `{0, 1, 2}`:
    let wA1 : Vertex 5 → K := e5W ![true, false, false, false, false]
    let wA2 : Vertex 5 → K := e5W ![false, true, false, false, false]
    let wA3 : Vertex 5 → K := e5W ![true, true, false, false, false]
    let wA4 : Vertex 5 → K := fun M ↦ e5W ![false, false, true, true, false] M + e5W ![false, false, true, false, true] M
    let wA5 : Vertex 5 → K := fun M ↦ e5W ![true, false, false, true, false] M + e5W ![true, false, false, false, true] M + e5W ![true, false, true, false, false] M
    -- (B) 4 witnesses for `{2, 3, 4}` (and `{0, 1, 3, 4}`):
    let wB1 : Vertex 5 → K := e5W ![false, false, false, false, true]
    let wB2 : Vertex 5 → K := e5W ![false, false, false, true, false]
    let wB3 : Vertex 5 → K := e5W ![false, false, false, true, true]
    let wB4 : Vertex 5 → K := fun M ↦ e5W ![false, false, true, false, true] M + e5W ![false, true, false, false, true] M + e5W ![true, false, false, false, true] M
    let wB5 : Vertex 5 → K := fun M ↦ e5W ![true, false, true, false, false] M + e5W ![false, true, true, false, false] M
    (∀ m, poleDW Q m3 m wA1 = 0 ∧ poleDW Q m3 m wA2 = 0 ∧ poleDW Q m3 m wA3 = 0 ∧
          poleDW Q m3 m wA4 = 0 ∧ poleDW Q m3 m wA5 = 0 ∧ poleDW Q m3 m wB1 = 0 ∧
          poleDW Q m3 m wB2 = 0 ∧ poleDW Q m3 m wB3 = 0 ∧ poleDW Q m3 m wB4 = 0 ∧
          poleDW Q m3 m wB5 = 0) ∧
    (poleCW Q x 0 wA1 = 0 ∧ poleCW Q x 1 wA1 = eval (poleZ x) (pderiv (singV 0) (pderiv top4V Q)) ∧
     poleCW Q x 1 wA2 = 0 ∧ poleCW Q x 2 wA2 = eval (poleZ x) (pderiv (singV 1) (pderiv top4V Q)) ∧
     poleCW Q x 0 wA3 = 0 ∧ poleCW Q x 2 wA3 = eval (poleZ x) (pderiv (w2V 5) (pderiv top4V Q)) ∧
     poleCW Q x 0 wA4 = eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q)) + eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q)) ∧ poleCW Q x 2 wA4 = 0 ∧
     poleCW Q x 0 wA5 = 0 ∧ poleCW Q x 2 wA5 = eval (poleZ x) (pderiv (w2V 3) (pderiv top4V Q)) + eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))) ∧
    (poleCW Q x 0 wB1 = eval (poleZ x) (pderiv (singV 3) (pderiv top4V Q)) ∧ poleCW Q x 3 wB1 = eval (poleZ x) (pderiv (singV 3) (pderiv top4V Q)) ∧ poleCW Q x 4 wB1 = 0 ∧
     poleCW Q x 0 wB2 = eval (poleZ x) (pderiv (singV 2) (pderiv top4V Q)) ∧ poleCW Q x 2 wB2 = eval (poleZ x) (pderiv (singV 2) (pderiv top4V Q)) ∧ poleCW Q x 3 wB2 = 0 ∧
     poleCW Q x 0 wB3 = eval (poleZ x) (pderiv (w2V 0) (pderiv top4V Q)) ∧ poleCW Q x 2 wB3 = eval (poleZ x) (pderiv (w2V 0) (pderiv top4V Q)) ∧ poleCW Q x 3 wB3 = 0 ∧
     poleCW Q x 2 wB4 = eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q)) + eval (poleZ x) (pderiv (w2V 3) (pderiv top4V Q)) ∧ poleCW Q x 4 wB4 = 0 ∧
     poleCW Q x 0 wB5 = eval (poleZ x) (pderiv (w2V 5) (pderiv top4V Q)) ∧ poleCW Q x 2 wB5 = 0 ∧ poleCW Q x 3 wB5 = eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q)) + eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))) := by
  intro wA1 wA2 wA3 wA4 wA5 wB1 wB2 wB3 wB4 wB5
  let c1 (i : Fin 4) := eval (poleZ x) (pderiv (singV i) (pderiv top4V Q))
  let c2 (r : Fin 6) := eval (poleZ x) (pderiv (w2V r) (pderiv top4V Q))
  obtain ⟨hu0, hu5, _, _, hu2_eq, hu4_eq⟩ := hp0
  have hu3_eq : w2MidPolyQ Q 3 = -w2MidPolyQ Q 1 := by linear_combination hsum0
  have hu4_eq' : w2MidPolyQ Q 4 = w2MidPolyQ Q 1 := by rw [hu4_eq, hu3_eq, neg_neg]
  have hD (m : Fin 5) (w : Vertex 5) :
      poleDW Q m3 m (e5W w) =
        (if Fin.insertNth m false (w2V 1) = w then eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 2) = w then -eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 3) = w then -eval m3 (w2MidPolyQ Q 1) else 0) +
        (if Fin.insertNth m false (w2V 4) = w then eval m3 (w2MidPolyQ Q 1) else 0) := by
    rw [poleDW_e5W, Fin.sum_univ_six, hu0, hu5, hu2_eq, hu3_eq, hu4_eq']
    simp only [map_zero, map_neg, ite_self, zero_add, add_zero]
  have hC (m : Fin 5) (w : Vertex 5) :
      poleCW Q x m (e5W w) =
        (∑ i : Fin 4, if Fin.insertNth m false (singV i) = w then c1 i else 0) +
        (∑ r : Fin 6, if Fin.insertNth m false (w2V r) = w then c2 r else 0) := by
    rw [poleCW_e5W]
    have hfilt : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) =
        (Finset.univ.image singV) ∪ (Finset.univ.image w2V) := by decide
    have hdisj : Disjoint (Finset.univ.image (singV : Fin 4 → Vertex 4)) (Finset.univ.image w2V) := by decide
    have hinj1 : Function.Injective (singV : Fin 4 → Vertex 4) := by decide
    have hinj2 : Function.Injective (w2V : Fin 6 → Vertex 4) := by decide
    rw [hfilt, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj1 h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj2 h)]
  have hker : ∀ m : Fin 5, poleDW Q m3 m wA1 = 0 ∧ poleDW Q m3 m wA2 = 0 ∧ poleDW Q m3 m wA3 = 0 ∧
      poleDW Q m3 m wA4 = 0 ∧ poleDW Q m3 m wA5 = 0 ∧ poleDW Q m3 m wB1 = 0 ∧
      poleDW Q m3 m wB2 = 0 ∧ poleDW Q m3 m wB3 = 0 ∧ poleDW Q m3 m wB4 = 0 ∧
      poleDW Q m3 m wB5 = 0 := by
    intro m
    dsimp only [wA1, wA2, wA3, wA4, wA5, wB1, wB2, wB3, wB4, wB5]
    simp only [poleDW_add, hD]
    fin_cases m <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec]; simp [v5_eq_iff]; try ring)
  refine ⟨hker, ?_, ?_⟩
  · dsimp only [wA1, wA2, wA3, wA4, wA5]
    simp only [poleCW_add, hC, Fin.sum_univ_four, Fin.sum_univ_six]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, c1, c2]; try ring)
  · dsimp only [wB1, wB2, wB3, wB4, wB5]
    simp only [poleCW_add, hC, Fin.sum_univ_four, Fin.sum_univ_six]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, c1, c2]; try ring)

/-- **Subcase `Plane 0b` (`C_m = (c2_4 / α) * D_m` identically on all 5 faces!):**
uses linear `(a, b, d)` parameterization (`face 2` hits diagonal at `(w, w, w)`!) and splits
`∃ (a, b, d), A(face 4) ≠ 0` (killing `TopSlotPropAt Q 3` → `O(ε¹)` on `(2, 4)`) vs
`∀ (a, b, d), A(face 4) = 0` (`multiaffine_factor_of_plane0b_face4` at `κ = 0` → `PiFacetSlot Q 3` +
`A(face 0) ≠ 0` → `O(ε¹)` on `(2, 0)`!). -/
private theorem plane0b_diag_kill_of_all_const [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp0 : IsPlane0 Q)
    (hsum0 : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0)
    (hT1 : ∀ p q r : K, TopSlotPropAt Q p q r 1) (hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0) (ha1 : eval m3 (w2MidPolyQ Q 1) ≠ 0)
    {w0 : K} (hA_w0 : eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0)
    (hc_all :
      let x : Fin 4 → K := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      let c := eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))
      ∀ m : Fin 5, ∀ j : Fin 3,
        poleCW Q x m (vs3P0b j) = (c / eval m3 (w2MidPolyQ Q 1)) * poleDW Q m3 m (vs3P0b j)) :
    (∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
      let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv (w2V 2) (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V 2) (pderiv top4V Q)) = 0) ∨
    (∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
      let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv (w2V 1) (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V 1) (pderiv top4V Q)) = 0) := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hD := poleDW_vs3P0b hp0 hsum0 m3
  set α := eval m3 (allDegAlpha Q)
  set x₀_star := -eval m3 (allDegGamma Q) / α
  set x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
  set τ := -eval m3 (allDegBeta Q) / α
  set u := eval m3 (w2MidPolyQ Q 1)
  set c := eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))
  have hvs_bot (j : Fin 3) : vs3P0b (K := K) j bot5W = 0 := vs3P0b_bot j
  obtain ⟨hden_ne, hden_iff, hη_ok⟩ := linear_param_ok Q hα vs3P0b hvs_bot
  let ηF : (Fin 3 → K) → Vertex 5 → K := fun t M ↦
    (if M = bot5W then 1 else 0) + ∑ j : Fin 3, t j * vs3P0b j M
  let den : Fin 5 → MvPolynomial (Fin 3) K := fun m ↦
    C α * (C α + ∑ j : Fin 3, C (poleCW Q x m (vs3P0b j)) * X j)
  let num : Fin 5 → MvPolynomial (Fin 3) K := fun m ↦
    C τ * den m - ∑ j : Fin 3, C (poleDW Q m3 m (vs3P0b j)) * X j
  -- Linear coordinates `s_m(t)`: `s = ![t 0, t 1, t 1 - t 0, t 2, t 0 - t 1 + t 2]`:
  let sL (t : Fin 3 → K) : Fin 5 → K := ![t 0, t 1, t 1 - t 0, t 2, t 0 - t 1 + t 2]
  have hs_D (t : Fin 3 → K) (m : Fin 5) :
      ∑ j : Fin 3, t j * poleDW Q m3 m (vs3P0b j) = u * sL t m := by
    rw [Fin.sum_univ_three]
    fin_cases m <;> simp [sL, hD, u] <;> ring
  have hs_C (t : Fin 3 → K) (m : Fin 5) :
      ∑ j : Fin 3, t j * poleCW Q x m (vs3P0b j) = c * sL t m := by
    have h1 : ∑ j : Fin 3, t j * poleCW Q x m (vs3P0b j) =
        (c / u) * ∑ j : Fin 3, t j * poleDW Q m3 m (vs3P0b j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc_all m j]; ring
    rw [h1, hs_D]; field_simp [ha1]
  have hs_den (t : Fin 3 → K) (m : Fin 5) : eval t (den m) = α * (α + c * sL t m) := by
    simp only [den, map_mul, map_add, map_sum, eval_C, eval_X]
    rw [show (∑ j : Fin 3, poleCW Q x m (vs3P0b j) * t j) = c * sL t m by
      rw [← hs_C]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  have hs_z (t : Fin 3 → K) (m : Fin 5) (hd : α + c * sL t m ≠ 0) :
      eval t (num m) / eval t (den m) = τ - u * sL t m / (α * (α + c * sL t m)) := by
    have hde : eval t (den m) ≠ 0 := by rw [hs_den]; exact mul_ne_zero hα hd
    simp only [num, map_sub, map_mul, map_sum, eval_C, eval_X]
    rw [show (∑ j : Fin 3, poleDW Q m3 m (vs3P0b j) * t j) = u * sL t m by
      rw [← hs_D]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, hs_den]
    field_simp [hα, hd]
  -- `face 2` hits `(y, y, y, y)` at `t = ![w, w, w]` where `w = α² (τ - y) / (u - α c (τ - y))`!
  let Gy : MvPolynomial (Fin 1) K := C u - C (α * c) * (C τ - X 0)
  have hGy_ne : Gy ≠ 0 := by
    intro h0; have := congrArg (eval (fun _ : Fin 1 ↦ τ)) h0
    simp only [Gy, map_sub, map_mul, eval_C, eval_X, sub_self, mul_zero, sub_zero, map_zero] at this
    exact ha1 this
  let t_of_y : K → Fin 3 → K := fun y ↦
    let w := α ^ 2 * (τ - y) / (u - α * c * (τ - y))
    ![w, w, w]
  have hty : ∀ y : K, eval (fun _ ↦ y) Gy ≠ 0 →
      (∀ q : Fin 4, eval (t_of_y y) (den ((2 : Fin 5).succAbove q)) ≠ 0) ∧
      ∀ q : Fin 4, eval (t_of_y y) (num ((2 : Fin 5).succAbove q)) /
        eval (t_of_y y) (den ((2 : Fin 5).succAbove q)) = y := by
    intro y hy
    have hd : u - α * c * (τ - y) ≠ 0 := by simpa [Gy] using hy
    obtain ⟨hden_w, hf_w⟩ := (mobius_hit_and_ne (c := c) hα ha1).1 y hd
    set w := α ^ 2 * (τ - y) / (u - α * c * (τ - y))
    have hs2 (q : Fin 4) : sL (t_of_y y) ((2 : Fin 5).succAbove q) = w := by
      have h2s : (2 : Fin 5).succAbove = ![0, 1, 3, 4] := by decide
      rw [h2s]; fin_cases q <;> simp [t_of_y, sL, w]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [hs_den, hs2 q]; exact mul_ne_zero hα hden_w
    · rw [hs_z _ _ (by rw [hs2 q]; exact hden_w), hs2 q]; exact hf_w
  -- Split: `∃ t : Fin 3 → K` regular with `A(face 4) ≠ 0` vs `∀ t` regular, `A(face 4) = 0`!
  by_cases hA4_ex : ∃ t : Fin 3 → K, (∀ m : Fin 5, eval t (den m) ≠ 0) ∧
      eval (fun q ↦ eval t (num ((4 : Fin 5).succAbove q)) / eval t (den ((4 : Fin 5).succAbove q)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0
  · -- **Sub-branch 1: `A(face 4) ≠ 0` → `face 2` vs `face 4` kills `TopSlotPropAt Q 3` → `O(ε¹)` on `(2, 4, r₀ = 2)`!**
    left
    obtain ⟨t4, ht4_den, ht4_A⟩ := hA4_ex
    -- Show `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3` via `face 2` vs `face 4` on `t : Fin 3 → K`!
    -- Wait: on `face 2 = (f(a), f(b), f(d), f(a - b + d))` vs `face 4 = (f(a), f(b), f(b - a), f(d))`:
    -- By `hT1, hT2`, `face 2` vs `face 4` gives `B(f(a), f(b), f(d), f(a - b + d)) / A(...) = B(f(a), f(b), f(d), f(d)) / A(...)`!
    -- Notice `(a, b, d) ↦ (a, b, d, a - b + d)`: fixing `(a, d)` and varying `b` varies BOTH `u_1 = f(b)` and `u_3 = f(a - b + d)`,
    -- OR EVEN CLEANER: since `hT1` and `hT2` ALREADY HOLD, `B/A(u_0, u_1, u_2, u_3)` depends ONLY on `(u_0, u_3)`!
    -- On `face 2`: `(u_0, u_3) = (f(a), f(a - b + d))` (INDEPENDENT `(a, a - b + d)` — hits ALL of `K²`!!)!
    -- On `face 4`: `(u_0, u_3) = (f(a), f(d))` (DIFFERENT `u_3`: `d ≠ a - b + d` whenever `a ≠ b`!!)!
    have hT3 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3 := by
      let P_A4 : MvPolynomial (Fin 3) K :=
        clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num ((4 : Fin 5).succAbove q)) (fun q ↦ den ((4 : Fin 5).succAbove q))
      have hPA4_ne : P_A4 ≠ 0 := by
        intro h0; have h1 := congrArg (eval t4) h0
        rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t4 (fun q ↦ ht4_den _), map_zero] at h1
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ ht4_den _) ht4_A h1
      have hX01_ne : (X (0 : Fin 3) - X 1 : MvPolynomial (Fin 3) K) ≠ 0 := by
        intro h0; have := congrArg (eval ![1, 0, 0]) h0; simp at this
      let G3 : MvPolynomial (Fin 3) K := P_A4 * (X 0 - X 1) * ∏ m : Fin 5, den m
      have hG3_ne : G3 ≠ 0 := mul_ne_zero (mul_ne_zero hPA4_ne hX01_ne)
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m)
      -- Use `topSlotPropAt_of_dense_u 3` on `u : Fin 4 → K` with `G_u := (C u - C (α c) (C τ - X 0)) * (C u - C (α c) (C τ - X 3)) * A_diag`!
      let G_u : MvPolynomial (Fin 4) K :=
        (C u - C (α * c) * (C τ - X 0)) * (C u - C (α * c) * (C τ - X 3)) *
          aeval (![X 0, X 0, X 3, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2))
      have hGu_ne : G_u ≠ 0 := by
        have hg0 : (C u - C (α * c) * (C τ - X (0 : Fin 4)) : MvPolynomial (Fin 4) K) ≠ 0 := by
          intro h0; have := congrArg (eval (fun _ ↦ τ)) h0; simp [ha1] at this
        have hg3 : (C u - C (α * c) * (C τ - X (3 : Fin 4)) : MvPolynomial (Fin 4) K) ≠ 0 := by
          intro h0; have := congrArg (eval (fun _ ↦ τ)) h0; simp [ha1] at this
        have hAd : aeval (![X 0, X 0, X 3, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
          aeval_topA_ne_zero_of_diag hMA hA_w0 _ (fun q ↦ by fin_cases q <;> simp)
        exact mul_ne_zero (mul_ne_zero hg0 hg3) hAd
      -- Prove `hfac_all`: for every `y` with `eval y G_u ≠ 0` and EVERY `s : K`,
      -- `B(![y 0, y 0, y 3, y 3]) * A(update ![y 0, y 0, y 3, y 3] 3 s) = ...`!
      have hfac_all (y : Fin 4 → K) (hy : eval y G_u ≠ 0) (s : K) :
          eval ![y 0, y 0, y 3, y 3] (topB Q (m3 0) (m3 1) (m3 2)) *
            eval (update ![y 0, y 0, y 3, y 3] 3 s) (topA Q (m3 0) (m3 1) (m3 2)) =
          eval (update ![y 0, y 0, y 3, y 3] 3 s) (topB Q (m3 0) (m3 1) (m3 2)) *
            eval ![y 0, y 0, y 3, y 3] (topA Q (m3 0) (m3 1) (m3 2)) := by
        let A_t' : MvPolynomial (Fin 4) K := aeval (update X 3 (C s)) (topA Q (m3 0) (m3 1) (m3 2))
        let B_t' : MvPolynomial (Fin 4) K := aeval (update X 3 (C s)) (topB Q (m3 0) (m3 1) (m3 2))
        have hdeg_upd (F : MvPolynomial (Fin 4) K) (hF : ∀ q, F.degreeOf q ≤ 1) (q : Fin 4) :
            (aeval (update X 3 (C s)) F).degreeOf q ≤ 1 := by
          rw [F.as_sum, map_sum]
          refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
          rw [aeval_monomial]; refine (degreeOf_mul_le q _ _).trans ?_; rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
          have hfp : (μ.prod fun r e ↦ (update X 3 (C s) r) ^ e) = ∏ r : Fin 4, (update X 3 (C s) r) ^ μ r := by
            rw [Finsupp.prod]; refine Finset.prod_subset (Finset.subset_univ _) fun r _ hrn ↦ ?_
            rw [Finsupp.notMem_support_iff.mp hrn, pow_zero]
          rw [hfp]
          have hprod_le : ∀ s' : Finset (Fin 4),
              (∏ r ∈ s', (update X 3 (C s) r) ^ μ r).degreeOf q ≤ if q ∈ s' then 1 else 0 := by
            intro s'; induction s' using Finset.induction_on with
            | empty => simp
            | insert a s' ha ih =>
              rw [Finset.prod_insert ha]
              have h1 : ((update X 3 (C s) a) ^ μ a).degreeOf q ≤ if a = q then 1 else 0 := by
                refine (degreeOf_pow_le q _ _).trans ?_
                have hle : μ a ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support a hμ).trans (hF a)
                by_cases has : a = 3
                · subst has; simp [degreeOf_C]
                · rw [update_of_ne has]; by_cases haq : a = q
                  · subst haq; rw [degreeOf_X, ite_eq_left rfl]; omega
                  · rw [degreeOf_X_of_ne (Ne.symm haq), ite_eq_right haq]; simp
              refine (degreeOf_mul_le q _ _).trans ((Nat.add_le_add h1 ih).trans ?_)
              by_cases haq : a = q
              · subst haq; simp [ha]
              · simp [haq, Ne.symm haq]
          exact (hprod_le Finset.univ).trans (by simp)
        have hAt'_ev (v : Fin 4 → K) : eval v A_t' = eval (update v 3 s) (topA Q (m3 0) (m3 1) (m3 2)) := by
          simp only [A_t', eval_aeval_wc]; congr 2; funext q; fin_cases q <;> simp
        have hBt'_ev (v : Fin 4 → K) : eval v B_t' = eval (update v 3 s) (topB Q (m3 0) (m3 1) (m3 2)) := by
          simp only [B_t', eval_aeval_wc]; congr 2; funext q; fin_cases q <;> simp
        let C_t : MvPolynomial (Fin 3) K :=
          clearDen4 (topB Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num ((2 : Fin 5).succAbove q)) (fun q ↦ den ((2 : Fin 5).succAbove q)) *
            clearDen4 A_t' (fun q ↦ num ((2 : Fin 5).succAbove q)) (fun q ↦ den ((2 : Fin 5).succAbove q)) -
          clearDen4 B_t' (fun q ↦ num ((2 : Fin 5).succAbove q)) (fun q ↦ den ((2 : Fin 5).succAbove q)) *
            clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num ((2 : Fin 5).succAbove q)) (fun q ↦ den ((2 : Fin 5).succAbove q))
        have hCt_zero : C_t = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun t ht ↦ ?_
          simp only [G3, map_mul, map_sub, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
            Finset.mem_univ, true_implies] at ht
          obtain ⟨⟨hPA4_t, ht01⟩, hden_t⟩ := ht
          obtain ⟨hbot_t, hreg_t, hz_t⟩ := hη_ok t hden_t
          set z : Fin 5 → K := fun m ↦ eval t (num m) / eval t (den m)
          have hA4_t : eval (fun q ↦ z ((4 : Fin 5).succAbove q)) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
            intro h0; apply hPA4_t
            rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _), h0, mul_zero]
          have hzne : z 3 ≠ z 4 := by
            have hd3 : α + c * sL t 3 ≠ 0 := fun h0 ↦ hden_t 3 (by rw [hs_den, h0, mul_zero])
            have hd4 : α + c * sL t 4 ≠ 0 := fun h0 ↦ hden_t 4 (by rw [hs_den, h0, mul_zero])
            rw [show z 3 = τ - u * sL t 3 / (α * (α + c * sL t 3)) from hs_z t 3 hd3,
              show z 4 = τ - u * sL t 4 / (α * (α + c * sL t 4)) from hs_z t 4 hd4]
            intro heq
            have h1 : u * sL t 3 / (α * (α + c * sL t 3)) = u * sL t 4 / (α * (α + c * sL t 4)) := by
              linear_combination -heq
            rw [div_eq_div_iff (mul_ne_zero hα hd3) (mul_ne_zero hα hd4)] at h1
            have h2 : α ^ 2 * u * (t 0 - t 1) = 0 := by
              have hs3 : sL t 3 = t 2 := rfl
              have hs4 : sL t 4 = t 0 - t 1 + t 2 := rfl
              rw [hs3, hs4] at h1; linear_combination -h1
            exact ht01 ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (pow_ne_zero 2 hα) ha1))
          have hcr0 := pole_r1_cross_zero h hα (ηF t) hbot_t hreg_t 2 4
          dsimp only at hcr0
          have hc2 : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((2 : Fin 5).succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
                (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
                  m3 0, m3 1, m3 2] ((2 : Fin 5).succAbove q) (ηF t)))) =
              (fun q ↦ eval t (num ((2 : Fin 5).succAbove q)) / eval t (den ((2 : Fin 5).succAbove q))) :=
            funext fun q ↦ hz_t ((2 : Fin 5).succAbove q)
          have hc4 : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((4 : Fin 5).succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
                (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
                  m3 0, m3 1, m3 2] ((4 : Fin 5).succAbove q) (ηF t)))) =
              (fun q ↦ eval t (num ((4 : Fin 5).succAbove q)) / eval t (den ((4 : Fin 5).succAbove q))) :=
            funext fun q ↦ hz_t ((4 : Fin 5).succAbove q)
          rw [hc2, hc4] at hcr0
          set u2 : Fin 4 → K := fun q ↦ z ((2 : Fin 5).succAbove q)
          set v4 : Fin 4 → K := fun q ↦ z ((4 : Fin 5).succAbove q)
          set w : Fin 4 → K := update u2 3 (v4 3)
          have hvw : eval w (topB Q (m3 0) (m3 1) (m3 2)) * eval v4 (topA Q (m3 0) (m3 1) (m3 2)) =
              eval v4 (topB Q (m3 0) (m3 1) (m3 2)) * eval w (topA Q (m3 0) (m3 1) (m3 2)) := by
            refine cross_eq_of_eq_outside_killed {1, 2} (fun q hq ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl; exact hT1 _ _ _; exact hT2 _ _ _) w v4 fun q hq ↦ ?_
            fin_cases q
            · rfl
            · exact absurd (by decide) hq
            · exact absurd (by decide) hq
            · simp [w]
          have huw : eval u2 (topB Q (m3 0) (m3 1) (m3 2)) * eval w (topA Q (m3 0) (m3 1) (m3 2)) =
              eval w (topB Q (m3 0) (m3 1) (m3 2)) * eval u2 (topA Q (m3 0) (m3 1) (m3 2)) := by
            have hmul : eval v4 (topA Q (m3 0) (m3 1) (m3 2)) *
                (eval u2 (topB Q (m3 0) (m3 1) (m3 2)) * eval w (topA Q (m3 0) (m3 1) (m3 2)) -
                  eval w (topB Q (m3 0) (m3 1) (m3 2)) * eval u2 (topA Q (m3 0) (m3 1) (m3 2))) = 0 := by
              linear_combination eval w (topA Q (m3 0) (m3 1) (m3 2)) * hcr0 -
                eval u2 (topA Q (m3 0) (m3 1) (m3 2)) * hvw
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA4_t)
          have hpt := topSlotPropAt_point_of_ne hMA 3 (by
            show z ((4 : Fin 5).succAbove 3) ≠ z ((2 : Fin 5).succAbove 3)
            rw [(show (4 : Fin 5).succAbove 3 = 3 by decide), (show (2 : Fin 5).succAbove 3 = 4 by decide)]
            exact hzne) huw s
          have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
          have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
          simp only [C_t, map_sub, map_mul,
            eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
            eval_clearDen4 hAt'_deg _ _ t (fun q ↦ hden_t _),
            eval_clearDen4 hBt'_deg _ _ t (fun q ↦ hden_t _),
            eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
            hAt'_ev, hBt'_ev]
          linear_combination (∏ q : Fin 4, eval t (den ((2 : Fin 5).succAbove q))) ^ 2 * hpt
        simp only [G_u, map_mul, map_sub, eval_C, eval_X, eval_aeval_wc, mul_ne_zero_iff] at hy
        obtain ⟨⟨hdy0, hdy3⟩, _⟩ := hy
        obtain ⟨hden_a0, hf_a0⟩ := (mobius_hit_and_ne (c := c) hα ha1).1 (y 0) hdy0
        obtain ⟨hden_e0, hf_e0⟩ := (mobius_hit_and_ne (c := c) hα ha1).1 (y 3) hdy3
        set a0 := α ^ 2 * (τ - y 0) / (u - α * c * (τ - y 0))
        set e0 := α ^ 2 * (τ - y 3) / (u - α * c * (τ - y 3))
        let ty : Fin 3 → K := ![a0, a0, e0]
        have h2s : (2 : Fin 5).succAbove = ![0, 1, 3, 4] := by decide
        have hty_den (q : Fin 4) : eval ty (den ((2 : Fin 5).succAbove q)) ≠ 0 := by
          rw [h2s, hs_den]; fin_cases q
          · exact mul_ne_zero hα hden_a0
          · exact mul_ne_zero hα hden_a0
          · exact mul_ne_zero hα hden_e0
          · have : sL ty 4 = e0 := by simp [sL, ty]
            simp only [vec4_mk3_wc]
            rw [this]; exact mul_ne_zero hα hden_e0
        have h0 := congrArg (eval ty) hCt_zero
        have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
        have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
        simp only [C_t, map_sub, map_mul, map_zero,
          eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ ty hty_den,
          eval_clearDen4 hAt'_deg _ _ ty hty_den,
          eval_clearDen4 hBt'_deg _ _ ty hty_den,
          eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ ty hty_den,
          hAt'_ev, hBt'_ev] at h0
        have hty_coord : (fun q ↦ eval ty (num ((2 : Fin 5).succAbove q)) / eval ty (den ((2 : Fin 5).succAbove q))) =
            ![y 0, y 0, y 3, y 3] := by
          funext q; rw [h2s]; fin_cases q
          · simp only [vec4_mk0_wc]
            have hs0 : sL ty 0 = a0 := by simp [sL, ty]
            rw [hs_z _ _ (by rw [hs0]; exact hden_a0), hs0]; exact hf_a0
          · simp only [vec4_mk1_wc]
            have hs1 : sL ty 1 = a0 := by simp [sL, ty]
            rw [hs_z _ _ (by rw [hs1]; exact hden_a0), hs1]; exact hf_a0
          · simp only [vec4_mk2_wc]
            have hs3 : sL ty 3 = e0 := by simp [sL, ty]
            rw [hs_z _ _ (by rw [hs3]; exact hden_e0), hs3]; exact hf_e0
          · simp only [vec4_mk3_wc]
            have hs4 : sL ty 4 = e0 := by simp [sL, ty]
            rw [hs_z _ _ (by rw [hs4]; exact hden_e0), hs4]; exact hf_e0
        rw [hty_coord] at h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ q : Fin 4, eval ty (den ((2 : Fin 5).succAbove q))) ^ 2 *
            (eval ![y 0, y 0, y 3, y 3] (topB Q (m3 0) (m3 1) (m3 2)) *
              eval (update ![y 0, y 0, y 3, y 3] 3 s) (topA Q (m3 0) (m3 1) (m3 2)) -
            eval (update ![y 0, y 0, y 3, y 3] 3 s) (topB Q (m3 0) (m3 1) (m3 2)) *
              eval ![y 0, y 0, y 3, y 3] (topA Q (m3 0) (m3 1) (m3 2))) = 0 by
            linear_combination h0)).resolve_left
          (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hty_den q)))
      refine topSlotPropAt_of_dense_u 3 hGu_ne fun y hy t' ↦ ?_
      have hA_y03 : eval ![y 0, y 0, y 3, y 3] (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
        simp only [G_u, map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy
        obtain ⟨_, hA_y⟩ := hy
        have hv : (fun q : Fin 4 ↦ eval y (![X 0, X 0, X 3, X 3] q)) = ![y 0, y 0, y 3, y 3] := by
          funext q; fin_cases q <;> simp
        rwa [hv] at hA_y
      have hcr12 (v₁ v₂ : Fin 4 → K) (h0v : v₁ 0 = v₂ 0) (h3v : v₁ 3 = v₂ 3) :
          eval v₁ (topB Q (m3 0) (m3 1) (m3 2)) * eval v₂ (topA Q (m3 0) (m3 1) (m3 2)) =
            eval v₂ (topB Q (m3 0) (m3 1) (m3 2)) * eval v₁ (topA Q (m3 0) (m3 1) (m3 2)) :=
        cross_eq_of_eq_outside_killed {1, 2} (fun q hq ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl; exact hT1 _ _ _; exact hT2 _ _ _) v₁ v₂ fun q hq ↦ by
            fin_cases q <;> first | exact h0v | exact h3v | exact absurd (by decide) hq
      let A1 : MvPolynomial (Fin 1) K :=
        aeval (![C (y 0), C (y 0), C (y 3), X 0] : Fin 4 → MvPolynomial (Fin 1) K) (topA Q (m3 0) (m3 1) (m3 2))
      have hA1_ne : A1 ≠ 0 := by
        intro h0; have h1 := congrArg (eval (fun _ : Fin 1 ↦ y 3)) h0
        simp only [A1, eval_aeval_wc, map_zero] at h1
        have hv : (fun q : Fin 4 ↦ eval (fun _ : Fin 1 ↦ y 3) (![C (y 0), C (y 0), C (y 3), X 0] q)) = ![y 0, y 0, y 3, y 3] := by
          funext q; fin_cases q <;> simp
        rw [hv] at h1; exact hA_y03 h1
      let Q1 : MvPolynomial (Fin 1) K :=
        C (eval y (topB Q (m3 0) (m3 1) (m3 2))) * aeval (update (fun q ↦ C (y q)) 3 (X 0)) (topA Q (m3 0) (m3 1) (m3 2)) -
        aeval (update (fun q ↦ C (y q)) 3 (X 0)) (topB Q (m3 0) (m3 1) (m3 2)) * C (eval y (topA Q (m3 0) (m3 1) (m3 2)))
      have hQ1 : Q1 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA1_ne fun s1 hs1 ↦ ?_
        simp only [A1, eval_aeval_wc] at hs1
        have hv1 : (fun q : Fin 4 ↦ eval s1 (![C (y 0), C (y 0), C (y 3), X 0] q)) = update ![y 0, y 0, y 3, y 3] 3 (s1 0) := by
          funext q; fin_cases q <;> simp
        rw [hv1] at hs1
        have h1 := hcr12 y ![y 0, y 0, y 3, y 3] rfl rfl
        have h2 := hfac_all y hy (s1 0)
        have h3 := hcr12 (update ![y 0, y 0, y 3, y 3] 3 (s1 0)) (update y 3 (s1 0)) (by simp) (by simp)
        have hmul : eval ![y 0, y 0, y 3, y 3] (topA Q (m3 0) (m3 1) (m3 2)) *
            eval (update ![y 0, y 0, y 3, y 3] 3 (s1 0)) (topA Q (m3 0) (m3 1) (m3 2)) *
            (eval y (topB Q (m3 0) (m3 1) (m3 2)) * eval (update y 3 (s1 0)) (topA Q (m3 0) (m3 1) (m3 2)) -
             eval (update y 3 (s1 0)) (topB Q (m3 0) (m3 1) (m3 2)) * eval y (topA Q (m3 0) (m3 1) (m3 2))) = 0 := by
          linear_combination eval (update ![y 0, y 0, y 3, y 3] 3 (s1 0)) (topA Q (m3 0) (m3 1) (m3 2)) *
            eval (update y 3 (s1 0)) (topA Q (m3 0) (m3 1) (m3 2)) * h1 +
            eval y (topA Q (m3 0) (m3 1) (m3 2)) * eval (update y 3 (s1 0)) (topA Q (m3 0) (m3 1) (m3 2)) * h2 +
            eval y (topA Q (m3 0) (m3 1) (m3 2)) * eval ![y 0, y 0, y 3, y 3] (topA Q (m3 0) (m3 1) (m3 2)) * h3
        have h0' := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hA_y03 hs1)
        simp only [Q1, map_sub, map_mul, eval_C, eval_aeval_wc]
        have hupd : (fun q ↦ eval s1 (update (fun r ↦ C (y r)) 3 (X 0) q)) = update y 3 (s1 0) := by
          funext q; fin_cases q <;> simp
        rw [hupd]; exact h0'
      have h := congrArg (eval (fun _ : Fin 1 ↦ t')) hQ1
      simp only [Q1, map_sub, map_mul, eval_C, eval_aeval_wc, map_zero] at h
      have hupd : (fun q ↦ eval (fun _ : Fin 1 ↦ t') (update (fun r ↦ C (y r)) 3 (X 0) q)) = update y 3 t' := by
        funext q; fin_cases q <;> simp
      rw [hupd] at h; exact sub_eq_zero.mp h
    refine ⟨Gy, hGy_ne, diag_deriv_zero_of_rational_param h hα {1, 2, 3} (fun q hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hT1 _ _ _
        · exact hT2 _ _ _
        · exact hT3) 2 2 4
      (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (by decide) hq)
      (by decide) ηF num den hden_ne hη_ok t4 (fun q ↦ ht4_den _) ht4_A Gy hGy_ne t_of_y hty⟩
  · -- **Sub-branch 2: `A(face 4) = 0` for all regular `t` → `multiaffine_factor_of_plane0b_face4` at `κ = 0`!**
    right
    push Not at hA4_ex
    let num1 : Fin 4 → MvPolynomial (Fin 4) K := fun q ↦ C τ * (C α * (C α + C c * X q)) - C u * X q
    let den1 : Fin 4 → MvPolynomial (Fin 4) K := fun q ↦ C α * (C α + C c * X q)
    let FsA : MvPolynomial (Fin 4) K := clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) num1 den1
    let FsB : MvPolynomial (Fin 4) K := clearDen4 (topB Q (m3 0) (m3 1) (m3 2)) num1 den1
    have hdeg_cd (F : MvPolynomial (Fin 4) K) (hF : ∀ q, F.degreeOf q ≤ 1) (q : Fin 4) :
        (clearDen4 F num1 den1).degreeOf q ≤ 1 := by
      unfold clearDen4
      refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
      refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
      have hprod_le : ∀ s : Finset (Fin 4),
          (∏ r ∈ s, if μ r = 0 then den1 r else num1 r).degreeOf q ≤ if q ∈ s then 1 else 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : (if μ a = 0 then den1 a else num1 a).degreeOf q ≤ if a = q then 1 else 0 := by
            rcases eq_or_ne a q with rfl | haq
            · simp only [↓reduceIte]; split_ifs
              · refine (degreeOf_mul_le a _ _).trans ?_; rw [degreeOf_C, zero_add]
                refine (degreeOf_add_le a _ _).trans (max_le (by simp [degreeOf_C]) ?_)
                refine (degreeOf_mul_le a _ _).trans ?_; simp [degreeOf_C, degreeOf_X]
              · refine (degreeOf_sub_le a _ _).trans (max_le ?_ ?_)
                · refine (degreeOf_mul_le a _ _).trans ?_; rw [degreeOf_C, zero_add]
                  refine (degreeOf_mul_le a _ _).trans ?_; rw [degreeOf_C, zero_add]
                  refine (degreeOf_add_le a _ _).trans (max_le (by simp [degreeOf_C]) ?_)
                  refine (degreeOf_mul_le a _ _).trans ?_; simp [degreeOf_C, degreeOf_X]
                · refine (degreeOf_mul_le a _ _).trans ?_; simp [degreeOf_C, degreeOf_X]
            · simp only [haq, ↓reduceIte]; split_ifs
              · refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
                refine (degreeOf_add_le q _ _).trans (max_le (by simp [degreeOf_C]) ?_)
                refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X_of_ne (Ne.symm haq)]
              · refine (degreeOf_sub_le q _ _).trans (max_le ?_ ?_)
                · refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
                  refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
                  refine (degreeOf_add_le q _ _).trans (max_le (by simp [degreeOf_C]) ?_)
                  refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X_of_ne (Ne.symm haq)]
                · refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X_of_ne (Ne.symm haq)]
          refine (degreeOf_mul_le q _ _).trans ((Nat.add_le_add h1 ih).trans ?_)
          rcases eq_or_ne a q with rfl | haq
          · simp [ha]
          · simp [haq, Ne.symm haq]
      exact (hprod_le Finset.univ).trans (by simp)
    -- Show `FsA` vanishes at `![a, b, b - a, d]` for ALL `(a, b, d)` (via density on `∏ m, den m ≠ 0`!):
    have hFsA_van (a b d : K) (_ : 1 + (0 : K) * a ≠ 0) :
        eval ![a, b, (b - a) / (1 + 0 * a), d] FsA = 0 := by
      rw [zero_mul, add_zero, div_one]
      let P3 : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, X 1 - X 0, X 2] FsA
      have hP3 : P3 = 0 := by
        have hprod_den : (∏ m : Fin 5, den m) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_den fun t ht ↦ ?_
        simp only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ht
        have hA40 := hA4_ex t ht
        have hdt_c (m : Fin 5) : α + c * sL t m ≠ 0 := fun h0 ↦ ht m (by rw [hs_den, h0, mul_zero])
        simp only [P3, eval_aeval_wc]
        have hvec : (fun q : Fin 4 ↦ eval t (![X 0, X 1, X 1 - X 0, X 2] q)) = ![t 0, t 1, t 1 - t 0, t 2] := by
          funext q; fin_cases q <;> simp
        rw [hvec, eval_clearDen4 (topA_degreeOf_le hMA _ _ _) num1 den1 ![t 0, t 1, t 1 - t 0, t 2] (fun q ↦ by
          simp only [den1, map_mul, map_add, eval_C, eval_X]
          fin_cases q
          · exact mul_ne_zero hα (hdt_c 0)
          · exact mul_ne_zero hα (hdt_c 1)
          · exact mul_ne_zero hα (hdt_c 2)
          · exact mul_ne_zero hα (hdt_c 3))]
        have hcoord : (fun q ↦ eval ![t 0, t 1, t 1 - t 0, t 2] (num1 q) /
            eval ![t 0, t 1, t 1 - t 0, t 2] (den1 q)) =
            (fun q ↦ eval t (num ((4 : Fin 5).succAbove q)) / eval t (den ((4 : Fin 5).succAbove q))) := by
          funext q
          have hs_eq : ![t 0, t 1, t 1 - t 0, t 2] q = sL t ((4 : Fin 5).succAbove q) := by
            fin_cases q <;> rfl
          rw [hs_z t ((4 : Fin 5).succAbove q) (hdt_c _)]
          simp only [num1, den1, map_sub, map_mul, map_add, eval_C, eval_X, hs_eq]
          have hd := hdt_c ((4 : Fin 5).succAbove q)
          field_simp [hα, hd]
        rw [hcoord, hA40, mul_zero]
      have h0 := congrArg (eval ![a, b, d]) hP3
      simp only [P3, eval_aeval_wc, map_zero] at h0
      have hvec : (fun q : Fin 4 ↦ eval ![a, b, d] (![X 0, X 1, X 1 - X 0, X 2] q)) = ![a, b, b - a, d] := by
        funext q; fin_cases q <;> simp
      rwa [hvec] at h0
    -- Similarly `FsB` vanishes at `![a, b, b - a, d]` because `A(face 2) ≠ 0` (hits diagonal!) and `A(face 4) = 0`!
    have hFsB_van (a b d : K) (_ : 1 + (0 : K) * a ≠ 0) :
        eval ![a, b, (b - a) / (1 + 0 * a), d] FsB = 0 := by
      rw [zero_mul, add_zero, div_one]
      let P_A2 : MvPolynomial (Fin 3) K :=
        clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num ((2 : Fin 5).succAbove q)) (fun q ↦ den ((2 : Fin 5).succAbove q))
      have hPA2_ne : P_A2 ≠ 0 := by
        -- Evaluate at `t_of_y y0` where `eval (fun _ ↦ y0) (aeval (fun _ ↦ X 0) topA) ≠ 0`!
        have hAd1 : aeval (fun _ : Fin 4 ↦ X (0 : Fin 1)) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
          aeval_topA_ne_zero_of_diag hMA hA_w0 _ (fun _ ↦ by simp)
        obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hGy_ne hAd1)
        simp only [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy1
        have hy1_eq : (fun _ : Fin 1 ↦ y1 0) = y1 := funext fun i ↦ by fin_cases i; rfl
        rw [← hy1_eq] at hy1
        obtain ⟨hden_y1, hz_y1⟩ := hty (y1 0) hy1.1
        intro h0; have h1 := congrArg (eval (t_of_y (y1 0))) h0
        rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ _ hden_y1, map_zero] at h1
        simp_rw [hz_y1] at h1
        have hAy : eval (fun _ : Fin 4 ↦ y1 0) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
          simpa using hy1.2
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hden_y1 q) hAy h1
      let P3 : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, X 1 - X 0, X 2] FsB
      have hP3 : P3 = 0 := by
        have hprod_den : (∏ m : Fin 5, den m) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (mul_ne_zero hPA2_ne hprod_den) fun t ht ↦ ?_
        simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ht
        obtain ⟨hPA2_t, hden_t⟩ := ht
        obtain ⟨hbot_t, hreg_t, hz_t⟩ := hη_ok t hden_t
        have hA2_t : eval (fun q ↦ eval t (num ((2 : Fin 5).succAbove q)) / eval t (den ((2 : Fin 5).succAbove q)))
            (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
          intro h0; apply hPA2_t
          rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _), h0, mul_zero]
        have hA40 := hA4_ex t hden_t
        have hcr := pole_r1_cross_zero h hα (ηF t) hbot_t hreg_t 4 2
        dsimp only at hcr
        have hc4 : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
            poleDW Q m3 ((4 : Fin 5).succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
              (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
                m3 0, m3 1, m3 2] ((4 : Fin 5).succAbove q) (ηF t)))) =
            (fun q ↦ eval t (num ((4 : Fin 5).succAbove q)) / eval t (den ((4 : Fin 5).succAbove q))) :=
          funext fun q ↦ hz_t ((4 : Fin 5).succAbove q)
        have hc2 : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
            poleDW Q m3 ((2 : Fin 5).succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
              (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
                m3 0, m3 1, m3 2] ((2 : Fin 5).succAbove q) (ηF t)))) =
            (fun q ↦ eval t (num ((2 : Fin 5).succAbove q)) / eval t (den ((2 : Fin 5).succAbove q))) :=
          funext fun q ↦ hz_t ((2 : Fin 5).succAbove q)
        rw [hc4, hc2, hA40, mul_zero] at hcr
        have hB40 : eval (fun q ↦ eval t (num ((4 : Fin 5).succAbove q)) / eval t (den ((4 : Fin 5).succAbove q)))
            (topB Q (m3 0) (m3 1) (m3 2)) = 0 := (mul_eq_zero.mp hcr).resolve_right hA2_t
        have hdt_c (m : Fin 5) : α + c * sL t m ≠ 0 := fun h0 ↦ hden_t m (by rw [hs_den, h0, mul_zero])
        simp only [P3, eval_aeval_wc]
        have hvec : (fun q : Fin 4 ↦ eval t (![X 0, X 1, X 1 - X 0, X 2] q)) = ![t 0, t 1, t 1 - t 0, t 2] := by
          funext q; fin_cases q <;> simp
        rw [hvec, eval_clearDen4 (topB_degreeOf_le hMA _ _ _) num1 den1 ![t 0, t 1, t 1 - t 0, t 2] (fun q ↦ by
          simp only [den1, map_mul, map_add, eval_C, eval_X]
          fin_cases q
          · exact mul_ne_zero hα (hdt_c 0)
          · exact mul_ne_zero hα (hdt_c 1)
          · exact mul_ne_zero hα (hdt_c 2)
          · exact mul_ne_zero hα (hdt_c 3))]
        have hcoord : (fun q ↦ eval ![t 0, t 1, t 1 - t 0, t 2] (num1 q) /
            eval ![t 0, t 1, t 1 - t 0, t 2] (den1 q)) =
            (fun q ↦ eval t (num ((4 : Fin 5).succAbove q)) / eval t (den ((4 : Fin 5).succAbove q))) := by
          funext q
          have hs_eq : ![t 0, t 1, t 1 - t 0, t 2] q = sL t ((4 : Fin 5).succAbove q) := by
            fin_cases q <;> rfl
          rw [hs_z t ((4 : Fin 5).succAbove q) (hdt_c _)]
          simp only [num1, den1, map_sub, map_mul, map_add, eval_C, eval_X, hs_eq]
          have hd := hdt_c ((4 : Fin 5).succAbove q)
          field_simp [hα, hd]
        rw [hcoord, hB40, mul_zero]
      have h0 := congrArg (eval ![a, b, d]) hP3
      simp only [P3, eval_aeval_wc, map_zero] at h0
      have hvec : (fun q : Fin 4 ↦ eval ![a, b, d] (![X 0, X 1, X 1 - X 0, X 2] q)) = ![a, b, b - a, d] := by
        funext q; fin_cases q <;> simp
      rwa [hvec] at h0
    obtain ⟨PA, hPA⟩ := multiaffine_factor_of_plane0b_face4 (hdeg_cd _ (topA_degreeOf_le hMA _ _ _)) 0 hFsA_van
    obtain ⟨PB, hPB⟩ := multiaffine_factor_of_plane0b_face4 (hdeg_cd _ (topB_degreeOf_le hMA _ _ _)) 0 hFsB_van
    -- Extract `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0` directly from `hPA, hPB`!
    have hT0 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0 := by
      let G4 : MvPolynomial (Fin 4) K := ∏ q : Fin 4, (C u - C (α * c) * (C τ - X q))
      have hG4_ne : G4 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ h0 ↦ by
        have := congrArg (eval (fun _ ↦ τ)) h0; simp [ha1] at this
      refine topSlotPropAt_of_dense_u 0 hG4_ne fun y hy t' ↦ ?_
      -- Actually `t'` needs `u - α c (τ - t') ≠ 0`; so prove it as a 1-var polynomial in `t'`!
      let P1 : MvPolynomial (Fin 1) K :=
        C (eval y (topB Q (m3 0) (m3 1) (m3 2))) * aeval (update (fun q ↦ C (y q)) 0 (X 0)) (topA Q (m3 0) (m3 1) (m3 2)) -
        aeval (update (fun q ↦ C (y q)) 0 (X 0)) (topB Q (m3 0) (m3 1) (m3 2)) * C (eval y (topA Q (m3 0) (m3 1) (m3 2)))
      have hP1 : P1 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGy_ne fun t1 ht1 ↦ ?_
        have ht1_eq : (fun _ : Fin 1 ↦ t1 0) = t1 := funext fun i ↦ by fin_cases i; rfl
        rw [← ht1_eq] at ht1
        have hdt1 : u - α * c * (τ - t1 0) ≠ 0 := by simpa [Gy] using ht1
        simp only [G4, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
          map_sub, map_mul, eval_C, eval_X] at hy
        let sy : Fin 4 → K := fun q ↦ α ^ 2 * (τ - y q) / (u - α * c * (τ - y q))
        let s' : Fin 4 → K := update sy 0 (α ^ 2 * (τ - t1 0) / (u - α * c * (τ - t1 0)))
        have hsy_ok (q : Fin 4) := (mobius_hit_and_ne (c := c) hα ha1).1 (y q) (hy q)
        have hs'_ok (q : Fin 4) : α + c * s' q ≠ 0 ∧
            τ - u * s' q / (α * (α + c * s' q)) = update y 0 (t1 0) q := by
          by_cases hq : q = 0
          · subst hq; simpa [s'] using (mobius_hit_and_ne (c := c) hα ha1).1 (t1 0) hdt1
          · simpa [s', update_of_ne hq] using hsy_ok q
        have hcd_eq (F : MvPolynomial (Fin 4) K) (hF : ∀ q, F.degreeOf q ≤ 1) (sv : Fin 4 → K)
            (yv : Fin 4 → K) (hok : ∀ q, α + c * sv q ≠ 0 ∧ τ - u * sv q / (α * (α + c * sv q)) = yv q) :
            eval sv (clearDen4 F num1 den1) = (∏ q : Fin 4, α * (α + c * sv q)) * eval yv F := by
          rw [eval_clearDen4 hF num1 den1 sv (fun q ↦ by
            simp only [den1, map_mul, map_add, eval_C, eval_X]; exact mul_ne_zero hα (hok q).1)]
          congr 1
          · refine Finset.prod_congr rfl fun q _ ↦ by simp [den1]
          · congr 2; funext q; rw [← (hok q).2]
            simp only [num1, den1, map_sub, map_mul, map_add, eval_C, eval_X]; field_simp [hα, (hok q).1]
        have h1A := hcd_eq (topA Q (m3 0) (m3 1) (m3 2)) (topA_degreeOf_le hMA _ _ _) sy y hsy_ok
        have h1B := hcd_eq (topB Q (m3 0) (m3 1) (m3 2)) (topB_degreeOf_le hMA _ _ _) sy y hsy_ok
        have h2A := hcd_eq (topA Q (m3 0) (m3 1) (m3 2)) (topA_degreeOf_le hMA _ _ _) s' (update y 0 (t1 0)) hs'_ok
        have h2B := hcd_eq (topB Q (m3 0) (m3 1) (m3 2)) (topB_degreeOf_le hMA _ _ _) s' (update y 0 (t1 0)) hs'_ok
        have hcross_s : eval sy FsB * eval s' FsA = eval s' FsB * eval sy FsA := by
          rw [hPB sy, hPA s', hPB s', hPA sy, show s' 3 = sy 3 by simp [s']]; ring
        have hprod0 : (∏ q : Fin 4, α * (α + c * sy q)) * (∏ q : Fin 4, α * (α + c * s' q)) *
            (eval y (topB Q (m3 0) (m3 1) (m3 2)) * eval (update y 0 (t1 0)) (topA Q (m3 0) (m3 1) (m3 2)) -
             eval (update y 0 (t1 0)) (topB Q (m3 0) (m3 1) (m3 2)) * eval y (topA Q (m3 0) (m3 1) (m3 2))) = 0 := by
          dsimp only [FsA, FsB] at hcross_s; rw [h1A, h1B, h2A, h2B] at hcross_s; linear_combination hcross_s
        have h0' := (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun q _ ↦ mul_ne_zero hα (hsy_ok q).1)
          (Finset.prod_ne_zero_iff.mpr fun q _ ↦ mul_ne_zero hα (hs'_ok q).1))
        simp only [P1, map_sub, map_mul, eval_C, eval_aeval_wc]
        have hupd : (fun q ↦ eval t1 (update (fun r ↦ C (y r)) 0 (X 0) q)) = update y 0 (t1 0) := by
          funext q; by_cases hq : q = 0
          · subst hq; simp
          · simp [update_of_ne hq]
        rw [hupd]; exact h0'
      have h := congrArg (eval (fun _ : Fin 1 ↦ t')) hP1
      simp only [P1, map_sub, map_mul, eval_C, eval_aeval_wc, map_zero] at h
      have hupd : (fun q ↦ eval (fun _ : Fin 1 ↦ t') (update (fun r ↦ C (y r)) 0 (X 0) q)) = update y 0 t' := by
        funext q; by_cases hq : q = 0
        · subst hq; simp
        · simp [update_of_ne hq]
      rw [hupd] at h; exact sub_eq_zero.mp h
    -- Also find `t0 : Fin 3 → K` regular with `A(face 0) ≠ 0`!
    have hPA_ne : PA ≠ 0 := by
      intro h0
      have hFsA0 : FsA = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 4) K) ≠ 0) ?_
        intro v _; rw [hPA v, h0, map_zero, mul_zero]
      -- Contradicts `hA_w0` via `mobius_hit_and_ne`!
      have hAd1 : aeval (fun _ : Fin 4 ↦ X (0 : Fin 1)) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
        aeval_topA_ne_zero_of_diag hMA hA_w0 _ (fun _ ↦ by simp)
      obtain ⟨w1, hw1_den, _, hw1_A⟩ := (mobius_hit_and_ne (τ := τ) (c := c) hα ha1).2 _ 1 hAd1 one_ne_zero
      have h1 := congrArg (eval (fun _ : Fin 4 ↦ w1)) hFsA0
      rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) num1 den1 (fun _ ↦ w1) (fun q ↦ by
        simp only [den1, map_mul, map_add, eval_C, eval_X]; exact mul_ne_zero hα hw1_den), map_zero] at h1
      have hcoord : (fun q ↦ eval (fun _ : Fin 4 ↦ w1) (num1 q) / eval (fun _ : Fin 4 ↦ w1) (den1 q)) =
          (fun _ ↦ τ - u * w1 / (α * (α + c * w1))) := by
        funext q; simp only [num1, den1, map_sub, map_mul, map_add, eval_C, eval_X]; field_simp [hα, hw1_den]
      rw [hcoord] at h1
      have hprod_ne : (∏ q : Fin 4, eval (fun _ : Fin 4 ↦ w1) (den1 q)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ ↦ by simp only [den1, map_mul, map_add, eval_C, eval_X]; exact mul_ne_zero hα hw1_den
      have hA0 := (mul_eq_zero.mp h1).resolve_left hprod_ne
      apply hw1_A; rw [eval_aeval_wc]; simp only [eval_X]; exact hA0
    -- On `face 0`, `sL t ∘ 0.succAbove = ![t 1, t 1 - t 0, t 2, t 0 - t 1 + t 2]`, so
    -- `FsA(sL t ∘ 0.succAbove) = (t 2 + t 0) * PA(t 0 - t 1 + t 2)` — NONZERO as a poly in `Fin 3`!
    let Q_f0 : MvPolynomial (Fin 3) K :=
      (X 2 + X 0) * aeval (fun _ : Fin 1 ↦ X 0 - X 1 + X 2) PA
    have hQf0_ne : Q_f0 ≠ 0 := by
      have hlin_ne : (X (2 : Fin 3) + X 0 : MvPolynomial (Fin 3) K) ≠ 0 := by
        intro h0; have := congrArg (eval ![1, 0, 0]) h0; simp at this
      have hPA3_ne : aeval (fun _ : Fin 1 ↦ (X (0 : Fin 3) - X 1 + X 2 : MvPolynomial (Fin 3) K)) PA ≠ 0 := by
        obtain ⟨s1, hs1⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPA_ne
        intro h0; have := congrArg (eval ![s1 0, 0, 0]) h0
        simp only [eval_aeval_wc, map_add, map_sub, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero, add_zero, map_zero] at this
        have hs1_eq : (fun _ : Fin 1 ↦ s1 0) = s1 := funext fun i ↦ by fin_cases i; rfl
        rw [hs1_eq] at this; exact hs1 this
      exact mul_ne_zero hlin_ne hPA3_ne
    have hprod_den0 : (∏ m : Fin 5, den m) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m
    obtain ⟨t0, ht0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hQf0_ne hprod_den0)
    rw [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at ht0
    obtain ⟨hQ0_t0, ht0_den'⟩ := ht0
    have ht0_den (m : Fin 5) : eval t0 (den m) ≠ 0 := ht0_den' m (Finset.mem_univ m)
    have ht0_A : eval (fun q ↦ eval t0 (num ((0 : Fin 5).succAbove q)) / eval t0 (den ((0 : Fin 5).succAbove q)))
        (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
      have hdt0 (m : Fin 5) : α + c * sL t0 m ≠ 0 := fun h0 ↦ ht0_den m (by rw [hs_den, h0, mul_zero])
      have hev := eval_clearDen4 (topA_degreeOf_le hMA (m3 0) (m3 1) (m3 2)) num1 den1
        (fun q ↦ sL t0 ((0 : Fin 5).succAbove q)) (fun q ↦ by
          simp only [den1, map_mul, map_add, eval_C, eval_X]; exact mul_ne_zero hα (hdt0 _))
      have hcoord : (fun q ↦ eval (fun r ↦ sL t0 ((0 : Fin 5).succAbove r)) (num1 q) /
          eval (fun r ↦ sL t0 ((0 : Fin 5).succAbove r)) (den1 q)) =
          (fun q ↦ eval t0 (num ((0 : Fin 5).succAbove q)) / eval t0 (den ((0 : Fin 5).succAbove q))) := by
        funext q; rw [hs_z t0 _ (hdt0 _)]
        simp only [num1, den1, map_sub, map_mul, map_add, eval_C, eval_X]; field_simp [hα, hdt0 _]
      rw [hcoord] at hev
      intro h0; rw [h0, mul_zero] at hev
      have hval := hPA (fun q ↦ sL t0 ((0 : Fin 5).succAbove q))
      change eval (fun q ↦ sL t0 ((0 : Fin 5).succAbove q)) FsA = 0 at hev
      rw [hev] at hval
      apply hQ0_t0
      simp only [Q_f0, map_mul, map_add, eval_X, eval_aeval_wc, map_sub]
      have hsimp : ((1 + 0 * sL t0 ((0 : Fin 5).succAbove 0)) * sL t0 ((0 : Fin 5).succAbove 2) -
          (sL t0 ((0 : Fin 5).succAbove 1) - sL t0 ((0 : Fin 5).succAbove 0))) = t0 2 + t0 0 := by
        have h0a : (0 : Fin 5).succAbove 0 = 1 := by decide
        have h1a : (0 : Fin 5).succAbove 1 = 2 := by decide
        have h2a : (0 : Fin 5).succAbove 2 = 3 := by decide
        rw [h0a, h1a, h2a]; simp [sL]
      have h3a : sL t0 ((0 : Fin 5).succAbove 3) = t0 0 - t0 1 + t0 2 := by
        rw [(show (0 : Fin 5).succAbove 3 = 4 by decide)]; rfl
      rw [hsimp, h3a] at hval; exact hval.symm
    refine ⟨Gy, hGy_ne, diag_deriv_zero_of_rational_param h hα {0, 1, 2} (fun q hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hT0
        · exact hT1 _ _ _
        · exact hT2 _ _ _) 1 2 0
      (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (by decide) hq)
      (by decide) ηF num den hden_ne hη_ok t0 (fun q ↦ ht0_den _) ht0_A Gy hGy_ne t_of_y hty⟩

/-- **Complete Closure of `Plane 0` (BOTH `α + β ≠ 0` and `α + β = 0`!):**
under `PoleR1Data Q` and `IsPlane0 Q`, derives `False`! -/
private theorem false_of_plane0_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (hKill0 : (∀ p q r : K, TopSlotPropAt Q p q r 0) → False) (hp0 : IsPlane0 Q) : False := by
  have hT1 : ∀ p q r : K, TopSlotPropAt Q p q r 1 :=
    topSlotPropAt_one_of_stars_ne h (Or.inl hp0.2.2.1) (Or.inr (Or.inl hp0.2.2.1))
  have hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2 :=
    topSlotPropAt_two_of_stars_ne h
      (Or.inr (Or.inl (by rw [hp0.2.2.2.2.1]; exact neg_ne_zero.mpr hp0.2.2.1)))
      (Or.inl hp0.2.2.2.1)
  by_cases hsum_ne : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 ≠ 0
  · exact false_of_plane0a h hp0 hT2 hsum_ne
  · push Not at hsum_ne
    have hsum0 : w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0 := hsum_ne
    -- **Subcase `Plane 0b` (`w2MidPolyQ Q 1 + w2MidPolyQ Q 3 = 0`):**
    -- Define the 5 polynomial conditions for `C` constant on `{0, 1, 2}` vs `{2, 3, 4}`!
    have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
    have hMA := hCQ.multiAffine
    obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
    set Hw0 : MvPolynomial (Fin 3) K :=
      aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
    have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
      simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
    -- Build the 3-variable polynomials `C_v(m3) = α * eval (poleZ x) (pderiv v (pderiv top4V Q))`!
    -- Even cleaner: `poleZ` is rational in `m3` (`x₀* = -γ/α, τ = -β/α`), so clear denominators by `α^4`
    -- (or `MvPolynomial.aeval` on `Fin 3`): since `pderiv v (pderiv top4V Q)` has `degreeOf ≤ 1` in each var
    -- and only depends on `bot4V` (`-γ/α`), wt1 (`m3 0`), wt2 (`m3 1`), wt3 (`m3 2`), wt4 (`-β/α` — already killed by `pderiv top4V`!),
    -- ONLY `bot4V` has a denominator `α`! So `α * eval (poleZ x) (pderiv v (pderiv top4V Q))` IS A POLYNOMIAL IN `m3 : Fin 3 → K`!!
    let cPoly (v : Vertex 4) : MvPolynomial (Fin 3) K :=
      let prof1 : Vertex 4 → MvPolynomial (Fin 3) K := fun w ↦
        if Cube.weight w = 0 then 0
        else if Cube.weight w = 1 then X 0
        else if Cube.weight w = 2 then X 1
        else if Cube.weight w = 3 then X 2
        else 0
      allDegAlpha Q * aeval prof1 (pderiv v (pderiv top4V Q)) -
        allDegGamma Q * aeval prof1 (pderiv bot4V (pderiv v (pderiv top4V Q)))
    have hcPoly_ev (v : Vertex 4) (m3 : Fin 3 → K) (hα : eval m3 (allDegAlpha Q) ≠ 0) :
        eval m3 (cPoly v) = eval m3 (allDegAlpha Q) *
          eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
            (pderiv v (pderiv top4V Q)) := by
      set x₀ := -eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)
      have hdeg := (pderiv_degreeOf_le_bt v bot4V (pderiv top4V Q)).trans
        ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
      have hlin := eval_update_of_degreeOf_le_one hdeg (poleZ ![0, m3 0, m3 1, m3 2]) x₀
      have hupd : update (poleZ ![0, m3 0, m3 1, m3 2]) bot4V x₀ = poleZ ![x₀, m3 0, m3 1, m3 2] := by
        funext w; by_cases hw : w = bot4V
        · subst hw; simp [poleZ, weightFin5_bot4V]
        · rw [update_of_ne hw]; unfold poleZ
          have h0 : weightFin5 w ≠ 0 := fun h0 ↦ hw (eq_bot4V_of_wt0_wc w (by rw [← wt5_eq_wc, h0]; rfl))
          generalize weightFin5 w = k at h0
          fin_cases k <;> first | exact absurd rfl h0 | rfl
      have hupd0 : update (poleZ ![0, m3 0, m3 1, m3 2]) bot4V 0 = poleZ ![0, m3 0, m3 1, m3 2] := by
        funext w; by_cases hw : w = bot4V
        · subst hw; simp [poleZ, weightFin5_bot4V]
        · rw [update_of_ne hw]
      rw [hupd, hupd0] at hlin
      simp only [cPoly, map_sub, map_mul, eval_aeval_wc]
      have hpf : (fun w : Vertex 4 ↦ eval m3 (if Cube.weight w = 0 then (0 : MvPolynomial (Fin 3) K)
          else if Cube.weight w = 1 then X 0 else if Cube.weight w = 2 then X 1
          else if Cube.weight w = 3 then X 2 else 0)) = poleZ ![0, m3 0, m3 1, m3 2] := by
        funext w; unfold poleZ
        have h5 := wt5_eq_wc w
        generalize weightFin5 w = k at h5
        fin_cases k <;> simp [← h5]
      rw [hpf, hlin]; dsimp only [x₀]; field_simp [hα]; ring
    -- Define the 5 `{0,1,2}` polynomials and 5 `{2,3,4}` polynomials:
    let pA1 := cPoly (singV 0)
    let pA2 := cPoly (singV 1)
    let pA3 := cPoly (w2V 5)
    let pA4 := cPoly (w2V 1) + cPoly (w2V 2)
    let pA5 := cPoly (w2V 3) + cPoly (w2V 4)
    let pB1 := cPoly (singV 3)
    let pB2 := cPoly (singV 2)
    let pB3 := cPoly (w2V 0)
    let pB4 := cPoly (w2V 1) + cPoly (w2V 3)
    let pB5 := cPoly (w2V 2) + cPoly (w2V 4)
    -- Helper: if ANY `pA ∈ {pA1..pA5}` is nonzero, we get `∀ p q r, TopSlotPropAt Q p q r 3`!
    have hkill0_of_B (hB_ne : pB1 ≠ 0 ∨ pB2 ≠ 0 ∨ pB3 ≠ 0 ∨ pB4 ≠ 0 ∨ pB5 ≠ 0) :
        ∀ p q r : K, TopSlotPropAt Q p q r 0 := by
      have hmk (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
          (hpt : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 (w2MidPolyQ Q 1) ≠ 0 →
            eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0 → eval m3 P ≠ 0 →
            TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0) : ∀ p q r : K, TopSlotPropAt Q p q r 0 :=
        topSlotPropAt_all_of_dense_triple 0
          (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp0.2.2.1) hw0_poly) hP) fun m3 hm3 ↦ by
            simp only [map_mul, mul_ne_zero_iff] at hm3
            exact hpt m3 hm3.1.1.1 hm3.1.1.2 (by rw [← hHw0_ev]; exact hm3.1.2) hm3.2
      rcases hB_ne with hne | hne | hne | hne | hne
      · refine hmk pB1 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        refine (plane0b_topSlot0_and_face0_of_ker_234 h hp0 hsum0 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.1)
          ⟨3, 4, by decide, by decide, by
            rw [hw.2.2.2.1, hw.2.2.2.2.1]; intro h0; apply hp; rw [hcPoly_ev _ m3 hα, h0, mul_zero]⟩).1
        apply e5W_bot_of_wt_pos; decide
      · refine hmk pB2 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        refine (plane0b_topSlot0_and_face0_of_ker_234 h hp0 hsum0 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.1)
          ⟨2, 3, by decide, by decide, by
            rw [hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1]; intro h0; apply hp; rw [hcPoly_ev _ m3 hα, h0, mul_zero]⟩).1
        apply e5W_bot_of_wt_pos; decide
      · refine hmk pB3 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        refine (plane0b_topSlot0_and_face0_of_ker_234 h hp0 hsum0 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.2.1)
          ⟨2, 3, by decide, by decide, by
            rw [hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1]; intro h0; apply hp; rw [hcPoly_ev _ m3 hα, h0, mul_zero]⟩).1
        apply e5W_bot_of_wt_pos; decide
      · refine hmk pB4 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        refine (plane0b_topSlot0_and_face0_of_ker_234 h hp0 hsum0 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.2.2.1)
          ⟨2, 4, by decide, by decide, by
            rw [hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1]; intro h0; apply hp
            simp only [pB4, map_add, hcPoly_ev _ m3 hα, ← mul_add, h0, mul_zero]⟩).1
        refine add_eq_zero_wc (add_eq_zero_wc ?_ ?_) ?_ <;> (apply e5W_bot_of_wt_pos; decide)
      · refine hmk pB5 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        refine (plane0b_topSlot0_and_face0_of_ker_234 h hp0 hsum0 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.2.2.2)
          ⟨2, 3, by decide, by decide, by
            rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; intro h0; apply hp
            simp only [pB5, map_add, hcPoly_ev _ m3 hα, ← mul_add, ← h0, mul_zero]⟩).1
        refine add_eq_zero_wc ?_ ?_ <;> (apply e5W_bot_of_wt_pos; decide)
    -- Helper: close `const on {0,1,2}` ∧ `non-const on {2,3,4}` (via `plane0b_diag_kill_of_ker_234_0134`!)
    have hclose_constA_nonconstB (hA0 : pA1 = 0 ∧ pA2 = 0 ∧ pA3 = 0 ∧ pA4 = 0 ∧ pA5 = 0)
        (hB_ne : pB1 ≠ 0 ∨ pB2 ≠ 0 ∨ pB3 ≠ 0 ∨ pB5 ≠ 0) : False := by
      apply hp0.2.2.1
      have hrun (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
          (hpt : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 (w2MidPolyQ Q 1) ≠ 0 →
            eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0 → eval m3 P ≠ 0 →
            ∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
              let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
              eval Y (pderiv top4V Q) * eval Y (pderiv (w2V 1) (killVarBT top4V Q)) -
                eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V 1) (pderiv top4V Q)) = 0) :
          w2MidPolyQ Q 1 = 0 :=
        w2MidPolyQ_eq_zero_of_dense_diag_deriv h 1
          (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp0.2.2.1) hw0_poly) hP) fun m3 hm3 ↦ by
            simp only [map_mul, mul_ne_zero_iff] at hm3
            exact hpt m3 hm3.1.1.1 hm3.1.1.2 (by rw [← hHw0_ev]; exact hm3.1.2) hm3.2
      rcases hB_ne with hne | hne | hne | hne
      · refine hrun pB1 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        have hc13 : eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
            (pderiv (singV 3) (pderiv top4V Q)) ≠ 0 := fun h0 ↦ hp (by rw [hcPoly_ev _ m3 hα, h0, mul_zero])
        refine plane0b_diag_kill_of_ker_234_0134 h hp0 hsum0 hT1 hT2 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.1)
          ⟨3, 4, by decide, by decide, by rw [hw.2.2.2.1, hw.2.2.2.2.1]; exact hc13⟩
          ⟨0, 4, by decide, by decide, by rw [hw.2.2.1, hw.2.2.2.2.1]; exact hc13⟩
        apply e5W_bot_of_wt_pos; decide
      · refine hrun pB2 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        have hc12 : eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
            (pderiv (singV 2) (pderiv top4V Q)) ≠ 0 := fun h0 ↦ hp (by rw [hcPoly_ev _ m3 hα, h0, mul_zero])
        refine plane0b_diag_kill_of_ker_234_0134 h hp0 hsum0 hT1 hT2 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.1)
          ⟨2, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1]; exact hc12⟩
          ⟨0, 3, by decide, by decide, by rw [hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1]; exact hc12⟩
        apply e5W_bot_of_wt_pos; decide
      · refine hrun pB3 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        have hc20 : eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
            (pderiv (w2V 0) (pderiv top4V Q)) ≠ 0 := fun h0 ↦ hp (by rw [hcPoly_ev _ m3 hα, h0, mul_zero])
        refine plane0b_diag_kill_of_ker_234_0134 h hp0 hsum0 hT1 hT2 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.2.1)
          ⟨2, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1]; exact hc20⟩
          ⟨0, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1]; exact hc20⟩
        apply e5W_bot_of_wt_pos; decide
      · refine hrun pB5 hne fun m3 hα ha1 hAw0 hp ↦ ?_
        have hw := plane0b_ker_witnesses hp0 hsum0 m3 ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        have hc25 : eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
            (pderiv (w2V 5) (pderiv top4V Q)) = 0 := by
          have h0 := congrArg (eval m3) hA0.2.2.1
          rw [hcPoly_ev _ m3 hα, map_zero] at h0; exact (mul_eq_zero.mp h0).resolve_left hα
        have hsum24 : eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
            (pderiv (w2V 2) (pderiv top4V Q)) +
            eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
            (pderiv (w2V 4) (pderiv top4V Q)) ≠ 0 := fun h0 ↦ hp (by
          simp only [pB5, map_add, hcPoly_ev _ m3 hα, ← mul_add, h0, mul_zero])
        refine plane0b_diag_kill_of_ker_234_0134 h hp0 hsum0 hT1 hT2 hα ha1 hAw0 _
          ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.2.2.2)
          ⟨2, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsum24.symm⟩
          ⟨0, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc25]; exact hsum24.symm⟩
        refine add_eq_zero_wc ?_ ?_ <;> (apply e5W_bot_of_wt_pos; decide)
    -- Now split on `(pA1..pA5)` vs `(pB1..pB5)`!
    by_cases hA_ne : pA1 ≠ 0 ∨ pA2 ≠ 0 ∨ pA3 ≠ 0 ∨ pA4 ≠ 0 ∨ pA5 ≠ 0
    · by_cases hB_ne : pB1 ≠ 0 ∨ pB2 ≠ 0 ∨ pB3 ≠ 0 ∨ pB4 ≠ 0 ∨ pB5 ≠ 0
      · -- **Case (A): BOTH non-const → `TopSlotPropAt Q 0` → `hKill0` → `False`!**
        exact hKill0 (hkill0_of_B hB_ne)
      · -- **Case (C): non-const on `{0, 1, 2}` ∧ const on `{2, 3, 4}` → apply `revDirPoly` (swaps `{0,1,2} ↔ {2,3,4}`)!**
        push Not at hB_ne
        -- Under `revDirPoly`: `cPoly (revDirPoly Q) v = cPoly Q (revVertex v)`!
        -- So `pA` for `revDirPoly Q` = `pB` for `Q` (all 0!) and `pB` for `revDirPoly Q` = `pA` for `Q` (not all 0)!
        --Wait: `revVertex` maps `singV 0 ↔ singV 3`, `singV 1 ↔ singV 2`, `w2V 5 ↔ w2V 0`, `w2V 1 ↔ w2V 4`, `w2V 2 ↔ w2V 2`, `w2V 3 ↔ w2V 3`!
        -- Check `pB_rev`:
        -- `singV 3` -> `singV 0` (`pA1`); `singV 2` -> `singV 1` (`pA2`); `w2V 0` -> `w2V 5` (`pA3`);
        -- `w2V 2 + w2V 4` -> `w2V 2 + w2V 1` (`pA4`)!
        -- And if `pA1=pA2=pA3=pA4=0` and `pA5 = c2_3 + c2_4 ≠ 0`, check `hB_ne`: `pB4 = c2_1 + c2_3 = 0, pB5 = c2_2 + c2_4 = 0`,
        -- while `pA4 = c2_1 + c2_2 = 0` → `c2_3 + c2_4 = -(c2_1 + c2_2) = 0` (`pA5 = 0` automatically!!)!
        -- So `pA1 ≠ 0 ∨ pA2 ≠ 0 ∨ pA3 ≠ 0 ∨ pA4 ≠ 0` MUST hold!!
        have hA14 : pA1 ≠ 0 ∨ pA2 ≠ 0 ∨ pA3 ≠ 0 ∨ pA4 ≠ 0 := by
          rcases hA_ne with h1 | h2 | h3 | h4 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
          · by_contra hno; push Not at hno
            apply h5
            have : pA5 = pB4 + pB5 - pA4 := by dsimp only [pA5, pB4, pB5, pA4]; ring
            rw [this, hB_ne.2.2.2.1, hB_ne.2.2.2.2, hno.2.2.2]; ring
        -- Transport directly to `Q' := revDirPoly Q` and run `plane0b_diag_kill_of_ker_234_0134` on `Q'`!
        set Q' := revDirPoly Q
        have h' : PoleR1Data Q' := poleR1Data_revDirPoly h
        have hp0' : IsPlane0 Q' := by
          have h1 : w2MidPolyQ Q' 1 = w2MidPolyQ Q 1 := by
            rw [w2MidPolyQ_revDirPoly h]; change w2MidPolyQ Q 4 = w2MidPolyQ Q 1
            rw [hp0.2.2.2.2.2]; linear_combination -hsum_ne
          have h2 : w2MidPolyQ Q' 2 = -w2MidPolyQ Q 1 := by
            rw [w2MidPolyQ_revDirPoly h]; exact hp0.2.2.2.2.1
          have h3 : w2MidPolyQ Q' 3 = -w2MidPolyQ Q 1 := by
            rw [w2MidPolyQ_revDirPoly h]; change w2MidPolyQ Q 3 = -w2MidPolyQ Q 1; linear_combination hsum_ne
          have h4 : w2MidPolyQ Q' 4 = w2MidPolyQ Q 1 := by
            rw [w2MidPolyQ_revDirPoly h]; rfl
          refine ⟨by rw [w2MidPolyQ_revDirPoly h]; exact hp0.2.1,
            by rw [w2MidPolyQ_revDirPoly h]; exact hp0.1,
            by rw [h1]; exact hp0.2.2.1,
            by rw [h3]; exact neg_ne_zero.mpr hp0.2.2.1,
            by rw [h1, h2], by rw [h3, h4, neg_neg]⟩
        have hsum0' : w2MidPolyQ Q' 1 + w2MidPolyQ Q' 3 = 0 := by
          rw [w2MidPolyQ_revDirPoly h, w2MidPolyQ_revDirPoly h]
          change w2MidPolyQ Q 4 + w2MidPolyQ Q 3 = 0; rw [hp0.2.2.2.2.2]; ring
        have hT1' : ∀ p q r : K, TopSlotPropAt Q' p q r 1 :=
          topSlotPropAt_one_of_stars_ne h' (Or.inl hp0'.2.2.1) (Or.inr (Or.inl hp0'.2.2.1))
        have hT2' : ∀ p q r : K, TopSlotPropAt Q' p q r 2 :=
          topSlotPropAt_two_of_stars_ne h'
            (Or.inr (Or.inl (by rw [hp0'.2.2.2.2.1]; exact neg_ne_zero.mpr hp0'.2.2.1)))
            (Or.inl hp0'.2.2.2.1)
        -- Relation between `poleZ` derivatives of `Q'` and `Q`:
        have hrev_c (v : Vertex 4) (x : Fin 4 → K) :
            eval (poleZ x) (pderiv v (pderiv top4V Q')) =
              eval (poleZ x) (pderiv (revVertex v) (pderiv top4V Q)) := by
          have htop_rev : revVertex top4V = top4V := by decide
          have hp1 : pderiv top4V Q' = revDirPoly (pderiv top4V Q) := by
            dsimp only [Q']; rw [pderiv_revDirPoly_wc, htop_rev]
          have hp2 : pderiv v (pderiv top4V Q') = revDirPoly (pderiv (revVertex v) (pderiv top4V Q)) := by
            rw [hp1, pderiv_revDirPoly_wc]
          rw [hp2, eval_revDirPoly_wc]
          congr 2; funext u; dsimp only [Function.comp_apply, poleZ]
          have h5 : weightFin5 (revVertex u) = weightFin5 u := by ext; simp [wt5_eq_wc, wt_revVertex_wc]
          rw [h5]
        obtain ⟨w0', hw0'_poly⟩ := exists_w0_allDegA_poly h'.hα
        set Hw0' : MvPolynomial (Fin 3) K :=
          aeval (![X 0, X 1, X 2, C w0'] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q')
        have hHw0'_ev (m3 : Fin 3 → K) : eval m3 Hw0' = eval ![m3 0, m3 1, m3 2, w0'] (allDegA Q') := by
          simp only [Hw0', eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
        have hα_eq : allDegAlpha Q' = allDegAlpha Q := allDegAlpha_revDirPoly Q
        apply hp0'.2.2.1
        have hγ' (m3 : Fin 3 → K) : eval m3 (allDegGamma Q') = eval m3 (allDegGamma Q) := by
          have hA0 := eval_allDegA_eq Q' ![0, m3 0, m3 1, m3 2]
          have hA1 := eval_allDegA_eq Q ![0, m3 0, m3 1, m3 2]
          have hmid : midTriple ![0, m3 0, m3 1, m3 2] = m3 := by funext i; fin_cases i <;> rfl
          rw [hmid] at hA0 hA1; simp only [Matrix.cons_val_zero, mul_zero, zero_add] at hA0 hA1
          rw [← hA0, ← hA1]
          have hMA' := (allDegCandidate_of_isBHCCPoly h'.hQ).1.multiAffine
          rw [← (eval_diag_topA_topB_eq_allDeg hMA' 0 (m3 0) (m3 1) (m3 2)).1,
            ← (eval_diag_topA_topB_eq_allDeg hMA 0 (m3 0) (m3 1) (m3 2)).1,
            eval_topA, eval_topA]
          have htop_rev : revVertex top4V = top4V := by decide
          rw [show pderiv top4V Q' = revDirPoly (pderiv top4V Q) by dsimp only [Q']; rw [pderiv_revDirPoly_wc, htop_rev],
            eval_revDirPoly_wc]
          congr 2; funext u; dsimp only [Function.comp_apply, topProfile]
          rw [wt_revVertex_wc u]
        have hrun' (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
            (hpt : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q') ≠ 0 → eval m3 (w2MidPolyQ Q' 1) ≠ 0 →
              eval ![m3 0, m3 1, m3 2, w0'] (allDegA Q') ≠ 0 → eval m3 P ≠ 0 →
              ∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
                let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
                eval Y (pderiv top4V Q') * eval Y (pderiv (w2V 1) (killVarBT top4V Q')) -
                  eval Y (killVarBT top4V Q') * eval Y (pderiv (w2V 1) (pderiv top4V Q')) = 0) :
            w2MidPolyQ Q' 1 = 0 :=
          w2MidPolyQ_eq_zero_of_dense_diag_deriv h' 1
            (mul_ne_zero (mul_ne_zero (mul_ne_zero h'.hα hp0'.2.2.1) hw0'_poly) hP) fun m3 hm3 ↦ by
              simp only [map_mul, mul_ne_zero_iff] at hm3
              exact hpt m3 hm3.1.1.1 hm3.1.1.2 (by rw [← hHw0'_ev]; exact hm3.1.2) hm3.2
        rcases hA14 with hne | hne | hne | hne
        · refine hrun' pA1 hne fun m3 hα' ha1' hAw0' hp ↦ ?_
          have hα : eval m3 (allDegAlpha Q) ≠ 0 := by rwa [← hα_eq]
          set x' : Fin 4 → K := ![(-eval m3 (allDegGamma Q') / eval m3 (allDegAlpha Q')), m3 0, m3 1, m3 2]
          have hx_eq : x' = ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] := by
            simp [x', hα_eq, hγ']
          have hw := plane0b_ker_witnesses hp0' hsum0' m3 x'
          have hc13' : eval (poleZ x') (pderiv (singV 3) (pderiv top4V Q')) ≠ 0 := by
            rw [hrev_c, hx_eq, (show revVertex (singV 3) = singV 0 by decide)]
            intro h0; apply hp; rw [hcPoly_ev _ m3 hα, h0, mul_zero]
          refine plane0b_diag_kill_of_ker_234_0134 h' hp0' hsum0' hT1' hT2' hα' ha1' hAw0' _
            ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.1)
            ⟨3, 4, by decide, by decide, by rw [hw.2.2.2.1, hw.2.2.2.2.1]; exact hc13'⟩
            ⟨0, 4, by decide, by decide, by rw [hw.2.2.1, hw.2.2.2.2.1]; exact hc13'⟩
          apply e5W_bot_of_wt_pos; decide
        · refine hrun' pA2 hne fun m3 hα' ha1' hAw0' hp ↦ ?_
          have hα : eval m3 (allDegAlpha Q) ≠ 0 := by rwa [← hα_eq]
          set x' : Fin 4 → K := ![(-eval m3 (allDegGamma Q') / eval m3 (allDegAlpha Q')), m3 0, m3 1, m3 2]
          have hx_eq : x' = ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] := by
            simp [x', hα_eq, hγ']
          have hw := plane0b_ker_witnesses hp0' hsum0' m3 x'
          have hc12' : eval (poleZ x') (pderiv (singV 2) (pderiv top4V Q')) ≠ 0 := by
            rw [hrev_c, hx_eq, (show revVertex (singV 2) = singV 1 by decide)]
            intro h0; apply hp; rw [hcPoly_ev _ m3 hα, h0, mul_zero]
          refine plane0b_diag_kill_of_ker_234_0134 h' hp0' hsum0' hT1' hT2' hα' ha1' hAw0' _
            ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.1)
            ⟨2, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1]; exact hc12'⟩
            ⟨0, 3, by decide, by decide, by rw [hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1]; exact hc12'⟩
          apply e5W_bot_of_wt_pos; decide
        · refine hrun' pA3 hne fun m3 hα' ha1' hAw0' hp ↦ ?_
          have hα : eval m3 (allDegAlpha Q) ≠ 0 := by rwa [← hα_eq]
          set x' : Fin 4 → K := ![(-eval m3 (allDegGamma Q') / eval m3 (allDegAlpha Q')), m3 0, m3 1, m3 2]
          have hx_eq : x' = ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] := by
            simp [x', hα_eq, hγ']
          have hw := plane0b_ker_witnesses hp0' hsum0' m3 x'
          have hc20' : eval (poleZ x') (pderiv (w2V 0) (pderiv top4V Q')) ≠ 0 := by
            rw [hrev_c, hx_eq, (show revVertex (w2V 0) = w2V 5 by decide)]
            intro h0; apply hp; rw [hcPoly_ev _ m3 hα, h0, mul_zero]
          refine plane0b_diag_kill_of_ker_234_0134 h' hp0' hsum0' hT1' hT2' hα' ha1' hAw0' _
            ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.2.1)
            ⟨2, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1]; exact hc20'⟩
            ⟨0, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1]; exact hc20'⟩
          apply e5W_bot_of_wt_pos; decide
        · refine hrun' pA4 hne fun m3 hα' ha1' hAw0' hp ↦ ?_
          have hα : eval m3 (allDegAlpha Q) ≠ 0 := by rwa [← hα_eq]
          set x' : Fin 4 → K := ![(-eval m3 (allDegGamma Q') / eval m3 (allDegAlpha Q')), m3 0, m3 1, m3 2]
          have hx_eq : x' = ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] := by
            simp [x', hα_eq, hγ']
          have hw := plane0b_ker_witnesses hp0' hsum0' m3 x'
          have hc25' : eval (poleZ x') (pderiv (w2V 5) (pderiv top4V Q')) = 0 := by
            rw [hrev_c, hx_eq, (show revVertex (w2V 5) = w2V 0 by decide)]
            have h0 := congrArg (eval m3) hB_ne.2.2.1
            rw [hcPoly_ev _ m3 hα, map_zero] at h0; exact (mul_eq_zero.mp h0).resolve_left hα
          have hsum24' : eval (poleZ x') (pderiv (w2V 2) (pderiv top4V Q')) +
              eval (poleZ x') (pderiv (w2V 4) (pderiv top4V Q')) ≠ 0 := by
            rw [hrev_c, hrev_c, hx_eq, (show revVertex (w2V 2) = w2V 2 by decide),
              (show revVertex (w2V 4) = w2V 1 by decide)]
            intro h0; apply hp
            simp only [pA4, map_add, hcPoly_ev _ m3 hα, ← mul_add]; rw [add_comm, h0, mul_zero]
          refine plane0b_diag_kill_of_ker_234_0134 h' hp0' hsum0' hT1' hT2' hα' ha1' hAw0' _
            ?_ (fun m ↦ (hw.1 m).2.2.2.2.2.2.2.2.2)
            ⟨2, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsum24'.symm⟩
            ⟨0, 3, by decide, by decide, by rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc25']; exact hsum24'.symm⟩
          refine add_eq_zero_wc ?_ ?_ <;> (apply e5W_bot_of_wt_pos; decide)
    · -- `const on {0, 1, 2}` (`pA1..pA5 = 0`):
      push Not at hA_ne
      by_cases hB_ne : pB1 ≠ 0 ∨ pB2 ≠ 0 ∨ pB3 ≠ 0 ∨ pB5 ≠ 0
      · -- **Case (B): const on `{0, 1, 2}` ∧ non-const on `{2, 3, 4}`!**
        exact hclose_constA_nonconstB hA_ne hB_ne
      · -- **Case (D): ALL `pA1..pA5 = 0` AND `pB1, pB2, pB3, pB5 = 0` → `C_m = (c2_4 / u) * D_m` identically!**
        push Not at hB_ne
        -- Note `pB4 = c2_1 + c2_3 = (pA4 + pA5) - pB5 = 0` automatically!
        have hpB4 : pB4 = 0 := by
          have : pB4 = pA4 + pA5 - pB5 := by dsimp only [pB4, pA4, pA5, pB5]; ring
          rw [this, hA_ne.2.2.2.1, hA_ne.2.2.2.2, hB_ne.2.2.2]; ring
        -- On `H := allDegAlpha Q * w2MidPolyQ Q 1 * Hw0 ≠ 0`, `plane0b_diag_kill_of_all_const` kills `w2V 2` OR `w2V 1`!
        -- Wait: `w2MidPolyQ Q 2 = -w2MidPolyQ Q 1`, so `pderiv (w2V 2)` OR `pderiv (w2V 1)` BOTH kill `w2MidPolyQ Q 1`!
        -- Actually, `plane0b_diag_kill_of_all_const` returns a pointwise disjunction per `m3`!
        -- Better: split `P_A4_globally = 0` vs `≠ 0` BEFORE quantifying `m3`, OR notice the two branches of
        -- `plane0b_diag_kill_of_all_const` give `(P4_w2V2(m3, w) = 0) ∨ (P4_w2V1(m3, w) = 0)` for each `m3` —
        -- hence `P4_w2V2 * P4_w2V1 = 0` in the domain `MvPolynomial (Fin 4) K` → ONE of them is `0` identically!!
        -- OH!! THAT'S SO CLEAN!! Check `P4(r₀)` product = 0!
        have hH_ne : allDegAlpha Q * w2MidPolyQ Q 1 * Hw0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero h.hα hp0.2.2.1) hw0_poly
        let prof4 : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
          if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0
        let P4 (r₀ : Fin 6) : MvPolynomial (Fin 4) K :=
          aeval prof4 (pderiv top4V Q) * aeval prof4 (pderiv (w2V r₀) (killVarBT top4V Q)) -
            aeval prof4 (killVarBT top4V Q) * aeval prof4 (pderiv (w2V r₀) (pderiv top4V Q))
        have hev4 (r₀ : Fin 6) (x : Fin 4 → K) : eval x (P4 r₀) =
            let Y := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0
            eval Y (pderiv top4V Q) * eval Y (pderiv (w2V r₀) (killVarBT top4V Q)) -
              eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V r₀) (pderiv top4V Q)) := by
          simp only [P4, map_sub, map_mul, eval_aeval_wc]
          have hpf : (fun v ↦ eval x (prof4 v)) = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
            funext v; unfold prof4 topProfile; split_ifs <;> simp
          rw [hpf]
        have hH4 : rename (Fin.castSucc : Fin 3 → Fin 4) (allDegAlpha Q * w2MidPolyQ Q 1 * Hw0) ≠ 0 :=
          fun h0 ↦ hH_ne (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 3) (h0.trans (map_zero _).symm))
        have hprod0 : P4 2 * P4 1 = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH4 fun x hx ↦ ?_
          rw [eval_rename] at hx
          set m3 : Fin 3 → K := x ∘ Fin.castSucc
          simp only [map_mul, mul_ne_zero_iff] at hx
          obtain ⟨⟨hα, ha1⟩, hAw0⟩ := hx
          rw [hHw0_ev] at hAw0
          have hc_all :
              let x0 : Fin 4 → K := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
              let c := eval (poleZ x0) (pderiv (w2V 4) (pderiv top4V Q))
              ∀ m : Fin 5, ∀ j : Fin 3,
                poleCW Q x0 m (vs3P0b j) = (c / eval m3 (w2MidPolyQ Q 1)) * poleDW Q m3 m (vs3P0b j) := by
            intro x0 c
            have hC_e5 (m : Fin 5) (w : Vertex 5) :
                poleCW Q x0 m (e5W w) =
                  (∑ i : Fin 4, if Fin.insertNth m false (singV i) = w then eval (poleZ x0) (pderiv (singV i) (pderiv top4V Q)) else 0) +
                  (∑ r : Fin 6, if Fin.insertNth m false (w2V r) = w then eval (poleZ x0) (pderiv (w2V r) (pderiv top4V Q)) else 0) := by
              rw [poleCW_e5W]
              have hfilt : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) =
                  (Finset.univ.image singV) ∪ (Finset.univ.image w2V) := by decide
              have hdisj : Disjoint (Finset.univ.image (singV : Fin 4 → Vertex 4)) (Finset.univ.image w2V) := by decide
              have hinj1 : Function.Injective (singV : Fin 4 → Vertex 4) := by decide
              have hinj2 : Function.Injective (w2V : Fin 6 → Vertex 4) := by decide
              rw [hfilt, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj1 h),
                Finset.sum_image (fun _ _ _ _ h ↦ hinj2 h)]
            have hget0 (v : Vertex 4) (hv : cPoly v = 0) : eval (poleZ x0) (pderiv v (pderiv top4V Q)) = 0 := by
              have h0 := congrArg (eval m3) hv; rw [hcPoly_ev v m3 hα, map_zero] at h0
              exact (mul_eq_zero.mp h0).resolve_left hα
            have hgetSum (v1 v2 : Vertex 4) (hv : cPoly v1 + cPoly v2 = 0) :
                eval (poleZ x0) (pderiv v1 (pderiv top4V Q)) + eval (poleZ x0) (pderiv v2 (pderiv top4V Q)) = 0 := by
              have h0 := congrArg (eval m3) hv
              simp only [map_add, hcPoly_ev _ m3 hα, ← mul_add, map_zero] at h0
              exact (mul_eq_zero.mp h0).resolve_left hα
            have hc25 := hget0 (w2V 5) hA_ne.2.2.1
            have hc22 : eval (poleZ x0) (pderiv (w2V 2) (pderiv top4V Q)) = -c := by
              have := hgetSum (w2V 2) (w2V 4) hB_ne.2.2.2; linear_combination this
            have hc23 : eval (poleZ x0) (pderiv (w2V 3) (pderiv top4V Q)) = -c := by
              have := hgetSum (w2V 3) (w2V 4) hA_ne.2.2.2.2; linear_combination this
            have hc21 : eval (poleZ x0) (pderiv (w2V 1) (pderiv top4V Q)) = c := by
              have := hgetSum (w2V 1) (w2V 2) hA_ne.2.2.2.1; linear_combination this - hc22
            have hD := poleDW_vs3P0b hp0 hsum_ne m3
            intro m j
            fin_cases m <;> fin_cases j <;>
              (simp [hD]; dsimp [vs3P0b];
                rw [hC_e5, Fin.sum_univ_four, Fin.sum_univ_six];
                simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc25, hc22, hc23, hc21, c];
                try field_simp [ha1]; try ring)
          have hdisj := plane0b_diag_kill_of_all_const h hp0 hsum_ne hT1 hT2 hα ha1 hAw0 hc_all
          -- Either `P4 2` vanishes on a dense 1-var set at `m3`, or `P4 1` does → vanishes at `x 3`!
          have h1var (r₀ : Fin 6) (hr : ∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
              let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
              eval Y (pderiv top4V Q) * eval Y (pderiv (w2V r₀) (killVarBT top4V Q)) -
                eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V r₀) (pderiv top4V Q)) = 0) :
              eval x (P4 r₀) = 0 := by
            obtain ⟨Gy, hGy, hw⟩ := hr
            let Q1 : MvPolynomial (Fin 1) K := aeval ![C (m3 0), C (m3 1), C (m3 2), X 0] (P4 r₀)
            have hQ1 : Q1 = 0 := by
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGy fun t ht ↦ ?_
              have ht_eq : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by fin_cases i; rfl
              rw [← ht_eq] at ht; simp only [Q1, eval_aeval_wc]
              have hv : (fun i : Fin 4 ↦ eval t (![C (m3 0), C (m3 1), C (m3 2), X 0] i)) = ![m3 0, m3 1, m3 2, t 0] := by
                funext i; fin_cases i <;> simp
              rw [hv, hev4]; exact hw (t 0) ht
            have h0 := congrArg (eval (fun _ : Fin 1 ↦ x 3)) hQ1
            simp only [Q1, eval_aeval_wc, map_zero] at h0
            have hv : (fun i : Fin 4 ↦ eval (fun _ : Fin 1 ↦ x 3) (![C (m3 0), C (m3 1), C (m3 2), X 0] i)) = x := by
              funext i; fin_cases i <;> simp [m3]
            rwa [hv] at h0
          rw [map_mul]
          rcases hdisj with h2 | h1
          · rw [h1var 2 h2, zero_mul]
          · rw [h1var 1 h1, mul_zero]
        have hkill (r₀ : Fin 6) (hP : P4 r₀ = 0) : w2MidPolyQ Q r₀ = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus h.hα fun m hm ↦ ?_
          rw [eval_w2MidPolyQ]
          have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
          rw [← hm']
          refine pderiv_w2_botTopDisc_midProf_eq_zero_of_diag hMA h.hΔ (w2V r₀) (wt_w2V_wc r₀)
            (m 0) (m 1) (m 2) (by rw [hm']; exact hm) fun m₀ ↦ ?_
          have h0 := congrArg (eval ![m₀, m 0, m 1, m 2]) hP; rw [hev4, map_zero] at h0; exact h0
        rcases mul_eq_zero.mp hprod0 with h2 | h1
        · exact (show w2MidPolyQ Q 2 ≠ 0 by rw [hp0.2.2.2.2.1]; exact neg_ne_zero.mpr hp0.2.2.1) (hkill 2 h2)
        · exact hp0.2.2.1 (hkill 1 h1)


/-! ### Section 4: Complete Closure of All 6 Canonical Pairs & Final Public Theorems -/

/-! #### Shared Section-4 Helpers (`cPolyW2`, 5-col Cramer+`C`-diff Slot Killer, Universal `κ`-Curve Kill) -/

/-- `cPolyW2 Q v` = `α * eval (poleZ x) (pderiv v (pderiv top4V Q))` as a polynomial in `Fin 3 → K`. -/
private def cPolyW2 (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 3) K :=
  let prof1 : Vertex 4 → MvPolynomial (Fin 3) K := fun w ↦
    if Cube.weight w = 0 then 0
    else if Cube.weight w = 1 then X 0
    else if Cube.weight w = 2 then X 1
    else if Cube.weight w = 3 then X 2
    else 0
  allDegAlpha Q * aeval prof1 (pderiv v (pderiv top4V Q)) -
    allDegGamma Q * aeval prof1 (pderiv bot4V (pderiv v (pderiv top4V Q)))

private theorem eval_cPolyW2 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (v : Vertex 4) (m3 : Fin 3 → K) (hα : eval m3 (allDegAlpha Q) ≠ 0) :
    eval m3 (cPolyW2 Q v) = eval m3 (allDegAlpha Q) *
      eval (poleZ ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2])
        (pderiv v (pderiv top4V Q)) := by
  set x₀ := -eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)
  have hdeg := (pderiv_degreeOf_le_bt v bot4V (pderiv top4V Q)).trans
    ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
  have hlin := eval_update_of_degreeOf_le_one hdeg (poleZ ![0, m3 0, m3 1, m3 2]) x₀
  have hupd : update (poleZ ![0, m3 0, m3 1, m3 2]) bot4V x₀ = poleZ ![x₀, m3 0, m3 1, m3 2] := by
    funext w; by_cases hw : w = bot4V
    · subst hw; simp [poleZ, weightFin5_bot4V]
    · rw [update_of_ne hw]; unfold poleZ
      have h0 : weightFin5 w ≠ 0 := fun h0 ↦ hw (eq_bot4V_of_wt0_wc w (by rw [← wt5_eq_wc, h0]; rfl))
      generalize weightFin5 w = k at h0
      fin_cases k <;> first | exact absurd rfl h0 | rfl
  have hupd0 : update (poleZ ![0, m3 0, m3 1, m3 2]) bot4V 0 = poleZ ![0, m3 0, m3 1, m3 2] := by
    funext w; by_cases hw : w = bot4V
    · subst hw; simp [poleZ, weightFin5_bot4V]
    · rw [update_of_ne hw]
  rw [hupd, hupd0] at hlin
  simp only [cPolyW2, map_sub, map_mul, eval_aeval_wc]
  have hpf : (fun w : Vertex 4 ↦ eval m3 (if Cube.weight w = 0 then (0 : MvPolynomial (Fin 3) K)
      else if Cube.weight w = 1 then X 0 else if Cube.weight w = 2 then X 1
      else if Cube.weight w = 3 then X 2 else 0)) = poleZ ![0, m3 0, m3 1, m3 2] := by
    funext w; unfold poleZ
    have h5 := wt5_eq_wc w
    generalize weightFin5 w = k at h5
    fin_cases k <;> simp [← h5]
  rw [hpf, hlin]; dsimp only [x₀]; field_simp [hα]; ring

private theorem poleCW_e5W_split (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (m : Fin 5) (w : Vertex 5) :
    poleCW Q x m (e5W w) =
      (∑ i : Fin 4, if Fin.insertNth m false (singV i) = w then eval (poleZ x) (pderiv (singV i) (pderiv top4V Q)) else 0) +
      (∑ r : Fin 6, if Fin.insertNth m false (w2V r) = w then eval (poleZ x) (pderiv (w2V r) (pderiv top4V Q)) else 0) := by
  rw [poleCW_e5W]
  have hfilt : (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) =
      (Finset.univ.image singV) ∪ (Finset.univ.image w2V) := by decide
  have hdisj : Disjoint (Finset.univ.image (singV : Fin 4 → Vertex 4)) (Finset.univ.image w2V) := by decide
  have hinj1 : Function.Injective (singV : Fin 4 → Vertex 4) := by decide
  have hinj2 : Function.Injective (w2V : Fin 6 → Vertex 4) := by decide
  rw [hfilt, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj1 h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj2 h)]

private theorem poleDW_e5W_pair {Q : MvPolynomial (Vertex 4) K} {r₁ r₂ : Fin 6}
    (hp : IsPairW2 Q r₁ r₂) (h12 : r₁ ≠ r₂) (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) :
    poleDW Q m3 m (e5W w) =
      (if Fin.insertNth m false (w2V r₁) = w then eval m3 (w2MidPolyQ Q r₁) else 0) +
      (if Fin.insertNth m false (w2V r₂) = w then -eval m3 (w2MidPolyQ Q r₁) else 0) := by
  rw [poleDW_e5W]
  have hsum : ∑ r : Fin 6, (if Fin.insertNth m false (w2V r) = w then eval m3 (w2MidPolyQ Q r) else 0) =
      (if Fin.insertNth m false (w2V r₁) = w then eval m3 (w2MidPolyQ Q r₁) else 0) +
      (if Fin.insertNth m false (w2V r₂) = w then eval m3 (w2MidPolyQ Q r₂) else 0) := by
    rw [Finset.sum_eq_add r₁ r₂ h12]
    · intro r _ ⟨hr1, hr2⟩; rw [hp.2.2 r hr1 hr2, map_zero, ite_self]
    · intro h; exact absurd (Finset.mem_univ r₁) h
    · intro h; exact absurd (Finset.mem_univ r₂) h
  rw [hsum, hp.2.1, map_neg]

/-- **5-Column Cramer + `C`-Difference Slot Killer (for `(0, 2), (0, 3), (0, 4)` when `C[m₁] ≠ C[m₂]`):**
if `cols4` has nonzero 4×4 Cramer determinants on BOTH `face i` and `face j` (which differ only in slot `s₀`),
`D_{m₁} = D_{m₂}` on all `cols4` with `D_{m₁}(cols4 k₀) ≠ 0`, and `w ∈ ker(D)` satisfies
`poleCW m₁ w ≠ poleCW m₂ w`, then `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s₀` holds! -/
private theorem topSlotPropAt_of_cramer4_and_c_diff [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    {w0 : K} (hA_w0 : eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0)
    (s₀ : Fin 4) (i j : Fin 5)
    (hsame : ∀ q : Fin 4, q ≠ s₀ → j.succAbove q = i.succAbove q)
    (cols4 : Fin 4 → Vertex 5 → K) (hcols_bot : ∀ k : Fin 4, cols4 k bot5W = 0)
    (hdet_i : (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 (i.succAbove k) (cols4 l)).det ≠ 0)
    (hdet_j : (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 (j.succAbove k) (cols4 l)).det ≠ 0)
    (k₀ : Fin 4)
    (hD_eq : poleDW Q m3 (j.succAbove s₀) (cols4 k₀) = poleDW Q m3 (i.succAbove s₀) (cols4 k₀))
    (hD_ne0 : poleDW Q m3 (i.succAbove s₀) (cols4 k₀) ≠ 0)
    (w : Vertex 5 → K) (hw_bot : w bot5W = 0)
    (hw_ker1 : poleDW Q m3 (j.succAbove s₀) w = 0) (hw_ker2 : poleDW Q m3 (i.succAbove s₀) w = 0)
    (hC_diff :
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (j.succAbove s₀) w ≠
      poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (i.succAbove s₀) w) :
    TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s₀ := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set α := eval m3 (allDegAlpha Q)
  set x₀_star := -eval m3 (allDegGamma Q) / α
  set x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
  set τ := -eval m3 (allDegBeta Q) / α
  let vs5 : Fin 5 → Vertex 5 → K := Fin.snoc cols4 w
  have hvs5_bot (k : Fin 5) : vs5 k bot5W = 0 := by
    refine Fin.lastCases ?_ ?_ k
    · dsimp only [vs5]; rw [Fin.snoc_last]; exact hw_bot
    · intro l; dsimp only [vs5]; rw [Fin.snoc_castSucc]; exact hcols_bot l
  let ηF : (Fin 5 → K) → Vertex 5 → K := fun t M ↦
    (if M = bot5W then 1 else 0) + ∑ k : Fin 5, t k * vs5 k M
  let den : Fin 5 → MvPolynomial (Fin 5) K := fun m ↦
    C α * (C α + ∑ k : Fin 5, C (poleCW Q x m (vs5 k)) * X k)
  let num : Fin 5 → MvPolynomial (Fin 5) K := fun m ↦
    C τ * den m - ∑ k : Fin 5, C (poleDW Q m3 m (vs5 k)) * X k
  obtain ⟨hden_ne, hden_iff, hη_ok⟩ := linear_param_ok Q hα vs5 hvs5_bot
  obtain ⟨Gi, hGi, hsol_i⟩ := exists_eta_of_rank_Md hα i.succAbove cols4 hcols_bot hdet_i
  obtain ⟨Gj, hGj, hsol_j⟩ := exists_eta_of_rank_Md hα j.succAbove cols4 hcols_bot hdet_j
  -- Helper: embedding `xK : Fin 4 → K` as `Fin.snoc xK 0 : Fin 5 → K` gives identical `η`!
  have hsnoc_eq (xK : Fin 4 → K) :
      (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 5, (Fin.snoc xK (0 : K) : Fin 5 → K) k * vs5 k M) =
        fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * cols4 k M := by
    funext M; simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, vs5]
  -- Pick `t_j = Fin.snoc xKj 0` with `A(face j) ≠ 0`!
  have hA_ne : topA Q (m3 0) (m3 1) (m3 2) ≠ 0 := topA_ne_zero_of_allDegA_ne hMA hA_w0
  obtain ⟨yj, hyj⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hGj hA_ne)
  rw [map_mul, mul_ne_zero_iff] at hyj
  obtain ⟨xKj, _, hxj_reg, hxj_z⟩ := hsol_j yj hyj.1
  let tj : Fin 5 → K := Fin.snoc xKj 0
  have htj_den : ∀ m : Fin 5, eval tj (den m) ≠ 0 := (hden_iff tj).mpr (by dsimp only [tj]; rw [hsnoc_eq]; exact hxj_reg)
  let P_Aj : MvPolynomial (Fin 5) K :=
    clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (j.succAbove q)) (fun q ↦ den (j.succAbove q))
  have hPAj_ne : P_Aj ≠ 0 := by
    intro h0; have h1 := congrArg (eval tj) h0
    rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ tj (fun q ↦ htj_den _), map_zero] at h1
    have hok := (hη_ok tj htj_den).2.2
    have hcoord_j : (fun q ↦ eval tj (num (j.succAbove q)) / eval tj (den (j.succAbove q))) = yj := by
      funext q; rw [← hok (j.succAbove q)]; dsimp only [tj]; rw [hsnoc_eq]; exact hxj_z q
    rw [hcoord_j] at h1
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ htj_den _) hyj.2 h1
  -- Prove `P_ne = num m₁ * den m₂ - num m₂ * den m₁ ≠ 0` by checking at `t(s, u) = s • e_{k₀} + u • e_4`!
  let m₁ := j.succAbove s₀
  let m₂ := i.succAbove s₀
  let P_ne : MvPolynomial (Fin 5) K := num m₁ * den m₂ - num m₂ * den m₁
  have hPne_ne : P_ne ≠ 0 := by
    intro h0
    -- Substitute `t = s • e_{k₀.castSucc} + u • e_4` into `P_ne = 0`!
    let ev2 (s u : K) : Fin 5 → K := fun k ↦
      (if k = k₀.castSucc then s else 0) + (if k = Fin.last 4 then u else 0)
    have hev_den (s u : K) (m : Fin 5) :
        eval (ev2 s u) (den m) = α * (α + poleCW Q x m (cols4 k₀) * s + poleCW Q x m w * u) := by
      simp only [den, map_mul, map_add, map_sum, eval_C, eval_X]
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_single k₀]
      · have hne4 : k₀.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last k₀
        simp only [ev2, vs5, Fin.snoc_castSucc, Fin.snoc_last, ite_true, hne4, ite_false, add_zero,
          hne4.symm, zero_add]; ring
      · intro k _ hk
        have hne4 : k.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last k
        simp only [ev2, Fin.castSucc_inj.ne.mpr hk, hne4, ite_false, add_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    have hev_num (s u : K) (m : Fin 5) (hwm : poleDW Q m3 m w = 0) :
        eval (ev2 s u) (num m) = τ * eval (ev2 s u) (den m) - poleDW Q m3 m (cols4 k₀) * s := by
      simp only [num, map_sub, map_mul, map_sum, eval_C, eval_X]
      congr 1
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_single k₀]
      · have hne4 : k₀.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last k₀
        simp only [ev2, vs5, Fin.snoc_castSucc, Fin.snoc_last, ite_true, hne4, ite_false, add_zero,
          hwm, zero_mul]
      · intro k _ hk
        have hne4 : k.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last k
        simp only [ev2, Fin.castSucc_inj.ne.mpr hk, hne4, ite_false, add_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    have hval (u : K) : eval (ev2 1 u) P_ne = 0 := by rw [h0, map_zero]
    have h1 := hval 1; have h0' := hval 0
    simp only [P_ne, map_sub, map_mul, hev_num _ _ m₁ hw_ker1, hev_num _ _ m₂ hw_ker2, hev_den,
      mul_one, mul_zero, add_zero] at h1 h0'
    rw [show poleDW Q m3 m₁ (cols4 k₀) = poleDW Q m3 m₂ (cols4 k₀) from hD_eq] at h1 h0'
    have hdiff : α * poleDW Q m3 m₂ (cols4 k₀) * (poleCW Q x m₁ w - poleCW Q x m₂ w) = 0 := by
      linear_combination h1 - h0'
    exact hC_diff (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hα hD_ne0)))
  let G_t : MvPolynomial (Fin 5) K := P_Aj * P_ne * ∏ m : Fin 5, den m
  have hGt_ne : G_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPAj_ne hPne_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m)
  refine topSlotPropAt_of_dense_u s₀ hGi fun u hu t' ↦ ?_
  let A_t' : MvPolynomial (Fin 4) K := aeval (update X s₀ (C t')) (topA Q (m3 0) (m3 1) (m3 2))
  let B_t' : MvPolynomial (Fin 4) K := aeval (update X s₀ (C t')) (topB Q (m3 0) (m3 1) (m3 2))
  have hdeg_upd (F : MvPolynomial (Fin 4) K) (hF : ∀ q, F.degreeOf q ≤ 1) (q : Fin 4) :
      (aeval (update X s₀ (C t')) F).degreeOf q ≤ 1 := by
    rw [F.as_sum, map_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
    rw [aeval_monomial]; refine (degreeOf_mul_le q _ _).trans ?_; rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
    have hfp : (μ.prod fun r e ↦ (update X s₀ (C t') r) ^ e) = ∏ r : Fin 4, (update X s₀ (C t') r) ^ μ r := by
      rw [Finsupp.prod]; refine Finset.prod_subset (Finset.subset_univ _) fun r _ hrn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hrn, pow_zero]
    rw [hfp]
    have hprod_le : ∀ s : Finset (Fin 4),
        (∏ r ∈ s, (update X s₀ (C t') r) ^ μ r).degreeOf q ≤ if q ∈ s then 1 else 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 : ((update X s₀ (C t') a) ^ μ a).degreeOf q ≤ if a = q then 1 else 0 := by
          refine (degreeOf_pow_le q _ _).trans ?_
          have hle : μ a ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support a hμ).trans (hF a)
          by_cases has : a = s₀
          · subst has; simp [degreeOf_C]
          · rw [update_of_ne has]; rcases eq_or_ne a q with rfl | haq
            · simp [degreeOf_X, hle]
            · simp [degreeOf_X_of_ne (Ne.symm haq)]
        refine (degreeOf_mul_le q _ _).trans ((Nat.add_le_add h1 ih).trans ?_)
        rcases eq_or_ne a q with rfl | haq
        · simp [ha]
        · simp [haq, Ne.symm haq]
    exact (hprod_le Finset.univ).trans (by simp)
  have hAt'_ev (y : Fin 4 → K) : eval y A_t' = eval (update y s₀ t') (topA Q (m3 0) (m3 1) (m3 2)) := by
    simp only [A_t', eval_aeval_wc]; congr 2; funext q; by_cases hq : q = s₀
    · subst hq; simp
    · simp [update_of_ne hq]
  have hBt'_ev (y : Fin 4 → K) : eval y B_t' = eval (update y s₀ t') (topB Q (m3 0) (m3 1) (m3 2)) := by
    simp only [B_t', eval_aeval_wc]; congr 2; funext q; by_cases hq : q = s₀
    · subst hq; simp
    · simp [update_of_ne hq]
  let C_t : MvPolynomial (Fin 5) K :=
    clearDen4 (topB Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 A_t' (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) -
    clearDen4 B_t' (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
      clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q))
  have hCt_zero : C_t = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGt_ne fun t ht ↦ ?_
    simp only [G_t, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at ht
    obtain ⟨⟨hPAj_t, hPne_t⟩, hden_t⟩ := ht
    obtain ⟨hbot_t, hreg_t, hz_t⟩ := hη_ok t hden_t
    set z : Fin 5 → K := fun m ↦ eval t (num m) / eval t (den m)
    have hzne : z m₁ ≠ z m₂ := by
      intro heq; apply hPne_t; simp only [P_ne, map_sub, map_mul]
      have h1 := hden_t m₁; have h2 := hden_t m₂
      have : eval t (num m₁) / eval t (den m₁) = eval t (num m₂) / eval t (den m₂) := heq
      rw [div_eq_div_iff h1 h2] at this; exact sub_eq_zero.mpr this
    have hcr0 := pole_r1_cross_zero h hα (ηF t) hbot_t hreg_t i j
    dsimp only at hcr0
    have hci : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
        poleDW Q m3 (i.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
          (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
            m3 0, m3 1, m3 2] (i.succAbove q) (ηF t)))) =
        (fun q ↦ eval t (num (i.succAbove q)) / eval t (den (i.succAbove q))) :=
      funext fun q ↦ hz_t (i.succAbove q)
    have hcj : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
        poleDW Q m3 (j.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
          (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
            m3 0, m3 1, m3 2] (j.succAbove q) (ηF t)))) =
        (fun q ↦ eval t (num (j.succAbove q)) / eval t (den (j.succAbove q))) :=
      funext fun q ↦ hz_t (j.succAbove q)
    rw [hci, hcj] at hcr0
    have hv_eq : (fun q ↦ z (j.succAbove q)) = update (fun q ↦ z (i.succAbove q)) s₀ (z m₁) := by
      funext q; by_cases hq : q = s₀
      · subst hq; simp [m₁]
      · simp [update_of_ne hq, hsame q hq]
    rw [hv_eq] at hcr0
    have hpt := topSlotPropAt_point_of_ne hMA s₀ hzne hcr0 t'
    have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
    have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
    simp only [C_t, map_sub, map_mul,
      eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hAt'_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 hBt'_deg _ _ t (fun q ↦ hden_t _),
      eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
      hAt'_ev, hBt'_ev]
    linear_combination (∏ q : Fin 4, eval t (den (i.succAbove q))) ^ 2 * hpt
  obtain ⟨xKi, _, hxi_reg, hxi_z⟩ := hsol_i u hu
  let ti : Fin 5 → K := Fin.snoc xKi 0
  have hti_den : ∀ m : Fin 5, eval ti (den m) ≠ 0 := (hden_iff ti).mpr (by dsimp only [ti]; rw [hsnoc_eq]; exact hxi_reg)
  have hok_ti := (hη_ok ti hti_den).2.2
  have h0 := congrArg (eval ti) hCt_zero
  have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
  have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
  simp only [C_t, map_sub, map_mul, map_zero,
    eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ ti (fun q ↦ hti_den _),
    eval_clearDen4 hAt'_deg _ _ ti (fun q ↦ hti_den _),
    eval_clearDen4 hBt'_deg _ _ ti (fun q ↦ hti_den _),
    eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ ti (fun q ↦ hti_den _),
    hAt'_ev, hBt'_ev] at h0
  have hcoord : (fun q ↦ eval ti (num (i.succAbove q)) / eval ti (den (i.succAbove q))) = u := by
    funext q; rw [← hok_ti (i.succAbove q)]; dsimp only [ti]; rw [hsnoc_eq]; exact hxi_z q
  rw [hcoord] at h0
  have hfac : (∏ q : Fin 4, eval ti (den (i.succAbove q))) ^ 2 *
      (eval u (topB Q (m3 0) (m3 1) (m3 2)) * eval (update u s₀ t') (topA Q (m3 0) (m3 1) (m3 2)) -
        eval (update u s₀ t') (topB Q (m3 0) (m3 1) (m3 2)) * eval u (topA Q (m3 0) (m3 1) (m3 2))) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hti_den _)))

/-- **Universal 3-Vertex `κ`-Curve Diagonal Kill (shared by `(0, 1)`, `(1, 2)`, and `(3, 4)`!):**
given a 3-col basis `cols3` where `ηF t = e₅(bot5W) - ∑ k, t k • cols3 k` has:
- `i.succAbove` consisting of 3 independent Mobius coordinates `f(t (proj q)) = τ - u * (t (proj q)) / (α * (α - c * t (proj q)))`
  with ONE repeated coordinate `proj s_known = proj s_base` (where `s_known ≠ s_new`, `s_known ≠ s_base`),
- `j.succAbove` matching `i.succAbove` on all `q ≠ s_new`, and at `s_new` having
  `D = u * (t p_y - t p_x)`, `C = -c' * t p_x - c * t p_y` (where `p_y = proj s_new ≠ p_x`),
- and `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s_known` already holds,
kills `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s_new` (via `topSlotPropAt_lift_of_eq_pair`) and applies
`diag_deriv_zero_of_rational_param` on `(i, j, r₀)` to kill `w2V r₀`! -/
private theorem kappa_curve_diag_kill [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    {m3 : Fin 3 → K} (hα : eval m3 (allDegAlpha Q) ≠ 0)
    {w0 : K} (hA_w0 : eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) ≠ 0)
    (r₀ : Fin 6) (i j : Fin 5) (s_base s_known s_new : Fin 4)
    (hkn_ne : s_known ≠ s_new) (hT_known : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s_known)
    (hsame : ∀ q : Fin 4, q ≠ s_new → i.succAbove q = j.succAbove q)
    (hMj : (Fin.insertNth i true (w2V r₀) : Vertex 5) j = false)
    (cols3 : Fin 3 → Vertex 5 → K) (hcols_bot : ∀ k : Fin 3, cols3 k bot5W = 0)
    (u c c' : K) (hu : u ≠ 0)
    (proj : Fin 4 → Fin 3)
    (hproj_surj : Function.Surjective proj)
    (hproj_fib : ∀ q₁ q₂ : Fin 4, proj q₁ = proj q₂ →
      q₁ = q₂ ∨ (q₁ = s_known ∧ q₂ = s_base) ∨ (q₁ = s_base ∧ q₂ = s_known))
    (hproj_new : ∀ q : Fin 4, q ≠ s_new → proj q ≠ proj s_new)
    (p_x : Fin 3) (hpx_ne : p_x ≠ proj s_new)
    (hD_i : ∀ (t : Fin 3 → K) (q : Fin 4),
      ∑ k : Fin 3, (-t k) * poleDW Q m3 (i.succAbove q) (cols3 k) = u * t (proj q))
    (hC_i : ∀ (t : Fin 3 → K) (q : Fin 4),
      ∑ k : Fin 3, (-t k) * poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        (i.succAbove q) (cols3 k) = -c * t (proj q))
    (hD_j : ∀ (t : Fin 3 → K),
      ∑ k : Fin 3, (-t k) * poleDW Q m3 (j.succAbove s_new) (cols3 k) = u * (t (proj s_new) - t p_x))
    (hC_j : ∀ (t : Fin 3 → K),
      ∑ k : Fin 3, (-t k) * poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        (j.succAbove s_new) (cols3 k) = -c' * t p_x - c * t (proj s_new)) :
    ∃ Gy : MvPolynomial (Fin 1) K, Gy ≠ 0 ∧ ∀ w : K, eval (fun _ ↦ w) Gy ≠ 0 →
      let Y := topProfile (m3 0) (m3 1) (m3 2) (fun _ ↦ w) 0
      eval Y (pderiv top4V Q) * eval Y (pderiv (w2V r₀) (killVarBT top4V Q)) -
        eval Y (killVarBT top4V Q) * eval Y (pderiv (w2V r₀) (pderiv top4V Q)) = 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set α := eval m3 (allDegAlpha Q)
  set x₀_star := -eval m3 (allDegGamma Q) / α
  set x : Fin 4 → K := ![x₀_star, m3 0, m3 1, m3 2]
  set τ := -eval m3 (allDegBeta Q) / α
  let vs3 : Fin 3 → Vertex 5 → K := fun k M ↦ -cols3 k M
  have hvs3_bot (k : Fin 3) : vs3 k bot5W = 0 := by simp [vs3, hcols_bot k]
  let ηF : (Fin 3 → K) → Vertex 5 → K := fun t M ↦
    (if M = bot5W then 1 else 0) + ∑ k : Fin 3, t k * vs3 k M
  let den : Fin 5 → MvPolynomial (Fin 3) K := fun m ↦
    C α * (C α + ∑ k : Fin 3, C (poleCW Q x m (vs3 k)) * X k)
  let num : Fin 5 → MvPolynomial (Fin 3) K := fun m ↦
    C τ * den m - ∑ k : Fin 3, C (poleDW Q m3 m (vs3 k)) * X k
  obtain ⟨hden_ne, hden_iff, hη_ok⟩ := linear_param_ok Q hα vs3 hvs3_bot
  have hD_neg (t : Fin 3 → K) (m : Fin 5) :
      ∑ k : Fin 3, t k * poleDW Q m3 m (vs3 k) = ∑ k : Fin 3, (-t k) * poleDW Q m3 m (cols3 k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : vs3 k = fun M ↦ (-1 : K) * cols3 k M := by funext M; simp [vs3]
    rw [hneg, poleDW_smul]; ring
  have hC_neg (t : Fin 3 → K) (m : Fin 5) :
      ∑ k : Fin 3, t k * poleCW Q x m (vs3 k) = ∑ k : Fin 3, (-t k) * poleCW Q x m (cols3 k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : vs3 k = fun M ↦ (-1 : K) * cols3 k M := by funext M; simp [vs3]
    rw [hneg, poleCW_smul]; ring
  have hden_i (t : Fin 3 → K) (q : Fin 4) : eval t (den (i.succAbove q)) = α * (α - c * t (proj q)) := by
    simp only [den, map_mul, map_add, map_sum, eval_C, eval_X]
    rw [show (∑ k : Fin 3, poleCW Q x (i.succAbove q) (vs3 k) * t k) = -c * t (proj q) by
      rw [← hC_i t q, ← hC_neg t]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]; ring
  have hz_i (t : Fin 3 → K) (q : Fin 4) (hd : α - c * t (proj q) ≠ 0) :
      eval t (num (i.succAbove q)) / eval t (den (i.succAbove q)) =
        τ - u * t (proj q) / (α * (α - c * t (proj q))) := by
    simp only [num, map_sub, map_mul, map_sum, eval_C, eval_X]
    rw [show (∑ k : Fin 3, poleDW Q m3 (i.succAbove q) (vs3 k) * t k) = u * t (proj q) by
      rw [← hD_i t q, ← hD_neg t]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _, hden_i]
    field_simp [hα, hd]
  have hden_j (t : Fin 3 → K) :
      eval t (den (j.succAbove s_new)) = α * (α - c' * t p_x - c * t (proj s_new)) := by
    simp only [den, map_mul, map_add, map_sum, eval_C, eval_X]
    rw [show (∑ k : Fin 3, poleCW Q x (j.succAbove s_new) (vs3 k) * t k) = -c' * t p_x - c * t (proj s_new) by
      rw [← hC_j t, ← hC_neg t]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]; ring
  have hz_j (t : Fin 3 → K) (hd : α - c' * t p_x - c * t (proj s_new) ≠ 0) :
      eval t (num (j.succAbove s_new)) / eval t (den (j.succAbove s_new)) =
        τ - u * (t (proj s_new) - t p_x) / (α * (α - c' * t p_x - c * t (proj s_new))) := by
    simp only [num, map_sub, map_mul, map_sum, eval_C, eval_X]
    rw [show (∑ k : Fin 3, poleDW Q m3 (j.succAbove s_new) (vs3 k) * t k) = u * (t (proj s_new) - t p_x) by
      rw [← hD_j t, ← hD_neg t]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _, hden_j]
    field_simp [hα, hd]
  -- Quadratic curve `t_j(w)` hitting diagonal `(f(w), f(w), f(w), f(w))` on `face j`!
  let y_of_w (w : K) : K := 2 * w - (c' + c) / α * w ^ 2
  let tj_of_w (w : K) : Fin 3 → K := update (fun _ ↦ w) (proj s_new) (y_of_w w)
  have htj_diag (w : K) (hdw : α - c * w ≠ 0) (hdj : α - c' * w - c * y_of_w w ≠ 0) :
      (∀ q : Fin 4, eval (tj_of_w w) (den (j.succAbove q)) ≠ 0) ∧
      ∀ q : Fin 4, eval (tj_of_w w) (num (j.succAbove q)) / eval (tj_of_w w) (den (j.succAbove q)) =
        τ - u * w / (α * (α - c * w)) := by
    have hpx_w : tj_of_w w p_x = w := by simp [tj_of_w, update_of_ne hpx_ne]
    have hpy_w : tj_of_w w (proj s_new) = y_of_w w := by simp [tj_of_w]
    have hq_other (q : Fin 4) (hq : q ≠ s_new) : proj q ≠ proj s_new := hproj_new q hq
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · by_cases hq : q = s_new
      · subst hq; rw [hden_j, hpx_w, hpy_w]; exact mul_ne_zero hα hdj
      · rw [← hsame q hq, hden_i, show tj_of_w w (proj q) = w by simp [tj_of_w, update_of_ne (hq_other q hq)]]
        exact mul_ne_zero hα hdw
    · by_cases hq : q = s_new
      · subst hq; rw [hz_j _ (by rw [hpx_w, hpy_w]; exact hdj), hpx_w, hpy_w]
        have hdj' : α * (α - c' * w - c * y_of_w w) ≠ 0 := mul_ne_zero hα hdj
        have hdw' : α * (α - c * w) ≠ 0 := mul_ne_zero hα hdw
        rw [sub_right_inj, div_eq_div_iff hdj' hdw']
        dsimp only [y_of_w]; field_simp [hα]; ring
      · rw [← hsame q hq, hz_i _ _ (by rw [show tj_of_w w (proj q) = w by simp [tj_of_w, update_of_ne (hq_other q hq)]]; exact hdw),
          show tj_of_w w (proj q) = w by simp [tj_of_w, update_of_ne (hq_other q hq)]]
  -- Find `w1 : K` with `tj_of_w w1` regular AND `A(face j) ≠ 0`!
  have hAd1 : aeval (fun _ : Fin 4 ↦ X (0 : Fin 1)) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
    aeval_topA_ne_zero_of_diag hMA hA_w0 _ (fun _ ↦ by simp)
  let D_ex : MvPolynomial (Fin 1) K :=
    C α - C c' * X 0 - C c * (C 2 * X 0 - C ((c' + c) / α) * X 0 ^ 2)
  have hDex_ne : D_ex ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp [D_ex, hα] at this
  obtain ⟨w1, hw1_den, hw1_dj, hw1_A⟩ := (mobius_hit_and_ne (τ := τ) (c := -c) hα hu).2 _ D_ex hAd1 hDex_ne
  have hw1_den' : α - c * w1 ≠ 0 := by simpa [sub_eq_add_neg] using hw1_den
  have hw1_dj' : α - c' * w1 - c * y_of_w w1 ≠ 0 := by
    simp only [D_ex, map_sub, map_mul, map_add, map_pow, eval_C, eval_X] at hw1_dj
    simpa [y_of_w] using hw1_dj
  obtain ⟨htj_den, htj_z⟩ := htj_diag w1 hw1_den' hw1_dj'
  have htj_A : eval (fun q ↦ eval (tj_of_w w1) (num (j.succAbove q)) / eval (tj_of_w w1) (den (j.succAbove q)))
      (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 := by
    simp_rw [htj_z]
    rw [eval_aeval_wc] at hw1_A
    simpa [sub_eq_add_neg] using hw1_A
  -- Now prove `TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s_new` via `face i` vs `face j` + `topSlotPropAt_lift_of_eq_pair`!
  have hT_new : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) s_new := by
    let P_Aj : MvPolynomial (Fin 3) K :=
      clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (j.succAbove q)) (fun q ↦ den (j.succAbove q))
    have hPAj_ne : P_Aj ≠ 0 := by
      intro h0; have h1 := congrArg (eval (tj_of_w w1)) h0
      rw [eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ _ htj_den, map_zero] at h1
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ htj_den q) htj_A h1
    have hne_poly : (X p_x * (C (c + c') * X (proj s_new) - C α) : MvPolynomial (Fin 3) K) ≠ 0 := by
      have h1 : (X p_x : MvPolynomial (Fin 3) K) ≠ 0 := X_ne_zero p_x
      have h2 : (C (c + c') * X (proj s_new) - C α : MvPolynomial (Fin 3) K) ≠ 0 := by
        intro h0; have := congrArg (eval 0) h0; simp [hα] at this
      exact mul_ne_zero h1 h2
    let G_t : MvPolynomial (Fin 3) K := P_Aj * (X p_x * (C (c + c') * X (proj s_new) - C α)) * ∏ m : Fin 5, den m
    have hGt_ne : G_t ≠ 0 := mul_ne_zero (mul_ne_zero hPAj_ne hne_poly)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m)
    -- Prove `hslice` on `u s_known = u s_base`:
    refine topSlotPropAt_lift_of_eq_pair hMA hA_w0 s_base s_known s_new hkn_ne hT_known fun y hy_eq t' ↦ ?_
    let A_t' : MvPolynomial (Fin 4) K := aeval (update X s_new (C t')) (topA Q (m3 0) (m3 1) (m3 2))
    let B_t' : MvPolynomial (Fin 4) K := aeval (update X s_new (C t')) (topB Q (m3 0) (m3 1) (m3 2))
    have hdeg_upd (F : MvPolynomial (Fin 4) K) (hF : ∀ q, F.degreeOf q ≤ 1) (q : Fin 4) :
        (aeval (update X s_new (C t')) F).degreeOf q ≤ 1 := by
      rw [F.as_sum, map_sum]
      refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
      rw [aeval_monomial]; refine (degreeOf_mul_le q _ _).trans ?_; rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
      have hfp : (μ.prod fun r e ↦ (update X s_new (C t') r) ^ e) = ∏ r : Fin 4, (update X s_new (C t') r) ^ μ r := by
        rw [Finsupp.prod]; refine Finset.prod_subset (Finset.subset_univ _) fun r _ hrn ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hrn, pow_zero]
      rw [hfp]
      have hprod_le : ∀ s : Finset (Fin 4),
          (∏ r ∈ s, (update X s_new (C t') r) ^ μ r).degreeOf q ≤ if q ∈ s then 1 else 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : ((update X s_new (C t') a) ^ μ a).degreeOf q ≤ if a = q then 1 else 0 := by
            refine (degreeOf_pow_le q _ _).trans ?_
            have hle : μ a ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support a hμ).trans (hF a)
            by_cases has : a = s_new
            · subst has; simp [degreeOf_C]
            · rw [update_of_ne has]; by_cases haq : a = q
              · subst haq; rw [degreeOf_X, ite_eq_left rfl]; omega
              · rw [degreeOf_X_of_ne (Ne.symm haq), ite_eq_right haq]; simp
          refine (degreeOf_mul_le q _ _).trans ((Nat.add_le_add h1 ih).trans ?_)
          by_cases haq : a = q
          · subst haq; simp [ha]
          · simp [haq, Ne.symm haq]
      exact (hprod_le Finset.univ).trans (by simp)
    have hAt'_ev (v : Fin 4 → K) : eval v A_t' = eval (update v s_new t') (topA Q (m3 0) (m3 1) (m3 2)) := by
      simp only [A_t', eval_aeval_wc]; congr 2; funext q; by_cases hq : q = s_new
      · subst hq; simp
      · simp [update_of_ne hq]
    have hBt'_ev (v : Fin 4 → K) : eval v B_t' = eval (update v s_new t') (topB Q (m3 0) (m3 1) (m3 2)) := by
      simp only [B_t', eval_aeval_wc]; congr 2; funext q; by_cases hq : q = s_new
      · subst hq; simp
      · simp [update_of_ne hq]
    let C_t : MvPolynomial (Fin 3) K :=
      clearDen4 (topB Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
        clearDen4 A_t' (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) -
      clearDen4 B_t' (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q)) *
        clearDen4 (topA Q (m3 0) (m3 1) (m3 2)) (fun q ↦ num (i.succAbove q)) (fun q ↦ den (i.succAbove q))
    have hCt_zero : C_t = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGt_ne fun t ht ↦ ?_
      simp only [G_t, map_mul, map_sub, map_prod, eval_C, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
        Finset.mem_univ, true_implies] at ht
      obtain ⟨⟨_, ⟨htx, hty⟩⟩, hden_t⟩ := ht
      obtain ⟨hbot_t, hreg_t, hz_t⟩ := hη_ok t hden_t
      set z : Fin 5 → K := fun m ↦ eval t (num m) / eval t (den m)
      have hdi : α - c * t (proj s_new) ≠ 0 := fun h0 ↦ hden_t (i.succAbove s_new) (by rw [hden_i, h0, mul_zero])
      have hdj : α - c' * t p_x - c * t (proj s_new) ≠ 0 := fun h0 ↦ hden_t (j.succAbove s_new) (by rw [hden_j, h0, mul_zero])
      have hzne : z (j.succAbove s_new) ≠ z (i.succAbove s_new) := by
        dsimp only [z]; rw [hz_j t hdj, hz_i t s_new hdi]
        intro heq
        have h1 : u * (t (proj s_new) - t p_x) / (α * (α - c' * t p_x - c * t (proj s_new))) =
            u * t (proj s_new) / (α * (α - c * t (proj s_new))) := by linear_combination -heq
        rw [div_eq_div_iff (mul_ne_zero hα hdj) (mul_ne_zero hα hdi)] at h1
        have h2 : α * u * t p_x * ((c + c') * t (proj s_new) - α) = 0 := by linear_combination h1
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα hu) htx) hty h2
      have hcr0 := pole_r1_cross_zero h hα (ηF t) hbot_t hreg_t i j
      dsimp only at hcr0
      have hci : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
          poleDW Q m3 (i.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
            (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
              m3 0, m3 1, m3 2] (i.succAbove q) (ηF t)))) =
          (fun q ↦ eval t (num (i.succAbove q)) / eval t (den (i.succAbove q))) :=
        funext fun q ↦ hz_t (i.succAbove q)
      have hcj : (fun q ↦ -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
          poleDW Q m3 (j.succAbove q) (ηF t) / (eval m3 (allDegAlpha Q) *
            (eval m3 (allDegAlpha Q) + poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)),
              m3 0, m3 1, m3 2] (j.succAbove q) (ηF t)))) =
          (fun q ↦ eval t (num (j.succAbove q)) / eval t (den (j.succAbove q))) :=
        funext fun q ↦ hz_t (j.succAbove q)
      rw [hci, hcj] at hcr0
      have hv_eq : (fun q ↦ z (j.succAbove q)) = update (fun q ↦ z (i.succAbove q)) s_new (z (j.succAbove s_new)) := by
        funext q; by_cases hq : q = s_new
        · subst hq; simp
        · simp [update_of_ne hq, hsame q hq]
      rw [hv_eq] at hcr0
      have hpt := topSlotPropAt_point_of_ne hMA s_new hzne hcr0 t'
      have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
      have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
      simp only [C_t, map_sub, map_mul,
        eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
        eval_clearDen4 hAt'_deg _ _ t (fun q ↦ hden_t _),
        eval_clearDen4 hBt'_deg _ _ t (fun q ↦ hden_t _),
        eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ t (fun q ↦ hden_t _),
        hAt'_ev, hBt'_ev]
      linear_combination (∏ q : Fin 4, eval t (den (i.succAbove q))) ^ 2 * hpt
    -- Now prove the `3`-variable polynomial `Q3(v) := B(v ∘ proj) * A(update (v ∘ proj) s_new t') - ... = 0`!
    let Q3 : MvPolynomial (Fin 3) K :=
      aeval (fun q ↦ X (proj q)) (topB Q (m3 0) (m3 1) (m3 2)) *
        aeval (fun q ↦ X (proj q)) A_t' -
      aeval (fun q ↦ X (proj q)) B_t' *
        aeval (fun q ↦ X (proj q)) (topA Q (m3 0) (m3 1) (m3 2))
    let G3 : MvPolynomial (Fin 3) K := ∏ k : Fin 3, (C u + C (α * c) * (C τ - X k))
    have hG3_ne : G3 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ by
      have := congrArg (eval (fun _ ↦ τ)) h0; simp [hu] at this
    have hQ3_zero : Q3 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun v hv ↦ ?_
      simp only [G3, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
        map_add, map_mul, map_sub, eval_C, eval_X] at hv
      have hinv (k : Fin 3) := (mobius_hit_and_ne (c := -c) hα hu).1 (v k) (by simpa [sub_eq_add_neg] using hv k)
      let tv : Fin 3 → K := fun k ↦ α ^ 2 * (τ - v k) / (u + α * c * (τ - v k))
      have htv_den (q : Fin 4) : eval tv (den (i.succAbove q)) ≠ 0 := by
        rw [hden_i]; exact mul_ne_zero hα (by simpa [tv, sub_eq_add_neg] using (hinv (proj q)).1)
      have h0 := congrArg (eval tv) hCt_zero
      have hAt'_deg : ∀ q, A_t'.degreeOf q ≤ 1 := hdeg_upd _ (topA_degreeOf_le hMA _ _ _)
      have hBt'_deg : ∀ q, B_t'.degreeOf q ≤ 1 := hdeg_upd _ (topB_degreeOf_le hMA _ _ _)
      simp only [C_t, map_sub, map_mul, map_zero,
        eval_clearDen4 (topB_degreeOf_le hMA _ _ _) _ _ tv htv_den,
        eval_clearDen4 hAt'_deg _ _ tv htv_den,
        eval_clearDen4 hBt'_deg _ _ tv htv_den,
        eval_clearDen4 (topA_degreeOf_le hMA _ _ _) _ _ tv htv_den,
        hAt'_ev, hBt'_ev] at h0
      have hcoord : (fun q ↦ eval tv (num (i.succAbove q)) / eval tv (den (i.succAbove q))) = v ∘ proj := by
        funext q; rw [hz_i tv q (by simpa [tv, sub_eq_add_neg] using (hinv (proj q)).1)]
        simpa [tv, sub_eq_add_neg] using (hinv (proj q)).2
      rw [hcoord] at h0
      have hfac := (mul_eq_zero.mp (show (∏ q : Fin 4, eval tv (den (i.succAbove q))) ^ 2 *
          (eval (v ∘ proj) (topB Q (m3 0) (m3 1) (m3 2)) *
            eval (update (v ∘ proj) s_new t') (topA Q (m3 0) (m3 1) (m3 2)) -
          eval (update (v ∘ proj) s_new t') (topB Q (m3 0) (m3 1) (m3 2)) *
            eval (v ∘ proj) (topA Q (m3 0) (m3 1) (m3 2))) = 0 by linear_combination h0)).resolve_left
        (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun q _ ↦ htv_den q))
      simp only [Q3, map_sub, map_mul, eval_aeval_wc, eval_X, hAt'_ev, hBt'_ev]
      exact hfac
    -- Extract `v : Fin 3 → K` with `v ∘ proj = y` (since `proj` is surjective and `y s_known = y s_base`!):
    let inv (k : Fin 3) : Fin 4 := Classical.choose (hproj_surj k)
    have hinv_spec (k : Fin 3) : proj (inv k) = k := Classical.choose_spec (hproj_surj k)
    let vy : Fin 3 → K := fun k ↦ y (inv k)
    have hvy_eq : vy ∘ proj = y := by
      funext q; dsimp only [Function.comp_apply, vy]
      have hsame_p : proj (inv (proj q)) = proj q := hinv_spec (proj q)
      rcases hproj_fib (inv (proj q)) q hsame_p with hqq | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hqq]
      · rw [h1, h2, hy_eq]
      · rw [h1, h2, hy_eq]
    have h0 := congrArg (eval vy) hQ3_zero
    simp only [Q3, map_sub, map_mul, eval_aeval_wc, hAt'_ev, hBt'_ev, map_zero] at h0
    have hv_comp : (fun q : Fin 4 ↦ eval vy (X (proj q))) = y := by
      funext q; simpa using congrFun hvy_eq q
    rw [hv_comp] at h0; exact sub_eq_zero.mp h0
  -- Finally apply `diag_deriv_zero_of_rational_param` on `(i, j, r₀)` with `S_diff = {s_new}`!
  let Gy : MvPolynomial (Fin 1) K := C u + C (α * c) * (C τ - X 0)
  have hGy_ne : Gy ≠ 0 := by
    intro h0; have := congrArg (eval (fun _ : Fin 1 ↦ τ)) h0; simp [Gy, hu] at this
  let t_of_y : K → Fin 3 → K := fun y _ ↦ α ^ 2 * (τ - y) / (u + α * c * (τ - y))
  have hty : ∀ y : K, eval (fun _ ↦ y) Gy ≠ 0 →
      (∀ q : Fin 4, eval (t_of_y y) (den (i.succAbove q)) ≠ 0) ∧
      ∀ q : Fin 4, eval (t_of_y y) (num (i.succAbove q)) / eval (t_of_y y) (den (i.succAbove q)) = y := by
    intro y hy
    have hd : u - α * (-c) * (τ - y) ≠ 0 := by simpa [Gy, sub_eq_add_neg] using hy
    obtain ⟨hden_w, hf_w⟩ := (mobius_hit_and_ne (c := -c) hα hu).1 y hd
    have hden_w' : α - c * (α ^ 2 * (τ - y) / (u + α * c * (τ - y))) ≠ 0 := by
      simpa [sub_eq_add_neg] using hden_w
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [hden_i]; exact mul_ne_zero hα hden_w'
    · rw [hz_i _ _ hden_w']; simpa [t_of_y, sub_eq_add_neg] using hf_w
  refine ⟨Gy, hGy_ne, diag_deriv_zero_of_rational_param h hα {s_new} (fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]; exact hT_new) r₀ i j
    (fun q hq ↦ hsame q (fun heq ↦ hq (heq ▸ Finset.mem_singleton_self s_new)))
    hMj ηF num den hden_ne hη_ok (tj_of_w w1) htj_den htj_A Gy hGy_ne t_of_y hty⟩

/-! #### Closing the 3 `Star 0` Canonical Pairs: `(0, 2)`, `(0, 1)`, `(1, 2)` -/

/-- **Shared `Star 0` `C[0] = C[1]` Test (single-vertex witnesses `e(1,0,0,0,0), e(1,0,1,0,0), e(1,0,0,1,0), e(1,0,0,0,1)`):**
evaluates `poleDW` (all 0!) and `poleCW` at `0, 1` for any `Star 0` pair `(r₁, r₂) ∈ {(0,2), (0,1), (1,2)}`! -/
private theorem star0_c01_witnesses {Q : MvPolynomial (Vertex 4) K} {r₁ r₂ : Fin 6}
    (hp : IsPairW2 Q r₁ r₂) (h12 : r₁ ≠ r₂)
    (hr1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2) (hr2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2)
    (m3 : Fin 3 → K) (x : Fin 4 → K) :
    let w1 : Vertex 5 → K := e5W ![true, false, false, false, false]
    let w2 : Vertex 5 → K := e5W ![true, false, true, false, false]
    let w3 : Vertex 5 → K := e5W ![true, false, false, true, false]
    let w4 : Vertex 5 → K := e5W ![true, false, false, false, true]
    (∀ m : Fin 5, poleDW Q m3 m w1 = 0 ∧ poleDW Q m3 m w2 = 0 ∧ poleDW Q m3 m w3 = 0 ∧ poleDW Q m3 m w4 = 0) ∧
    (poleCW Q x 0 w1 = 0 ∧ poleCW Q x 1 w1 = eval (poleZ x) (pderiv (singV 0) (pderiv top4V Q)) ∧
     poleCW Q x 0 w2 = 0 ∧ poleCW Q x 1 w2 = eval (poleZ x) (pderiv (w2V 5) (pderiv top4V Q)) ∧
     poleCW Q x 0 w3 = 0 ∧ poleCW Q x 1 w3 = eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q)) ∧
     poleCW Q x 0 w4 = 0 ∧ poleCW Q x 1 w4 = eval (poleZ x) (pderiv (w2V 3) (pderiv top4V Q))) := by
  intro w1 w2 w3 w4
  refine ⟨fun m ↦ ?_, ?_⟩
  · dsimp only [w1, w2, w3, w4]
    simp only [poleDW_e5W_pair hp h12]
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;> fin_cases m <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
  · dsimp only [w1, w2, w3, w4]
    simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff])

/-- **Closure of Pair `(0, 2)`:** 4×4 Cramer on `face 0` and `face 1`!
- If ANY of `c1_0, c2_5, c2_4, c2_3 ≠ 0`: 5-col `topSlotPropAt_of_cramer4_and_c_diff` kills `TopSlotPropAt Q 0`,
  then `diag_deriv_zero_of_surj_face` on `(i = 1, j = 0, r₀ = 0)` kills `w2MidPolyQ Q 0 = 0`!
- If ALL 4 vanish (`z_0 = z_1` identically!): `diag_deriv_zero_of_surj_face` on `(i = 1, j = 2, r₀ = 0)`
  with `hT1` kills `w2MidPolyQ Q 0 = 0`! -/
private theorem false_of_pair_02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp : IsPairW2 Q 0 2) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hT1 : ∀ p q r : K, TopSlotPropAt Q p q r 1 :=
    topSlotPropAt_one_of_stars_ne h
      (Or.inr (Or.inl (by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1))) (Or.inl hp.1)
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols4 : Fin 4 → Vertex 5 → K :=
    ![e5W ![false, true, true, false, false],
      e5W ![false, true, false, true, false],
      e5W ![false, false, true, true, false],
      e5W ![false, false, true, false, true]]
  have hcols_bot (k : Fin 4) : cols4 k bot5W = 0 := by fin_cases k <;> (dsimp [cols4]; apply e5W_bot_of_wt_pos; decide)
  have hdet01 (m3 : Fin 3 → K) (hu0 : eval m3 (w2MidPolyQ Q 0) ≠ 0) :
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((1 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((0 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      poleDW Q m3 0 (cols4 2) = -eval m3 (w2MidPolyQ Q 0) ∧
      poleDW Q m3 1 (cols4 2) = -eval m3 (w2MidPolyQ Q 0) := by
    have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [det_fin_four_wc]
      have hi : (1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧
          (1 : Fin 5).succAbove 2 = 3 ∧ (1 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, cols4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]; exact hu0
    · rw [det_fin_four_wc]
      have hi : (0 : Fin 5).succAbove 0 = 1 ∧ (0 : Fin 5).succAbove 1 = 2 ∧
          (0 : Fin 5).succAbove 2 = 3 ∧ (0 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, cols4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]; exact hu0
    · simp only [cols4, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, Matrix.cons_val_zero, Matrix.cons_val_one, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
    · simp only [cols4, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, Matrix.cons_val_zero, Matrix.cons_val_one, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
  apply hp.1
  by_cases hc_ne : cPolyW2 Q (singV 0) ≠ 0 ∨ cPolyW2 Q (w2V 5) ≠ 0 ∨
      cPolyW2 Q (w2V 4) ≠ 0 ∨ cPolyW2 Q (w2V 3) ≠ 0
  · -- Branch 1: `C[0] ≠ C[1]` → `TopSlotPropAt Q 0` → `O(ε¹)` on `(i = 1, j = 0, r₀ = 0)`!
    have hrun (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
        (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
          ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 w) :
        w2MidPolyQ Q 0 = 0 := by
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 0
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨⟨hα, hu0⟩, hAw0⟩, hPm⟩ := hm3
      rw [hHw0_ev] at hAw0
      obtain ⟨hd1, hd0, hD0, hD1⟩ := hdet01 m3 hu0
      obtain ⟨w, hwb, hwk, hwc⟩ := hw_fn m3 hα hPm
      have hT0 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0 :=
        topSlotPropAt_of_cramer4_and_c_diff h hα hAw0 0 1 0
          (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
          cols4 hcols_bot hd1 hd0 2 (by rw [(show (0 : Fin 5).succAbove 0 = 1 by decide),
            (show (1 : Fin 5).succAbove 0 = 0 by decide), hD1, hD0])
          (by rw [(show (1 : Fin 5).succAbove 0 = 0 by decide), hD0]; exact neg_ne_zero.mpr hu0)
          w hwb (hwk _) (hwk _) (by rw [(show (0 : Fin 5).succAbove 0 = 1 by decide),
            (show (1 : Fin 5).succAbove 0 = 0 by decide)]; exact hwc)
      obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank_Md hα (1 : Fin 5).succAbove cols4 hcols_bot hd1
      obtain ⟨G0, hG0, hsol0⟩ := exists_eta_of_rank_Md hα (0 : Fin 5).succAbove cols4 hcols_bot hd0
      obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG0 (topA_ne_zero_of_allDegA_ne hMA hAw0))
      rw [map_mul, mul_ne_zero_iff] at hy0
      obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol0 y0 hy0.1
      exact diag_deriv_zero_of_surj_face h hα {0} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT0)
        0 1 0 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 0) hq)
        (by decide) cols4 hcols_bot G1 hG1
        (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol1 y hy; ⟨xK, hreg, hz⟩)
        tj htj_reg (by simp_rw [htj_z]; exact hy0.2)
    rcases hc_ne with hne | hne | hne | hne
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).1, by
        rw [hw.2.1, hw.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.1, by
        rw [hw.2.2.2.1, hw.2.2.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.2.1, by
        rw [hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.2.2, by
        rw [hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
  · -- Branch 2: ALL 4 vanish (`z_0 = z_1` identically on `cols4`!) → `O(ε¹)` on `(i = 1, j = 2, r₀ = 0)` with `hT1`!
    push Not at hc_ne
    refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 0
      (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) fun m3 hm3 ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hm3
    obtain ⟨⟨hα, hu0⟩, hAw0⟩ := hm3
    rw [hHw0_ev] at hAw0
    obtain ⟨hd1, _, _, _⟩ := hdet01 m3 hu0
    obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank_Md hα (1 : Fin 5).succAbove cols4 hcols_bot hd1
    -- Show `z 1 = z 0` for all `η = e₅(bot5W) + ∑ k, t k • cols4 k`!
    have hD_01 (k : Fin 4) : poleDW Q m3 1 (cols4 k) = poleDW Q m3 0 (cols4 k) := by
      have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
      fin_cases k <;> (dsimp [cols4]; simp [hD, ins_w2V_eq_vec, v5_eq_iff])
    have hC_01 (k : Fin 4) :
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (cols4 k) =
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 (cols4 k) := by
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
        have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hα
      have hc25 := hget0 (w2V 5) hc_ne.2.1
      have hc24 := hget0 (w2V 4) hc_ne.2.2.1
      have hc23 := hget0 (w2V 3) hc_ne.2.2.2
      fin_cases k <;> (dsimp [cols4]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc25, hc24, hc23])
    -- Pick `tj` from `hsol1` where `A(y 0, y 0, y 2, y 3) ≠ 0`!
    have hA_eq_ne : aeval (![X 0, X 0, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
      aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
    obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1 hA_eq_ne)
    rw [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy1
    obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol1 y1 hy1.1
    have htj_face2 : (fun q : Fin 4 ↦
        -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
          poleDW Q m3 ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) /
            (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M)))) =
        ![y1 0, y1 0, y1 2, y1 3] := by
      have h10_D : poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleDW Q m3 0 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_01 k]
      have h10_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_01 k]
      funext q; fin_cases q
      · exact htj_z 0
      · rw [show (2 : Fin 5).succAbove = ![0, 1, 3, 4] by decide]; simp only [vec4_mk1_wc]; rw [h10_D, h10_C]; exact htj_z 0
      · exact htj_z 2
      · exact htj_z 3
    refine diag_deriv_zero_of_surj_face h hα {1} (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]; exact hT1 _ _ _) 0 1 2
      (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 1) hq)
      (by decide) cols4 hcols_bot G1 hG1
      (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol1 y hy; ⟨xK, hreg, hz⟩)
      tj htj_reg (by dsimp only; rw [htj_face2]; intro h0; apply hy1.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)

/-- **Closure of Pair `(0, 1)`:**
- Branch 1 (`C[0] ≠ C[1]`): 4-col `r₁`-upgrade upgrades BOTH `face 3` and `face 2` to surjective onto `K⁴`
  → `face 3` vs `face 2` kills `TopSlotPropAt Q 2` → `O(ε¹)` on `(3, 2, r₀ = 1)` kills `w2MidPolyQ Q 1 = 0`!
- Branch 2a (`C[0] = C[1]`, `r₂`-upgrade `c1_1, c1_2, c2_2` not all 0): `face 1` surjective (`z_0 = z_1`)
  → `O(ε¹)` on `(1, 2, r₀ = 0)` with `hT1` kills `w2MidPolyQ Q 0 = 0`!
- Branch 2b (`C[0] = C[1]` and `c1_1 = c1_2 = c2_2 = 0`): `kappa_curve_diag_kill` on `(3, 2, r₀ = 1)` kills `w2MidPolyQ Q 1 = 0`! -/
private theorem false_of_pair_01 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp : IsPairW2 Q 0 1) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hT1 : ∀ p q r : K, TopSlotPropAt Q p q r 1 :=
    topSlotPropAt_one_of_stars_ne h
      (Or.inl (by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)) (Or.inl hp.1)
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols3 : Fin 3 → Vertex 5 → K :=
    ![e5W ![false, false, true, false, true],
      e5W ![false, true, false, false, true],
      e5W ![false, true, false, true, false]]
  have hcols_bot (k : Fin 3) : cols3 k bot5W = 0 := by fin_cases k <;> (dsimp [cols3]; apply e5W_bot_of_wt_pos; decide)
  -- `poleDW` on `cols3`: `m=0: [-u,0,0], m=1: [-u,0,0], m=2: [0,-u,0], m=3: [u,-u,0], m=4: [0,0,-u]`!
  have hD_c3 (m3 : Fin 3 → K) :
      let u := eval m3 (w2MidPolyQ Q 0)
      poleDW Q m3 0 (cols3 0) = -u ∧ poleDW Q m3 0 (cols3 1) = 0 ∧ poleDW Q m3 0 (cols3 2) = 0 ∧
      poleDW Q m3 1 (cols3 0) = -u ∧ poleDW Q m3 1 (cols3 1) = 0 ∧ poleDW Q m3 1 (cols3 2) = 0 ∧
      poleDW Q m3 2 (cols3 0) = 0 ∧ poleDW Q m3 2 (cols3 1) = -u ∧ poleDW Q m3 2 (cols3 2) = 0 ∧
      poleDW Q m3 3 (cols3 0) = u ∧ poleDW Q m3 3 (cols3 1) = -u ∧ poleDW Q m3 3 (cols3 2) = 0 ∧
      poleDW Q m3 4 (cols3 0) = 0 ∧ poleDW Q m3 4 (cols3 1) = 0 ∧ poleDW Q m3 4 (cols3 2) = -u := by
    have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
    dsimp [cols3]
    simp only [hD]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
  by_cases hc_ne : cPolyW2 Q (singV 0) ≠ 0 ∨ cPolyW2 Q (w2V 5) ≠ 0 ∨
      cPolyW2 Q (w2V 4) ≠ 0 ∨ cPolyW2 Q (w2V 3) ≠ 0
  · -- Branch 1: `C[0] ≠ C[1]` → `face 3` and `face 2` BOTH surjective → kill `TopSlotPropAt Q 2` → `O(ε¹)` on `(3, 2, r₀ = 1)`!
    apply (show w2MidPolyQ Q 1 ≠ 0 by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)
    have hrun (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
        (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
          ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 w ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w) :
        w2MidPolyQ Q 1 = 0 := by
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 1
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨⟨hα, hu0⟩, hAw0⟩, hPm⟩ := hm3
      rw [hHw0_ev] at hAw0
      obtain ⟨w, hwb, hwk, hwc⟩ := hw_fn m3 hα hPm
      have hD := hD_c3 m3
      let vs : Fin 4 → Vertex 5 → K := ![cols3 0, cols3 1, cols3 2, w]
      have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
        fin_cases k
        · exact hcols_bot 0
        · exact hcols_bot 1
        · exact hcols_bot 2
        · exact hwb
      let r1 : Fin 4 → K := ![1, 0, 0, -1]
      -- Upgrade `face 3 = [0, 1, 2, 4]` (reordered `[0, 2, 4, 1]`):
      let idx3p : Fin 4 → Fin 5 := ![0, 2, 4, 1]
      have hM3_3 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx3p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, idx3p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
        have : -((eval m3 (w2MidPolyQ Q 0)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu0)
        convert this using 1; ring
      have hrel3 (j : Fin 4) : ∑ k : Fin 4, r1 k * poleDW Q m3 (idx3p k) (vs j) = 0 := by
        rw [Fin.sum_univ_four]; fin_cases j <;> simp [r1, idx3p, vs, hD, hwk]
      obtain ⟨G3p, hG3p, hsol3p⟩ := exists_eta_of_rank3_upgrade hα idx3p vs hvs_bot (fun k ↦ hwk _) hM3_3
        r1 rfl hrel3 ⟨0, 3, by simp [r1], by simp [r1], hwc⟩
      -- Upgrade `face 2 = [0, 1, 3, 4]` (reordered `[0, 3, 4, 1]`):
      let idx2p : Fin 4 → Fin 5 := ![0, 3, 4, 1]
      have hM3_2 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx2p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, idx2p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
        have : -((eval m3 (w2MidPolyQ Q 0)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu0)
        convert this using 1; ring
      have hrel2 (j : Fin 4) : ∑ k : Fin 4, r1 k * poleDW Q m3 (idx2p k) (vs j) = 0 := by
        rw [Fin.sum_univ_four]; fin_cases j <;> simp [r1, idx2p, vs, hD, hwk]
      obtain ⟨G2p, hG2p, hsol2p⟩ := exists_eta_of_rank3_upgrade hα idx2p vs hvs_bot (fun k ↦ hwk _) hM3_2
        r1 rfl hrel2 ⟨0, 3, by simp [r1], by simp [r1], hwc⟩
      let σ : Fin 4 → Fin 4 := ![0, 2, 3, 1]
      have hσ_inj : Function.Injective σ := by decide
      let G3 : MvPolynomial (Fin 4) K := rename σ G3p
      let G2 : MvPolynomial (Fin 4) K := rename σ G2p
      obtain ⟨y2, hy2⟩ := CubeType.exists_eval_ne_zero_iff.mpr
        (mul_ne_zero (rename_ne_zero_of_inj hG2p σ hσ_inj) (topA_ne_zero_of_allDegA_ne hMA hAw0))
      rw [map_mul, eval_rename, mul_ne_zero_iff] at hy2
      obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol2p (y2 ∘ σ) hy2.1
      have htj_face2 : (fun q : Fin 4 ↦
          -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
            poleDW Q m3 ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) /
              (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                  ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M)))) = y2 := by
        funext q; fin_cases q
        · exact htj_z 0
        · exact htj_z 3
        · exact htj_z 1
        · exact htj_z 2
      have hsurj3 : ∀ y : Fin 4 → K, eval y G3 ≠ 0 →
          ∃ xK : Fin 4 → K,
            (∀ m : Fin 5, eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] m
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M) ≠ 0) ∧
            (∀ q : Fin 4, -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M) /
                (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                  poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                    ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M))) = y q) := by
        intro y hy; rw [eval_rename] at hy
        obtain ⟨xK, _, hreg, hz⟩ := hsol3p (y ∘ σ) hy
        refine ⟨xK, hreg, fun q ↦ ?_⟩; fin_cases q
        · exact hz 0
        · exact hz 3
        · exact hz 1
        · exact hz 2
      have hT2 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 2 :=
        topSlotPropAt_of_surj_face_pair h hα ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) 2 3 2
          (fun q _ hq2 ↦ by fin_cases q <;> first | decide | exact absurd rfl hq2)
          vs hvs_bot 0 (by
            show poleDW Q m3 ((2 : Fin 5).succAbove 2) (cols3 0) ≠ poleDW Q m3 ((3 : Fin 5).succAbove 2) (cols3 0)
            rw [(show (2 : Fin 5).succAbove 2 = 3 by decide), (show (3 : Fin 5).succAbove 2 = 2 by decide),
              hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.1]; exact hu0)
          G3 (rename_ne_zero_of_inj hG3p σ hσ_inj) hsurj3 tj htj_reg (by dsimp only; rw [htj_face2]; exact hy2.2)
      exact diag_deriv_zero_of_surj_face h hα {2} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT2)
        1 3 2 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 2) hq)
        (by decide) vs hvs_bot G3 (rename_ne_zero_of_inj hG3p σ hσ_inj) hsurj3 tj htj_reg
        (by dsimp only; rw [htj_face2]; exact hy2.2)
    rcases hc_ne with hne | hne | hne | hne
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).1, by
        rw [hw.2.1, hw.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.1, by
        rw [hw.2.2.2.1, hw.2.2.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.2.1, by
        rw [hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.2.2, by
        rw [hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
  · -- Branch 2: `C[0] = C[1]` (`c1_0 = c2_5 = c2_4 = c2_3 = 0`)!
    push Not at hc_ne
    by_cases hr2_ne : cPolyW2 Q (singV 1) ≠ 0 ∨ cPolyW2 Q (singV 2) ≠ 0 ∨ cPolyW2 Q (w2V 2) ≠ 0
    · -- Branch 2a: `r₂`-upgrade on `face 1 = [0, 2, 3, 4]` (reordered `[0, 2, 4, 3]`, `r₂ = [-1, 1, 0, -1]`)
      -- → `O(ε¹)` on `(i = 1, j = 2, r₀ = 0)` with `hT1`!
      apply hp.1
      have hrun2 (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
          (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
            ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w =
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 w ∧
              ∃ a b : Fin 5, a ∈ ({0, 2, 3} : Finset (Fin 5)) ∧ b ∈ ({0, 2, 3} : Finset (Fin 5)) ∧
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] a w ≠
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] b w) :
          w2MidPolyQ Q 0 = 0 := by
        refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 0
          (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
        simp only [map_mul, mul_ne_zero_iff] at hm3
        obtain ⟨⟨⟨hα, hu0⟩, hAw0⟩, hPm⟩ := hm3
        rw [hHw0_ev] at hAw0
        obtain ⟨w, hwb, hwk, hwc01, a, b, ha, hb, hab⟩ := hw_fn m3 hα hPm
        have hD := hD_c3 m3
        let vs : Fin 4 → Vertex 5 → K := ![cols3 0, cols3 1, cols3 2, w]
        have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
          fin_cases k
          · exact hcols_bot 0
          · exact hcols_bot 1
          · exact hcols_bot 2
          · exact hwb
        let idx1p : Fin 4 → Fin 5 := ![0, 2, 4, 3]
        have hM3 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx1p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
          rw [Matrix.det_fin_three]
          simp only [Matrix.of_apply, idx1p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
          have : -((eval m3 (w2MidPolyQ Q 0)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu0)
          convert this using 1; ring
        let r2 : Fin 4 → K := ![-1, 1, 0, -1]
        have hrel (j : Fin 4) : ∑ k : Fin 4, r2 k * poleDW Q m3 (idx1p k) (vs j) = 0 := by
          rw [Fin.sum_univ_four]; fin_cases j <;> simp [r2, idx1p, vs, hD, hwk] <;> ring
        have hdist : ∃ i₁ i₂ : Fin 4, r2 i₁ ≠ 0 ∧ r2 i₂ ≠ 0 ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx1p i₁) (vs 3) ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx1p i₂) (vs 3) := by
          have hmem (m : Fin 5) (hm : m ∈ ({0, 2, 3} : Finset (Fin 5))) : ∃ k : Fin 4, idx1p k = m ∧ r2 k ≠ 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact ⟨0, rfl, by simp [r2]⟩
            · exact ⟨1, rfl, by simp [r2]⟩
            · exact ⟨3, rfl, by simp [r2]⟩
          obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
          exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
        obtain ⟨G1p, hG1p, hsol1p⟩ := exists_eta_of_rank3_upgrade hα idx1p vs hvs_bot (fun k ↦ hwk _) hM3
          r2 rfl hrel hdist
        let σ : Fin 4 → Fin 4 := ![0, 1, 3, 2]
        have hσ_inj : Function.Injective σ := by decide
        let G1 : MvPolynomial (Fin 4) K := rename σ G1p
        have hG1_ne : G1 ≠ 0 := rename_ne_zero_of_inj hG1p σ hσ_inj
        -- Show `z 1 = z 0` for all `ηF t` on `vs`:
        have hD_01 (k : Fin 4) : poleDW Q m3 1 (vs k) = poleDW Q m3 0 (vs k) := by
          fin_cases k <;> simp [vs, hD, hwk]
        have hC_01 (k : Fin 4) :
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (vs k) =
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 (vs k) := by
          set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
          have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
            have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left hα
          have hc24 := hget0 (w2V 4) hc_ne.2.2.1; have hc23 := hget0 (w2V 3) hc_ne.2.2.2
          fin_cases k
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff]
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff, hc23]
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff, hc24]
          · exact hwc01
        have hA_eq_ne : aeval (![X 0, X 0, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
          aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
        obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1_ne hA_eq_ne)
        rw [map_mul, eval_rename, eval_aeval_wc, mul_ne_zero_iff] at hy1
        obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol1p (y1 ∘ σ) hy1.1
        have htj_face2 : (fun q : Fin 4 ↦
            -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) /
                (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                  poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                    ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M)))) =
            ![y1 0, y1 0, y1 2, y1 3] := by
          have h10_D : poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) =
              poleDW Q m3 0 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) := by
            rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_01 k]
          have h10_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) =
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) := by
            rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_01 k]
          funext q; fin_cases q
          · exact htj_z 0
          · rw [show (2 : Fin 5).succAbove = ![0, 1, 3, 4] by decide]; simp only [vec4_mk1_wc]; rw [h10_D, h10_C]; exact htj_z 0
          · exact htj_z 3
          · exact htj_z 2
        refine diag_deriv_zero_of_surj_face h hα {1} (fun q hq ↦ by
            rw [Finset.mem_singleton.mp hq]; exact hT1 _ _ _) 0 1 2
          (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 1) hq)
          (by decide) vs hvs_bot G1 hG1_ne (fun y hy ↦ by
            rw [eval_rename] at hy; obtain ⟨xK, _, hreg, hz⟩ := hsol1p (y ∘ σ) hy
            refine ⟨xK, hreg, fun q ↦ ?_⟩; fin_cases q
            · exact hz 0
            · exact hz 1
            · exact hz 3
            · exact hz 2)
          tj htj_reg (by dsimp only; rw [htj_face2]; intro h0; apply hy1.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)
      have hC_w (x : Fin 4 → K) (m : Fin 5) (w : Vertex 5) := poleCW_e5W_split Q x m w
      have hD_w (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) := poleDW_e5W_pair hp (by decide) m3 m w
      rcases hr2_ne with hne | hne | hne
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        have hc10 : eval (poleZ x) (pderiv (singV 0) (pderiv top4V Q)) = 0 := by
          have h0 := congrArg (eval m3) hc_ne.1; rw [eval_cPolyW2 hMA _ m3 hα, map_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left hα
        -- Witness `e(0,0,1,0,0)`: `C` on `[0,1,2,3] = [c1_1, c1_1, 0, c1_2]`!
        refine ⟨e5W ![false, false, true, false, false], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          0, 2, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        -- Witness `e(0,0,0,1,0)`: `C` on `[0,1,2,3] = [c1_2, c1_2, c1_2, 0]`!
        refine ⟨e5W ![false, false, false, true, false], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          0, 3, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
        have hc25 : eval (poleZ x) (pderiv (w2V 5) (pderiv top4V Q)) = 0 := by
          have h0 := congrArg (eval m3) hc_ne.2.1; rw [eval_cPolyW2 hMA _ m3 hα, map_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left hα
        -- Witness `e(0,1,1,0,0)`: `C` on `[0,1,2,3] = [c2_5=0, 0, 0, c2_2]`!
        refine ⟨e5W ![false, true, true, false, false], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          2, 3, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]; exact hc25.symm
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]
    · -- Branch 2b: `c1_0=c1_1=c1_2=c2_2=c2_3=c2_4=c2_5=0` → `kappa_curve_diag_kill` on `(3, 2, r₀ = 1)`!
      push Not at hr2_ne
      apply (show w2MidPolyQ Q 1 ≠ 0 by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 1
        (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨hα, hu0⟩, hAw0⟩ := hm3
      rw [hHw0_ev] at hAw0
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
        have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hα
      have hc22 := hget0 (w2V 2) hr2_ne.2.2; have hc23 := hget0 (w2V 3) hc_ne.2.2.2
      have hc24 := hget0 (w2V 4) hc_ne.2.2.1
      have hD := hD_c3 m3
      have hC_m (m : Fin 5) (k : Fin 3) : poleCW Q x m (cols3 k) =
          match m, k with
          | 0, 0 => eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q))
          | 1, 0 => eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q))
          | 2, 1 => eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q))
          | 3, 0 => eval (poleZ x) (pderiv (w2V 0) (pderiv top4V Q))
          | 3, 1 => eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q))
          | 4, 2 => eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q))
          | _, _ => 0 := by
        fin_cases m <;> fin_cases k <;>
          (dsimp [cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six];
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc22, hc23, hc24])
      dsimp only [x] at hC_m
      refine kappa_curve_diag_kill h hα hAw0 1 3 2 0 1 2 (by decide) (hT1 _ _ _)
        (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
        (by decide) cols3 hcols_bot (eval m3 (w2MidPolyQ Q 0))
        (eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q)))
        (eval (poleZ x) (pderiv (w2V 0) (pderiv top4V Q))) hu0
        ![0, 0, 1, 2]
        (fun k ↦ by fin_cases k; exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩)
        (by decide) (by decide) 0 (by decide)
        (fun t q ↦ by
          have hi : (3 : Fin 5).succAbove = ![0, 1, 2, 4] := by decide
          rw [Fin.sum_univ_three, hi]; fin_cases q <;> simp [vec4_mk0_wc, vec4_mk1_wc, vec4_mk2_wc, vec4_mk3_wc, hD] <;> ring)
        (fun t q ↦ by
          have hi : (3 : Fin 5).succAbove = ![0, 1, 2, 4] := by decide
          rw [Fin.sum_univ_three, hi]; fin_cases q <;> (simp only [vec4_mk0_wc, vec4_mk1_wc, vec4_mk2_wc, vec4_mk3_wc, hC_m]; dsimp only [x]; ring))
        (fun t ↦ by rw [Fin.sum_univ_three, (show (2 : Fin 5).succAbove 2 = 3 by decide)]; simp [hD]; ring)
        (fun t ↦ by rw [Fin.sum_univ_three, (show (2 : Fin 5).succAbove 2 = 3 by decide)]; simp only [hC_m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc]; dsimp only [x]; ring)

/-- **Closure of Pair `(1, 2)`:**
- Branch 1 (`C[0] ≠ C[1]`): 4-col `r₁`-upgrade upgrades BOTH `face 3` and `face 4` to surjective onto `K⁴`
  → `face 3` vs `face 4` kills `TopSlotPropAt Q 3` → `O(ε¹)` on `(3, 4, r₀ = 2)` kills `w2MidPolyQ Q 2 = 0`!
- Branch 2a (`C[0] = C[1]`, `r₂`-upgrade `c1_2, c1_3, c2_0` not all 0): `face 1` surjective (`z_0 = z_1`)
  → `face 1` vs `face 3` (with `hT1`) kills `TopSlotPropAt Q 2` → `O(ε¹)` on `(1, 3, r₀ = 1)` kills `w2MidPolyQ Q 1 = 0`!
- Branch 2b (`C[0] = C[1]` and `c1_2 = c1_3 = c2_0 = 0`): `kappa_curve_diag_kill` on `(4, 3, r₀ = 2)` kills `w2MidPolyQ Q 2 = 0`! -/
private theorem false_of_pair_12 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp : IsPairW2 Q 1 2) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hT1 : ∀ p q r : K, TopSlotPropAt Q p q r 1 :=
    topSlotPropAt_one_of_stars_ne h (Or.inl hp.1) (Or.inr (Or.inl hp.1))
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols3 : Fin 3 → Vertex 5 → K :=
    ![e5W ![false, false, true, true, false],
      e5W ![false, true, false, true, false],
      e5W ![false, true, true, false, false]]
  have hcols_bot (k : Fin 3) : cols3 k bot5W = 0 := by fin_cases k <;> (dsimp [cols3]; apply e5W_bot_of_wt_pos; decide)
  -- `poleDW` on `cols3`: `m=0: [-u,0,0], m=1: [-u,0,0], m=2: [0,-u,0], m=3: [0,0,-u], m=4: [0,u,-u]`!
  have hD_c3 (m3 : Fin 3 → K) :
      let u := eval m3 (w2MidPolyQ Q 1)
      poleDW Q m3 0 (cols3 0) = -u ∧ poleDW Q m3 0 (cols3 1) = 0 ∧ poleDW Q m3 0 (cols3 2) = 0 ∧
      poleDW Q m3 1 (cols3 0) = -u ∧ poleDW Q m3 1 (cols3 1) = 0 ∧ poleDW Q m3 1 (cols3 2) = 0 ∧
      poleDW Q m3 2 (cols3 0) = 0 ∧ poleDW Q m3 2 (cols3 1) = -u ∧ poleDW Q m3 2 (cols3 2) = 0 ∧
      poleDW Q m3 3 (cols3 0) = 0 ∧ poleDW Q m3 3 (cols3 1) = 0 ∧ poleDW Q m3 3 (cols3 2) = -u ∧
      poleDW Q m3 4 (cols3 0) = 0 ∧ poleDW Q m3 4 (cols3 1) = u ∧ poleDW Q m3 4 (cols3 2) = -u := by
    have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
    dsimp [cols3]
    simp only [hD]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
  by_cases hc_ne : cPolyW2 Q (singV 0) ≠ 0 ∨ cPolyW2 Q (w2V 5) ≠ 0 ∨
      cPolyW2 Q (w2V 4) ≠ 0 ∨ cPolyW2 Q (w2V 3) ≠ 0
  · -- Branch 1: `C[0] ≠ C[1]` → `face 3` and `face 4` BOTH surjective → kill `TopSlotPropAt Q 3` → `O(ε¹)` on `(3, 4, r₀ = 2)`!
    apply (show w2MidPolyQ Q 2 ≠ 0 by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)
    have hrun (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
        (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
          ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 w ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w) :
        w2MidPolyQ Q 2 = 0 := by
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 2
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨⟨hα, hu1⟩, hAw0⟩, hPm⟩ := hm3
      rw [hHw0_ev] at hAw0
      obtain ⟨w, hwb, hwk, hwc⟩ := hw_fn m3 hα hPm
      have hD := hD_c3 m3
      let vs : Fin 4 → Vertex 5 → K := ![cols3 0, cols3 1, cols3 2, w]
      have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
        fin_cases k
        · exact hcols_bot 0
        · exact hcols_bot 1
        · exact hcols_bot 2
        · exact hwb
      let r1 : Fin 4 → K := ![1, 0, 0, -1]
      -- Upgrade `face 3 = [0, 1, 2, 4]` (reordered `[0, 2, 4, 1]`):
      let idx3p : Fin 4 → Fin 5 := ![0, 2, 4, 1]
      have hM3_3 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx3p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, idx3p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
        have : -((eval m3 (w2MidPolyQ Q 1)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu1)
        convert this using 1; ring
      have hrel3 (j : Fin 4) : ∑ k : Fin 4, r1 k * poleDW Q m3 (idx3p k) (vs j) = 0 := by
        rw [Fin.sum_univ_four]; fin_cases j <;> simp [r1, idx3p, vs, hD, hwk]
      obtain ⟨G3p, hG3p, hsol3p⟩ := exists_eta_of_rank3_upgrade hα idx3p vs hvs_bot (fun k ↦ hwk _) hM3_3
        r1 rfl hrel3 ⟨0, 3, by simp [r1], by simp [r1], hwc⟩
      -- Upgrade `face 4 = [0, 1, 2, 3]` (reordered `[0, 2, 3, 1]`):
      let idx4p : Fin 4 → Fin 5 := ![0, 2, 3, 1]
      have hM3_4 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx4p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, idx4p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
        have : -((eval m3 (w2MidPolyQ Q 1)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu1)
        convert this using 1; ring
      have hrel4 (j : Fin 4) : ∑ k : Fin 4, r1 k * poleDW Q m3 (idx4p k) (vs j) = 0 := by
        rw [Fin.sum_univ_four]; fin_cases j <;> simp [r1, idx4p, vs, hD, hwk]
      obtain ⟨G4p, hG4p, hsol4p⟩ := exists_eta_of_rank3_upgrade hα idx4p vs hvs_bot (fun k ↦ hwk _) hM3_4
        r1 rfl hrel4 ⟨0, 3, by simp [r1], by simp [r1], hwc⟩
      let σ : Fin 4 → Fin 4 := ![0, 2, 3, 1]
      have hσ_inj : Function.Injective σ := by decide
      let G3 : MvPolynomial (Fin 4) K := rename σ G3p
      obtain ⟨y4, hy4⟩ := CubeType.exists_eval_ne_zero_iff.mpr
        (mul_ne_zero (rename_ne_zero_of_inj hG4p σ hσ_inj) (topA_ne_zero_of_allDegA_ne hMA hAw0))
      rw [map_mul, eval_rename, mul_ne_zero_iff] at hy4
      obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol4p (y4 ∘ σ) hy4.1
      have htj_face4 : (fun q : Fin 4 ↦
          -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
            poleDW Q m3 ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) /
              (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                  ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M)))) = y4 := by
        funext q; fin_cases q
        · exact htj_z 0
        · exact htj_z 3
        · exact htj_z 1
        · exact htj_z 2
      have hsurj3 : ∀ y : Fin 4 → K, eval y G3 ≠ 0 →
          ∃ xK : Fin 4 → K,
            (∀ m : Fin 5, eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] m
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M) ≠ 0) ∧
            (∀ q : Fin 4, -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M) /
                (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                  poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                    ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M))) = y q) := by
        intro y hy; rw [eval_rename] at hy
        obtain ⟨xK, _, hreg, hz⟩ := hsol3p (y ∘ σ) hy
        refine ⟨xK, hreg, fun q ↦ ?_⟩; fin_cases q
        · exact hz 0
        · exact hz 3
        · exact hz 1
        · exact hz 2
      have hT3 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3 :=
        topSlotPropAt_of_surj_face_pair h hα ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) 3 3 4
          (fun q _ hq3 ↦ by fin_cases q <;> first | decide | exact absurd rfl hq3)
          vs hvs_bot 1 (by
            show poleDW Q m3 ((4 : Fin 5).succAbove 3) (cols3 1) ≠ poleDW Q m3 ((3 : Fin 5).succAbove 3) (cols3 1)
            rw [(show (4 : Fin 5).succAbove 3 = 3 by decide), (show (3 : Fin 5).succAbove 3 = 4 by decide),
              hD.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hu1.symm)
          G3 (rename_ne_zero_of_inj hG3p σ hσ_inj) hsurj3 tj htj_reg (by dsimp only; rw [htj_face4]; exact hy4.2)
      exact diag_deriv_zero_of_surj_face h hα {3} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT3)
        2 3 4 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 3) hq)
        (by decide) vs hvs_bot G3 (rename_ne_zero_of_inj hG3p σ hσ_inj) hsurj3 tj htj_reg
        (by dsimp only; rw [htj_face4]; exact hy4.2)
    rcases hc_ne with hne | hne | hne | hne
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).1, by
        rw [hw.2.1, hw.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.1, by
        rw [hw.2.2.2.1, hw.2.2.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.2.1, by
        rw [hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star0_c01_witnesses hp (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.2.2, by
        rw [hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
  · -- Branch 2: `C[0] = C[1]` (`c1_0 = c2_5 = c2_4 = c2_3 = 0`)!
    push Not at hc_ne
    by_cases hr2_ne : cPolyW2 Q (singV 2) ≠ 0 ∨ cPolyW2 Q (singV 3) ≠ 0 ∨ cPolyW2 Q (w2V 0) ≠ 0
    · -- Branch 2a: `r₂`-upgrade on `face 1 = [0, 2, 3, 4]` (`r₂ = [0, -1, 1, -1]`)
      -- → `face 1` vs `face 3` (with `hT1`) kills `TopSlotPropAt Q 2` → `O(ε¹)` on `(1, 3, r₀ = 1)`!
      apply hp.1
      have hrun2 (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
          (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
            ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w =
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 w ∧
              ∃ a b : Fin 5, a ∈ ({2, 3, 4} : Finset (Fin 5)) ∧ b ∈ ({2, 3, 4} : Finset (Fin 5)) ∧
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] a w ≠
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] b w) :
          w2MidPolyQ Q 1 = 0 := by
        refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 1
          (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
        simp only [map_mul, mul_ne_zero_iff] at hm3
        obtain ⟨⟨⟨hα, hu1⟩, hAw0⟩, hPm⟩ := hm3
        rw [hHw0_ev] at hAw0
        obtain ⟨w, hwb, hwk, hwc01, a, b, ha, hb, hab⟩ := hw_fn m3 hα hPm
        have hD := hD_c3 m3
        let vs : Fin 4 → Vertex 5 → K := ![cols3 0, cols3 1, cols3 2, w]
        have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
          fin_cases k
          · exact hcols_bot 0
          · exact hcols_bot 1
          · exact hcols_bot 2
          · exact hwb
        let idx1 : Fin 4 → Fin 5 := (1 : Fin 5).succAbove
        have hM3 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx1 k.castSucc) (vs j.castSucc)).det ≠ 0 := by
          rw [Matrix.det_fin_three]
          have hi : idx1 0 = 0 ∧ idx1 1 = 2 ∧ idx1 2 = 3 := by decide
          simp only [Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc, hi.1, hi.2.1, hi.2.2,
            vs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
          have : -((eval m3 (w2MidPolyQ Q 1)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu1)
          convert this using 1; ring
        let r2 : Fin 4 → K := ![0, -1, 1, -1]
        have hrel (j : Fin 4) : ∑ k : Fin 4, r2 k * poleDW Q m3 (idx1 k) (vs j) = 0 := by
          rw [Fin.sum_univ_four]
          have hi : idx1 0 = 0 ∧ idx1 1 = 2 ∧ idx1 2 = 3 ∧ idx1 3 = 4 := by decide
          fin_cases j <;> simp [r2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, vs, hD, hwk] <;> ring
        have hdist : ∃ i₁ i₂ : Fin 4, r2 i₁ ≠ 0 ∧ r2 i₂ ≠ 0 ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx1 i₁) (vs 3) ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx1 i₂) (vs 3) := by
          have hmem (m : Fin 5) (hm : m ∈ ({2, 3, 4} : Finset (Fin 5))) : ∃ k : Fin 4, idx1 k = m ∧ r2 k ≠ 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact ⟨1, by decide, by simp [r2]⟩
            · exact ⟨2, by decide, by simp [r2]⟩
            · exact ⟨3, by decide, by simp [r2]⟩
          obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
          exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
        obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank3_upgrade hα idx1 vs hvs_bot (fun k ↦ hwk _) hM3
          r2 rfl hrel hdist
        have hD_01 (k : Fin 4) : poleDW Q m3 1 (vs k) = poleDW Q m3 0 (vs k) := by
          fin_cases k <;> simp [vs, hD, hwk]
        have hC_01 (k : Fin 4) :
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (vs k) =
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 (vs k) := by
          set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
          have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
            have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left hα
          have hc25 := hget0 (w2V 5) hc_ne.2.1; have hc24 := hget0 (w2V 4) hc_ne.2.2.1
          fin_cases k
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff]
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff, hc24]
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff, hc25]
          · exact hwc01
        have hA_eq_ne : aeval (![X 0, X 0, X 1, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
          aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
        obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1 hA_eq_ne)
        rw [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy1
        obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol1 y1 hy1.1
        have htj_face3 : (fun q : Fin 4 ↦
            -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) /
                (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                  poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                    ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M)))) =
            ![y1 0, y1 0, y1 1, y1 3] := by
          have h10_D : poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) =
              poleDW Q m3 0 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) := by
            rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_01 k]
          have h10_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) =
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) := by
            rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_01 k]
          funext q; fin_cases q
          · exact htj_z 0
          · rw [show (3 : Fin 5).succAbove = ![0, 1, 2, 4] by decide]; simp only [vec4_mk1_wc]; rw [h10_D, h10_C]; exact htj_z 0
          · exact htj_z 1
          · exact htj_z 3
        have hT2 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 2 :=
          topSlotPropAt_of_surj_face_pair h hα {1} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT1 _ _ _)
            2 1 3 (fun q hq1 hq2 ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 1) hq1 | exact absurd rfl hq2)
            vs hvs_bot 1 (by
              show poleDW Q m3 ((3 : Fin 5).succAbove 2) (cols3 1) ≠ poleDW Q m3 ((1 : Fin 5).succAbove 2) (cols3 1)
              rw [(show (3 : Fin 5).succAbove 2 = 2 by decide), (show (1 : Fin 5).succAbove 2 = 3 by decide),
                hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.1]; exact neg_ne_zero.mpr hu1)
            G1 hG1 (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol1 y hy; ⟨xK, hreg, hz⟩)
            tj htj_reg (by dsimp only; rw [htj_face3]; intro h0; apply hy1.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)
        refine diag_deriv_zero_of_surj_face h hα {1, 2} (fun q hq ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl; exact hT1 _ _ _; exact hT2)
          1 1 3 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (by decide) hq)
          (by decide) vs hvs_bot G1 hG1
          (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol1 y hy; ⟨xK, hreg, hz⟩)
          tj htj_reg (by dsimp only; rw [htj_face3]; intro h0; apply hy1.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)
      have hC_w (x : Fin 4 → K) (m : Fin 5) (w : Vertex 5) := poleCW_e5W_split Q x m w
      have hD_w (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) := poleDW_e5W_pair hp (by decide) m3 m w
      rcases hr2_ne with hne | hne | hne
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        -- Witness `e(0,0,0,1,0)`: `C` on `[0,1,2,3,4] = [c1_2, c1_2, c1_2, 0, c1_3]`!
        refine ⟨e5W ![false, false, false, true, false], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          2, 3, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        -- Witness `e(0,0,0,0,1)`: `C` on `[0,1,2,3,4] = [c1_3, c1_3, c1_3, c1_3, 0]`!
        refine ⟨e5W ![false, false, false, false, true], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          3, 4, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        -- Witness `e(0,0,0,1,1)`: `C` on `[0,1,2,3,4] = [c2_0, c2_0, c2_0, 0, 0]`!
        refine ⟨e5W ![false, false, false, true, true], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          2, 3, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
    · -- Branch 2b: `c1_0=c1_2=c1_3=c2_0=c2_3=c2_4=c2_5=0` → `kappa_curve_diag_kill` on `(4, 3, r₀ = 2)`!
      push Not at hr2_ne
      apply (show w2MidPolyQ Q 2 ≠ 0 by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 2
        (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨hα, hu1⟩, hAw0⟩ := hm3
      rw [hHw0_ev] at hAw0
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
        have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hα
      have hc20 := hget0 (w2V 0) hr2_ne.2.2; have hc23 := hget0 (w2V 3) hc_ne.2.2.2
      have hc24 := hget0 (w2V 4) hc_ne.2.2.1; have hc25 := hget0 (w2V 5) hc_ne.2.1
      have hD := hD_c3 m3
      have hC_m (m : Fin 5) (k : Fin 3) : poleCW Q x m (cols3 k) =
          match m, k with
          | 0, 0 => eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q))
          | 1, 0 => eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q))
          | 2, 1 => eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q))
          | 3, 2 => eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q))
          | 4, 1 => eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q))
          | 4, 2 => eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q))
          | _, _ => 0 := by
        fin_cases m <;> fin_cases k <;>
          (dsimp [cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six];
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc20, hc23, hc24, hc25])
      dsimp only [x] at hC_m
      refine kappa_curve_diag_kill h hα hAw0 2 4 3 0 1 3 (by decide) (hT1 _ _ _)
        (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
        (by decide) cols3 hcols_bot (eval m3 (w2MidPolyQ Q 1))
        (eval (poleZ x) (pderiv (w2V 2) (pderiv top4V Q)))
        (eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q))) hu1
        ![0, 0, 1, 2]
        (fun k ↦ by fin_cases k; exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩)
        (by decide) (by decide) 1 (by decide)
        (fun t q ↦ by
          have hi : (4 : Fin 5).succAbove = ![0, 1, 2, 3] := by decide
          rw [Fin.sum_univ_three, hi]; fin_cases q <;> simp [vec4_mk0_wc, vec4_mk1_wc, vec4_mk2_wc, vec4_mk3_wc, hD] <;> ring)
        (fun t q ↦ by
          have hi : (4 : Fin 5).succAbove = ![0, 1, 2, 3] := by decide
          rw [Fin.sum_univ_three, hi]; fin_cases q <;> (simp only [vec4_mk0_wc, vec4_mk1_wc, vec4_mk2_wc, vec4_mk3_wc, hC_m]; dsimp only [x]; ring))
        (fun t ↦ by rw [Fin.sum_univ_three, (show (3 : Fin 5).succAbove 3 = 4 by decide)]; simp [hD]; ring)
        (fun t ↦ by rw [Fin.sum_univ_three, (show (3 : Fin 5).succAbove 3 = 4 by decide)]; simp only [hC_m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc]; dsimp only [x]; ring)

/-! #### Closing the 3 `Star 1` Canonical Pairs: `(0, 3)`, `(0, 4)`, `(3, 4)` -/

/-- **Shared `Star 1` `C[1] = C[2]` Test (first 3 common witnesses `e(0,1,0,0,0), e(1,1,0,0,0), e(0,0,1,0,1)`):**
evaluates `poleDW` (all 0!) and `poleCW` at `1, 2` for any `Star 1` pair `(r₁, r₂) ∈ {(0,3), (0,4), (3,4)}`! -/
private theorem star1_c12_common_witnesses {Q : MvPolynomial (Vertex 4) K}
    (hp : IsPairW2 Q 3 4) (m3 : Fin 3 → K) (x : Fin 4 → K) :
    let w1 : Vertex 5 → K := e5W ![false, true, false, false, false]
    let w2 : Vertex 5 → K := e5W ![true, true, false, false, false]
    let w3 : Vertex 5 → K := e5W ![false, false, true, false, true]
    (∀ m : Fin 5, poleDW Q m3 m w1 = 0 ∧ poleDW Q m3 m w2 = 0 ∧ poleDW Q m3 m w3 = 0) ∧
    (poleCW Q x 1 w1 = 0 ∧ poleCW Q x 2 w1 = eval (poleZ x) (pderiv (singV 1) (pderiv top4V Q)) ∧
     poleCW Q x 1 w2 = 0 ∧ poleCW Q x 2 w2 = eval (poleZ x) (pderiv (w2V 5) (pderiv top4V Q)) ∧
     poleCW Q x 1 w3 = eval (poleZ x) (pderiv (w2V 1) (pderiv top4V Q)) ∧ poleCW Q x 2 w3 = 0) := by
  intro w1 w2 w3
  refine ⟨fun m ↦ ?_, ?_⟩
  · dsimp only [w1, w2, w3]
    simp only [poleDW_e5W_pair hp (by decide)]
    fin_cases m <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
  · dsimp only [w1, w2, w3]
    simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff])

/-- **Closure of Pair `(0, 3)`:** 4×4 Cramer on `face 2` and `face 1`!
- Branch 1 (`C[1] ≠ C[2]`): 5-col `topSlotPropAt_of_cramer4_and_c_diff` kills `TopSlotPropAt Q 1`,
  then `diag_deriv_zero_of_surj_face` on `(i = 2, j = 1, r₀ = 3)` kills `w2MidPolyQ Q 3 = 0`!
- Branch 2 (`C[1] = C[2]`, `z_1 = z_2` identically!): `diag_deriv_zero_of_surj_face` on `(i = 2, j = 3, r₀ = 3)`
  with `hT2` kills `w2MidPolyQ Q 3 = 0`! -/
private theorem false_of_pair_03 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp : IsPairW2 Q 0 3) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2 :=
    topSlotPropAt_two_of_stars_ne h (Or.inl hp.1)
      (Or.inl (by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1))
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols4 : Fin 4 → Vertex 5 → K :=
    ![e5W ![true, false, false, true, false],
      e5W ![true, false, false, false, true],
      e5W ![false, true, false, false, true],
      e5W ![false, false, true, false, true]]
  have hcols_bot (k : Fin 4) : cols4 k bot5W = 0 := by fin_cases k <;> (dsimp [cols4]; apply e5W_bot_of_wt_pos; decide)
  have hdet12 (m3 : Fin 3 → K) (hu0 : eval m3 (w2MidPolyQ Q 0) ≠ 0) :
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((2 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((1 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      poleDW Q m3 1 (cols4 1) = -eval m3 (w2MidPolyQ Q 0) ∧
      poleDW Q m3 2 (cols4 1) = -eval m3 (w2MidPolyQ Q 0) := by
    have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [det_fin_four_wc]
      have hi : (2 : Fin 5).succAbove 0 = 0 ∧ (2 : Fin 5).succAbove 1 = 1 ∧
          (2 : Fin 5).succAbove 2 = 3 ∧ (2 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, cols4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]; exact hu0
    · rw [det_fin_four_wc]
      have hi : (1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧
          (1 : Fin 5).succAbove 2 = 3 ∧ (1 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, cols4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]; exact hu0
    · simp only [cols4, Matrix.cons_val_one, Matrix.cons_val_zero, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
    · simp only [cols4, Matrix.cons_val_one, Matrix.cons_val_zero, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
  apply (show w2MidPolyQ Q 3 ≠ 0 by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)
  by_cases hc_ne : cPolyW2 Q (w2V 1) ≠ 0
  · -- Branch 1: `cPolyW2 Q (w2V 1) ≠ 0` → witness `e(0,1,0,0,1)` has `D 1 = D 2 = 0`, `C 1 = 0`, `C 2 = c2_1 ≠ 0`!
    refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 3
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hc_ne) fun m3 hm3 ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hm3
    obtain ⟨⟨⟨hα, hu0⟩, hAw0⟩, hPm⟩ := hm3
    rw [hHw0_ev] at hAw0
    obtain ⟨hd2, hd1, hD1, hD2⟩ := hdet12 m3 hu0
    let w : Vertex 5 → K := e5W ![false, true, false, false, true]
    have hwb : w bot5W = 0 := by apply e5W_bot_of_wt_pos; decide
    have hwk2 : poleDW Q m3 ((1 : Fin 5).succAbove 1) w = 0 := by
      rw [(show (1 : Fin 5).succAbove 1 = 2 by decide), poleDW_e5W_pair hp (by decide)]
      simp only [ins_w2V_eq_vec]; simp [v5_eq_iff]
    have hwk1 : poleDW Q m3 ((2 : Fin 5).succAbove 1) w = 0 := by
      rw [(show (2 : Fin 5).succAbove 1 = 1 by decide), poleDW_e5W_pair hp (by decide)]
      simp only [ins_w2V_eq_vec]; simp [v5_eq_iff]
    have hwc :
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] ((1 : Fin 5).succAbove 1) w ≠
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] ((2 : Fin 5).succAbove 1) w := by
      rw [(show (1 : Fin 5).succAbove 1 = 2 by decide), (show (2 : Fin 5).succAbove 1 = 1 by decide)]
      simp only [w, poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]
      simp [v5_eq_iff]
      intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
    have hT1 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 1 :=
      topSlotPropAt_of_cramer4_and_c_diff h hα hAw0 1 2 1
        (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
        cols4 hcols_bot hd2 hd1 1 (by rw [(show (1 : Fin 5).succAbove 1 = 2 by decide),
          (show (2 : Fin 5).succAbove 1 = 1 by decide), hD2, hD1])
        (by rw [(show (2 : Fin 5).succAbove 1 = 1 by decide), hD1]; exact neg_ne_zero.mpr hu0)
        w hwb hwk2 hwk1 hwc
    obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank_Md hα (2 : Fin 5).succAbove cols4 hcols_bot hd2
    obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank_Md hα (1 : Fin 5).succAbove cols4 hcols_bot hd1
    obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1 (topA_ne_zero_of_allDegA_ne hMA hAw0))
    rw [map_mul, mul_ne_zero_iff] at hy1
    obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol1 y1 hy1.1
    exact diag_deriv_zero_of_surj_face h hα {1} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT1)
      3 2 1 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 1) hq)
      (by decide) cols4 hcols_bot G2 hG2
      (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
      tj htj_reg (by simp_rw [htj_z]; exact hy1.2)
  · -- Branch 2: `C[1] = C[2]` (`z_1 = z_2` identically on `cols4`!) → `O(ε¹)` on `(i = 2, j = 3, r₀ = 3)` with `hT2`!
    push Not at hc_ne
    refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 3
      (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) fun m3 hm3 ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hm3
    obtain ⟨⟨hα, hu0⟩, hAw0⟩ := hm3
    rw [hHw0_ev] at hAw0
    obtain ⟨hd2, _, _, _⟩ := hdet12 m3 hu0
    obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank_Md hα (2 : Fin 5).succAbove cols4 hcols_bot hd2
    have hD_12 (k : Fin 4) : poleDW Q m3 2 (cols4 k) = poleDW Q m3 1 (cols4 k) := by
      have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
      fin_cases k <;> (dsimp [cols4]; simp [hD, ins_w2V_eq_vec, v5_eq_iff])
    have hC_12 (k : Fin 4) :
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 (cols4 k) =
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (cols4 k) := by
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
        have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hα
      have hc21 := hget0 (w2V 1) hc_ne
      fin_cases k <;> (dsimp [cols4]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc21])
    have hA_eq_ne : aeval (![X 0, X 1, X 1, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
      aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
    obtain ⟨y2, hy2⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG2 hA_eq_ne)
    rw [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy2
    obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol2 y2 hy2.1
    have htj_face3 : (fun q : Fin 4 ↦
        -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
          poleDW Q m3 ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) /
            (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M)))) =
        ![y2 0, y2 1, y2 1, y2 3] := by
      have h21_D : poleDW Q m3 2 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_12 k]
      have h21_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_12 k]
      funext q; fin_cases q
      · exact htj_z 0
      · exact htj_z 1
      · rw [show (3 : Fin 5).succAbove = ![0, 1, 2, 4] by decide]; simp only [vec4_mk2_wc]; rw [h21_D, h21_C]; exact htj_z 1
      · exact htj_z 3
    refine diag_deriv_zero_of_surj_face h hα {2} (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]; exact hT2 _ _ _) 3 2 3
      (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 2) hq)
      (by decide) cols4 hcols_bot G2 hG2
      (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
      tj htj_reg (by dsimp only; rw [htj_face3]; intro h0; apply hy2.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)

/-- **Closure of Pair `(0, 4)`:** 4×4 Cramer on `face 2` and `face 1`!
- Branch 1 (`C[1] ≠ C[2]`): 5-col `topSlotPropAt_of_cramer4_and_c_diff` kills `TopSlotPropAt Q 1`,
  then `diag_deriv_zero_of_surj_face` on `(i = 2, j = 1, r₀ = 4)` kills `w2MidPolyQ Q 4 = 0`!
- Branch 2 (`C[1] = C[2]`, `z_1 = z_2` identically!): `face 2` vs `face 4` (with `hT2`) kills `TopSlotPropAt Q 3`,
  then `diag_deriv_zero_of_surj_face` on `(i = 2, j = 4, r₀ = 4)` kills `w2MidPolyQ Q 4 = 0`! -/
private theorem false_of_pair_04 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp : IsPairW2 Q 0 4) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2 :=
    topSlotPropAt_two_of_stars_ne h (Or.inl hp.1)
      (Or.inr (Or.inl (by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)))
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols4 : Fin 4 → Vertex 5 → K :=
    ![e5W ![true, false, true, false, false],
      e5W ![true, false, false, true, false],
      e5W ![false, true, false, true, false],
      e5W ![false, false, true, true, false]]
  have hcols_bot (k : Fin 4) : cols4 k bot5W = 0 := by fin_cases k <;> (dsimp [cols4]; apply e5W_bot_of_wt_pos; decide)
  have hdet12 (m3 : Fin 3 → K) (hu0 : eval m3 (w2MidPolyQ Q 0) ≠ 0) :
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((2 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((1 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      poleDW Q m3 1 (cols4 1) = -eval m3 (w2MidPolyQ Q 0) ∧
      poleDW Q m3 2 (cols4 1) = -eval m3 (w2MidPolyQ Q 0) ∧
      poleDW Q m3 3 (cols4 3) = 0 ∧
      poleDW Q m3 4 (cols4 3) = eval m3 (w2MidPolyQ Q 0) := by
    have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [det_fin_four_wc]
      have hi : (2 : Fin 5).succAbove 0 = 0 ∧ (2 : Fin 5).succAbove 1 = 1 ∧
          (2 : Fin 5).succAbove 2 = 3 ∧ (2 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, cols4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]; exact hu0
    · rw [det_fin_four_wc]
      have hi : (1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧
          (1 : Fin 5).succAbove 2 = 3 ∧ (1 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, cols4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]; exact hu0
    · simp only [cols4, Matrix.cons_val_one, Matrix.cons_val_zero, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
    · simp only [cols4, Matrix.cons_val_one, Matrix.cons_val_zero, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
    · simp only [cols4, Matrix.cons_val, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, Matrix.cons_val_one, Matrix.cons_val_zero, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
    · simp only [cols4, Matrix.cons_val, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, Matrix.cons_val_one, Matrix.cons_val_zero, hD]
      simp only [ins_w2V_eq_vec]
      simp [v5_eq_iff]
  apply (show w2MidPolyQ Q 4 ≠ 0 by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)
  by_cases hc_ne : cPolyW2 Q (w2V 5) ≠ 0 ∨ cPolyW2 Q (w2V 2) ≠ 0
  · -- Branch 1: `c2_5 ≠ 0` or `c2_2 ≠ 0` → single-vertex witness with `D 1 = D 2 = 0` and `C 2 ≠ C 1`!
    have hrun (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
        (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
          ∃ w : Vertex 5 → K, w bot5W = 0 ∧ poleDW Q m3 2 w = 0 ∧ poleDW Q m3 1 w = 0 ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 w ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w) :
        w2MidPolyQ Q 4 = 0 := by
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 4
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨⟨hα, hu0⟩, hAw0⟩, hPm⟩ := hm3
      rw [hHw0_ev] at hAw0
      obtain ⟨hd2, hd1, hD1, hD2, _, _⟩ := hdet12 m3 hu0
      obtain ⟨w, hwb, hwk2, hwk1, hwc⟩ := hw_fn m3 hα hPm
      have hT1 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 1 :=
        topSlotPropAt_of_cramer4_and_c_diff h hα hAw0 1 2 1
          (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
          cols4 hcols_bot hd2 hd1 1 (by rw [(show (1 : Fin 5).succAbove 1 = 2 by decide),
            (show (2 : Fin 5).succAbove 1 = 1 by decide), hD2, hD1])
          (by rw [(show (2 : Fin 5).succAbove 1 = 1 by decide), hD1]; exact neg_ne_zero.mpr hu0)
          w hwb (by rw [(show (1 : Fin 5).succAbove 1 = 2 by decide)]; exact hwk2)
          (by rw [(show (2 : Fin 5).succAbove 1 = 1 by decide)]; exact hwk1)
          (by rw [(show (1 : Fin 5).succAbove 1 = 2 by decide),
            (show (2 : Fin 5).succAbove 1 = 1 by decide)]; exact hwc)
      obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank_Md hα (2 : Fin 5).succAbove cols4 hcols_bot hd2
      obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank_Md hα (1 : Fin 5).succAbove cols4 hcols_bot hd1
      obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1 (topA_ne_zero_of_allDegA_ne hMA hAw0))
      rw [map_mul, mul_ne_zero_iff] at hy1
      obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol1 y1 hy1.1
      exact diag_deriv_zero_of_surj_face h hα {1} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT1)
        4 2 1 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 1) hq)
        (by decide) cols4 hcols_bot G2 hG2
        (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
        tj htj_reg (by simp_rw [htj_z]; exact hy1.2)
    rcases hc_ne with hne | hne
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      refine ⟨e5W ![true, true, false, false, false], e5W_bot_of_wt_pos (by decide), ?_, ?_, ?_⟩
      · rw [poleDW_e5W_pair hp (by decide)]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff]
      · rw [poleDW_e5W_pair hp (by decide)]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff]
      · simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]
        simp [v5_eq_iff]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      refine ⟨e5W ![false, true, false, true, false], e5W_bot_of_wt_pos (by decide), ?_, ?_, ?_⟩
      · rw [poleDW_e5W_pair hp (by decide)]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff]
      · rw [poleDW_e5W_pair hp (by decide)]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff]
      · simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]
        simp [v5_eq_iff]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
  · -- Branch 2: `C[1] = C[2]` (`z_1 = z_2` identically!) → `face 2` vs `face 4` (`TopSlotPropAt Q 3`) → `O(ε¹)` on `(2, 4, r₀ = 4)`!
    push Not at hc_ne
    refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 4
      (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) fun m3 hm3 ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hm3
    obtain ⟨⟨hα, hu0⟩, hAw0⟩ := hm3
    rw [hHw0_ev] at hAw0
    obtain ⟨hd2, _, _, _, hD3, hD4⟩ := hdet12 m3 hu0
    obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank_Md hα (2 : Fin 5).succAbove cols4 hcols_bot hd2
    have hD_12 (k : Fin 4) : poleDW Q m3 2 (cols4 k) = poleDW Q m3 1 (cols4 k) := by
      have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
      fin_cases k <;> (dsimp [cols4]; simp [hD, ins_w2V_eq_vec, v5_eq_iff])
    have hC_12 (k : Fin 4) :
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 (cols4 k) =
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (cols4 k) := by
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
        have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hα
      have hc25 := hget0 (w2V 5) hc_ne.1; have hc22 := hget0 (w2V 2) hc_ne.2
      fin_cases k <;> (dsimp [cols4]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc25, hc22])
    have hA_eq_ne : aeval (![X 0, X 1, X 1, X 2] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
      aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
    obtain ⟨y2, hy2⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG2 hA_eq_ne)
    rw [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy2
    obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol2 y2 hy2.1
    have htj_face4 : (fun q : Fin 4 ↦
        -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
          poleDW Q m3 ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) /
            (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M)))) =
        ![y2 0, y2 1, y2 1, y2 2] := by
      have h21_D : poleDW Q m3 2 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_12 k]
      have h21_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_12 k]
      funext q; fin_cases q
      · exact htj_z 0
      · exact htj_z 1
      · rw [show (4 : Fin 5).succAbove = ![0, 1, 2, 3] by decide]; simp only [vec4_mk2_wc]; rw [h21_D, h21_C]; exact htj_z 1
      · exact htj_z 2
    have hT3 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3 :=
      topSlotPropAt_of_surj_face_pair h hα {2} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT2 _ _ _)
        3 2 4 (fun q hq2 hq3 ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 2) hq2 | exact absurd rfl hq3)
        cols4 hcols_bot 3 (by
          rw [(show (4 : Fin 5).succAbove 3 = 3 by decide), (show (2 : Fin 5).succAbove 3 = 4 by decide), hD3, hD4]
          exact hu0.symm)
        G2 hG2 (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
        tj htj_reg (by dsimp only; rw [htj_face4]; intro h0; apply hy2.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)
    refine diag_deriv_zero_of_surj_face h hα {2, 3} (fun q hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl; exact hT2 _ _ _; exact hT3)
      4 2 4 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (by decide) hq)
      (by decide) cols4 hcols_bot G2 hG2
      (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
      tj htj_reg (by dsimp only; rw [htj_face4]; intro h0; apply hy2.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)

/-- **Closure of Pair `(3, 4)`:**
- Branch 1 (`C[1] ≠ C[2]`): 4-col `r₁`-upgrade upgrades BOTH `face 4` and `face 3` to surjective onto `K⁴`
  → `face 4` vs `face 3` kills `TopSlotPropAt Q 3` → `O(ε¹)` on `(4, 3, r₀ = 4)` kills `w2MidPolyQ Q 4 = 0`!
- Branch 2a (`C[1] = C[2]`, `r₂`-upgrade `c1_2, c1_3, c2_0` not all 0): `face 2` surjective (`z_1 = z_2`)
  → `face 2` vs `face 4` (with `hT2`) kills `TopSlotPropAt Q 3` → `O(ε¹)` on `(2, 4, r₀ = 4)` kills `w2MidPolyQ Q 4 = 0`!
- Branch 2b (`C[1] = C[2]` and `c1_2 = c1_3 = c2_0 = 0`): `kappa_curve_diag_kill` on `(4, 3, r₀ = 4)` kills `w2MidPolyQ Q 4 = 0`! -/
private theorem false_of_pair_34 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q) (hp : IsPairW2 Q 3 4) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2 :=
    topSlotPropAt_two_of_stars_ne h
      (Or.inr (Or.inr (by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1))) (Or.inl hp.1)
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols3 : Fin 3 → Vertex 5 → K :=
    ![e5W ![false, true, false, true, false],
      e5W ![true, false, false, true, false],
      e5W ![true, false, true, false, false]]
  have hcols_bot (k : Fin 3) : cols3 k bot5W = 0 := by fin_cases k <;> (dsimp [cols3]; apply e5W_bot_of_wt_pos; decide)
  -- `poleDW` on `cols3`: `m=0: [-u,0,0], m=1: [0,-u,0], m=2: [0,-u,0], m=3: [0,0,-u], m=4: [0,u,-u]`!
  have hD_c3 (m3 : Fin 3 → K) :
      let u := eval m3 (w2MidPolyQ Q 3)
      poleDW Q m3 0 (cols3 0) = -u ∧ poleDW Q m3 0 (cols3 1) = 0 ∧ poleDW Q m3 0 (cols3 2) = 0 ∧
      poleDW Q m3 1 (cols3 0) = 0 ∧ poleDW Q m3 1 (cols3 1) = -u ∧ poleDW Q m3 1 (cols3 2) = 0 ∧
      poleDW Q m3 2 (cols3 0) = 0 ∧ poleDW Q m3 2 (cols3 1) = -u ∧ poleDW Q m3 2 (cols3 2) = 0 ∧
      poleDW Q m3 3 (cols3 0) = 0 ∧ poleDW Q m3 3 (cols3 1) = 0 ∧ poleDW Q m3 3 (cols3 2) = -u ∧
      poleDW Q m3 4 (cols3 0) = 0 ∧ poleDW Q m3 4 (cols3 1) = u ∧ poleDW Q m3 4 (cols3 2) = -u := by
    have hD := fun m w ↦ poleDW_e5W_pair hp (by decide) m3 m w
    dsimp [cols3]
    simp only [hD]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
  apply (show w2MidPolyQ Q 4 ≠ 0 by rw [hp.2.1]; exact neg_ne_zero.mpr hp.1)
  by_cases hc_ne : cPolyW2 Q (singV 1) ≠ 0 ∨ cPolyW2 Q (w2V 5) ≠ 0 ∨
      cPolyW2 Q (w2V 1) ≠ 0 ∨ cPolyW2 Q (w2V 2) ≠ 0
  · -- Branch 1: `C[1] ≠ C[2]` → `face 4` and `face 3` BOTH surjective → kill `TopSlotPropAt Q 3` → `O(ε¹)` on `(4, 3, r₀ = 4)`!
    have hrun (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
        (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
          ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 w) :
        w2MidPolyQ Q 4 = 0 := by
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 4
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨⟨hα, hu3⟩, hAw0⟩, hPm⟩ := hm3
      rw [hHw0_ev] at hAw0
      obtain ⟨w, hwb, hwk, hwc⟩ := hw_fn m3 hα hPm
      have hD := hD_c3 m3
      let vs : Fin 4 → Vertex 5 → K := ![cols3 0, cols3 1, cols3 2, w]
      have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
        fin_cases k
        · exact hcols_bot 0
        · exact hcols_bot 1
        · exact hcols_bot 2
        · exact hwb
      let r1 : Fin 4 → K := ![0, 1, 0, -1]
      -- Upgrade `face 4 = [0, 1, 2, 3]` (reordered `[0, 1, 3, 2]`):
      let idx4p : Fin 4 → Fin 5 := ![0, 1, 3, 2]
      have hM3_4 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx4p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, idx4p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
        have : -((eval m3 (w2MidPolyQ Q 3)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu3)
        convert this using 1; ring
      have hrel4 (j : Fin 4) : ∑ k : Fin 4, r1 k * poleDW Q m3 (idx4p k) (vs j) = 0 := by
        rw [Fin.sum_univ_four]; fin_cases j <;> simp [r1, idx4p, vs, hD, hwk]
      obtain ⟨G4p, hG4p, hsol4p⟩ := exists_eta_of_rank3_upgrade hα idx4p vs hvs_bot (fun k ↦ hwk _) hM3_4
        r1 rfl hrel4 ⟨1, 3, by simp [r1], by simp [r1], hwc⟩
      -- Upgrade `face 3 = [0, 1, 2, 4]` (reordered `[0, 1, 4, 2]`):
      let idx3p : Fin 4 → Fin 5 := ![0, 1, 4, 2]
      have hM3_3 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx3p k.castSucc) (vs j.castSucc)).det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, idx3p, vs, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
        have : -((eval m3 (w2MidPolyQ Q 3)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu3)
        convert this using 1; ring
      have hrel3 (j : Fin 4) : ∑ k : Fin 4, r1 k * poleDW Q m3 (idx3p k) (vs j) = 0 := by
        rw [Fin.sum_univ_four]; fin_cases j <;> simp [r1, idx3p, vs, hD, hwk]
      obtain ⟨G3p, hG3p, hsol3p⟩ := exists_eta_of_rank3_upgrade hα idx3p vs hvs_bot (fun k ↦ hwk _) hM3_3
        r1 rfl hrel3 ⟨1, 3, by simp [r1], by simp [r1], hwc⟩
      let σ : Fin 4 → Fin 4 := ![0, 1, 3, 2]
      have hσ_inj : Function.Injective σ := by decide
      let G4 : MvPolynomial (Fin 4) K := rename σ G4p
      obtain ⟨y3, hy3⟩ := CubeType.exists_eval_ne_zero_iff.mpr
        (mul_ne_zero (rename_ne_zero_of_inj hG3p σ hσ_inj) (topA_ne_zero_of_allDegA_ne hMA hAw0))
      rw [map_mul, eval_rename, mul_ne_zero_iff] at hy3
      obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol3p (y3 ∘ σ) hy3.1
      have htj_face3 : (fun q : Fin 4 ↦
          -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
            poleDW Q m3 ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) /
              (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                  ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M)))) = y3 := by
        funext q; fin_cases q
        · exact htj_z 0
        · exact htj_z 1
        · exact htj_z 3
        · exact htj_z 2
      have hsurj4 : ∀ y : Fin 4 → K, eval y G4 ≠ 0 →
          ∃ xK : Fin 4 → K,
            (∀ m : Fin 5, eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] m
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M) ≠ 0) ∧
            (∀ q : Fin 4, -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M) /
                (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                  poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                    ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, xK k * vs k M))) = y q) := by
        intro y hy; rw [eval_rename] at hy
        obtain ⟨xK, _, hreg, hz⟩ := hsol4p (y ∘ σ) hy
        refine ⟨xK, hreg, fun q ↦ ?_⟩; fin_cases q
        · exact hz 0
        · exact hz 1
        · exact hz 3
        · exact hz 2
      have hT3 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3 :=
        topSlotPropAt_of_surj_face_pair h hα ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) 3 4 3
          (fun q _ hq3 ↦ by fin_cases q <;> first | decide | exact absurd rfl hq3)
          vs hvs_bot 1 (by
            show poleDW Q m3 ((3 : Fin 5).succAbove 3) (cols3 1) ≠ poleDW Q m3 ((4 : Fin 5).succAbove 3) (cols3 1)
            rw [(show (3 : Fin 5).succAbove 3 = 4 by decide), (show (4 : Fin 5).succAbove 3 = 3 by decide),
              hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.1]; exact hu3)
          G4 (rename_ne_zero_of_inj hG4p σ hσ_inj) hsurj4 tj htj_reg (by dsimp only; rw [htj_face3]; exact hy3.2)
      exact diag_deriv_zero_of_surj_face h hα {3} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT3)
        4 4 3 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 3) hq)
        (by decide) vs hvs_bot G4 (rename_ne_zero_of_inj hG4p σ hσ_inj) hsurj4 tj htj_reg
        (by dsimp only; rw [htj_face3]; exact hy3.2)
    rcases hc_ne with hne | hne | hne | hne
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star1_c12_common_witnesses hp m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).1, by
        rw [hw.2.1, hw.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star1_c12_common_witnesses hp m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.1, by
        rw [hw.2.2.2.1, hw.2.2.2.2.1]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, ← h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      have hw := star1_c12_common_witnesses hp m3
        ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      refine ⟨_, ?_, fun m ↦ (hw.1 m).2.2, by
        rw [hw.2.2.2.2.2.1, hw.2.2.2.2.2.2]; intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]⟩
      apply e5W_bot_of_wt_pos; decide
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      -- Witness `e(0,0,1,1,0)`: `D = 0`, `C 1 = c2_2`, `C 2 = 0`!
      refine ⟨e5W ![false, false, true, true, false], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_⟩
      · fin_cases m <;> (rw [poleDW_e5W_pair hp (by decide)]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
      · simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
        simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
  · -- Branch 2: `C[1] = C[2]` (`c1_1 = c2_5 = c2_1 = c2_2 = 0`)!
    push Not at hc_ne
    by_cases hr2_ne : cPolyW2 Q (singV 2) ≠ 0 ∨ cPolyW2 Q (singV 3) ≠ 0 ∨ cPolyW2 Q (w2V 0) ≠ 0
    · -- Branch 2a: `r₂`-upgrade on `face 2 = [0, 1, 3, 4]` (`r₂ = [0, -1, 1, -1]`)
      -- → `face 2` vs `face 4` (with `hT2`) kills `TopSlotPropAt Q 3` → `O(ε¹)` on `(2, 4, r₀ = 4)`!
      have hrun2 (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
          (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
            ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 w =
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w ∧
              ∃ a b : Fin 5, a ∈ ({1, 3, 4} : Finset (Fin 5)) ∧ b ∈ ({1, 3, 4} : Finset (Fin 5)) ∧
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] a w ≠
                poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] b w) :
          w2MidPolyQ Q 4 = 0 := by
        refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 4
          (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) hP) fun m3 hm3 ↦ ?_
        simp only [map_mul, mul_ne_zero_iff] at hm3
        obtain ⟨⟨⟨hα, hu3⟩, hAw0⟩, hPm⟩ := hm3
        rw [hHw0_ev] at hAw0
        obtain ⟨w, hwb, hwk, hwc12, a, b, ha, hb, hab⟩ := hw_fn m3 hα hPm
        have hD := hD_c3 m3
        let vs : Fin 4 → Vertex 5 → K := ![cols3 0, cols3 1, cols3 2, w]
        have hvs_bot (k : Fin 4) : vs k bot5W = 0 := by
          fin_cases k
          · exact hcols_bot 0
          · exact hcols_bot 1
          · exact hcols_bot 2
          · exact hwb
        let idx2 : Fin 4 → Fin 5 := (2 : Fin 5).succAbove
        have hM3 : (Matrix.of fun k j : Fin 3 ↦ poleDW Q m3 (idx2 k.castSucc) (vs j.castSucc)).det ≠ 0 := by
          rw [Matrix.det_fin_three]
          have hi : idx2 0 = 0 ∧ idx2 1 = 1 ∧ idx2 2 = 3 := by decide
          simp only [Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_wc, hi.1, hi.2.1, hi.2.2,
            vs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc, hD]
          have : -((eval m3 (w2MidPolyQ Q 3)) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hu3)
          convert this using 1; ring
        let r2 : Fin 4 → K := ![0, -1, 1, -1]
        have hrel (j : Fin 4) : ∑ k : Fin 4, r2 k * poleDW Q m3 (idx2 k) (vs j) = 0 := by
          rw [Fin.sum_univ_four]
          have hi : idx2 0 = 0 ∧ idx2 1 = 1 ∧ idx2 2 = 3 ∧ idx2 3 = 4 := by decide
          fin_cases j <;> simp [r2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, vs, hD, hwk] <;> ring
        have hdist : ∃ i₁ i₂ : Fin 4, r2 i₁ ≠ 0 ∧ r2 i₂ ≠ 0 ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx2 i₁) (vs 3) ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] (idx2 i₂) (vs 3) := by
          have hmem (m : Fin 5) (hm : m ∈ ({1, 3, 4} : Finset (Fin 5))) : ∃ k : Fin 4, idx2 k = m ∧ r2 k ≠ 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact ⟨1, by decide, by simp [r2]⟩
            · exact ⟨2, by decide, by simp [r2]⟩
            · exact ⟨3, by decide, by simp [r2]⟩
          obtain ⟨i₁, hi1, hr1⟩ := hmem a ha; obtain ⟨i₂, hi2, hr2⟩ := hmem b hb
          exact ⟨i₁, i₂, hr1, hr2, by rw [hi1, hi2]; exact hab⟩
        obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank3_upgrade hα idx2 vs hvs_bot (fun k ↦ hwk _) hM3
          r2 rfl hrel hdist
        have hD_12 (k : Fin 4) : poleDW Q m3 2 (vs k) = poleDW Q m3 1 (vs k) := by
          fin_cases k <;> simp [vs, hD, hwk]
        have hC_12 (k : Fin 4) :
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 (vs k) =
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (vs k) := by
          set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
          have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
            have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left hα
          have hc25 := hget0 (w2V 5) hc_ne.2.1; have hc22 := hget0 (w2V 2) hc_ne.2.2.2
          fin_cases k
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff, hc22]
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff]
          · dsimp [vs, cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six]
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]
            simp [v5_eq_iff, hc25]
          · exact hwc12
        have hA_eq_ne : aeval (![X 0, X 1, X 1, X 2] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
          aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
        obtain ⟨y2, hy2⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG2 hA_eq_ne)
        rw [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy2
        obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol2 y2 hy2.1
        have htj_face4 : (fun q : Fin 4 ↦
            -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
              poleDW Q m3 ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) /
                (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
                  poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                    ((4 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M)))) =
            ![y2 0, y2 1, y2 1, y2 2] := by
          have h21_D : poleDW Q m3 2 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) =
              poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) := by
            rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_12 k]
          have h21_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) =
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
                (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * vs k M) := by
            rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_12 k]
          funext q; fin_cases q
          · exact htj_z 0
          · exact htj_z 1
          · rw [show (4 : Fin 5).succAbove = ![0, 1, 2, 3] by decide]; simp only [vec4_mk2_wc]; rw [h21_D, h21_C]; exact htj_z 1
          · exact htj_z 2
        have hT3 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 3 :=
          topSlotPropAt_of_surj_face_pair h hα {2} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT2 _ _ _)
            3 2 4 (fun q hq2 hq3 ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 2) hq2 | exact absurd rfl hq3)
            vs hvs_bot 1 (by
              show poleDW Q m3 ((4 : Fin 5).succAbove 3) (cols3 1) ≠ poleDW Q m3 ((2 : Fin 5).succAbove 3) (cols3 1)
              rw [(show (4 : Fin 5).succAbove 3 = 3 by decide), (show (2 : Fin 5).succAbove 3 = 4 by decide),
                hD.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hu3.symm)
            G2 hG2 (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
            tj htj_reg (by dsimp only; rw [htj_face4]; intro h0; apply hy2.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)
        refine diag_deriv_zero_of_surj_face h hα {2, 3} (fun q hq ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl; exact hT2 _ _ _; exact hT3)
          4 2 4 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (by decide) hq)
          (by decide) vs hvs_bot G2 hG2
          (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
          tj htj_reg (by dsimp only; rw [htj_face4]; intro h0; apply hy2.2; rw [← h0]; congr 2; funext i; fin_cases i <;> simp)
      have hC_w (x : Fin 4 → K) (m : Fin 5) (w : Vertex 5) := poleCW_e5W_split Q x m w
      have hD_w (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) := poleDW_e5W_pair hp (by decide) m3 m w
      rcases hr2_ne with hne | hne | hne
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        -- Witness `e(0,0,0,1,0)`: `C` on `[0,1,2,3,4] = [c1_2, c1_2, c1_2, 0, c1_3]`!
        refine ⟨e5W ![false, false, false, true, false], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          1, 3, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        -- Witness `e(0,0,0,0,1)`: `C` on `[0,1,2,3,4] = [c1_3, c1_3, c1_3, c1_3, 0]`!
        refine ⟨e5W ![false, false, false, false, true], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          3, 4, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
      · refine hrun2 _ hne fun m3 hα hPm ↦ ?_
        -- Witness `e(0,0,0,1,1)`: `C` on `[0,1,2,3,4] = [c2_0, c2_0, c2_0, 0, 0]`!
        refine ⟨e5W ![false, false, false, true, true], e5W_bot_of_wt_pos (by decide), fun m ↦ ?_, ?_,
          1, 3, by decide, by decide, ?_⟩
        · fin_cases m <;> (rw [hD_w]; simp only [ins_w2V_eq_vec]; simp [v5_eq_iff])
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
        · simp only [hC_w, Fin.sum_univ_four, Fin.sum_univ_six]
          simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff]
          intro h0; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0, mul_zero]
    · -- Branch 2b: `c1_1=c1_2=c1_3=c2_0=c2_1=c2_2=c2_5=0` → `kappa_curve_diag_kill` on `(4, 3, r₀ = 4)`!
      push Not at hr2_ne
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 4
        (mul_ne_zero (mul_ne_zero h.hα hp.1) hw0_poly) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨hα, hu3⟩, hAw0⟩ := hm3
      rw [hHw0_ev] at hAw0
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
        have h0 := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hα
      have hc20 := hget0 (w2V 0) hr2_ne.2.2; have hc21 := hget0 (w2V 1) hc_ne.2.2.1
      have hc22 := hget0 (w2V 2) hc_ne.2.2.2; have hc25 := hget0 (w2V 5) hc_ne.2.1
      have hD := hD_c3 m3
      have hC_m (m : Fin 5) (k : Fin 3) : poleCW Q x m (cols3 k) =
          match m, k with
          | 0, 0 => eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))
          | 1, 1 => eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))
          | 2, 1 => eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))
          | 3, 2 => eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))
          | 4, 1 => eval (poleZ x) (pderiv (w2V 3) (pderiv top4V Q))
          | 4, 2 => eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q))
          | _, _ => 0 := by
        fin_cases m <;> fin_cases k <;>
          (dsimp [cols3]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six];
            simp only [ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc20, hc21, hc22, hc25])
      dsimp only [x] at hC_m
      refine kappa_curve_diag_kill h hα hAw0 4 4 3 1 2 3 (by decide) (hT2 _ _ _)
        (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
        (by decide) cols3 hcols_bot (eval m3 (w2MidPolyQ Q 3))
        (eval (poleZ x) (pderiv (w2V 4) (pderiv top4V Q)))
        (eval (poleZ x) (pderiv (w2V 3) (pderiv top4V Q))) hu3
        ![0, 1, 1, 2]
        (fun k ↦ by fin_cases k; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨3, rfl⟩)
        (by decide) (by decide) 1 (by decide)
        (fun t q ↦ by
          have hi : (4 : Fin 5).succAbove = ![0, 1, 2, 3] := by decide
          rw [Fin.sum_univ_three, hi]; fin_cases q <;> simp [vec4_mk0_wc, vec4_mk1_wc, vec4_mk2_wc, vec4_mk3_wc, hD] <;> ring)
        (fun t q ↦ by
          have hi : (4 : Fin 5).succAbove = ![0, 1, 2, 3] := by decide
          rw [Fin.sum_univ_three, hi]; fin_cases q <;> (simp only [vec4_mk0_wc, vec4_mk1_wc, vec4_mk2_wc, vec4_mk3_wc, hC_m]; dsimp only [x]; ring))
        (fun t ↦ by rw [Fin.sum_univ_three, (show (3 : Fin 5).succAbove 3 = 4 by decide)]; simp [hD]; ring)
        (fun t ↦ by rw [Fin.sum_univ_three, (show (3 : Fin 5).succAbove 3 = 4 by decide)]; simp only [hC_m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vec4_3_wc]; dsimp only [x]; ring)


/-! #### Generic Rank-4 `Star 0` and `Star 1` Closures (`false_of_star0_generic`, `false_of_star1_generic`) -/

private theorem poleDW_e5W_star0 {Q : MvPolynomial (Vertex 4) K}
    (h3 : w2MidPolyQ Q 3 = 0) (h4 : w2MidPolyQ Q 4 = 0) (h5 : w2MidPolyQ Q 5 = 0)
    (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) :
    poleDW Q m3 m (e5W w) =
      (if Fin.insertNth m false (w2V 0) = w then eval m3 (w2MidPolyQ Q 0) else 0) +
      (if Fin.insertNth m false (w2V 1) = w then eval m3 (w2MidPolyQ Q 1) else 0) +
      (if Fin.insertNth m false (w2V 2) = w then eval m3 (w2MidPolyQ Q 2) else 0) := by
  rw [poleDW_e5W, Fin.sum_univ_six, h3, h4, h5]
  simp only [map_zero, ite_self, add_zero]

private theorem poleDW_e5W_star1 {Q : MvPolynomial (Vertex 4) K}
    (h1 : w2MidPolyQ Q 1 = 0) (h2 : w2MidPolyQ Q 2 = 0) (h5 : w2MidPolyQ Q 5 = 0)
    (m3 : Fin 3 → K) (m : Fin 5) (w : Vertex 5) :
    poleDW Q m3 m (e5W w) =
      (if Fin.insertNth m false (w2V 0) = w then eval m3 (w2MidPolyQ Q 0) else 0) +
      (if Fin.insertNth m false (w2V 3) = w then eval m3 (w2MidPolyQ Q 3) else 0) +
      (if Fin.insertNth m false (w2V 4) = w then eval m3 (w2MidPolyQ Q 4) else 0) := by
  rw [poleDW_e5W, Fin.sum_univ_six, h1, h2, h5]
  simp only [map_zero, ite_self, add_zero]

/-- **Generic Rank-4 Closure of `Star 0` (`u0, u1, u2 ≠ 0`, `u3 = u4 = u5 = 0`):**
4×4 Cramer on `cols4 = [(1,2), (1,3), (1,4), (2,3)]` has `det = u0 * u1 * u2^2 ≠ 0` on BOTH
`face 1` and `face 0`:
- Branch 1 (`c2_5 ≠ 0 ∨ c2_4 ≠ 0 ∨ c2_3 ≠ 0`): 5-col `topSlotPropAt_of_cramer4_and_c_diff` kills
  `TopSlotPropAt Q 0`, then `diag_deriv_zero_of_surj_face` on `(i = 1, j = 0, r₀ = 0)` kills `w2MidPolyQ Q 0 = 0`!
- Branch 2 (`c2_5 = c2_4 = c2_3 = 0`, `z_0 = z_1` identically on `cols4`!):
  `diag_deriv_zero_of_surj_face` on `(i = 1, j = 2, r₀ = 0)` with `hT1` kills `w2MidPolyQ Q 0 = 0`! -/
private theorem false_of_star0_generic [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (h3 : w2MidPolyQ Q 3 = 0) (h4 : w2MidPolyQ Q 4 = 0) (h5 : w2MidPolyQ Q 5 = 0)
    (h0 : w2MidPolyQ Q 0 ≠ 0) (h1 : w2MidPolyQ Q 1 ≠ 0) (h2 : w2MidPolyQ Q 2 ≠ 0) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hsum : w2MidPolyQ Q 0 + w2MidPolyQ Q 1 + w2MidPolyQ Q 2 = 0 := by
    have hs := sum_w2MidPolyQ_eq_zero h
    rw [Fin.sum_univ_six, h3, h4, h5] at hs
    linear_combination hs
  have hT1 : ∀ p q r : K, TopSlotPropAt Q p q r 1 :=
    topSlotPropAt_one_of_stars_ne h (Or.inl h1) (Or.inl h0)
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols4 : Fin 4 → Vertex 5 → K :=
    ![e5W ![false, true, true, false, false],
      e5W ![false, true, false, true, false],
      e5W ![false, true, false, false, true],
      e5W ![false, false, true, true, false]]
  have hcols_bot (k : Fin 4) : cols4 k bot5W = 0 := by
    fin_cases k <;> (dsimp [cols4]; apply e5W_bot_of_wt_pos; decide)
  have hdet01 (m3 : Fin 3 → K) (hu0 : eval m3 (w2MidPolyQ Q 0) ≠ 0)
      (hu1 : eval m3 (w2MidPolyQ Q 1) ≠ 0) (hu2 : eval m3 (w2MidPolyQ Q 2) ≠ 0) :
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((1 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((0 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      poleDW Q m3 0 (cols4 3) = eval m3 (w2MidPolyQ Q 2) ∧
      poleDW Q m3 1 (cols4 3) = eval m3 (w2MidPolyQ Q 2) := by
    have hD := fun m w ↦ poleDW_e5W_star0 h3 h4 h5 m3 m w
    have hu_sum : eval m3 (w2MidPolyQ Q 0) + eval m3 (w2MidPolyQ Q 1) + eval m3 (w2MidPolyQ Q 2) = 0 := by
      have hs := congrArg (eval m3) hsum
      simp only [map_add, map_zero] at hs; exact hs
    have hne_prod : eval m3 (w2MidPolyQ Q 0) * eval m3 (w2MidPolyQ Q 1) * eval m3 (w2MidPolyQ Q 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hu0 hu1) (pow_ne_zero 2 hu2)
    have hEntry (m : Fin 5) (l : Fin 4) : poleDW Q m3 m (cols4 l) =
        match m, l with
        | 0, 3 => eval m3 (w2MidPolyQ Q 2)
        | 1, 3 => eval m3 (w2MidPolyQ Q 2)
        | 2, 1 => eval m3 (w2MidPolyQ Q 2)
        | 2, 2 => eval m3 (w2MidPolyQ Q 1)
        | 3, 0 => eval m3 (w2MidPolyQ Q 2)
        | 3, 2 => eval m3 (w2MidPolyQ Q 1)
        | 4, 0 => eval m3 (w2MidPolyQ Q 2)
        | 4, 1 => eval m3 (w2MidPolyQ Q 1)
        | 4, 3 => eval m3 (w2MidPolyQ Q 0)
        | _, _ => 0 := by
      fin_cases m <;> fin_cases l <;> (dsimp [cols4]; simp [hD, ins_w2V_eq_vec, v5_eq_iff])
    refine ⟨?_, ?_, hEntry 0 3, hEntry 1 3⟩
    · rw [det_fin_four_wc]
      have hi : (1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧
          (1 : Fin 5).succAbove 2 = 3 ∧ (1 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hEntry]
      intro hd0; apply hne_prod
      linear_combination hd0 + eval m3 (w2MidPolyQ Q 1) * eval m3 (w2MidPolyQ Q 2) ^ 2 * hu_sum
    · rw [det_fin_four_wc]
      have hi : (0 : Fin 5).succAbove 0 = 1 ∧ (0 : Fin 5).succAbove 1 = 2 ∧
          (0 : Fin 5).succAbove 2 = 3 ∧ (0 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hEntry]
      intro hd0; apply hne_prod
      linear_combination hd0 + eval m3 (w2MidPolyQ Q 1) * eval m3 (w2MidPolyQ Q 2) ^ 2 * hu_sum
  have hH012 : w2MidPolyQ Q 0 * w2MidPolyQ Q 1 * w2MidPolyQ Q 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h0 h1) h2
  apply h0
  by_cases hc_ne : cPolyW2 Q (w2V 5) ≠ 0 ∨ cPolyW2 Q (w2V 4) ≠ 0 ∨ cPolyW2 Q (w2V 3) ≠ 0
  · -- Branch 1: `C[0] ≠ C[1]` via `ker(D)` witness `(0,2)/(0,3)/(0,4)` → `TopSlotPropAt Q 0` → `O(ε¹)` on `(1, 0, r₀ = 0)`!
    have hrun (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0)
        (hw_fn : ∀ m3 : Fin 3 → K, eval m3 (allDegAlpha Q) ≠ 0 → eval m3 P ≠ 0 →
          ∃ w : Vertex 5 → K, w bot5W = 0 ∧ (∀ m, poleDW Q m3 m w = 0) ∧
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w ≠
            poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 w) :
        w2MidPolyQ Q 0 = 0 := by
      refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 0
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hH012) hw0_poly) hP) fun m3 hm3 ↦ ?_
      simp only [map_mul, mul_ne_zero_iff] at hm3
      obtain ⟨⟨⟨hα, ⟨⟨hu0, hu1⟩, hu2⟩⟩, hAw0⟩, hPm⟩ := hm3
      rw [hHw0_ev] at hAw0
      obtain ⟨hd1, hd0, hD0, hD1⟩ := hdet01 m3 hu0 hu1 hu2
      obtain ⟨w, hwb, hwk, hwc⟩ := hw_fn m3 hα hPm
      have hT0 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 0 :=
        topSlotPropAt_of_cramer4_and_c_diff h hα hAw0 0 1 0
          (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
          cols4 hcols_bot hd1 hd0 3 (by rw [(show (0 : Fin 5).succAbove 0 = 1 by decide),
            (show (1 : Fin 5).succAbove 0 = 0 by decide), hD1, hD0])
          (by rw [(show (1 : Fin 5).succAbove 0 = 0 by decide), hD0]; exact hu2)
          w hwb (hwk _) (hwk _) (by rw [(show (0 : Fin 5).succAbove 0 = 1 by decide),
            (show (1 : Fin 5).succAbove 0 = 0 by decide)]; exact hwc)
      obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank_Md hα (1 : Fin 5).succAbove cols4 hcols_bot hd1
      obtain ⟨G0, hG0, hsol0⟩ := exists_eta_of_rank_Md hα (0 : Fin 5).succAbove cols4 hcols_bot hd0
      obtain ⟨y0, hy0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG0 (topA_ne_zero_of_allDegA_ne hMA hAw0))
      rw [map_mul, mul_ne_zero_iff] at hy0
      obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol0 y0 hy0.1
      exact diag_deriv_zero_of_surj_face h hα {0} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT0)
        0 1 0 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 0) hq)
        (by decide) cols4 hcols_bot G1 hG1
        (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol1 y hy; ⟨xK, hreg, hz⟩)
        tj htj_reg (by simp_rw [htj_z]; exact hy0.2)
    rcases hc_ne with hne | hne | hne
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      refine ⟨e5W ![true, false, true, false, false], e5W_bot_of_wt_pos (by decide),
        fun m ↦ by fin_cases m <;> (rw [poleDW_e5W_star0 h3 h4 h5]; simp [ins_w2V_eq_vec, v5_eq_iff]), ?_⟩
      simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]
      simp [v5_eq_iff]
      intro h0'; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0', mul_zero]
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      refine ⟨e5W ![true, false, false, true, false], e5W_bot_of_wt_pos (by decide),
        fun m ↦ by fin_cases m <;> (rw [poleDW_e5W_star0 h3 h4 h5]; simp [ins_w2V_eq_vec, v5_eq_iff]), ?_⟩
      simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]
      simp [v5_eq_iff]
      intro h0'; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0', mul_zero]
    · refine hrun _ hne fun m3 hα hPm ↦ ?_
      refine ⟨e5W ![true, false, false, false, true], e5W_bot_of_wt_pos (by decide),
        fun m ↦ by fin_cases m <;> (rw [poleDW_e5W_star0 h3 h4 h5]; simp [ins_w2V_eq_vec, v5_eq_iff]), ?_⟩
      simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]
      simp [v5_eq_iff]
      intro h0'; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0', mul_zero]
  · -- Branch 2: `c2_5 = c2_4 = c2_3 = 0` (`z_0 = z_1` identically on `cols4`!) → `O(ε¹)` on `(1, 2, r₀ = 0)` with `hT1`!
    push Not at hc_ne
    refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 0
      (mul_ne_zero (mul_ne_zero h.hα hH012) hw0_poly) fun m3 hm3 ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hm3
    obtain ⟨⟨hα, ⟨⟨hu0, hu1⟩, hu2⟩⟩, hAw0⟩ := hm3
    rw [hHw0_ev] at hAw0
    obtain ⟨hd1, _, _, _⟩ := hdet01 m3 hu0 hu1 hu2
    obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank_Md hα (1 : Fin 5).succAbove cols4 hcols_bot hd1
    have hD_01 (k : Fin 4) : poleDW Q m3 1 (cols4 k) = poleDW Q m3 0 (cols4 k) := by
      have hD := fun m w ↦ poleDW_e5W_star0 h3 h4 h5 m3 m w
      fin_cases k <;> (dsimp [cols4]; simp [hD, ins_w2V_eq_vec, v5_eq_iff])
    have hC_01 (k : Fin 4) :
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (cols4 k) =
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0 (cols4 k) := by
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hget0 (v : Vertex 4) (hv : cPolyW2 Q v = 0) : eval (poleZ x) (pderiv v (pderiv top4V Q)) = 0 := by
        have h0' := congrArg (eval m3) hv; rw [eval_cPolyW2 hMA v m3 hα, map_zero] at h0'
        exact (mul_eq_zero.mp h0').resolve_left hα
      have hc25 := hget0 (w2V 5) hc_ne.1
      have hc24 := hget0 (w2V 4) hc_ne.2.1
      have hc23 := hget0 (w2V 3) hc_ne.2.2
      fin_cases k <;> (dsimp [cols4]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc25, hc24, hc23])
    have hA_eq_ne : aeval (![X 0, X 0, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
      aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
    obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1 hA_eq_ne)
    rw [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy1
    obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol1 y1 hy1.1
    have htj_face2 : (fun q : Fin 4 ↦
        -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
          poleDW Q m3 ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) /
            (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                ((2 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M)))) =
        ![y1 0, y1 0, y1 2, y1 3] := by
      have h10_D : poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleDW Q m3 0 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_01 k]
      have h10_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 0
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_01 k]
      funext q; fin_cases q
      · exact htj_z 0
      · rw [show (2 : Fin 5).succAbove = ![0, 1, 3, 4] by decide]; simp only [vec4_mk1_wc]; rw [h10_D, h10_C]; exact htj_z 0
      · exact htj_z 2
      · exact htj_z 3
    refine diag_deriv_zero_of_surj_face h hα {1} (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]; exact hT1 _ _ _) 0 1 2
      (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 1) hq)
      (by decide) cols4 hcols_bot G1 hG1
      (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol1 y hy; ⟨xK, hreg, hz⟩)
      tj htj_reg (by dsimp only; rw [htj_face2]; intro h0'; apply hy1.2; rw [← h0']; congr 2; funext i; fin_cases i <;> simp)

/-- **Generic Rank-4 Closure of `Star 1` (`u0, u3, u4 ≠ 0`, `u1 = u2 = u5 = 0`):**
4×4 Cramer on `cols4 = [(0,2), (0,3), (0,4), (3,4)]` has `det = u0^2 * u3 * u4 ≠ 0` on BOTH
`face 2` and `face 1`:
- Branch 1 (`c2_5 ≠ 0`): 5-col `topSlotPropAt_of_cramer4_and_c_diff` with `ker(D)` witness `(0,1)`
  kills `TopSlotPropAt Q 1`, then `diag_deriv_zero_of_surj_face` on `(i = 2, j = 1, r₀ = 3)` kills `w2MidPolyQ Q 3 = 0`!
- Branch 2 (`c2_5 = 0`, `z_1 = z_2` identically on `cols4`!):
  `diag_deriv_zero_of_surj_face` on `(i = 2, j = 3, r₀ = 3)` with `hT2` kills `w2MidPolyQ Q 3 = 0`! -/
private theorem false_of_star1_generic [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (h1 : w2MidPolyQ Q 1 = 0) (h2 : w2MidPolyQ Q 2 = 0) (h5 : w2MidPolyQ Q 5 = 0)
    (h0 : w2MidPolyQ Q 0 ≠ 0) (h3 : w2MidPolyQ Q 3 ≠ 0) (h4 : w2MidPolyQ Q 4 ≠ 0) : False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hsum : w2MidPolyQ Q 0 + w2MidPolyQ Q 3 + w2MidPolyQ Q 4 = 0 := by
    have hs := sum_w2MidPolyQ_eq_zero h
    rw [Fin.sum_univ_six, h1, h2, h5] at hs
    linear_combination hs
  have hT2 : ∀ p q r : K, TopSlotPropAt Q p q r 2 :=
    topSlotPropAt_two_of_stars_ne h (Or.inl h0) (Or.inl h3)
  obtain ⟨w0, hw0_poly⟩ := exists_w0_allDegA_poly h.hα
  set Hw0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 2, C w0] : Fin 4 → MvPolynomial (Fin 3) K) (allDegA Q)
  have hHw0_ev (m3 : Fin 3 → K) : eval m3 Hw0 = eval ![m3 0, m3 1, m3 2, w0] (allDegA Q) := by
    simp only [Hw0, eval_aeval_wc]; congr 2; funext i; fin_cases i <;> simp
  let cols4 : Fin 4 → Vertex 5 → K :=
    ![e5W ![true, false, true, false, false],
      e5W ![true, false, false, true, false],
      e5W ![true, false, false, false, true],
      e5W ![false, false, false, true, true]]
  have hcols_bot (k : Fin 4) : cols4 k bot5W = 0 := by
    fin_cases k <;> (dsimp [cols4]; apply e5W_bot_of_wt_pos; decide)
  have hdet12 (m3 : Fin 3 → K) (hu0 : eval m3 (w2MidPolyQ Q 0) ≠ 0)
      (hu3 : eval m3 (w2MidPolyQ Q 3) ≠ 0) (hu4 : eval m3 (w2MidPolyQ Q 4) ≠ 0) :
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((2 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      (Matrix.of fun k l : Fin 4 ↦ poleDW Q m3 ((1 : Fin 5).succAbove k) (cols4 l)).det ≠ 0 ∧
      poleDW Q m3 1 (cols4 2) = eval m3 (w2MidPolyQ Q 3) ∧
      poleDW Q m3 2 (cols4 2) = eval m3 (w2MidPolyQ Q 3) := by
    have hD := fun m w ↦ poleDW_e5W_star1 h1 h2 h5 m3 m w
    have hu_sum : eval m3 (w2MidPolyQ Q 0) + eval m3 (w2MidPolyQ Q 3) + eval m3 (w2MidPolyQ Q 4) = 0 := by
      have hs := congrArg (eval m3) hsum
      simp only [map_add, map_zero] at hs; exact hs
    have hne_prod : eval m3 (w2MidPolyQ Q 0) ^ 2 * eval m3 (w2MidPolyQ Q 3) * eval m3 (w2MidPolyQ Q 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) hu3) hu4
    have hEntry (m : Fin 5) (l : Fin 4) : poleDW Q m3 m (cols4 l) =
        match m, l with
        | 0, 3 => eval m3 (w2MidPolyQ Q 0)
        | 1, 1 => eval m3 (w2MidPolyQ Q 4)
        | 1, 2 => eval m3 (w2MidPolyQ Q 3)
        | 1, 3 => eval m3 (w2MidPolyQ Q 0)
        | 2, 1 => eval m3 (w2MidPolyQ Q 4)
        | 2, 2 => eval m3 (w2MidPolyQ Q 3)
        | 2, 3 => eval m3 (w2MidPolyQ Q 0)
        | 3, 0 => eval m3 (w2MidPolyQ Q 4)
        | 3, 2 => eval m3 (w2MidPolyQ Q 3)
        | 4, 0 => eval m3 (w2MidPolyQ Q 4)
        | 4, 1 => eval m3 (w2MidPolyQ Q 3)
        | _, _ => 0 := by
      fin_cases m <;> fin_cases l <;> (dsimp [cols4]; simp [hD, ins_w2V_eq_vec, v5_eq_iff])
    refine ⟨?_, ?_, hEntry 1 2, hEntry 2 2⟩
    · rw [det_fin_four_wc]
      have hi : (2 : Fin 5).succAbove 0 = 0 ∧ (2 : Fin 5).succAbove 1 = 1 ∧
          (2 : Fin 5).succAbove 2 = 3 ∧ (2 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hEntry]
      intro hd0; apply hne_prod
      linear_combination hd0 + eval m3 (w2MidPolyQ Q 0) * eval m3 (w2MidPolyQ Q 3) * eval m3 (w2MidPolyQ Q 4) * hu_sum
    · rw [det_fin_four_wc]
      have hi : (1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧
          (1 : Fin 5).succAbove 2 = 3 ∧ (1 : Fin 5).succAbove 3 = 4 := by decide
      simp only [Matrix.of_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hEntry]
      intro hd0; apply hne_prod
      linear_combination hd0 + eval m3 (w2MidPolyQ Q 0) * eval m3 (w2MidPolyQ Q 3) * eval m3 (w2MidPolyQ Q 4) * hu_sum
  have hH034 : w2MidPolyQ Q 0 * w2MidPolyQ Q 3 * w2MidPolyQ Q 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h0 h3) h4
  apply h3
  by_cases hc_ne : cPolyW2 Q (w2V 5) ≠ 0
  · -- Branch 1: `c2_5 ≠ 0` → `ker(D)` witness `(0, 1)` → `TopSlotPropAt Q 1` → `O(ε¹)` on `(2, 1, r₀ = 3)`!
    refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 3
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h.hα hH034) hw0_poly) hc_ne) fun m3 hm3 ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hm3
    obtain ⟨⟨⟨hα, ⟨⟨hu0, hu3⟩, hu4⟩⟩, hAw0⟩, hPm⟩ := hm3
    rw [hHw0_ev] at hAw0
    obtain ⟨hd2, hd1, hD1, hD2⟩ := hdet12 m3 hu0 hu3 hu4
    let w : Vertex 5 → K := e5W ![true, true, false, false, false]
    have hwb : w bot5W = 0 := e5W_bot_of_wt_pos (by decide)
    have hwk (m : Fin 5) : poleDW Q m3 m w = 0 := by
      fin_cases m <;> (dsimp [w]; rw [poleDW_e5W_star1 h1 h2 h5]; simp [ins_w2V_eq_vec, v5_eq_iff])
    have hwc : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 w ≠
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 w := by
      dsimp [w]
      simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]
      simp [v5_eq_iff]
      intro h0'; apply hPm; rw [eval_cPolyW2 hMA _ m3 hα, h0', mul_zero]
    have hT1 : TopSlotPropAt Q (m3 0) (m3 1) (m3 2) 1 :=
      topSlotPropAt_of_cramer4_and_c_diff h hα hAw0 1 2 1
        (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd rfl hq)
        cols4 hcols_bot hd2 hd1 2 (by rw [(show (1 : Fin 5).succAbove 1 = 2 by decide),
          (show (2 : Fin 5).succAbove 1 = 1 by decide), hD2, hD1])
        (by rw [(show (2 : Fin 5).succAbove 1 = 1 by decide), hD1]; exact hu3)
        w hwb (hwk _) (hwk _) (by rw [(show (1 : Fin 5).succAbove 1 = 2 by decide),
          (show (2 : Fin 5).succAbove 1 = 1 by decide)]; exact hwc)
    obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank_Md hα (2 : Fin 5).succAbove cols4 hcols_bot hd2
    obtain ⟨G1, hG1, hsol1⟩ := exists_eta_of_rank_Md hα (1 : Fin 5).succAbove cols4 hcols_bot hd1
    obtain ⟨y1, hy1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG1 (topA_ne_zero_of_allDegA_ne hMA hAw0))
    rw [map_mul, mul_ne_zero_iff] at hy1
    obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol1 y1 hy1.1
    exact diag_deriv_zero_of_surj_face h hα {1} (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hT1)
      3 2 1 (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 1) hq)
      (by decide) cols4 hcols_bot G2 hG2
      (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
      tj htj_reg (by simp_rw [htj_z]; exact hy1.2)
  · -- Branch 2: `c2_5 = 0` (`z_1 = z_2` identically on `cols4`!) → `O(ε¹)` on `(2, 3, r₀ = 3)` with `hT2`!
    push Not at hc_ne
    refine w2MidPolyQ_eq_zero_of_dense_diag_deriv h 3
      (mul_ne_zero (mul_ne_zero h.hα hH034) hw0_poly) fun m3 hm3 ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hm3
    obtain ⟨⟨hα, ⟨⟨hu0, hu3⟩, hu4⟩⟩, hAw0⟩ := hm3
    rw [hHw0_ev] at hAw0
    obtain ⟨hd2, _, _, _⟩ := hdet12 m3 hu0 hu3 hu4
    obtain ⟨G2, hG2, hsol2⟩ := exists_eta_of_rank_Md hα (2 : Fin 5).succAbove cols4 hcols_bot hd2
    have hD_12 (k : Fin 4) : poleDW Q m3 2 (cols4 k) = poleDW Q m3 1 (cols4 k) := by
      have hD := fun m w ↦ poleDW_e5W_star1 h1 h2 h5 m3 m w
      fin_cases k <;> (dsimp [cols4]; simp [hD, ins_w2V_eq_vec, v5_eq_iff])
    have hC_12 (k : Fin 4) :
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2 (cols4 k) =
        poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1 (cols4 k) := by
      set x := ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
      have hc25 : eval (poleZ x) (pderiv (w2V 5) (pderiv top4V Q)) = 0 := by
        have h0' := congrArg (eval m3) hc_ne; rw [eval_cPolyW2 hMA _ m3 hα, map_zero] at h0'
        exact (mul_eq_zero.mp h0').resolve_left hα
      fin_cases k <;> (dsimp [cols4]; simp only [poleCW_e5W_split, Fin.sum_univ_four, Fin.sum_univ_six, ins_w2V_eq_vec, ins_singV_eq_vec]; simp [v5_eq_iff, hc25])
    have hA_eq_ne : aeval (![X 0, X 1, X 1, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (topA Q (m3 0) (m3 1) (m3 2)) ≠ 0 :=
      aeval_topA_ne_zero_of_diag hMA hAw0 _ (fun q ↦ by fin_cases q <;> simp)
    obtain ⟨y2, hy2⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hG2 hA_eq_ne)
    rw [map_mul, eval_aeval_wc, mul_ne_zero_iff] at hy2
    obtain ⟨tj, _, htj_reg, htj_z⟩ := hsol2 y2 hy2.1
    have htj_face3 : (fun q : Fin 4 ↦
        -eval m3 (allDegBeta Q) / eval m3 (allDegAlpha Q) -
          poleDW Q m3 ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) /
            (eval m3 (allDegAlpha Q) * (eval m3 (allDegAlpha Q) +
              poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2]
                ((3 : Fin 5).succAbove q) (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M)))) =
        ![y2 0, y2 1, y2 1, y2 3] := by
      have h21_D : poleDW Q m3 2 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleDW Q m3 1 (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleDW_add, poleDW_add, poleDW_e5W_bot, poleDW_e5W_bot, zero_add, zero_add, poleDW_sum, poleDW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleDW_smul, poleDW_smul, hD_12 k]
      have h21_C : poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 2
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) =
          poleCW Q ![(-eval m3 (allDegGamma Q) / eval m3 (allDegAlpha Q)), m3 0, m3 1, m3 2] 1
            (fun M ↦ (if M = bot5W then 1 else 0) + ∑ k : Fin 4, tj k * cols4 k M) := by
        rw [poleCW_add, poleCW_add, poleCW_e5W_bot, poleCW_e5W_bot, zero_add, zero_add, poleCW_sum, poleCW_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [poleCW_smul, poleCW_smul, hC_12 k]
      funext q; fin_cases q
      · exact htj_z 0
      · exact htj_z 1
      · rw [show (3 : Fin 5).succAbove = ![0, 1, 2, 4] by decide]; simp only [vec4_mk2_wc]; rw [h21_D, h21_C]; exact htj_z 1
      · exact htj_z 3
    refine diag_deriv_zero_of_surj_face h hα {2} (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]; exact hT2 _ _ _) 3 2 3
      (fun q hq ↦ by fin_cases q <;> first | decide | exact absurd (Finset.mem_singleton_self 2) hq)
      (by decide) cols4 hcols_bot G2 hG2
      (fun y hy ↦ let ⟨xK, _, hreg, hz⟩ := hsol2 y hy; ⟨xK, hreg, hz⟩)
      tj htj_reg (by dsimp only; rw [htj_face3]; intro h0'; apply hy2.2; rw [← h0']; congr 2; funext i; fin_cases i <;> simp)

/-! #### Complete `Star 0` / `Star 1` Vanishing & Final Uniform Public Theorems -/

private theorem star0_all_w2_zero_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (h3 : w2MidPolyQ Q 3 = 0) (h4 : w2MidPolyQ Q 4 = 0) (h5 : w2MidPolyQ Q 5 = 0) :
    ∀ r : Fin 6, w2MidPolyQ Q r = 0 := by
  have hsum : w2MidPolyQ Q 0 + w2MidPolyQ Q 1 + w2MidPolyQ Q 2 = 0 := by
    have hs := sum_w2MidPolyQ_eq_zero h
    rw [Fin.sum_univ_six, h3, h4, h5] at hs
    linear_combination hs
  by_cases h0 : w2MidPolyQ Q 0 = 0
  · by_cases h1 : w2MidPolyQ Q 1 = 0
    · have h2 : w2MidPolyQ Q 2 = 0 := by linear_combination hsum - h0 - h1
      intro r; match r with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
    · exfalso; refine false_of_pair_12 h ⟨h1, by linear_combination hsum - h0, fun r hr1 hr2 ↦ ?_⟩
      match r with
      | 0 => exact h0 | 1 => exact absurd rfl hr1 | 2 => exact absurd rfl hr2
      | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  · by_cases h1 : w2MidPolyQ Q 1 = 0
    · exfalso; refine false_of_pair_02 h ⟨h0, by linear_combination hsum - h1, fun r hr0 hr2 ↦ ?_⟩
      match r with
      | 0 => exact absurd rfl hr0 | 1 => exact h1 | 2 => exact absurd rfl hr2
      | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
    · by_cases h2 : w2MidPolyQ Q 2 = 0
      · exfalso; refine false_of_pair_01 h ⟨h0, by linear_combination hsum - h2, fun r hr0 hr1 ↦ ?_⟩
        match r with
        | 0 => exact absurd rfl hr0 | 1 => exact absurd rfl hr1 | 2 => exact h2
        | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
      · exact (false_of_star0_generic h h3 h4 h5 h0 h1 h2).elim

private theorem star1_all_w2_zero_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (h1 : w2MidPolyQ Q 1 = 0) (h2 : w2MidPolyQ Q 2 = 0) (h5 : w2MidPolyQ Q 5 = 0) :
    ∀ r : Fin 6, w2MidPolyQ Q r = 0 := by
  have hsum : w2MidPolyQ Q 0 + w2MidPolyQ Q 3 + w2MidPolyQ Q 4 = 0 := by
    have hs := sum_w2MidPolyQ_eq_zero h
    rw [Fin.sum_univ_six, h1, h2, h5] at hs
    linear_combination hs
  by_cases h0 : w2MidPolyQ Q 0 = 0
  · by_cases h3 : w2MidPolyQ Q 3 = 0
    · have h4 : w2MidPolyQ Q 4 = 0 := by linear_combination hsum - h0 - h3
      intro r; match r with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
    · exfalso; refine false_of_pair_34 h ⟨h3, by linear_combination hsum - h0, fun r hr3 hr4 ↦ ?_⟩
      match r with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
      | 3 => exact absurd rfl hr3 | 4 => exact absurd rfl hr4 | 5 => exact h5
  · by_cases h3 : w2MidPolyQ Q 3 = 0
    · exfalso; refine false_of_pair_04 h ⟨h0, by linear_combination hsum - h3, fun r hr0 hr4 ↦ ?_⟩
      match r with
      | 0 => exact absurd rfl hr0 | 1 => exact h1 | 2 => exact h2
      | 3 => exact h3 | 4 => exact absurd rfl hr4 | 5 => exact h5
    · by_cases h4 : w2MidPolyQ Q 4 = 0
      · exfalso; refine false_of_pair_03 h ⟨h0, by linear_combination hsum - h4, fun r hr0 hr3 ↦ ?_⟩
        match r with
        | 0 => exact absurd rfl hr0 | 1 => exact h1 | 2 => exact h2
        | 3 => exact absurd rfl hr3 | 4 => exact h4 | 5 => exact h5
      · exact (false_of_star1_generic h h1 h2 h5 h0 h3 h4).elim

private theorem layeredGradG_w2_zero_of_all_w2MidPolyQ [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : PoleR1Data Q)
    (hall : ∀ r : Fin 6, w2MidPolyQ Q r = 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 → layeredGradG Q x₀ x₁ x₂ x₃ v = 0 := by
  intro x₀ x₁ x₂ x₃ hg v hv2
  have hex : ∃ r : Fin 6, w2V r = v :=
    (show ∀ v' : Vertex 4, Cube.weight v' = 2 → ∃ r : Fin 6, w2V r = v' by decide) v hv2
  obtain ⟨r, rfl⟩ := hex
  exact layeredGradG_eq_zero_of_w2MidPolyQ h r (hall r) x₀ x₁ x₂ x₃ hg

private theorem layeredGradG_w2_zero_of_revDirPoly_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K}
    (hw2' : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly (revDirPoly Q)) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 →
        layeredGradG (complementPoly (revDirPoly Q)) x₀ x₁ x₂ x₃ v = 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0 := by
  intro x₀ x₁ x₂ x₃ hg v hv2
  have hg' : GenericPoleTriple (complementPoly (revDirPoly Q)) x₀ x₁ x₂ := by
    rw [complementPoly_revDirPoly, genericPoleTriple_revDirPoly_iff]; exact hg
  have h1 := hw2' x₀ x₁ x₂ x₃ hg' (revVertex v)
    ((show ∀ w : Vertex 4, Cube.weight w = 2 → Cube.weight (revVertex w) = 2 by decide) v hv2)
  rw [complementPoly_revDirPoly, layeredGradG_revDirPoly] at h1
  have hrr : revVertex (revVertex v) = v :=
    (show ∀ w : Vertex 4, revVertex (revVertex w) = w by decide) v
  rwa [hrr] at h1

/-- **Support-free `W₂`-vanishing whenever `clearedGradX (complementPoly Q) (lagW3 0) ≠ 0`:**
uses ZERO assumptions on the other three `W₃` slots `1, 2, 3`! -/
theorem layeredGradG_w2_zero_of_g0_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hg0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0 := by
  set R := complementPoly Q
  have hR : PoleR1Data R := poleR1Data_of_dpv h
  have hCR := (allDegCandidate_of_isBHCCPoly hR.hQ).1
  have hcrossR : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i j
  have hkill0 : (∀ p q r : K, TopSlotPropAt R p q r 0) → False := fun hall ↦
    hg0 (clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha hCR.multiAffine hR.hα hR.hΔ 0 hall)
  refine layeredGradG_w2_zero_of_all_w2MidPolyQ hR ?_
  rcases topSlotPropAt_zero_all_or_weight2_support hCR.multiAffine hcrossR hR.hΔ hR.hW0R with
    hT0 | hstar0 | hstar2 | hstar3 | hplane0
  · exact absurd hT0 hkill0
  · exact star0_all_w2_zero_r1 hR
      (w2MidPolyQ_eq_zero_of_genericPole hR 3 fun _ _ _ _ hg ↦ hstar0 _ _ _ _ hg _ (by decide) (by decide))
      (w2MidPolyQ_eq_zero_of_genericPole hR 4 fun _ _ _ _ hg ↦ hstar0 _ _ _ _ hg _ (by decide) (by decide))
      (w2MidPolyQ_eq_zero_of_genericPole hR 5 fun _ _ _ _ hg ↦ hstar0 _ _ _ _ hg _ (by decide) (by decide))
  · -- `Star 2` on `R` transports via `revDirPoly` to `Star 1` on `revDirPoly R`:
    have hR' := poleR1Data_revDirPoly hR
    have hall' : ∀ r : Fin 6, w2MidPolyQ (revDirPoly R) r = 0 := star1_all_w2_zero_r1 hR'
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 4 fun _ _ _ _ hg ↦ hstar2 _ _ _ _ hg _ (by decide) (by decide))
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 2 fun _ _ _ _ hg ↦ hstar2 _ _ _ _ hg _ (by decide) (by decide))
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 0 fun _ _ _ _ hg ↦ hstar2 _ _ _ _ hg _ (by decide) (by decide))
    intro r
    have hinv : revW2Idx (revW2Idx r) = r := by revert r; decide
    rw [← hinv, ← w2MidPolyQ_revDirPoly hR]; exact hall' (revW2Idx r)
  · -- `Star 3` on `R` transports via `revDirPoly` to `Star 0` on `revDirPoly R`:
    have hR' := poleR1Data_revDirPoly hR
    have hall' : ∀ r : Fin 6, w2MidPolyQ (revDirPoly R) r = 0 := star0_all_w2_zero_r1 hR'
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 3 fun _ _ _ _ hg ↦ hstar3 _ _ _ _ hg _ (by decide) (by decide))
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 1 fun _ _ _ _ hg ↦ hstar3 _ _ _ _ hg _ (by decide) (by decide))
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 0 fun _ _ _ _ hg ↦ hstar3 _ _ _ _ hg _ (by decide) (by decide))
    intro r
    have hinv : revW2Idx (revW2Idx r) = r := by revert r; decide
    rw [← hinv, ← w2MidPolyQ_revDirPoly hR]; exact hall' (revW2Idx r)
  · -- `Plane 0` on `R`:
    have h0 : w2MidPolyQ R 0 = 0 := w2MidPolyQ_eq_zero_of_genericPole hR 0 fun x₀ x₁ x₂ x₃ hg ↦ by
      have hp := (hplane0 x₀ x₁ x₂ x₃ hg).2.1; exact (show OneStep.pairV 2 3 = w2V 0 by decide) ▸ hp
    have h5 : w2MidPolyQ R 5 = 0 := w2MidPolyQ_eq_zero_of_genericPole hR 5 fun x₀ x₁ x₂ x₃ hg ↦ by
      have hp := (hplane0 x₀ x₁ x₂ x₃ hg).1; exact (show OneStep.pairV 0 1 = w2V 5 by decide) ▸ hp
    have h21 : w2MidPolyQ R 2 = -w2MidPolyQ R 1 := by
      refine eq_neg_of_add_eq_zero_left (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hR.hα fun m hm ↦ ?_)
      rw [map_add, eval_w2MidPolyQ_eq_layeredGradG_r1 hR m hm 2, eval_w2MidPolyQ_eq_layeredGradG_r1 hR m hm 1]
      have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
      have hgen : GenericPoleTriple R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) :=
        ⟨m 2, by rw [hm']; exact hm, by rw [hm']; field_simp [hm]; ring⟩
      have hp := (hplane0 _ _ _ (m 2) hgen).2.2.2
      rw [show OneStep.pairV 1 3 = w2V 1 by decide, show OneStep.pairV 1 2 = w2V 2 by decide] at hp
      linear_combination hp
    have h43 : w2MidPolyQ R 4 = -w2MidPolyQ R 3 := by
      refine eq_neg_of_add_eq_zero_left (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hR.hα fun m hm ↦ ?_)
      rw [map_add, eval_w2MidPolyQ_eq_layeredGradG_r1 hR m hm 4, eval_w2MidPolyQ_eq_layeredGradG_r1 hR m hm 3]
      have hm' : (![m 0, m 1, m 2] : Fin 3 → K) = m := by funext i; fin_cases i <;> rfl
      have hgen : GenericPoleTriple R (-eval m (allDegGamma R) / eval m (allDegAlpha R)) (m 0) (m 1) :=
        ⟨m 2, by rw [hm']; exact hm, by rw [hm']; field_simp [hm]; ring⟩
      have hp := (hplane0 _ _ _ (m 2) hgen).2.2.1
      rw [show OneStep.pairV 0 3 = w2V 3 by decide, show OneStep.pairV 0 2 = w2V 4 by decide] at hp
      linear_combination hp
    by_cases h1 : w2MidPolyQ R 1 = 0
    · exact star1_all_w2_zero_r1 hR h1 (by rw [h21, h1, neg_zero]) h5
    · by_cases h3 : w2MidPolyQ R 3 = 0
      · exact star0_all_w2_zero_r1 hR h3 (by rw [h43, h3, neg_zero]) h5
      · exact (false_of_plane0_r1 hR hkill0 ⟨h0, h5, h1, h3, h21, h43⟩).elim

/-- **Support-free `W₂`-vanishing whenever `clearedGradX (complementPoly Q) (lagW3 1) ≠ 0`:**
uses ZERO assumptions on the other three `W₃` slots `0, 2, 3`! -/
theorem layeredGradG_w2_zero_of_g1_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hg1 : clearedGradX (complementPoly Q) (lagW3 1) ≠ 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0 := by
  set R := complementPoly Q
  have hR : PoleR1Data R := poleR1Data_of_dpv h
  have hCR := (allDegCandidate_of_isBHCCPoly hR.hQ).1
  have hcrossR : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i j
  have hkill1 : (∀ p q r : K, TopSlotPropAt R p q r 1) → False := fun hall ↦
    hg1 (clearedGradX_lagW3_eq_zero_of_topSlotPropAt_of_alpha hCR.multiAffine hR.hα hR.hΔ 1 hall)
  refine layeredGradG_w2_zero_of_all_w2MidPolyQ hR ?_
  rcases topSlotPropAt_one_all_or_weight2_support hCR.multiAffine hcrossR hR.hΔ hR.hW0R with
    hT1 | hstar1 | hstar3
  · exact absurd hT1 hkill1
  · exact star1_all_w2_zero_r1 hR
      (w2MidPolyQ_eq_zero_of_genericPole hR 1 fun _ _ _ _ hg ↦ hstar1 _ _ _ _ hg _ (by decide) (by decide))
      (w2MidPolyQ_eq_zero_of_genericPole hR 2 fun _ _ _ _ hg ↦ hstar1 _ _ _ _ hg _ (by decide) (by decide))
      (w2MidPolyQ_eq_zero_of_genericPole hR 5 fun _ _ _ _ hg ↦ hstar1 _ _ _ _ hg _ (by decide) (by decide))
  · have hR' := poleR1Data_revDirPoly hR
    have hall' : ∀ r : Fin 6, w2MidPolyQ (revDirPoly R) r = 0 := star0_all_w2_zero_r1 hR'
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 3 fun _ _ _ _ hg ↦ hstar3 _ _ _ _ hg _ (by decide) (by decide))
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 1 fun _ _ _ _ hg ↦ hstar3 _ _ _ _ hg _ (by decide) (by decide))
      (by rw [w2MidPolyQ_revDirPoly hR]; exact w2MidPolyQ_eq_zero_of_genericPole hR 0 fun _ _ _ _ hg ↦ hstar3 _ _ _ _ hg _ (by decide) (by decide))
    intro r
    have hinv : revW2Idx (revW2Idx r) = r := by revert r; decide
    rw [← hinv, ← w2MidPolyQ_revDirPoly hR]; exact hall' (revW2Idx r)

/-- **Uniform `W₂`-vanishing across ALL 15 nonempty `W₃`-supports:**
whenever `∃ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0`, `layeredGradG (complementPoly Q)`
vanishes identically on all weight-2 vertices at every `GenericPoleTriple`! -/
theorem layeredGradG_w2_zero_of_nonempty_W3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hne : ∃ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0) :
    ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      ∀ v : Vertex 4, Cube.weight v = 2 →
        layeredGradG (complementPoly Q) x₀ x₁ x₂ x₃ v = 0 := by
  obtain ⟨q, hq⟩ := hne
  fin_cases q
  · exact layeredGradG_w2_zero_of_g0_ne_zero h hq
  · exact layeredGradG_w2_zero_of_g1_ne_zero h hq
  · have hq' : clearedGradX (complementPoly (revDirPoly Q)) (lagW3 1) ≠ 0 := by
      rw [complementPoly_revDirPoly, clearedGradX_revDirPoly, revVertex_lagW3]
      rwa [show (1 : Fin 4).rev = 2 by decide]
    exact layeredGradG_w2_zero_of_revDirPoly_r1
      (layeredGradG_w2_zero_of_g1_ne_zero (doublePoleVanishData_revDirPoly h) hq')
  · have hq' : clearedGradX (complementPoly (revDirPoly Q)) (lagW3 0) ≠ 0 := by
      rw [complementPoly_revDirPoly, clearedGradX_revDirPoly, revVertex_lagW3]
      rwa [show (0 : Fin 4).rev = 3 by decide]
    exact layeredGradG_w2_zero_of_revDirPoly_r1
      (layeredGradG_w2_zero_of_g0_ne_zero (doublePoleVanishData_revDirPoly h) hq')

/-- **Uniform `r ≥ 2` Across ALL 15 Nonempty `W₃`-Supports (`two_le_globalMinOrderBT_of_nonempty_W3`):**
for EVERY `DoublePoleVanishData Q` with `∃ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0`,
`2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1`
holds unconditionally — simultaneously closing ALL 8/8 `r = 1` orbits of
`DoublePoleVanishPartialW3Cover` (including `{0, 1}`, `{0}`, `{1}`)! -/
theorem two_le_globalMinOrderBT_of_nonempty_W3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hne : ∃ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1 :=
  two_le_globalMinOrderBT_of_layeredGradG_w2_zero h (layeredGradG_w2_zero_of_nonempty_W3 h hne)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
