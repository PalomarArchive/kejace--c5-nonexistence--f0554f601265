module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1Close

/-!
# World II, Subcase S2, `FlatPropBotW2Zero`: Complete `|N(REV Q)| = 1 ∧ Sing` Closure (`World2S2FlatBotW2ZeroRevN1`)

Eliminates `|N(REV Q)| = 1 ∧ Sing(Q)` across ALL of `HypWorldIIS2FifthFlatPropBotW2Zero K`
(both `topA = 0` and `topA ≠ 0`!) over any algebraically closed field `K` of characteristic `0`:

1. **`eval_splitProfX_pderiv_eq_zero_of_flat_revN1` (Section 1):**
   Using ONLY `hflat` (`eval_splitProfX_rev_pderiv_w1_eq_zero_of_flat`), `eval_pderiv_bot4V_splitProfX_eq_zero`,
   `wronskian1_zero_and_wronskian2_ne_zero_of_revN1`, and TWO `decide`-verified single-vertex
   `layB` 1st-order `crossPoly4 = 0` witnesses (`exists_w1_gradY_witness`, `exists_w2_gradX_witness`),
   proves that ALL 11 non-top vertices `v` with `Cube.weight v ≤ 1 ∨ v n₀ = true` satisfy
   `eval (splitProfX (REV Q) x) (pderiv v (REV Q)) = 0` (ZERO `PoleVanish` needed!).
2. **`not_rev_N1_of_flatPropBotW2Zero_of_sing` (Section 2):**
   Combines `two_le_globalMinOrderBT_of_flatPropBot_of_sing` (`2 ≤ r`),
   `eval_wt1_homogPartBT_botTopDisc_rev_eq_zero_of_revN1_w2Zero` (`hDr_w2`),
   `eval_splitProfX_pderiv_eq_zero_of_flat_revN1`, the `xShift0` power-series setup
   (`World2S2FlatBotRevN1R2Setup.coeff_eval₂_PS_diff_minOrder`), and `rigid_revN1_r2_n0_zero` /
   `rigid_revN1_r2_n0_one` (`World2S2FlatBotRevN1R2Rigid`) + `revDirPoly` transport for `n₀ ∈ {2, 3}`
   to prove `False` unconditionally for ALL FOUR `n₀ ∈ {0, 1, 2, 3}`!
3. **`rev_in_S2_of_flatPropBotW2Zero_of_topA_ne_zero` (Section 3):**
   Combines `s2_rev_trichotomy` with `not_rev_N2_of_flatPropBot`,
   `sing_of_flatPropBotW2Zero_of_topA_ne_zero`, and `not_rev_N1_of_flatPropBotW2Zero_of_sing`
   to prove unconditionally that every `Q` in `HypWorldIIS2FifthFlatPropBotW2Zero K` with
   `topA Q ≠ 0` at some `GenericPoleTriple` MUST satisfy `Sing(Q)` AND `REV Q ∈ S2`
   (`clearedAlpha1 R = 0 ∧ clearedA1 R = 0 ∧ clearedB1 R = 0 ∧ S2ZClosureBlockedPerturbed R`)!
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

private abbrev V4 := Vertex 4
private abbrev V5 := Vertex 5

/-! ### Section 1: Pure `layB` 1st-Order Collapse & Lower-Face Gradient Support -/

private theorem eq_bot4V_of_wt0_n1z (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_n1z (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem singV_singVIdx_n1z (v : Vertex 4) (h : Cube.weight v = 1) : singV (singVIdx v) = v := by
  revert v h; decide

private theorem eq_lagW3_of_wt3_n1z (v : Vertex 4) (h : Cube.weight v = 3) : lagW3 (lagW3Idx v) = v := by
  revert v h; decide

private theorem singV_ne_top4V_n1z (k : Fin 4) : singV k ≠ top4V := by
  revert k; decide

private theorem singV_ne_lagW3_n1z (k n₀ : Fin 4) : singV k ≠ lagW3 n₀ := by
  revert k n₀; decide

private theorem lagW3_ne_top4V_n1z (q : Fin 4) : lagW3 q ≠ top4V := by
  revert q; decide

private theorem wt_singV_le2_n1z (k : Fin 4) : Cube.weight (singV k) ≤ 2 := by
  revert k; decide

private theorem wt_ins_true_le2_n1z (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by
  revert k v hv; decide

private theorem wt_ins_true_lagW3_n1z (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem missCoord_ins_true_lagW3_n1z (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem wt_rem_ne_top_of_wt2_n1z (m : Fin 5) (S : Vertex 5) (hS : Cube.weight S = 2) :
    Fin.removeNth m S ≠ top4V := by
  revert m S hS; decide

private theorem wt_rem_eq_one_of_wt2_true_n1z (k : Fin 5) (S : Vertex 5) (hS : Cube.weight S = 2)
    (hSk : S k = true) : Cube.weight (Fin.removeNth k S) = 1 := by
  revert k S hS hSk; decide

private theorem wt_ins_false_top4V_n1z (m : Fin 5) :
    Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by
  revert m; decide

private theorem wt_ins_true_eq_succ_n1z (j : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth j true v : Vertex 5) = Cube.weight v + 1 := by
  revert j v; decide

private theorem miss_ins_true_wt3_n1z (j : Fin 5) (v : Vertex 4) (h : Cube.weight v = 3) :
    missCoord (Fin.insertNth j true v) = j.succAbove (PoleJetGood.lagIdx v) := by
  revert j v; decide

private theorem wt_lagW3_n1z (n : Fin 4) : Cube.weight (lagW3 n) = 3 := by
  revert n; decide

private theorem lagIdx_lagW3_n1z (n : Fin 4) : PoleJetGood.lagIdx (lagW3 n) = n := by
  revert n; decide

private theorem revVertex_lagW3_n1z (n : Fin 4) : revVertex (lagW3 n) = lagW3 n.rev := by
  revert n; decide

private theorem w2Triple_mem_iff_n1z (n₀ : Fin 4) (v : Vertex 4) :
    let (u₀, u₁, u₂) := w2Triple n₀
    (v = u₀ ∨ v = u₁ ∨ v = u₂) ↔ (Cube.weight v = 2 ∧ v n₀ = false) := by
  revert n₀ v; decide

private theorem w2Triple_ne_n1z (n₀ : Fin 4) :
    (w2Triple n₀).1 ≠ (w2Triple n₀).2.1 ∧ (w2Triple n₀).1 ≠ (w2Triple n₀).2.2 ∧
    (w2Triple n₀).2.1 ≠ (w2Triple n₀).2.2 ∧
    (w2Triple n₀).1 ≠ top4V ∧ (w2Triple n₀).2.1 ≠ top4V ∧ (w2Triple n₀).2.2 ≠ top4V ∧
    (w2Triple n₀).1 ≠ lagW3 n₀ ∧ (w2Triple n₀).2.1 ≠ lagW3 n₀ ∧ (w2Triple n₀).2.2 ≠ lagW3 n₀ ∧
    lagW3 n₀ ≠ top4V := by
  revert n₀; decide

private theorem not_w2_or_lagW3_iff_n1z (n₀ : Fin 4) (v : Vertex 4) (hv : v ≠ top4V) :
    v ≠ lagW3 n₀ → v ≠ (w2Triple n₀).1 → v ≠ (w2Triple n₀).2.1 → v ≠ (w2Triple n₀).2.2 →
      Cube.weight v ≤ 1 ∨ v n₀ = true := by
  revert n₀ v hv; decide

private theorem lagW3_bit_eq_true_iff_ne_n1z (n₀ n : Fin 4) :
    lagW3 n n₀ = true ↔ n ≠ n₀ := by
  revert n₀ n; decide

private theorem eq_w3_or_bot_or_top_n1z (v : Vertex 4)
    (h1 : Cube.weight v ≠ 1) (h2 : Cube.weight v ≠ 2) :
    Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V := by
  revert v h1 h2; decide

/-- All 16 `(n₀, k)` pairs admit a weight-2 5-cube vertex `S` and faces `k_hit, k_zero : Fin 5`
that isolate `∂_{singV k} R (splitProfY R x) = 0` directly in a single `layB` 1st-order cross
equation (the indirect `lagW3 n₀` lower-face contribution cancels identically!). -/
private theorem exists_w1_gradY_witness (n₀ k : Fin 4) :
    ∃ (S : Vertex 5) (k_hit k_zero : Fin 5),
      Cube.weight S = 2 ∧
      S k_hit = true ∧ Fin.removeNth k_hit S = singV k ∧
      S k_zero = false ∧
      ((S (k_hit.succAbove n₀) = true ∧ S (k_zero.succAbove n₀) = true) ∨
       (S (k_hit.succAbove n₀) = false ∧ S (k_zero.succAbove n₀) = false ∧
         Fin.removeNth (k_hit.succAbove n₀) S = Fin.removeNth (k_zero.succAbove n₀) S)) := by
  revert n₀ k; decide

/-- All 12 `(n₀, v)` pairs (`Cube.weight v = 2`, `v n₀ = true`) admit a weight-2 5-cube vertex `S`
and faces `k_hit, k_zero : Fin 5` such that `S` hits `v` on the indirect lower face
`k_hit.succAbove n₀` and misses the indirect lower face `k_zero.succAbove n₀`! -/
private theorem exists_w2_gradX_witness (n₀ : Fin 4) (v : Vertex 4)
    (hv2 : Cube.weight v = 2) (hvn0 : v n₀ = true) :
    ∃ (S : Vertex 5) (k_hit k_zero : Fin 5),
      Cube.weight S = 2 ∧
      S (k_hit.succAbove n₀) = false ∧ Fin.removeNth (k_hit.succAbove n₀) S = v ∧
      S (k_zero.succAbove n₀) = true := by
  revert n₀ v hv2 hvn0; decide

private theorem allDegAlpha_rev_ne_n1z {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0) :
    allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_n1z {Q : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc Q = 0) :
    allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem splitProfX_eq_revPoleProf_n1z (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    splitProfX P x = revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val P x) := by
  rw [splitProfX_eq_weightFin5]
  funext v
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h]); simp [revPoleProf, hw, h]
  · have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h]); simp [revPoleProf, hw, h]
  · have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h]); simp [revPoleProf, hw, h]
  · have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h]); simp [revPoleProf, hw, h]
  · have hw : weightFin5 v = 4 := Fin.ext (by simp [weightFin5, h]); simp [revPoleProf, hw, h]

private theorem lower4_layB_eq_revPoleProf0_n1z (x : Fin 4 → K) (m : Fin 5) :
    lower4 (layB (x 0) (x 1) (x 2) (x 3)) m = revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [lower4, ext0, wt_ins_false_top4V_n1z m, revPoleProf, show Cube.weight top4V = 4 by decide]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_n1z v h4)
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [revPoleProf, topProfile, h]

private theorem update_lower4_layB_eq_splitProfX_n1z (P : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (m : Fin 5) :
    update (lower4 (layB (x 0) (x 1) (x 2) (x 3)) m) top4V (x4Val P x) = splitProfX P x := by
  rw [lower4_layB_eq_revPoleProf0_n1z, splitProfX_eq_revPoleProf_n1z]
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [revPoleProf, show Cube.weight top4V = 4 by decide]
  · rw [update_of_ne hv]
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_n1z v h4)
    have hle := Cube.CountingCompletion.weight_le v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [revPoleProf, topProfile, h]

private theorem upLimB_layB_eq_update_splitProfY_n1z (P : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (k : Fin 5) :
    update (upLimB (layB (x 0) (x 1) (x 2) (x 3)) (fun _ ↦ x4Val P x) k) top4V (x5Val P x) =
      splitProfY P x := by
  funext v
  rw [splitProfY_eq_weightFin5]
  by_cases hv : v = top4V
  · subst hv
    have hw : weightFin5 (top4V : Vertex 4) = 4 := by decide
    simp [hw]
  · rw [update_of_ne hv]
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_n1z v h4)
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h
    · have hw5 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 1 := by revert k v h; decide
      have hw : weightFin5 v = 0 := Fin.ext (by simp [weightFin5, h])
      simp [upLimB, layB, w3PerturbInit, hw5, hw]
    · have hw5 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 2 := by revert k v h; decide
      have hw : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, h])
      simp [upLimB, layB, w3PerturbInit, hw5, hw]
    · have hw5 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 3 := by revert k v h; decide
      have hw : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, h])
      simp [upLimB, layB, w3PerturbInit, hw5, hw]
    · have hw5 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 4 := by revert k v h; decide
      have hw : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, h])
      simp [upLimB, hw5, hw]

private theorem eval_pderiv_top4V_splitProfX_n1z {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 4 → K) :
    eval (splitProfX P x) (pderiv top4V P) = eval x (allDegA P) := by
  have h1 : eval (splitProfX P x) (pderiv top4V P) =
      eval (fun v : Vertex 4 ↦ ![x 0, x 1, x 2, x 3, 0] (weightFin5 v)) (pderiv top4V P) := by
    rw [splitProfX_eq_weightFin5]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) ?_
    intro u hu
    have hne4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_n1z u h4)
    have hle : Cube.weight u ≤ 4 := Cube.CountingCompletion.weight_le u
    have hcases : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨ Cube.weight u = 3 := by omega
    rcases hcases with h | h | h | h
    · have hw : weightFin5 u = 0 := Fin.ext (by simp [weightFin5, h]); simp [hw]
    · have hw : weightFin5 u = 1 := Fin.ext (by simp [weightFin5, h]); simp [hw]
    · have hw : weightFin5 u = 2 := Fin.ext (by simp [weightFin5, h]); simp [hw]
    · have hw : weightFin5 u = 3 := Fin.ext (by simp [weightFin5, h]); simp [hw]
  rw [h1, eval_pderiv_top4V_layer_allDeg hMA]
  exact congrArg (fun f ↦ eval f (allDegA P)) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem eval_pderiv_top4V_splitProfY_n1z {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 4 → K) :
    eval (splitProfY P x) (pderiv top4V P) = eval (shift4Val P x) (allDegA P) := by
  have h1 : eval (splitProfY P x) (pderiv top4V P) =
      eval (fun v : Vertex 4 ↦ ![shift4Val P x 0, shift4Val P x 1, shift4Val P x 2, shift4Val P x 3, 0]
        (weightFin5 v)) (pderiv top4V P) := by
    rw [splitProfY_eq_weightFin5]
    refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) ?_
    intro u hu
    have hne4 : Cube.weight u ≠ 4 := fun h4 ↦ hu (eq_top4V_of_wt4_n1z u h4)
    have hle : Cube.weight u ≤ 4 := Cube.CountingCompletion.weight_le u
    have hcases : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨ Cube.weight u = 3 := by omega
    rcases hcases with h | h | h | h
    · have hw : weightFin5 u = 0 := Fin.ext (by simp [weightFin5, h]); simp [hw, shift4Val]
    · have hw : weightFin5 u = 1 := Fin.ext (by simp [weightFin5, h]); simp [hw, shift4Val]
    · have hw : weightFin5 u = 2 := Fin.ext (by simp [weightFin5, h]); simp [hw, shift4Val]
    · have hw : weightFin5 u = 3 := Fin.ext (by simp [weightFin5, h]); simp [hw, shift4Val]
  rw [h1, eval_pderiv_top4V_layer_allDeg hMA]
  exact congrArg (fun f ↦ eval f (allDegA P)) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem eval_pderiv_topAt_update_eq_n1z {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (c : K) (y : Vertex 4 → K) {w : Vertex 4} (hw : w ≠ top4V) :
    eval y (pderiv w (topAt c P)) = eval (update y top4V c) (pderiv w P) := by
  unfold topAt
  have hkill_comm : pderiv w (killVarBT top4V P) = killVarBT top4V (pderiv w P) := by
    ext s; rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
    by_cases hs : s top4V = 0
    · have hs' : (s + Finsupp.single w (1 : ℕ)) top4V = 0 := by simp [hs, hw]
      rw [ite_eq_left hs, ite_eq_left hs']
    · have hs' : (s + Finsupp.single w (1 : ℕ)) top4V ≠ 0 := by simp [hw, hs]
      rw [ite_eq_right hs, ite_eq_right hs', zero_mul]
  rw [map_add, pderiv_C_mul, hkill_comm, map_add, map_mul, eval_C]
  have hma_w : (pderiv w P).degreeOf top4V ≤ 1 := (pderiv_degreeOf_le_bt w top4V P).trans (hMA top4V)
  have hdecomp := eq_killVarBT_add_X_mul_pderiv hma_w
  have hev := congrArg (MvPolynomial.eval (update y top4V c)) hdecomp
  rw [map_add, map_mul, eval_X, update_self] at hev
  have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
      eval (update y top4V c) F = eval y F :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun u hu ↦ by simp [update_of_ne hu])
  rw [hagree _ (degreeOf_killVarBT_self top4V _),
    hagree _ (degreeOf_pderiv_self_eq_zero_bt hma_w), pderiv_comm_bt] at hev
  exact hev.symm

private theorem lowEta_single_of_true_n1z {S : Vertex 5} {m : Fin 5} (hm : S m = true) :
    lowEta (Pi.single S (1 : K)) m = 0 := by
  funext v
  unfold lowEta
  by_cases hv : v = top4V
  · rw [ite_eq_left hv]; rfl
  · rw [ite_eq_right hv]
    have hne : Fin.insertNth m false v ≠ S := by
      intro heq
      have h1 := congrFun heq m
      simp only [Fin.insertNth_apply_same] at h1
      rw [hm] at h1
      exact Bool.noConfusion h1
    exact Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) hne (1 : K)

private theorem lowEta_single_of_false_n1z {S : Vertex 5} {m : Fin 5} (hm : S m = false)
    (hS : Cube.weight S = 2) :
    lowEta (Pi.single S (1 : K)) m = Pi.single (Fin.removeNth m S) (1 : K) := by
  have hne_top : Fin.removeNth m S ≠ top4V := wt_rem_ne_top_of_wt2_n1z m S hS
  have hins : Fin.insertNth m false (Fin.removeNth m S) = S := by
    funext i
    refine Fin.succAboveCases m ?_ ?_ i
    · simp [hm]
    · intro r; simp [Fin.removeNth]
  funext w
  unfold lowEta
  by_cases hw : w = top4V
  · rw [ite_eq_left hw, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (hw ▸ hne_top.symm)]
  · rw [ite_eq_right hw]
    by_cases hwr : w = Fin.removeNth m S
    · subst hwr; rw [hins]; simp
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hwr]
      refine Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) ?_ (1 : K)
      intro heq
      have hrem := congrArg (Fin.removeNth m) heq
      simp only [Fin.removeNth_insertNth] at hrem
      exact hwr hrem

private theorem tauUp_single_le2_n1z {P : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Vertex 5} {k : Fin 5} {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    tauUp P b (Pi.single S (1 : K)) k v =
      if S k = true ∧ Fin.removeNth k S = v then 1 else 0 := by
  have hlt := wt_ins_true_le2_n1z k v hv
  unfold tauUp
  rw [ite_eq_left hlt]
  by_cases hcond : S k = true ∧ Fin.removeNth k S = v
  · rw [ite_eq_left hcond]
    have heq : Fin.insertNth k true v = S := by
      rw [← hcond.2]
      funext i
      refine Fin.succAboveCases k ?_ ?_ i
      · simp [hcond.1]
      · intro r; simp [Fin.removeNth]
    rw [heq]; simp
  · rw [ite_eq_right hcond]
    refine Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) ?_ (1 : K)
    intro heq
    apply hcond
    constructor
    · have := congrFun heq k; simpa using this.symm
    · have := congrArg (Fin.removeNth k) heq; simpa using this.symm

/-- Exact 1st-order indirect displacement formula on `layB` for a single weight-2 perturbation
`η = Pi.single S 1` at `u = lagW3 n₀`! -/
private theorem tauUp_single_lagW3_n1z {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hΔR : allDegDisc R = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular R x)
    {S : Vertex 5} (hS : Cube.weight S = 2) (k : Fin 5) (n₀ : Fin 4) :
    tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single S (1 : K)) k (lagW3 n₀) =
      if S (k.succAbove n₀) = false then
        -eval (splitProfX R x) (pderiv (Fin.removeNth (k.succAbove n₀) S) R) / eval x (allDegA R)
      else 0 := by
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set φ := x4Val R x
  set m := k.succAbove n₀
  have h4 := wt_ins_true_lagW3_n1z k n₀
  unfold tauUp offM offN
  rw [ite_eq_right (by omega), ite_eq_left h4, missCoord_ins_true_lagW3_n1z]
  by_cases hmf : S m = false
  · rw [ite_eq_left hmf, lowEta_single_of_false_n1z hmf hS]
    set u := Fin.removeNth m S
    have hu_ne_top : u ≠ top4V := wt_rem_ne_top_of_wt2_n1z m S hS
    have hsum_single (F : MvPolynomial (Vertex 4) K) :
        (∑ q : Vertex 4, eval (lower4 b m) (pderiv q F) *
          (Pi.single u (1 : K) : Vertex 4 → K) q) = eval (lower4 b m) (pderiv u F) := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro q _ hne; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    rw [hsum_single, hsum_single]
    have hA_eq : eval (lower4 b m) (pderiv top4V R) = eval x (allDegA R) := by
      have hagree : eval (lower4 b m) (pderiv top4V R) = eval (splitProfX R x) (pderiv top4V R) := by
        rw [← update_lower4_layB_eq_splitProfX_n1z R x m]
        exact (eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
          (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) (fun v hv ↦ by simp [update_of_ne hv, b])).symm
      rw [hagree, eval_pderiv_top4V_splitProfX_n1z hMAR x]
    have hB_eq : eval (lower4 b m) (killVarBT top4V R) = -(φ * eval x (allDegA R)) := by
      have hR0 : eval (splitProfX R x) R = 0 := eval_splitProfX_eq_zero hMAR hΔR hsr.1
      rw [← update_lower4_layB_eq_splitProfX_n1z R x m] at hR0
      have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
      have hev := congrArg (MvPolynomial.eval (update (lower4 b m) top4V φ)) hdecomp
      rw [hR0, map_add, map_mul, eval_X, update_self] at hev
      have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
          eval (update (lower4 b m) top4V φ) F = eval (lower4 b m) F :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun v hv ↦ by simp [update_of_ne hv])
      rw [hagree _ (degreeOf_killVarBT_self top4V R),
        hagree _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)), hA_eq] at hev
      linear_combination -hev
    have hpd_eq : eval (lower4 b m) (pderiv u (killVarBT top4V R)) +
        φ * eval (lower4 b m) (pderiv u (pderiv top4V R)) = eval (splitProfX R x) (pderiv u R) := by
      have h1 := eval_pderiv_topAt_update_eq_n1z hMAR φ (lower4 b m) hu_ne_top
      rw [update_lower4_layB_eq_splitProfX_n1z R x m] at h1
      unfold topAt at h1
      rw [map_add, pderiv_C_mul, map_add, map_mul, eval_C] at h1
      exact h1
    rw [hA_eq, hB_eq]
    have hAx : eval x (allDegA R) ≠ 0 := hsr.2.2.1
    field_simp [hAx]
    linear_combination -hpd_eq
  · have hmt : S m = true := by cases h : S m <;> [exact absurd h hmf; rfl]
    rw [ite_eq_right hmf, lowEta_single_of_true_n1z hmt]; simp

/-- Shared `layB` 1st-order cross-equation setup for a single weight-2 perturbation `η = Pi.single S 1`
in `|N(REV Q)| = 1` (requires ZERO `PoleVanish` and ZERO `hflat`!). -/
private theorem firstOrder_layB_single_n1z [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hCR : AllDegCandidate R) (hΔR : allDegDisc R = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular R x)
    (S : Vertex 5) (k₁ k₂ : Fin 5) :
    (∑ u : Vertex 4,
      eval (upLimB (layB (x 0) (x 1) (x 2) (x 3)) (fun _ ↦ x4Val R x) k₁)
        (pderiv u (topAt (x5Val R x) R)) *
      tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single S (1 : K)) k₁ u) =
    (∑ u : Vertex 4,
      eval (upLimB (layB (x 0) (x 1) (x 2) (x 3)) (fun _ ↦ x4Val R x) k₂)
        (pderiv u (topAt (x5Val R x) R)) *
      tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single S (1 : K)) k₂ u) := by
  have hMAR := hCR.multiAffine
  have hcrossR : ∀ i l : Fin 5, crossPoly4 (polyFn R) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMAR) hCR.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set φ := x4Val R x
  set φ₂ := x5Val R x
  have hreg_b : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V R) ≠ 0 := fun m ↦ by
    have hagree : eval (lower4 b m) (pderiv top4V R) = eval (splitProfX R x) (pderiv top4V R) := by
      rw [← update_lower4_layB_eq_splitProfX_n1z R x m]
      exact (eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
        (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) (fun u hu ↦ by simp [update_of_ne hu, b])).symm
    rw [hagree, eval_pderiv_top4V_splitProfX_n1z hMAR x]
    exact hsr.2.2.1
  have hlow_val : lowVal R b = fun _ ↦ φ := by
    funext m; unfold lowVal
    have hR0 : eval (splitProfX R x) R = 0 := eval_splitProfX_eq_zero hMAR hΔR hsr.1
    rw [← update_lower4_layB_eq_splitProfX_n1z R x m] at hR0
    have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
    have hev := congrArg (MvPolynomial.eval (update (lower4 b m) top4V φ)) hdecomp
    rw [hR0, map_add, map_mul, eval_X, update_self] at hev
    have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
        eval (update (lower4 b m) top4V φ) F = eval (lower4 b m) F :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun u hu ↦ by simp [update_of_ne hu])
    rw [hagree _ (degreeOf_killVarBT_self top4V R),
      hagree _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))] at hev
    rw [div_eq_iff (hreg_b m)]
    linear_combination hev
  have hU_topAt0 (k : Fin 5) : eval (upLimB b (fun _ ↦ φ) k) (topAt φ₂ R) = 0 := by
    have h0 := eval_splitProfY_eq_zero hMAR hΔR hsr.2.1
    rw [← upLimB_layB_eq_update_splitProfY_n1z R x k] at h0
    have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMAR top4V)
    have hev := congrArg (MvPolynomial.eval (update (upLimB b (fun _ ↦ φ) k) top4V φ₂)) hdecomp
    rw [h0, map_add, map_mul, eval_X, update_self] at hev
    have hagree (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0) :
        eval (update (upLimB b (fun _ ↦ φ) k) top4V φ₂) F = eval (upLimB b (fun _ ↦ φ) k) F :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hF (fun u hu ↦ by simp [update_of_ne hu])
    rw [hagree _ (degreeOf_killVarBT_self top4V R),
      hagree _ (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))] at hev
    unfold topAt
    rw [map_add, map_mul, eval_C]
    exact hev.symm
  have hU_A_eq (k : Fin 5) :
      eval (upLimB b (fun _ ↦ φ) k) (pderiv top4V R) = eval (shift4Val R x) (allDegA R) := by
    have hagree : eval (upLimB b (fun _ ↦ φ) k) (pderiv top4V R) =
        eval (splitProfY R x) (pderiv top4V R) := by
      rw [← upLimB_layB_eq_update_splitProfY_n1z R x k]
      exact (eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
        (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)) (fun u hu ↦ by simp [update_of_ne hu]; rfl)).symm
    rw [hagree, eval_pderiv_top4V_splitProfY_n1z hMAR x]
  let η : Vertex 5 → K := Pi.single S 1
  let f : Fin 5 → Vertex 4 → PowerSeries K :=
    fun k ↦ poleUpSer (offPath b η) (offQA R b η) (offQB R b η) k
  have hf0 (k : Fin 5) : (fun u ↦ PowerSeries.coeff 0 (f k u)) = upLimB b (fun _ ↦ φ) k := by
    have hlim : offLim R b η = fun _ ↦ φ := by
      funext m; unfold offLim
      rw [ite_eq_right (show ¬ offInd R b m from hreg_b m)]
      exact congrFun hlow_val m
    rw [coeff_zero_offUpSer, hlim]
  have hf1 (k : Fin 5) (u : Vertex 4) : PowerSeries.coeff 1 (f k u) = tauUp R b η k u :=
    coeff_one_upSer R b hreg_b η k u
  have hser := off_series_cross hMAR hcrossR b (fun m hm ↦ absurd hm (hreg_b m)) η
    (fun m hm ↦ absurd hm (hreg_b m)) k₁ k₂
  have hfo := firstOrder_of_series_cross R φ₂ (f k₁) (f k₂) hser
    (by rw [hf0]; exact hU_topAt0 k₁) (by rw [hf0]; exact hU_topAt0 k₂)
  simp only [hf0, hf1, hU_A_eq] at hfo
  exact mul_right_cancel₀ hsr.2.2.2 hfo

/-- **Pure `layB` Weight-1 Upper-Gradient Vanishing in `|N(REV Q)| = 1`:**
using ONLY `hother : ∀ n ≠ n₀, clearedGradY R (lagW3 n) = 0` (ZERO `PoleVanish` and ZERO `hflat`!),
`eval (splitProfY R x) (pderiv (singV k) R) = 0` for all `k : Fin 4`! -/
private theorem eval_splitProfY_pderiv_singV_eq_zero_of_revN1 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R) (hΔR : allDegDisc R = 0)
    (hregR : splitRegPoly R ≠ 0) {n₀ : Fin 4}
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY R (lagW3 n) = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular R x) (k : Fin 4) :
    eval (splitProfY R x) (pderiv (singV k) R) = 0 := by
  have hMAR := hCR.multiAffine
  obtain ⟨S, k_hit, k_zero, hSwt, hS_hit, hrem_hit, hS_zero, hsame_lag⟩ :=
    exists_w1_gradY_witness n₀ k
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set φ := x4Val R x
  set φ₂ := x5Val R x
  set η : Vertex 5 → K := Pi.single S 1
  have hfo := firstOrder_layB_single_n1z hCR hΔR hsr S k_hit k_zero
  -- Indirect `lagW3 n₀` displacement is identical on `k_hit` and `k_zero`!
  have htau_eq : tauUp R b η k_hit (lagW3 n₀) = tauUp R b η k_zero (lagW3 n₀) := by
    rw [tauUp_single_lagW3_n1z hMAR hΔR hsr hSwt k_hit n₀,
      tauUp_single_lagW3_n1z hMAR hΔR hsr hSwt k_zero n₀]
    rcases hsame_lag with ⟨ht1, ht2⟩ | ⟨hf1, hf2, hrem_eq⟩
    · rw [ite_eq_right (by rw [ht1]; decide), ite_eq_right (by rw [ht2]; decide)]
    · rw [ite_eq_left hf1, ite_eq_left hf2, hrem_eq]
  -- Evaluate the `k_zero` sum: only `u = lagW3 n₀` survives!
  have hsum_zero :
      (∑ u : Vertex 4, eval (upLimB b (fun _ ↦ φ) k_zero) (pderiv u (topAt φ₂ R)) *
        tauUp R b η k_zero u) =
      eval (splitProfY R x) (pderiv (lagW3 n₀) R) * tauUp R b η k_zero (lagW3 n₀) := by
    rw [Finset.sum_eq_single (lagW3 n₀)]
    · rw [eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ (lagW3_ne_top4V_n1z n₀),
        upLimB_layB_eq_update_splitProfY_n1z]
    · intro u _ hune
      by_cases hutop : u = top4V
      · subst hutop; rw [tauUp_top, mul_zero]
      · by_cases hu3 : Cube.weight u = 3
        · have hq : lagW3Idx u ≠ n₀ := fun h ↦ hune (by rw [← eq_lagW3_of_wt3_n1z u hu3, h])
          rw [eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ hutop,
            upLimB_layB_eq_update_splitProfY_n1z, ← eq_lagW3_of_wt3_n1z u hu3]
          have h0 := (clearedGradY_eq_zero_iff_eval_split hregR (lagW3 (lagW3Idx u))).mp
            (hother (lagW3Idx u) hq) x hsr
          rw [h0, zero_mul]
        · have hle2 : Cube.weight u ≤ 2 := by
            have hle := Cube.CountingCompletion.weight_le u
            have h4 : Cube.weight u ≠ 4 := fun h4 ↦ hutop (eq_top4V_of_wt4_n1z u h4)
            omega
          rw [tauUp_single_le2_n1z hle2, ite_eq_right (fun h ↦ Bool.noConfusion (hS_zero.symm.trans h.1)),
            mul_zero]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  -- Evaluate the `k_hit` sum: only `u = singV k` and `u = lagW3 n₀` survive!
  have hne_sl : singV k ≠ lagW3 n₀ := singV_ne_lagW3_n1z k n₀
  have hsum_hit :
      (∑ u : Vertex 4, eval (upLimB b (fun _ ↦ φ) k_hit) (pderiv u (topAt φ₂ R)) *
        tauUp R b η k_hit u) =
      eval (splitProfY R x) (pderiv (singV k) R) +
      eval (splitProfY R x) (pderiv (lagW3 n₀) R) * tauUp R b η k_hit (lagW3 n₀) := by
    have hsub : ({singV k, lagW3 n₀} : Finset (Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub]
    have hrest : ∑ u ∈ Finset.univ \ ({singV k, lagW3 n₀} : Finset (Vertex 4)),
        eval (upLimB b (fun _ ↦ φ) k_hit) (pderiv u (topAt φ₂ R)) * tauUp R b η k_hit u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_sdiff] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      by_cases hutop : u = top4V
      · subst hutop; rw [tauUp_top, mul_zero]
      · by_cases hu3 : Cube.weight u = 3
        · have hq : lagW3Idx u ≠ n₀ := fun h ↦ hu.2.2 (by rw [← eq_lagW3_of_wt3_n1z u hu3, h])
          rw [eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ hutop,
            upLimB_layB_eq_update_splitProfY_n1z, ← eq_lagW3_of_wt3_n1z u hu3]
          have h0 := (clearedGradY_eq_zero_iff_eval_split hregR (lagW3 (lagW3Idx u))).mp
            (hother (lagW3Idx u) hq) x hsr
          rw [h0, zero_mul]
        · have hle2 : Cube.weight u ≤ 2 := by
            have hle := Cube.CountingCompletion.weight_le u
            have h4 : Cube.weight u ≠ 4 := fun h4 ↦ hutop (eq_top4V_of_wt4_n1z u h4)
            omega
          rw [tauUp_single_le2_n1z hle2,
            ite_eq_right (fun h ↦ hu.2.1 (h.2.symm.trans hrem_hit)), mul_zero]
    rw [hrest, zero_add, Finset.sum_pair hne_sl,
      eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ (singV_ne_top4V_n1z k),
      eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ (lagW3_ne_top4V_n1z n₀),
      upLimB_layB_eq_update_splitProfY_n1z,
      tauUp_single_le2_n1z (wt_singV_le2_n1z k), ite_eq_left ⟨hS_hit, hrem_hit⟩, mul_one]
  rw [hsum_hit, hsum_zero, htau_eq] at hfo
  linear_combination hfo

/-- **Pure `layB` Weight-2 (`v n₀ = true`) Lower-Gradient Vanishing in `|N(REV Q)| = 1`:**
using ONLY `hother` and `hgn0` (ZERO `PoleVanish` and ZERO `hflat`!), every weight-2 vertex `v`
with `v n₀ = true` satisfies `eval (splitProfX R x) (pderiv v R) = 0`! -/
private theorem eval_splitProfX_pderiv_w2_bit_true_eq_zero_of_revN1 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hCR : AllDegCandidate R) (hΔR : allDegDisc R = 0)
    (hregR : splitRegPoly R ≠ 0) {n₀ : Fin 4}
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY R (lagW3 n) = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular R x)
    (hgn0 : eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0)
    {v : Vertex 4} (hv2 : Cube.weight v = 2) (hvn0 : v n₀ = true) :
    eval (splitProfX R x) (pderiv v R) = 0 := by
  have hMAR := hCR.multiAffine
  obtain ⟨S, k_hit, k_zero, hSwt, hS_hit_f, hrem_hit, hS_zero_t⟩ :=
    exists_w2_gradX_witness n₀ v hv2 hvn0
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set φ := x4Val R x
  set φ₂ := x5Val R x
  set η : Vertex 5 → K := Pi.single S 1
  have hfo := firstOrder_layB_single_n1z hCR hΔR hsr S k_hit k_zero
  -- Helper: for ANY face `k`, every term `u ≠ lagW3 n₀` vanishes in the `layB` sum!
  have hterm_other (k : Fin 5) (u : Vertex 4) (hune : u ≠ lagW3 n₀) :
      eval (upLimB b (fun _ ↦ φ) k) (pderiv u (topAt φ₂ R)) * tauUp R b η k u = 0 := by
    by_cases hutop : u = top4V
    · subst hutop; rw [tauUp_top, mul_zero]
    · by_cases hu3 : Cube.weight u = 3
      · have hq : lagW3Idx u ≠ n₀ := fun h ↦ hune (by rw [← eq_lagW3_of_wt3_n1z u hu3, h])
        rw [eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ hutop,
          upLimB_layB_eq_update_splitProfY_n1z, ← eq_lagW3_of_wt3_n1z u hu3]
        have h0 := (clearedGradY_eq_zero_iff_eval_split hregR (lagW3 (lagW3Idx u))).mp
          (hother (lagW3Idx u) hq) x hsr
        rw [h0, zero_mul]
      · have hle2 : Cube.weight u ≤ 2 := by
          have hle := Cube.CountingCompletion.weight_le u
          have h4 : Cube.weight u ≠ 4 := fun h4 ↦ hutop (eq_top4V_of_wt4_n1z u h4)
          omega
        rw [tauUp_single_le2_n1z hle2]
        by_cases hcond : S k = true ∧ Fin.removeNth k S = u
        · rw [ite_eq_left hcond, mul_one, eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ hutop,
            upLimB_layB_eq_update_splitProfY_n1z]
          have hu1 : Cube.weight u = 1 := by
            rw [← hcond.2]; exact wt_rem_eq_one_of_wt2_true_n1z k S hSwt hcond.1
          rw [← singV_singVIdx_n1z u hu1]
          exact eval_splitProfY_pderiv_singV_eq_zero_of_revN1 hCR hΔR hregR hother hsr (singVIdx u)
        · rw [ite_eq_right hcond, mul_zero]
  have hsum_k (k : Fin 5) :
      (∑ u : Vertex 4, eval (upLimB b (fun _ ↦ φ) k) (pderiv u (topAt φ₂ R)) * tauUp R b η k u) =
      eval (splitProfY R x) (pderiv (lagW3 n₀) R) * tauUp R b η k (lagW3 n₀) := by
    rw [Finset.sum_eq_single (lagW3 n₀)]
    · rw [eval_pderiv_topAt_update_eq_n1z hMAR φ₂ _ (lagW3_ne_top4V_n1z n₀),
        upLimB_layB_eq_update_splitProfY_n1z]
    · intro u _ hune; exact hterm_other k u hune
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  rw [hsum_k k_hit, hsum_k k_zero,
    tauUp_single_lagW3_n1z hMAR hΔR hsr hSwt k_hit n₀,
    tauUp_single_lagW3_n1z hMAR hΔR hsr hSwt k_zero n₀,
    ite_eq_left hS_hit_f, hrem_hit,
    ite_eq_right (by rw [hS_zero_t]; decide), mul_zero] at hfo
  have hdiv0 : -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) = 0 :=
    (mul_eq_zero.mp hfo).resolve_left hgn0
  have hneg0 : -eval (splitProfX R x) (pderiv v R) = 0 :=
    (div_eq_zero_iff.mp hdiv0).resolve_right hsr.2.2.1
  exact neg_eq_zero.mp hneg0

/-- **Complete 11-Vertex Lower-Face Gradient Vanishing (`FlatPropBot ∧ |N(REV Q)| = 1`):**
for EVERY `Q` satisfying `hflat` (BOTH `topA = 0` and `topA ≠ 0`!), every `n₀ : Fin 4` with
`clearedGradY R (lagW3 n₀) ≠ 0` and `∀ n ≠ n₀, clearedGradY R (lagW3 n) = 0`, every split-regular
`x` with `∂_{lagW3 n₀} R (splitProfY R x) ≠ 0`, and ALL 11 non-top vertices `v` with
`Cube.weight v ≤ 1 ∨ v n₀ = true`, `eval (splitProfX R x) (pderiv v R) = 0`! -/
theorem eval_splitProfX_pderiv_eq_zero_of_flat_revN1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular (complementPoly Q) x)
    (hgn0 : eval (splitProfY (complementPoly Q) x) (pderiv (lagW3 n₀) (complementPoly Q)) ≠ 0)
    {v : Vertex 4} (hvtop : v ≠ top4V) (hv : Cube.weight v ≤ 1 ∨ v n₀ = true) :
    eval (splitProfX (complementPoly Q) x) (pderiv v (complementPoly Q)) = 0 := by
  set R := complementPoly Q
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  have hCR : AllDegCandidate R :=
    (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_n1z hΔ
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvtop (eq_top4V_of_wt4_n1z v h4)
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [eq_bot4V_of_wt0_n1z v h0]
    exact eval_pderiv_bot4V_splitProfX_eq_zero hMAR hsr.1
  · rw [← singV_singVIdx_n1z v h1]
    exact eval_splitProfX_rev_pderiv_w1_eq_zero_of_flat hMA hflat hsr.1 (singVIdx v)
  · have hvn0 : v n₀ = true := hv.resolve_left (by omega)
    exact eval_splitProfX_pderiv_w2_bit_true_eq_zero_of_revN1 hCR hΔR hregR hother hsr hgn0 h2 hvn0
  · have hvn0 : v n₀ = true := hv.resolve_left (by omega)
    have hvl := eq_lagW3_of_wt3_n1z v h3
    have hne : lagW3Idx v ≠ n₀ := (lagW3_bit_eq_true_iff_ne_n1z n₀ (lagW3Idx v)).mp (by rwa [hvl])
    have hXother := (wronskian1_zero_and_wronskian2_ne_zero_of_revN1 hQ hΔ hregR hn₀ hother).2.2.2
    rw [← hvl]
    have h0 := hXother (lagW3Idx v) hne
    have hev := congrArg (MvPolynomial.eval x) h0
    rw [map_zero, eval_clearedGradX R (lagW3 (lagW3Idx v)) x hsr.1] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hsr.1)

/-! ### Section 2: Unconditional Exclusion of `|N(REV Q)| = 1 ∧ 2 ≤ r` in `W2Zero` -/

private theorem deriv_eval₂_poly_shift_n1z {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) (y : σ → K) (e : σ → K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) + Polynomial.C (e v) * Polynomial.X) P).derivative =
      eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) + Polynomial.C (e v) * Polynomial.X)
        (∑ v : σ, C (e v) * pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p u ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, ih, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X, zero_add,
      zero_mul, mul_one]
    have hsum :
        (∑ v : σ, C (e v) * pderiv v (p * X u)) =
          (∑ v : σ, C (e v) * pderiv v p) * X u + C (e u) * p := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Pi.single_apply]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ by ring
      · rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Ne.symm hvu]
        · intro h; exact absurd (Finset.mem_univ u) h
    rw [hsum, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, eval₂_C]
    ring

private theorem eval_Dr_tr_of_layer_deriv_zero_n1z [CharZero K]
    {Dr : MvPolynomial (Vertex 4) K}
    (hlay : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v Dr = 0)
    (y : Vertex 4 → K) (c : K) :
    eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr := by
  let e : Vertex 4 → K := fun v ↦ if Cube.weight v = 2 then 1 else 0
  let q : Polynomial K :=
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) + Polynomial.C (e v) * Polynomial.X) Dr
  have hq_eval (t : K) : q.eval t = eval (fun v ↦ y v + if Cube.weight v = 2 then t else 0) Dr := by
    rw [poly_eval_eval₂]
    refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    dsimp only [e]
    split_ifs <;> simp
  have hq_deriv : q.derivative = 0 := by
    rw [deriv_eval₂_poly_shift_n1z]
    have hsum0 : (∑ v : Vertex 4, C (e v) * pderiv v Dr) = 0 := by
      have hfilt : (∑ v : Vertex 4, C (e v) * pderiv v Dr) =
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v Dr := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [e]; split_ifs <;> simp
      rw [hfilt, hlay]
    rw [hsum0, eval₂_zero]
  have hq_const : q = Polynomial.C (q.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hq_deriv)
  have h1 := congrArg (Polynomial.eval c) hq_const
  have h0 := congrArg (Polynomial.eval 0) hq_const
  simp only [Polynomial.eval_C, hq_eval] at h1 h0
  rw [h1, ← h0]
  refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
  split_ifs <;> simp

private theorem degreeOf_shiftPolyBT_le_one_n1z {σ : Type*} [DecidableEq σ]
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

private theorem degreeOf_defY_le_one_n1z {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (Y : Vertex 4 → K) (n₀ : Fin 4) {v : Vertex 4} (hv : v ≠ lagW3 n₀) :
    (defY P Y (lagW3 n₀)).degreeOf v ≤ 1 := by
  have hbar0 (F : MvPolynomial (Vertex 4) K) : (barMap (lagW3 n₀) F).degreeOf v = 0 := by
    classical
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    have hc := mem_support_iff.mp hs
    rw [coeff_barMap] at hc
    split_ifs at hc with honly
    · exact Nat.le_of_eq (honly v hv)
    · exact absurd rfl hc
  have hB : (bsY P Y).degreeOf v ≤ 1 :=
    degreeOf_shiftPolyBT_le_one_n1z Y ((degreeOf_killVarBT_le top4V v P).trans (hMA v))
  have hA : (asY P Y).degreeOf v ≤ 1 :=
    degreeOf_shiftPolyBT_le_one_n1z Y ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v))
  unfold defY defectPoly
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by rw [hbar0]; omega)
  · exact (degreeOf_mul_le v _ _).trans (by rw [hbar0]; omega)

private theorem genLowerZ_eq_of_low_agree_n1z [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (x : Fin 4 → K) (m : Fin 5) {η₁ η₂ : V5 → K}
    (hagree : ∀ M : V5, M m = false → η₁ M = η₂ M) :
    genLowerZ R x (etaSer η₁) m = genLowerZ R x (etaSer η₂) m := by
  unfold genLowerZ
  rw [eval₂_lowerA4_eq_pderiv_top4V hMA, eval₂_lowerA4_eq_pderiv_top4V hMA,
    eval₂_lowerB4_eq_killVarBT_top4V hMA, eval₂_lowerB4_eq_killVarBT_top4V hMA]
  have hlc : lowerCurveSer R x (etaSer η₁) m = lowerCurveSer R x (etaSer η₂) m := by
    funext v
    unfold lowerCurveSer
    split_ifs with hv
    · congr 1
      simp only [etaSer]
      congr 2
      exact hagree (Fin.insertNth m false v) (by simp)
    · rfl
  rw [hlc]

private theorem theta1_xShift0_eq_thE1_n1z [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1)
    {x : Fin 4 → K} (hsr : IsSplitRegular (complementPoly Q) x)
    (hgn0 : eval (splitProfY (complementPoly Q) x) (pderiv (lagW3 n₀) (complementPoly Q)) ≠ 0)
    {s : K} (hs : s ≠ 0) (η : V5 → K) (m : Fin 5) :
    let R := complementPoly Q
    let L0 : Vertex 4 → K := fun v ↦ -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)
    theta1 R (xShift0 R x s) η m =
      thE1 n₀ (L0 (lagW3 n₀)) (L0 (w2Triple n₀).1) (L0 (w2Triple n₀).2.1) m η := by
  intro R L0
  set u₀ := (w2Triple n₀).1
  set u₁ := (w2Triple n₀).2.1
  set u₂ := (w2Triple n₀).2.2
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hR.multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_n1z hΔ
  have hα : eval (midTriple x) (allDegAlpha R) ≠ 0 := hsr.1
  have hAx : eval x (allDegA R) ≠ 0 := hsr.2.2.1
  have hL0_eq (v : Vertex 4) :
      -(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) = L0 v := by
    set t : K := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
    have hx_eq : xShift0 R x t = x := by
      funext i; fin_cases i <;> simp [xShift0, t]
    have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t := by
      conv_lhs => rw [← hx_eq]
      exact eval_allDegA_xShift0 R hα t
    have hdeg : (pderiv v R).degreeOf bot4V ≤ 1 := (pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)
    have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V + t)
    have h2 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V)
    rw [update_eq_self] at h2
    have hW0_0 : eval (poleW0 R x) (pderiv v R) = 0 :=
      eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hα v
    have hsp : eval (splitProfX R x) (pderiv v R) =
        t * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
      conv_lhs => rw [← hx_eq]
      rw [splitProfX_xShift0, h1]
      linear_combination -h2 + hW0_0
    dsimp only [L0]
    rw [hsp, hAt]
    have ht : t ≠ 0 := fun ht0 ↦ hAx (by rw [hAt, ht0, mul_zero])
    field_simp [hα, ht]
  have hL0_zero (v : Vertex 4) (hvtop : v ≠ top4V)
      (h1 : v ≠ lagW3 n₀) (h2 : v ≠ u₀) (h3 : v ≠ u₁) (h4 : v ≠ u₂) : L0 v = 0 := by
    have hdisj := not_w2_or_lagW3_iff_n1z n₀ v hvtop h1 h2 h3 h4
    dsimp only [L0]
    rw [eval_splitProfX_pderiv_eq_zero_of_flat_revN1 hQ hΔ hflat hregR hn₀ hother hsr hgn0 hvtop hdisj,
      neg_zero, zero_div]
  have hsum_w2 : L0 u₂ = -(L0 u₀ + L0 u₁) := by
    have hW1 : wronskian1 R = 0 :=
      (wronskian1_zero_and_wronskian2_ne_zero_of_revN1 hQ hΔ hregR hn₀ hother).1
    have hlay := sum_layer_pderiv_splitProfX_eq_wronskian hMAR hΔR (1 : Fin 3) hα
    have hW1' : allDegAlpha R * pderiv 1 (allDegBeta R) -
        allDegBeta R * pderiv 1 (allDegAlpha R) = 0 := hW1
    rw [hW1', map_zero, mul_zero] at hlay
    have hsum0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 (1 : Fin 3)),
        eval (splitProfX R x) (pderiv v R) = 0 :=
      (mul_eq_zero.mp hlay).resolve_left (pow_ne_zero 2 hα)
    have hfilt_eq :
        Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 (1 : Fin 3)) =
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; revert v; decide
    rw [hfilt_eq] at hsum0
    have hsub : ({u₀, u₁, u₂} : Finset (Vertex 4)) ⊆
        Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((w2Triple_mem_iff_n1z n₀ v).mp hv).1
    rw [← Finset.sum_sdiff hsub] at hsum0
    have hsdiff0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) \
        ({u₀, u₁, u₂} : Finset (Vertex 4)), eval (splitProfX R x) (pderiv v R) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Finset.mem_sdiff] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hv
      have hvt : v ≠ top4V := by rintro rfl; exact absurd hv.1 (by decide)
      have htrue : v n₀ = true := by
        cases h : v n₀
        · exfalso
          have hm := (w2Triple_mem_iff_n1z n₀ v).mpr ⟨hv.1, h⟩
          rcases hm with rfl | rfl | rfl
          · exact hv.2.1 rfl
          · exact hv.2.2.1 rfl
          · exact hv.2.2.2 rfl
        · rfl
      exact eval_splitProfX_pderiv_eq_zero_of_flat_revN1 hQ hΔ hflat hregR hn₀ hother hsr hgn0 hvt
        (Or.inr htrue)
    rw [hsdiff0, zero_add] at hsum0
    obtain ⟨h01, h02, h12, _⟩ := w2Triple_ne_n1z n₀
    have h01' : u₀ ≠ u₁ := h01
    have h02' : u₀ ≠ u₂ := h02
    have h12' : u₁ ≠ u₂ := h12
    rw [Finset.sum_insert (by simp [h01', h02']), Finset.sum_pair h12'] at hsum0
    dsimp only [L0]
    field_simp [hAx]
    linear_combination -hsum0
  rw [theta1_xShift0 hMAR hΔR hα hs η m]
  have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
      (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
        s⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
        η (Fin.insertNth m false v)) =
      ∑ v : Vertex 4, if v = top4V then (0 : K) else L0 v * η (Fin.insertNth m false v) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v = top4V
    · simp [hv]
    · rw [ite_eq_right hv, ite_eq_right hv, eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hα v,
        neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
  rw [hrew]
  obtain ⟨h01, h02, h12, h0t, h1t, h2t, h0l, h1l, h2l, hlt⟩ := w2Triple_ne_n1z n₀
  have h01' : u₀ ≠ u₁ := h01
  have h02' : u₀ ≠ u₂ := h02
  have h12' : u₁ ≠ u₂ := h12
  have h0t' : u₀ ≠ top4V := h0t
  have h1t' : u₁ ≠ top4V := h1t
  have h2t' : u₂ ≠ top4V := h2t
  have h0l' : u₀ ≠ lagW3 n₀ := h0l
  have h1l' : u₁ ≠ lagW3 n₀ := h1l
  have h2l' : u₂ ≠ lagW3 n₀ := h2l
  have hsub4 : ({lagW3 n₀, u₀, u₁, u₂} : Finset (Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub4]
  have hrest0 : ∑ v ∈ Finset.univ \ ({lagW3 n₀, u₀, u₁, u₂} : Finset (Vertex 4)),
      (if v = top4V then (0 : K) else L0 v * η (Fin.insertNth m false v)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_sdiff] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    by_cases hvt : v = top4V
    · simp [hvt]
    · rw [ite_eq_right hvt, hL0_zero v hvt hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2, zero_mul]
  rw [hrest0, zero_add]
  rw [Finset.sum_insert (by simp [h0l'.symm, h1l'.symm, h2l'.symm]),
    Finset.sum_insert (by simp [h01', h02']),
    Finset.sum_pair h12',
    ite_eq_right hlt, ite_eq_right h0t', ite_eq_right h1t', ite_eq_right h2t', hsum_w2]
  unfold thE1 PoleJetGood.lo
  dsimp only [u₀, u₁, u₂]
  ring

/-- Core `r ≥ 2` exclusion for `n₀ ∈ {0, 1}` across ALL of `FlatPropBot` (both `topA = 0` and
`topA ≠ 0`!), calling `rigid_revN1_r2_n0_zero` / `rigid_revN1_r2_n0_one`! -/
private theorem false_of_w2Zero_revN1_r2_n0_zero_or_one [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4} (hn₀_01 : n₀ = 0 ∨ n₀ = 1)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1) :
    False := by
  classical
  set R := complementPoly Q
  have hQ_cand := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_n1z hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_n1z hΔ
  have hX0 : clearedGradX R (lagW3 n₀) ≠ 0 :=
    (wronskian1_zero_and_wronskian2_ne_zero_of_revN1 hQ hΔ hregR hn₀ hother).2.2.1
  obtain ⟨DBT, hDBT_ne, hDBT_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hR
  have hDBT4_ne : rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 := fun h0 ↦
    hDBT_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  have hprod_ne : splitRegPoly R * clearedGradY R (lagW3 n₀) * clearedGradX R (lagW3 n₀) *
      rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hregR hn₀) hX0) hDBT4_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  have hsr : IsSplitRegular R x := (eval_splitRegPoly_ne_zero_iff R x).mp hx.1.1.1
  have hαx : eval (midTriple x) (allDegAlpha R) ≠ 0 := hsr.1
  have hAx : eval x (allDegA R) ≠ 0 := hsr.2.2.1
  have hgn0 : eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0 := by
    have h1 := hx.1.1.2
    rw [eval_clearedGradY R (lagW3 n₀) x hsr.1 hsr.2.1] at h1
    exact right_ne_zero_of_mul h1
  have hgx0 : eval (splitProfX R x) (pderiv (lagW3 n₀) R) ≠ 0 := by
    have h1 := hx.1.2
    rw [eval_clearedGradX R (lagW3 n₀) x hsr.1] at h1
    exact right_ne_zero_of_mul h1
  set r := globalMinOrderBT hR
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  have hDr_ne : Dr ≠ 0 := hDBT_spec (midTriple x) hx.2
  have hDr_van : ∀ m < r, homogPartBT m (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    fun m hm ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hR hm (midTriple x)
  have hDr_deg : ∀ v : V4, v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V →
      Dr.degreeOf v = 0 :=
    botTopDisc_degreeOf_eq_zero_of_N1 hR hαR hΔR hregR hother hsr hgn0
  have hDr_tr : ∀ (y : V4 → K) (c : K),
      eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr :=
    eval_Dr_tr_of_layer_deriv_zero_n1z
      (homogPartBT_globalMinOrder_layer_deriv_zero hR hαR hΔR 1 (midTriple x))
  have hDr_w2 : ∀ y : V4 → K, (∀ v : V4, Cube.weight v = 2 → y v = 0) → eval y Dr = 0 := fun y hy ↦
    eval_wt1_homogPartBT_botTopDisc_rev_eq_zero_of_revN1_w2Zero hQ_cand.multiAffine hΔ hW0R
      hflat hbot hαx r n₀ hDr_deg y hy
  set L0 : Vertex 4 → K := fun v ↦ -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)
  set φ₀ : K := L0 (lagW3 n₀)
  set a : K := L0 (w2Triple n₀).1
  set b : K := L0 (w2Triple n₀).2.1
  have hφ : φ₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hgx0) hAx
  have hth (s : K) (hs : s ≠ 0) (η : V5 → K) (m : Fin 5) :
      theta1 R (xShift0 R x s) η m = thE1 n₀ φ₀ a b m η :=
    theta1_xShift0_eq_thE1_n1z hQ hΔ hflat hregR hn₀ hother hr2 hsr hgn0 hs η m
  set Y := oneStepProfY R x 0
  have hAY : eval Y (pderiv top4V R) ≠ 0 := by
    have h1 := hsr.2.2.2
    have heq : eval Y (pderiv top4V R) = eval (shift4Val R x) (allDegA R) := by
      unfold Y oneStepProfY
      rw [eval_pderiv_top4V_layer_allDeg hMAR]
      refine congrArg (fun f ↦ eval f (allDegA R)) (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    rwa [heq]
  set q₀ := lagW3 n₀
  set Ξ := defY R Y q₀
  have hΞ_ne : Ξ ≠ 0 := fun h0 ↦ botTopDisc_ne_zero hR (botTopDisc_eq_zero_of_defY hMAR Y n₀ hAY h0)
  have hex : ∃ k, homogPartBT k Ξ ≠ 0 := exists_homogPartBT_ne_zero hΞ_ne
  set k := Nat.find hex
  have hH_ne : homogPartBT k Ξ ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ m < k, homogPartBT m Ξ = 0 := fun m hm ↦ by
    by_contra h'; exact Nat.find_min hex hm h'
  set H := homogPartBT k Ξ
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    apply hH_ne
    dsimp only [H]
    rw [hk0]
    ext s
    rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
    split_ifs with hs0
    · have hs_eq : s = 0 := by
        ext v; by_contra hv
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
        have hle : s v ≤ s.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hv)
        omega
      subst hs_eq
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      dsimp only [Ξ, defY]
      rw [eval_defectPoly]
      have hbp : barPt q₀ (0 : V4 → K) = 0 := by funext v; simp [barPt]
      rw [hbp]; simp
    · rfl
  have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k Ξ
  have hHtop : H.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V Ξ).trans_eq (degreeOf_top_defY hMAR Y n₀))
  have hHMA : ∀ v : V4, v ≠ q₀ → H.degreeOf v ≤ 1 := fun v hv ↦
    (degreeOf_homogPartBT_le k v Ξ).trans (degreeOf_defY_le_one_n1z hMAR Y n₀ hv)
  have hHbar : barMap q₀ H = 0 := by
    have := barMap_wPart_homogPart_defect q₀ (bsY R Y) (asY R Y) ∅ 0 k
    have hw : wPart (∅ : Finset V4) 0 H = H := by
      ext s; rw [coeff_wPart, ite_eq_left (by simp [wDegS])]
    rwa [show wPart (∅ : Finset V4) 0 (homogPartBT k (defectPoly q₀ (bsY R Y) (asY R Y))) = H from hw] at this
  have hA0 : eval 0 (asY R Y) ≠ 0 := by
    rw [asY, eval_shiftPolyBT_eq]; simpa using hAY
  have hAs_ne (s : K) (hs : s ≠ 0) : eval (xShift0 R x s) (allDegA R) ≠ 0 := by
    rw [eval_allDegA_xShift0 R hαx s]; exact mul_ne_zero hαx hs
  have hαs_ne (s : K) : eval (midTriple (xShift0 R x s)) (allDegAlpha R) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hYs (s : K) : oneStepProfY R (xShift0 R x s) 0 = Y := oneStepProfY_xShift0 R x s 0
  have h_bs_as_cross (s : K) (hs : s ≠ 0) (η : V5 → K) (j l : Fin 5) :
      let d (i : Fin 5) (v : V4) : PowerSeries K :=
        genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)
      eval₂ PowerSeries.C (d j) (bsY R Y) * eval₂ PowerSeries.C (d l) (asY R Y) =
        eval₂ PowerSeries.C (d l) (bsY R Y) * eval₂ PowerSeries.C (d j) (asY R Y) := by
    intro d
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    have hcross := allDeg_oneStep_general_series_cross_eq hMAR hR.consistent (hAs_ne s hs)
      (etaSer η) hu0 j l 0
    unfold genUpBSer genUpASer at hcross
    have hdY (i : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) i 0 =
        fun v ↦ PowerSeries.C (Y v) + d i v := by funext v; simp [d]
    have htop_s (i : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) i 0 top4V = 0 := by
      unfold genUpSer
      have hw : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
        rw [wt_ins_true_eq_succ_n1z]; decide
      rw [dif_neg (by omega), if_neg (by omega), map_zero]
    have hB (i : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) R =
        eval₂ PowerSeries.C (d i) (bsY R Y) := by
      have h1 : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) (killVarBT top4V R) =
          eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) R := by
        rw [eval₂_killVarBT]; congr 1; funext v
        by_cases hv : v = top4V
        · subst hv; rw [update_self, htop_s]
        · rw [update_of_ne hv]
      rw [← h1, bsY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
    have hA (i : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) (pderiv top4V R) =
        eval₂ PowerSeries.C (d i) (asY R Y) := by
      rw [asY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
    rwa [hB, hB, hA, hA] at hcross
  have hd_coeff0 (s : K) (hs : s ≠ 0) (η : V5 → K) (i : Fin 5) (v : V4) :
      PowerSeries.coeff 0 (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)) = 0 := by
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    rw [map_sub, coeff_zero_genUpSer hMAR hΔR (hαs_ne s) (hAs_ne s hs) hu0, hYs s,
      PowerSeries.coeff_zero_C, sub_self]
  have hd_coeff1 (s : K) (hs : s ≠ 0) (η : V5 → K) (i : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1
        (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v))) =
      phiE1 n₀ φ₀ a b i η := by
    funext v
    rw [coeff_one_genUpSer_sub]
    unfold phiE1
    congr 1
    funext m e
    exact hth s hs e m
  have hsame : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove n₀ = j'.succAbove n₀ →
      eval (phiE1 n₀ φ₀ a b j η) H = eval (phiE1 n₀ φ₀ a b j' η) H := by
    intro η j j' hjj'
    have h1 := defect_identity_generic hMAR hR.consistent hΔR (hαs_ne 1) (hAs_ne 1 one_ne_zero)
      (by rwa [hYs 1]) n₀ k (by simpa only [hYs 1] using hk_lt) η j j' hjj'
    rw [hYs 1] at h1
    have hmt (i : Fin 5) :
        PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 R (xShift0 R x 1) e m) i η =
          phiE1 n₀ φ₀ a b i η := by
      unfold phiE1; congr 1; funext m e; exact hth 1 one_ne_zero e m
    rwa [hmt j, hmt j'] at h1
  have hdiff2 : ∀ (η va vb : V5 → K) (j l : Fin 5), j.succAbove n₀ ≠ l.succAbove n₀ →
      (∀ M : V5, M (j.succAbove n₀) = false → va M = 0) →
      (∀ M : V5, M (l.succAbove n₀) = false → vb M = 0) →
      diff2V5 (fun e ↦ eval (phiE1 n₀ φ₀ a b j e) H - eval (phiE1 n₀ φ₀ a b l e) H) η va vb = 0 := by
    intro η va vb j l _ hva hvb
    let d1 (e : V5 → K) (i : Fin 5) (v : V4) : PowerSeries K :=
      genUpSer R (xShift0 R x 1) (etaSer e) i 0 v - PowerSeries.C (Y v)
    let Fbar (m : Fin 5) (e : V5 → K) : K :=
      let dp : V4 → PowerSeries K :=
        barPt q₀ (fun _ ↦ genLowerZ R (xShift0 R x 1) (etaSer e) m - PowerSeries.C (Y q₀))
      PowerSeries.coeff k (eval₂ PowerSeries.C dp (bsY R Y) * (eval₂ PowerSeries.C dp (asY R Y))⁻¹)
    have hFbar_agree (m : Fin 5) (e₁ e₂ : V5 → K) (h : ∀ M : V5, M m = false → e₁ M = e₂ M) :
        Fbar m e₁ = Fbar m e₂ := by
      dsimp only [Fbar]
      rw [genLowerZ_eq_of_low_agree_n1z hMAR (xShift0 R x 1) m h]
    have hval_diff (e : V5 → K) :
        (eval 0 (asY R Y) ^ 2)⁻¹ *
          (eval (phiE1 n₀ φ₀ a b j e) H - eval (phiE1 n₀ φ₀ a b l e) H) =
        Fbar (j.succAbove n₀) e - Fbar (l.succAbove n₀) e := by
      have hcr := h_bs_as_cross 1 one_ne_zero e j l
      let A (i : Fin 5) := eval₂ PowerSeries.C (d1 e i) (asY R Y)
      let B (i : Fin 5) := eval₂ PowerSeries.C (d1 e i) (bsY R Y)
      let Ab (i : Fin 5) := eval₂ PowerSeries.C (barPt q₀ (d1 e i)) (asY R Y)
      let Bb (i : Fin 5) := eval₂ PowerSeries.C (barPt q₀ (d1 e i)) (bsY R Y)
      let Xd (i : Fin 5) := eval₂ PowerSeries.C (d1 e i) Ξ
      have hA_c0 (i : Fin 5) : PowerSeries.coeff 0 (A i) = eval 0 (asY R Y) := by
        dsimp only [A]; rw [coeff_zero_eval₂_PS_bt]
        exact congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ hd_coeff0 1 one_ne_zero e i v)
      have hAb_c0 (i : Fin 5) : PowerSeries.coeff 0 (Ab i) = eval 0 (asY R Y) := by
        dsimp only [Ab]; rw [coeff_zero_eval₂_PS_bt]
        refine congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ ?_)
        unfold barPt; split_ifs
        · exact hd_coeff0 1 one_ne_zero e i q₀
        · simp
      have hA_inv (i : Fin 5) : A i * (A i)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel (A i) (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA_c0]; exact hA0)
      have hAb_inv (i : Fin 5) : Ab i * (Ab i)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel (Ab i) (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hAb_c0]; exact hA0)
      have hX_id (i : Fin 5) : Xd i * (A i)⁻¹ * (Ab i)⁻¹ = Bb i * (Ab i)⁻¹ - B i * (A i)⁻¹ := by
        have hXd : Xd i = Bb i * A i - B i * Ab i := by
          dsimp only [Xd, Ξ, defY, defectPoly, Bb, A, B, Ab]
          simp only [eval₂_sub, eval₂_mul, eval₂_barMap]
        rw [hXd, sub_mul, sub_mul]
        have h1 : Bb i * A i * (A i)⁻¹ * (Ab i)⁻¹ = Bb i * (Ab i)⁻¹ := by
          calc Bb i * A i * (A i)⁻¹ * (Ab i)⁻¹
              = Bb i * (A i * (A i)⁻¹) * (Ab i)⁻¹ := by ring
            _ = Bb i * (Ab i)⁻¹ := by rw [hA_inv i, mul_one]
        have h2 : B i * Ab i * (A i)⁻¹ * (Ab i)⁻¹ = B i * (A i)⁻¹ := by
          calc B i * Ab i * (A i)⁻¹ * (Ab i)⁻¹
              = B i * (A i)⁻¹ * (Ab i * (Ab i)⁻¹) := by ring
            _ = B i * (A i)⁻¹ := by rw [hAb_inv i, mul_one]
        rw [h1, h2]
      have hBA_eq : B j * (A j)⁻¹ = B l * (A l)⁻¹ := by
        calc B j * (A j)⁻¹
            = (B j * A l) * (A j)⁻¹ * (A l)⁻¹ := by
                calc B j * (A j)⁻¹ = B j * (A j)⁻¹ * (A l * (A l)⁻¹) := by rw [hA_inv l, mul_one]
                  _ = (B j * A l) * (A j)⁻¹ * (A l)⁻¹ := by ring
          _ = (B l * A j) * (A j)⁻¹ * (A l)⁻¹ := by rw [hcr]
          _ = B l * (A j * (A j)⁻¹) * (A l)⁻¹ := by ring
          _ = B l * (A l)⁻¹ := by rw [hA_inv j, mul_one]
      have hps_eq : Xd j * (A j)⁻¹ * (Ab j)⁻¹ - Xd l * (A l)⁻¹ * (Ab l)⁻¹ =
          Bb j * (Ab j)⁻¹ - Bb l * (Ab l)⁻¹ := by
        rw [hX_id j, hX_id l, hBA_eq]; ring
      have hinv0 (i : Fin 5) : PowerSeries.coeff 0 ((A i)⁻¹ * (Ab i)⁻¹) = (eval 0 (asY R Y) ^ 2)⁻¹ := by
        have h1 : PowerSeries.coeff 0 (A i)⁻¹ = (eval 0 (asY R Y))⁻¹ := by
          have hm := congrArg PowerSeries.constantCoeff (hA_inv i)
          rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hA_c0] at hm
          field_simp [hA0]; linear_combination hm
        have h2 : PowerSeries.coeff 0 (Ab i)⁻¹ = (eval 0 (asY R Y))⁻¹ := by
          have hm := congrArg PowerSeries.constantCoeff (hAb_inv i)
          rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hAb_c0] at hm
          field_simp [hA0]; linear_combination hm
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, h1, h2]
        field_simp [hA0]
      have hck (i : Fin 5) : PowerSeries.coeff k (Xd i * (A i)⁻¹ * (Ab i)⁻¹) =
          (eval 0 (asY R Y) ^ 2)⁻¹ * eval (phiE1 n₀ φ₀ a b i e) H := by
        rw [mul_assoc, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
        · obtain ⟨_, hk'⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 1 one_ne_zero e i)
          rw [hinv0 i]
          dsimp only [Xd, d1]
          rw [hk', hd_coeff1 1 one_ne_zero e i]; ring
        · rintro ⟨a', b'⟩ hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          have ha' : a' < k := by simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
          obtain ⟨hlow, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 1 one_ne_zero e i)
          dsimp only [Xd, d1]; rw [hlow a' ha', zero_mul]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) h
      have hbar_eq (i : Fin 5) :
          barPt q₀ (d1 e i) =
            barPt q₀ (fun _ ↦ genLowerZ R (xShift0 R x 1) (etaSer e) (i.succAbove n₀) - PowerSeries.C (Y q₀)) := by
        funext v; unfold barPt
        split_ifs with hv
        · subst hv; dsimp only [d1, genUpSer]
          have hw : Cube.weight (Fin.insertNth i true q₀ : Vertex 5) = 4 := by
            rw [wt_ins_true_eq_succ_n1z, wt_lagW3_n1z]
          rw [dif_neg (by omega), if_pos hw, miss_ins_true_wt3_n1z i q₀ (wt_lagW3_n1z n₀), lagIdx_lagW3_n1z]
        · rfl
      have hck_eq := congrArg (PowerSeries.coeff k) hps_eq
      rw [map_sub, map_sub, hck j, hck l] at hck_eq
      have hF_j : PowerSeries.coeff k (Bb j * (Ab j)⁻¹) = Fbar (j.succAbove n₀) e := by
        dsimp only [Bb, Ab, Fbar]; rw [hbar_eq j]
      have hF_l : PowerSeries.coeff k (Bb l * (Ab l)⁻¹) = Fbar (l.succAbove n₀) e := by
        dsimp only [Bb, Ab, Fbar]; rw [hbar_eq l]
      rw [hF_j, hF_l] at hck_eq
      linear_combination hck_eq
    have hdiff_scaled :
        (eval 0 (asY R Y) ^ 2)⁻¹ *
          diff2V5 (fun e ↦ eval (phiE1 n₀ φ₀ a b j e) H - eval (phiE1 n₀ φ₀ a b l e) H) η va vb = 0 := by
      unfold diff2V5
      have h1 := hval_diff (fun M ↦ η M + va M + vb M)
      have h2 := hval_diff (fun M ↦ η M + va M)
      have h3 := hval_diff (fun M ↦ η M + vb M)
      have h4 := hval_diff η
      have hFj1 : Fbar (j.succAbove n₀) (fun M ↦ η M + va M + vb M) =
          Fbar (j.succAbove n₀) (fun M ↦ η M + vb M) :=
        hFbar_agree (j.succAbove n₀) _ _ fun M hM ↦ by rw [hva M hM, add_zero]
      have hFj2 : Fbar (j.succAbove n₀) (fun M ↦ η M + va M) = Fbar (j.succAbove n₀) η :=
        hFbar_agree (j.succAbove n₀) _ _ fun M hM ↦ by rw [hva M hM, add_zero]
      have hFl1 : Fbar (l.succAbove n₀) (fun M ↦ η M + va M + vb M) =
          Fbar (l.succAbove n₀) (fun M ↦ η M + va M) :=
        hFbar_agree (l.succAbove n₀) _ _ fun M hM ↦ by rw [hvb M hM, add_zero]
      have hFl2 : Fbar (l.succAbove n₀) (fun M ↦ η M + vb M) = Fbar (l.succAbove n₀) η :=
        hFbar_agree (l.succAbove n₀) _ _ fun M hM ↦ by rw [hvb M hM, add_zero]
      linear_combination h1 - h2 - h3 + h4 + hFj1 - hFj2 - hFl1 + hFl2
    exact (mul_eq_zero.mp hdiff_scaled).resolve_left (inv_ne_zero (pow_ne_zero 2 hA0))
  have hdt : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove n₀ = j'.succAbove n₀ →
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b j η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j.succAbove q)) Dr =
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b j' η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j'.succAbove q)) Dr := by
    intro η j l hjl
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    let d_s (s : K) (i : Fin 5) (v : V4) : PowerSeries K :=
      genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)
    let d_inf (i : Fin 5) (v : V4) : PowerSeries K :=
      infUpSer R x (etaSer η) i 0 v - PowerSeries.C (Y v)
    have hlow_eq (m : Fin 5) :
        (fun v : V4 ↦ if hv : v ≠ top4V then
          PowerSeries.coeff 1 (etaSer η ⟨Fin.insertNth m false v, lower4_of_ne_top m hv⟩) else 0) =
        lowEta η m := by
      funext v; unfold lowEta etaSer
      by_cases hv : v = top4V
      · simp [hv]
      · simp [hv]
    have hd_lt (s : K) (hs : s ≠ 0) (i : Fin 5) (v : V4) (n : ℕ) (hn : n < r) :
        PowerSeries.coeff n (d_s s i v) = PowerSeries.coeff n (d_inf i v) := by
      dsimp only [d_s, d_inf]; rw [map_sub, map_sub]; congr 1
      unfold genUpSer infUpSer
      split_ifs with hlt4 heq4
      · have hne0 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by
          rw [wt_ins_true_eq_succ_n1z]; omega
        rw [oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth i true v, hlt4⟩ hne0]
      · exact (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van hs hu0 _).1 n hn
      · rfl
    have hd_inf0 (i : Fin 5) (v : V4) : PowerSeries.coeff 0 (d_inf i v) = 0 := by
      rw [← hd_lt 1 one_ne_zero i v 0 (by omega)]
      exact hd_coeff0 1 one_ne_zero η i v
    have hd_inf1 (i : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_inf i v)) = phiE1 n₀ φ₀ a b i η := by
      funext v
      rw [← hd_lt 1 one_ne_zero i v 1 (by omega)]
      exact congrFun (hd_coeff1 1 one_ne_zero η i) v
    have hd_r (s : K) (hs : s ≠ 0) (i : Fin 5) (v : V4) :
        PowerSeries.coeff r (d_s s i v) - PowerSeries.coeff r (d_inf i v) =
          if Cube.weight v = 3 then
            -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
              eval (lowEta η (missCoord (Fin.insertNth i true v))) Dr)
          else 0 := by
      dsimp only [d_s, d_inf]
      have hsub : PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)) -
          PowerSeries.coeff r (infUpSer R x (etaSer η) i 0 v - PowerSeries.C (Y v)) =
          PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) i 0 v) -
          PowerSeries.coeff r (infUpSer R x (etaSer η) i 0 v) := by
        simp only [map_sub]; ring
      rw [hsub]
      unfold genUpSer infUpSer
      have hwt := wt_ins_true_eq_succ_n1z i v
      by_cases hw3 : Cube.weight v = 3
      · have hlt4 : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, ite_eq_left hw3]
        have hcr := (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van hs hu0
          (missCoord (Fin.insertNth i true v))).2
        rw [hlow_eq] at hcr
        linear_combination hcr
      · rw [ite_eq_right hw3]
        have hle4 : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
        by_cases hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
        · have hne0 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by omega
          rw [dite_eq_left hlt4, dite_eq_left hlt4,
            oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth i true v, hlt4⟩ hne0, sub_self]
        · have heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
          rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
    let Ssum (i : Fin 5) : K :=
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b i η) (pderiv (lagW3 q) H) *
        eval (lowEta η (i.succAbove q)) Dr
    have hprod_diff (s : K) (hs : s ≠ 0) (i i' : Fin 5) :
        PowerSeries.coeff (k + r - 1)
          (eval₂ PowerSeries.C (d_s s i) Ξ * eval₂ PowerSeries.C (d_s s i') (asY R Y)) -
        PowerSeries.coeff (k + r - 1)
          (eval₂ PowerSeries.C (d_inf i) Ξ * eval₂ PowerSeries.C (d_inf i') (asY R Y)) =
        -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * eval 0 (asY R Y) * Ssum i) := by
      obtain ⟨hΞ_lt, hΞ_top⟩ := coeff_eval₂_PS_diff_minOrder Ξ hk1 hr2 hk_lt
        (hd_coeff0 s hs η i) (hd_inf0 i) (hd_lt s hs i)
      obtain ⟨hA_lt, _⟩ := coeff_eval₂_PS_diff_le_r (asY R Y) (by omega : 1 ≤ r) (hd_lt s hs i')
      obtain ⟨hΞs_low, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 s hs η i)
      obtain ⟨hΞi_low, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_inf0 i)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single (k + r - 1, 0)]
      · have hA0_s : PowerSeries.coeff 0 (eval₂ PowerSeries.C (d_s s i') (asY R Y)) = eval 0 (asY R Y) := by
          rw [coeff_zero_eval₂_PS_bt]
          exact congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ hd_coeff0 s hs η i' v)
        have hA0_i : PowerSeries.coeff 0 (eval₂ PowerSeries.C (d_inf i') (asY R Y)) = eval 0 (asY R Y) := by
          rw [coeff_zero_eval₂_PS_bt]
          exact congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ hd_inf0 i' v)
        rw [hA0_s, hA0_i, ← sub_mul, hΞ_top, hd_inf1 i]
        have hsum_eq :
            (∑ v : V4, eval (phiE1 n₀ φ₀ a b i η) (pderiv v H) *
              (PowerSeries.coeff r (d_s s i v) - PowerSeries.coeff r (d_inf i v))) =
            -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * Ssum i) := by
          have hfilt :
              (∑ v : V4, eval (phiE1 n₀ φ₀ a b i η) (pderiv v H) *
                (PowerSeries.coeff r (d_s s i v) - PowerSeries.coeff r (d_inf i v))) =
              ∑ v ∈ Finset.univ.filter (fun v : V4 ↦ Cube.weight v = 3),
                eval (phiE1 n₀ φ₀ a b i η) (pderiv v H) *
                  (-(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
                    eval (lowEta η (missCoord (Fin.insertNth i true v))) Dr)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [hd_r s hs i v]; split_ifs <;> simp
          rw [hfilt]
          have hset : Finset.univ.filter (fun v : V4 ↦ Cube.weight v = 3) =
              Finset.image lagW3 Finset.univ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            revert v; decide
          have hinj : Function.Injective lagW3 := by decide
          rw [hset, Finset.sum_image (fun a' _ b' _ hab ↦ hinj hab)]
          dsimp only [Ssum]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [miss_ins_true_wt3_n1z i (lagW3 q) (wt_lagW3_n1z q), lagIdx_lagW3_n1z]; ring
        rw [hsum_eq]; ring
      · rintro ⟨a', b'⟩ hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases ha' : a' < k
        · rw [hΞs_low a' ha', hΞi_low a' ha', zero_mul, zero_mul, sub_self]
        · have hb'_pos : 0 < b' := by
            by_contra hb0; apply hne; ext <;> omega
          rw [hΞ_lt a' (by omega), hA_lt b' (by omega), sub_self]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h
    have hΞ_cross (s : K) (hs : s ≠ 0) :
        eval₂ PowerSeries.C (d_s s j) Ξ * eval₂ PowerSeries.C (d_s s l) (asY R Y) =
          eval₂ PowerSeries.C (d_s s l) Ξ * eval₂ PowerSeries.C (d_s s j) (asY R Y) := by
      have hcr := h_bs_as_cross s hs η j l
      have hq : d_s s j q₀ = d_s s l q₀ := by
        dsimp only [d_s]; congr 1; unfold genUpSer
        have hw (i : Fin 5) : Cube.weight (Fin.insertNth i true q₀ : Vertex 5) = 4 := by
          rw [wt_ins_true_eq_succ_n1z, wt_lagW3_n1z]
        rw [dif_neg (by rw [hw j]; omega), if_pos (hw j), dif_neg (by rw [hw l]; omega),
          if_pos (hw l), miss_ins_true_wt3_n1z j q₀ (wt_lagW3_n1z n₀),
          miss_ins_true_wt3_n1z l q₀ (wt_lagW3_n1z n₀), lagIdx_lagW3_n1z, hjl]
      have hbar_eq : barPt q₀ (d_s s j) = barPt q₀ (d_s s l) := by
        funext v; simp [barPt, hq]
      simp only [Ξ, defY, defectPoly, eval₂_sub, eval₂_mul, eval₂_barMap, hbar_eq]
      linear_combination (-(eval₂ PowerSeries.C (barPt q₀ (d_s s l)) (asY R Y))) * hcr
    have h1 := congrArg (PowerSeries.coeff (k + r - 1)) (hΞ_cross 1 one_ne_zero)
    have hm1 := congrArg (PowerSeries.coeff (k + r - 1)) (hΞ_cross (-1) (neg_ne_zero.mpr one_ne_zero))
    have hd1_jl := hprod_diff 1 one_ne_zero j l
    have hd1_lj := hprod_diff 1 one_ne_zero l j
    have hdm1_jl := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) j l
    have hdm1_lj := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) l j
    have hcomb :
        (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * eval 0 (asY R Y) * (Ssum j - Ssum l) = 0 := by
      simp only [inv_one, inv_neg] at hd1_jl hd1_lj hdm1_jl hdm1_lj
      linear_combination (hd1_jl - hd1_lj - h1) - (hdm1_jl - hdm1_lj - hm1)
    have hnz : (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * eval 0 (asY R Y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hαx))) hA0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hnz)
  rcases hn₀_01 with rfl | rfl
  · exact hH_ne (rigid_revN1_r2_n0_zero hφ hDr_ne hDr_deg hDr_tr hDr_w2 hHhom hHtop hHMA hHbar
      hsame hdiff2 hdt)
  · exact hH_ne (rigid_revN1_r2_n0_one hφ hDr_ne hDr_deg hDr_tr hDr_w2 hHhom hHtop hHMA hHbar
      hsame hdiff2 hdt)

/-- **Complete `r ≥ 2` Exclusion for ALL FOUR `n₀ ∈ {0, 1, 2, 3}` across ALL of `FlatPropBot`:**
transports `n₀ ∈ {2, 3}` to `n₀ ∈ {1, 0}` via `revDirPoly`! -/
theorem false_of_w2Zero_revN1_r2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1) :
    False := by
  have htransport :
      IsBHCCPoly (revDirPoly Q) ∧
      allDegAlpha (revDirPoly Q) ≠ 0 ∧
      allDegDisc (revDirPoly Q) = 0 ∧
      wronskian0 (complementPoly (revDirPoly Q)) = 0 ∧
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (revDirPoly Q) x₀ x₁ x₂ → ∀ n : Fin 4,
        layeredGradA (revDirPoly Q) x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧
        layeredGradB (revDirPoly Q) x₀ x₁ x₂ x₃ (lagW3 n) = 0) ∧
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple (revDirPoly Q) x₀ x₁ x₂ → ∀ y : Fin 4 → K,
        eval ![x₁, x₂, x₃] (allDegBeta (revDirPoly Q)) * eval y (topA (revDirPoly Q) x₀ x₁ x₂) =
          eval ![x₁, x₂, x₃] (allDegAlpha (revDirPoly Q)) * eval y (topB (revDirPoly Q) x₀ x₁ x₂)) ∧
      splitRegPoly (complementPoly (revDirPoly Q)) ≠ 0 := by
    refine ⟨isBHCCPoly_revDirPoly hQ, by rwa [allDegAlpha_revDirPoly],
      by rw [allDegDisc_revDirPoly, hΔ],
      by rw [wronskian0_complementPoly_revDirPoly, hW0R], ?_, ?_,
      by rw [complementPoly_revDirPoly, splitRegPoly_revDirPoly]; exact hregR⟩
    · intro x₀ x₁ x₂ x₃ hg n
      rw [genericPoleTriple_revDirPoly_iff] at hg
      rw [layeredGradA_revDirPoly, layeredGradB_revDirPoly, revVertex_lagW3_n1z]
      exact hflat x₀ x₁ x₂ x₃ hg n.rev
    · intro x₀ x₁ x₂ x₃ hg y
      rw [genericPoleTriple_revDirPoly_iff] at hg
      rw [allDegBeta_revDirPoly, allDegAlpha_revDirPoly, topA_revDirPoly, topB_revDirPoly,
        eval_rename, eval_rename]
      exact hbot x₀ x₁ x₂ x₃ hg (y ∘ Fin.rev)
  fin_cases n₀
  · exact false_of_w2Zero_revN1_r2_n0_zero_or_one hQ hα hΔ hW0R hflat hbot hregR (Or.inl rfl)
      hn₀ hother hr2
  · exact false_of_w2Zero_revN1_r2_n0_zero_or_one hQ hα hΔ hW0R hflat hbot hregR (Or.inr rfl)
      hn₀ hother hr2
  · obtain ⟨hQ', hα', hΔ', hW0R', hflat', hbot', hregR'⟩ := htransport
    have hn₀' : clearedGradY (complementPoly (revDirPoly Q)) (lagW3 1) ≠ 0 := by
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, revVertex_lagW3_n1z]; exact hn₀
    have hother' : ∀ n : Fin 4, n ≠ 1 → clearedGradY (complementPoly (revDirPoly Q)) (lagW3 n) = 0 := by
      intro n hn
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, revVertex_lagW3_n1z]
      refine hother n.rev fun heq ↦ hn ?_
      have := congrArg Fin.rev heq; simpa using this
    have hr2' : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1 := by
      have hR_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
      have hR'_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1
      have hgm : globalMinOrderBT hR'_cand = globalMinOrderBT (allDegCandidate_revDirPoly hR_cand) :=
        globalMinOrderBT_congr (complementPoly_revDirPoly Q) hR'_cand (allDegCandidate_revDirPoly hR_cand)
      rw [hgm, globalMinOrderBT_revDirPoly hR_cand]; exact hr2
    exact false_of_w2Zero_revN1_r2_n0_zero_or_one hQ' hα' hΔ' hW0R' hflat' hbot' hregR' (Or.inr rfl)
      hn₀' hother' hr2'
  · obtain ⟨hQ', hα', hΔ', hW0R', hflat', hbot', hregR'⟩ := htransport
    have hn₀' : clearedGradY (complementPoly (revDirPoly Q)) (lagW3 0) ≠ 0 := by
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, revVertex_lagW3_n1z]; exact hn₀
    have hother' : ∀ n : Fin 4, n ≠ 0 → clearedGradY (complementPoly (revDirPoly Q)) (lagW3 n) = 0 := by
      intro n hn
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, revVertex_lagW3_n1z]
      refine hother n.rev fun heq ↦ hn ?_
      have := congrArg Fin.rev heq; simpa using this
    have hr2' : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1 := by
      have hR_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
      have hR'_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1
      have hgm : globalMinOrderBT hR'_cand = globalMinOrderBT (allDegCandidate_revDirPoly hR_cand) :=
        globalMinOrderBT_congr (complementPoly_revDirPoly Q) hR'_cand (allDegCandidate_revDirPoly hR_cand)
      rw [hgm, globalMinOrderBT_revDirPoly hR_cand]; exact hr2
    exact false_of_w2Zero_revN1_r2_n0_zero_or_one hQ' hα' hΔ' hW0R' hflat' hbot' hregR' (Or.inl rfl)
      hn₀' hother' hr2'

/-- **Complete `|N(REV Q)| = 1 ∧ Sing(Q)` Exclusion across ALL of `FlatPropBot`:**
combines `two_le_globalMinOrderBT_of_flatPropBot_of_sing` with `false_of_w2Zero_revN1_r2`! -/
theorem not_rev_N1_of_flatPropBotW2Zero_of_sing [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0) :
    False :=
  false_of_w2Zero_revN1_r2 hQ hα hΔ hW0R hflat hbot hregR hn₀ hother
    (two_le_globalMinOrderBT_of_flatPropBot_of_sing hQ hα hΔ hW0 hW0R hflat hSing)

/-! ### Section 3: Unconditional `Sing(Q) ∧ REV Q ∈ S2` Reduction for `W2Zero ∧ topA ≠ 0` -/

/-- **Unconditional `W2Zero ∧ topA ≠ 0` Reduction:**
every `Q` in `HypWorldIIS2FifthFlatPropBotW2Zero K` with `topA Q ≠ 0` at some `GenericPoleTriple`
MUST satisfy `Sing(Q)` (`G_pole[W₂] = 0`) AND `REV Q ∈ S2`
(`clearedAlpha1 R = 0 ∧ clearedA1 R = 0 ∧ clearedB1 R = 0 ∧ S2ZClosureBlockedPerturbed R`)! -/
theorem rev_in_S2_of_flatPropBotW2Zero_of_topA_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hW2 : wronskian2 Q = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hbot : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂))
    (htopA_ex : ∃ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ ∧ topA Q x₀ x₁ x₂ ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) ∧
    clearedAlpha1 (complementPoly Q) = 0 ∧
    clearedA1 (complementPoly Q) = 0 ∧
    clearedB1 (complementPoly Q) = 0 ∧
    S2ZClosureBlockedPerturbed (complementPoly Q) := by
  have hSing := sing_of_flatPropBotW2Zero_of_topA_ne_zero hQ hα hΔ hW0 hW0R hW2 hα1 hA1 hB1
    hflat hbot htopA_ex
  rcases s2_rev_trichotomy hQ hα hΔ hW0 hW0R with hS2R | ⟨hregR, n₀, hn₀, hother⟩ |
      ⟨hregR, n₀, n₁, hlt, hn₀, hn₁, hother⟩
  · exact ⟨hSing, hS2R⟩
  · exact absurd (not_rev_N1_of_flatPropBotW2Zero_of_sing hQ hα hΔ hW0 hW0R hflat hbot hSing
      hregR hn₀ hother) id
  · exact absurd (not_rev_N2_of_flatPropBot hQ hα hΔ hW0R hflat hregR hlt hn₀ hn₁ hother) id

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
