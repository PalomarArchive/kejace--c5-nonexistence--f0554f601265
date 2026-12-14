module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafWallZero
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaTripleNV

/-!
# Leaf `(α)` is empty (`LeafAlphaDiag`)

Kernel-checked here, over every infinite field:

* `diagAlive_y0`: for every `AllDegCandidate P`, `W_{y₀}(P) ≢ 0` on the full weight-1 diagonal
  `D = {u₀ = u₁ = u₂ = u₃}`. More precisely `false_of_diag_indep_y0`: the direction `[A : B]` of `P`
  on `D` depends on the slot `y₀`.
* `gapLeafAlphaC1Const : GapLeafAlphaC1Const K` and `gapLeafAlphaC2 : GapLeafAlphaC2 K`, and all of
  Leaf `(α)` (`leafAlpha_false`: `VanishFourS1Blocks P` and `¬ InRegimeI1 P` are incompatible).
* `allDegCandidate_not_levelInf_of_gapLeafBeta`: Stratum 5c is empty under `GapLeafBeta K` alone.

Proof of `false_of_diag_indep_y0` (placement `G`, `a₀₁ = a₀₂ = a₀₃ = a₀₄`, `gCollapse5`). Upper `0`
lies on `D`, lowers `1, …, 4` on `Block3(0)`, lower `0` is free, upper `1` is dense
(`g_clearedUpperW1_ne_zero`).

1. If the direction of `P` on `D` does not depend on `y₀`, the dead-direction rule
   (`clearedCollapseUpper_eq_zero_of_dead_direction`, `e = {2,3,4}`, the slot `y₀` of the free lower
   `0` and of lower `1`, comparison upper `1`) makes upper `0` degenerate on `G`.
2. The four-lower sweep of upper `0` (`rename_topAB_eq_zero_of_sweep4_collapse`) by `[5] ∖ {0, k}` at the
   slots `y₀` of lowers `k = 1, …, 4`, alive on `Block3(0)` by `Wall(0)` (`rename_blk0_wronskian_y0_ne`),
   gives `A ≡ B ≡ 0` on `D`, i.e. `P` is in Regime `I₁`, against `gapRegimeI1`.

In Leaf `(α)` with `w1DiagAlpha P ≠ 0`, `A|_D = α Ω₆` and `B|_D = β Ω₆` with `β = -c(x₀, x₁) α`, so the
direction on `D` does not depend on `y₀` (`leafAlpha_diag_indep`). The case `w1DiagAlpha P = 0` goes to
`invertPoly P` (`w1DiagAlpha_invertPoly_ne_zero`), as in `leafAlpha_false_of_gaps`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafAlphaDiag

variable {K : Type*} [Field K]

/-! ## 1. Upper `0` of placement `G` lies on `D` -/

theorem g_upper0_diagCollapse : ∀ u : NonTop4, diagCollapse u = u ∨
    ∃ (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true (diagCollapse u).1) < 4),
      gCollapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ =
        gCollapse5 ⟨Fin.insertNth 0 true (diagCollapse u).1, hw'⟩ := by decide

theorem g_prof0_comp {P : MvPolynomial (Vertex 4) K} (a : InitialData 4 K) :
    collapseUpperProf P gCollapse5 a 0 ∘ diagCollapse = collapseUpperProf P gCollapse5 a 0 := by
  funext u
  rcases g_upper0_diagCollapse u with hu | ⟨hw, hw', he⟩
  · rw [comp_apply, hu]
  · rw [comp_apply]; unfold collapseUpperProf
    rw [dite_cond_eq_true (eq_true hw), dite_cond_eq_true (eq_true hw'), he]

/-- `A ≡ B ≡ 0` on `D` puts `P` in Regime `I₁`. -/
theorem inRegimeI1_of_diagZero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hA0 : rename diagCollapse (topASub P) = 0) (hB0 : rename diagCollapse (topBSub P) = 0) :
    InRegimeI1 P := by
  classical
  intro x hx
  set f : NonTop4 → K := fun v ↦ x v.1 with hfdef
  have hf : f ∘ diagCollapse = f := by
    funext v
    simp only [comp_apply, hfdef, diagCollapse]
    split_ifs with hv
    · rw [hx _ hv, hx _ (w1Sub_weight 0)]
    · rfl
  have hA : eval f (topASub P) = 0 := by
    rw [← hf, ← eval_rename, hA0, map_zero]
  have hB : eval f (topBSub P) = 0 := by
    rw [← hf, ← eval_rename, hB0, map_zero]
  have hlin := eval_update_of_degreeOf_le_one (hMA top4V) (extTop4 f 0) (x top4V)
  have hx' : update (extTop4 f 0) top4V (x top4V) = x := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [update_self]
    · rw [update_of_ne hv]; simp [extTop4, hv, hfdef]
  have h0 : update (extTop4 f 0) top4V 0 = extTop4 f 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [update_self]; simp [extTop4]
    · rw [update_of_ne hv]
  rw [hx', h0] at hlin
  rw [hlin]
  rw [topASub, eval_restrictNonTop] at hA
  rw [topBSub, eval_restrictNonTop] at hB
  rw [hA, hB]; ring

/-! ## 2. The direction on `D` depends on `y₀` -/

/-- **`y₀` on `D`.** For an `AllDegCandidate`, the direction `[A : B]` on `D` depends on `y₀`. -/
theorem false_of_diag_indep_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hind : ∀ (g : NonTop4 → K) (t : K),
      eval (update g (w3Sub 0) t ∘ diagCollapse) (topBSub P) * eval (g ∘ diagCollapse) (topASub P) =
        eval (g ∘ diagCollapse) (topBSub P) *
          eval (update g (w3Sub 0) t ∘ diagCollapse) (topASub P)) : False := by
  have hdeg : clearedCollapseUpper P gCollapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P gCollapse5 0 (topBSub P) = 0 := by
    refine clearedCollapseUpper_eq_zero_of_dead_direction h gCollapse5 (m₀ := 0) (r₁ := 1)
      (by decide) (edgeY5 0 1 (by decide)) (by decide) (by decide) (by decide) (w3Sub 0)
      (by decide) ?_ (g_lowerA_ne_zero h)
      (g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)))
      (g_clearedUpperW1_ne_zero h _)
    intro a x
    have hcv : ∀ y, diagCollapse y = w3Sub 0 ↔ y = w3Sub 0 := by decide
    set f := collapseUpperProf P gCollapse5 a 0 with hf
    have hfc : f ∘ diagCollapse = f := g_prof0_comp a
    have hfu : update f (w3Sub 0) x ∘ diagCollapse = update f (w3Sub 0) x := by
      funext y
      by_cases hy : y = w3Sub 0
      · subst hy; rw [comp_apply, (hcv _).mpr rfl]
      · rw [comp_apply, update_of_ne hy, update_of_ne (fun h' ↦ hy ((hcv y).mp h'))]
        exact congrFun hfc y
    have hi := hind f x
    rw [hfu, hfc] at hi
    rw [upSlot_zero_one]
    exact hi
  have hW (k : Fin 5) : rename (gCollapse5 ∘ lowerInitSub k) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    g_lowerW_ne_zero h k _ (fun _ ↦ rename_blk0_wronskian_y0_ne h)
  have hAB := rename_topAB_eq_zero_of_sweep4_collapse h gCollapse5 0 4 (by decide) ![1, 2, 3]
    (by decide) (by decide) (by decide) (by decide)
    ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide)
    (edgeY5 0 4 (by decide)) diagCollapse (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (w3Sub 0) (by decide)
    (g_lowerA_ne_zero h) (fun j ↦ by fin_cases j <;> exact hW _) (hW 4) hdeg
  exact gapRegimeI1 P h (inRegimeI1_of_diagZero h.multiAffine hAB.1 hAB.2)

/-- **`y₀` is alive on `D`** for every `AllDegCandidate`. -/
theorem diagAlive_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename diagCollapse (wronskianSub P (w3Sub 0)) ≠ 0 := fun hd ↦
  false_of_diag_indep_y0 h (collapse_indep_of_wronskian_zero h.multiAffine (by decide) hd)

/-! ## 3. Leaf `(α)` -/

/-- Leaf `(α)` with `w1DiagAlpha P ≠ 0` is empty. -/
theorem leafAlpha_false_of_alpha_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h4S1 : VanishFourS1Blocks P) (hα : w1DiagAlpha P ≠ 0) : False :=
  false_of_diag_indep_y0 h (leafAlpha_diag_indep h h4S1 hα)

/-- **Leaf `(α)` is empty.** No `AllDegCandidate` outside Regime `I₁` vanishes on the four
`S₁`-blocks. -/
theorem leafAlpha_false [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (h4S1 : VanishFourS1Blocks P) (hnI1 : ¬ InRegimeI1 P) : False := by
  by_cases hα : w1DiagAlpha P = 0
  · exact leafAlpha_false_of_alpha_ne (allDegCandidate_invertPoly h)
      (vanishFourS1Blocks_invertPoly h.multiAffine h4S1)
      (w1DiagAlpha_invertPoly_ne_zero h h4S1 hα hnI1)
  · exact leafAlpha_false_of_alpha_ne h h4S1 hα

/-- **`GapLeafAlphaC1Const` (kernel-checked).** -/
theorem gapLeafAlphaC1Const [Infinite K] : GapLeafAlphaC1Const K :=
  fun _ _ h h4S1 _ _ hα _ _ ↦
    leafAlpha_false_of_alpha_ne h h4S1 (w1DiagAlpha_ne_zero_of_leafAlpha0_ne_zero hα)

/-- **`GapLeafAlphaC2` (kernel-checked).** -/
theorem gapLeafAlphaC2 [Infinite K] : GapLeafAlphaC2 K :=
  fun _ _ h h4S1 _ hα _ ↦
    leafAlpha_false_of_alpha_ne h h4S1 (w1DiagAlpha_ne_zero_of_leafAlpha0_ne_zero hα)

/-- **Stratum 5c under `GapLeafBeta` alone.** -/
theorem allDegCandidate_not_levelInf_of_gapLeafBeta [Infinite K] (gβ : GapLeafBeta K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) : False :=
  allDegCandidate_not_levelInf_of_leafGaps gapLeafAlphaC1Const gapLeafAlphaC2 gβ h h5c

end LeafAlphaDiag

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
