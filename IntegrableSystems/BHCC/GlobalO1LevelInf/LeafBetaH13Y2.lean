module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaTripleY1
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaTwoZeros

/-!
# `y₂` is alive on `H₁₃`, `y₁` on `H₁₃` and `H₁₂` (`LeafBetaH13Y2`)

The alive facts (F) / (F') of `docs/conjectures/o1-level-inf-beta.md` (§7.3, §7.5, §7.8 item 1),
kernel-checked for every `AllDegCandidate` over an infinite field.

* `h13Alive_y1`, `h12Alive_y1`: from `tripleAlive_y1` (`T₀ ⊂ H₁₃`, `T₀ ⊂ H₁₂`).
* `h13Alive_y2`: closure-model core `scripts/research/o1-nv-closure-s1/results/beta_core_H13_y2.txt`.
  Placement `a₀₄ ↦ a₀₂` (`f2Collapse5`): upper `0` lies on `H₁₃`, lower `1` on `{w₀₁ = w₀₃}`, lower
  `3` on `N₀`, lowers `0, 2, 4` are free. If `y₂` is dead on `H₁₃`, the dead-direction rule
  (`m₀ = 0`, `r₁ = 3`, `e = {1,2,4}`; comparison upper `3` swept at `y₂` of lowers `0, 1, 2`, with
  `y₂` alive on `{w₀₁ = w₀₃}`, and `y₃` of lower `4`) makes upper `0` degenerate. The sweep of
  lowers `2, 3, 4` at their slots `y₀` (`y₀` alive on `N₀`, Theorem E), skipping lower `1`, then
  gives `W_{y₀}(P) ≡ 0` on `H₁₃`, against `h13Alive_y0`.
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

section LeafBetaH13Y2

variable {K : Type*} [Field K]

theorem tripleCollapse_h13Collapse : tripleCollapse ∘ h13Collapse = tripleCollapse := by
  funext v; revert v; decide

theorem tripleCollapse_h12Collapse : tripleCollapse ∘ h12Collapse = tripleCollapse := by
  funext v; revert v; decide

/-- `y₁` is alive on `H₁₃`. -/
theorem h13Alive_y1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h13Collapse (wronskianSub P (w3Sub 1)) ≠ 0 := fun h0 ↦
  tripleAlive_y1 h (rename_eq_zero_of_comp_eq tripleCollapse_h13Collapse h0)

/-- `y₁` is alive on `H₁₂`. -/
theorem h12Alive_y1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h12Collapse (wronskianSub P (w3Sub 1)) ≠ 0 := fun h0 ↦
  tripleAlive_y1 h (rename_eq_zero_of_comp_eq tripleCollapse_h12Collapse h0)

/-! ## Placement `a₀₄ ↦ a₀₂` -/

/-- The collapse `{w₀₁ = w₀₃}` on `NonTop4`. -/
abbrev w0103c : NonTop4 → NonTop4 := pairCollapse4 (w2Sub 0 1 (by decide)) (w2Sub 0 3 (by decide))

theorem w0103c_topASub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename w0103c (topASub P) ≠ 0 := fun h0 ↦
  not_wronskianZeroOnPair_w01_w03 h
    (rename_wronskianSub_eq_zero_of_topA h.multiAffine (by decide) h0)

theorem f2_lower1_fac : ∀ u : NonTop4,
    f2Collapse5 (lowerInitSub 1 u) = collEmb f2Collapse5 w0103c 1 (w0103c u) := by decide

theorem collEmb_f2_1_injective : Injective (collEmb f2Collapse5 w0103c 1) := by decide

theorem f2_lower3_fac : ∀ u : NonTop4,
    f2Collapse5 (lowerInitSub 3 u) = collEmb f2Collapse5 n0c 3 (n0c u) := by decide

theorem collEmb_f2_3_injective : Injective (collEmb f2Collapse5 n0c 3) := by decide

theorem f2_lower_injective : ∀ k : Fin 5, (k = 0 ∨ k = 2 ∨ k = 4) →
    Injective (fun u : NonTop4 ↦ f2Collapse5 (lowerInitSub k u)) := by decide

theorem f2_upper3_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4} ↦
      f2Collapse5 ⟨Fin.insertNth (3 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem f2_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) : rename f2Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq h.multiAffine]
  by_cases hk1 : k = 1
  · subst hk1
    exact lower_rename_ne_zero_of_fac f2_lower1_fac collEmb_f2_1_injective
      (w0103c_topASub_ne_zero h)
  by_cases hk3 : k = 3
  · subst hk3
    exact lower_rename_ne_zero_of_fac f2_lower3_fac collEmb_f2_3_injective (n0c_topASub_ne_zero h)
  have hk : k = 0 ∨ k = 2 ∨ k = 4 := by revert k hk1 hk3; decide
  exact lower_rename_ne_zero_of_inj (f2_lower_injective k hk)
    (fun h0 ↦ n0c_topASub_ne_zero h (by rw [h0, map_zero]))

theorem f2_lowerW_free [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) (hk : k = 0 ∨ k = 2 ∨ k = 4) (s : NonTop4) :
    rename (f2Collapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 :=
  lower_rename_ne_zero_of_inj (f2_lower_injective k hk)
    (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)

/-- Upper `3` under `a₀₄ ↦ a₀₂` has a nonzero cleared Wronskian at every slot. -/
theorem f2_clearedUpperW3_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P f2Collapse5 3 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h f2Collapse5 3 u ![0, 1, 2, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 3 0 (by decide), edgeY5 3 1 (by decide), edgeY5 3 2 (by decide),
      edgeY5 3 4 (by decide)] f2_upper3_inj (by decide) (by decide)
    ![w3Sub 2, w3Sub 2, w3Sub 2, w3Sub 3] (by decide) (fun _ ↦ f2_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact f2_lowerW_free h 0 (by decide) _
  · exact lower_rename_ne_zero_of_fac f2_lower1_fac collEmb_f2_1_injective
      (not_wronskianZeroOnPair_w01_w03 h)
  · exact f2_lowerW_free h 2 (by decide) _
  · exact f2_lowerW_free h 4 (by decide) _

theorem f2_upper0_h13 : ∀ u : NonTop4, h13Collapse u = u ∨
    ∃ (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true (h13Collapse u).1) < 4),
      f2Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ =
        f2Collapse5 ⟨Fin.insertNth 0 true (h13Collapse u).1, hw'⟩ := by decide

theorem f2_prof0_comp {P : MvPolynomial (Vertex 4) K} (a : InitialData 4 K) :
    collapseUpperProf P f2Collapse5 a 0 ∘ h13Collapse = collapseUpperProf P f2Collapse5 a 0 := by
  funext u
  rcases f2_upper0_h13 u with hu | ⟨hw, hw', he⟩
  · rw [comp_apply, hu]
  · rw [comp_apply]; unfold collapseUpperProf
    rw [dif_pos hw, dif_pos hw', he]

theorem upSlot_zero_three : upSlot 0 3 = w3Sub 2 := by decide

theorem upSlot_zero_one' : upSlot 0 1 = w3Sub 0 := by decide

/-- If `y₂` is dead on `H₁₃`, upper `0` is degenerate under `a₀₄ ↦ a₀₂`. -/
theorem f2_upper0_degenerate_of_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy2 : rename h13Collapse (wronskianSub P (w3Sub 2)) = 0) :
    clearedCollapseUpper P f2Collapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P f2Collapse5 0 (topBSub P) = 0 := by
  have hMA := h.multiAffine
  refine clearedCollapseUpper_eq_zero_of_dead_direction h f2Collapse5 (m₀ := 0) (r₁ := 3)
    (by decide) (edgeY5 0 3 (by decide)) (by decide) (by decide) (by decide) (w3Sub 2)
    (by decide) ?_ (f2_lowerA_ne_zero h) (f2_lowerW_free h 0 (by decide) _)
    (f2_clearedUpperW3_ne_zero h _)
  intro a x
  have hcv : ∀ y, h13Collapse y = w3Sub 2 ↔ y = w3Sub 2 := by decide
  set f := collapseUpperProf P f2Collapse5 a 0 with hf
  have hfc : f ∘ h13Collapse = f := f2_prof0_comp a
  have hfu : update f (w3Sub 2) x ∘ h13Collapse = update f (w3Sub 2) x := by
    funext y
    by_cases hy : y = w3Sub 2
    · subst hy; rw [comp_apply, (hcv _).mpr rfl]
    · rw [comp_apply, update_of_ne hy, update_of_ne (fun h' ↦ hy ((hcv y).mp h'))]
      exact congrFun hfc y
  have hi := collapse_indep_of_wronskian_zero hMA hcv hy2 f x
  rw [hfu, hfc] at hi
  rw [upSlot_zero_three]
  exact hi

theorem f2_upper0_h13_fac : ∀ (u u' : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
    (hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true u'.1) < 4),
    f2Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ = f2Collapse5 ⟨Fin.insertNth 0 true u'.1, hw'⟩ →
      h13Collapse u = h13Collapse u' := by decide

theorem h13Collapse_fix_upper0 : ∀ u : NonTop4,
    ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 → h13Collapse u = u := by decide

/-- **`y₂` is alive on `H₁₃ = {u₁ = u₃}`** for every `AllDegCandidate`. -/
theorem h13Alive_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h13Collapse (wronskianSub P (w3Sub 2)) ≠ 0 := by
  intro hy2
  have hMA := h.multiAffine
  have hdeg := f2_upper0_degenerate_of_y2 h hy2
  have hN0 : rename (f2Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac f2_lower3_fac collEmb_f2_3_injective (hypN0SharedNV P h)
  have hW : ∀ j : Fin 3, rename (f2Collapse5 ∘ lowerInitSub ((![2, 3, 4] : Fin 3 → Fin 5) j))
      (wronskianSub P (w3Sub 0)) ≠ 0 := by
    intro j; fin_cases j
    · exact f2_lowerW_free h 2 (by decide) _
    · exact hN0
    · exact f2_lowerW_free h 4 (by decide) _
  have hslot : ∀ (j : Fin 3) (u : NonTop4),
      f2Collapse5 (lowerInitSub ((![2, 3, 4] : Fin 3 → Fin 5) j) u) =
        (![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] :
          Fin 3 → InitialVertex 4) j ↔ u = w3Sub 0 := by decide
  have hzero : rename h13Collapse (wronskianSub P (w3Sub 0)) = 0 := by
    refine rename_eq_zero_of_sweepN_collapse hMA f2Collapse5 0 ![2, 3, 4] (by decide) (by decide)
      ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] (by decide)
      (by decide) h13Collapse f2_upper0_h13_fac h13Collapse_fix_upper0
      (rename f2Collapse5 (lowerA4 (polyFn P) 1)) (fun _ ↦ 0) (fun _ ↦ 1) ?_ _ ?_ ?_
    · have hNC (j : Fin 3) : lowerNC P f2Collapse5 ((![2, 3, 4] : Fin 3 → Fin 5) j)
          ((![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] :
            Fin 3 → InitialVertex 4) j) 0 1 =
          rename (f2Collapse5 ∘ lowerInitSub ((![2, 3, 4] : Fin 3 → Fin 5) j))
            (wronskianSub P (w3Sub 0)) := by
        rw [lowerNC_eq hMA f2Collapse5 _ _ (w3Sub 0) (hslot j) 0 1, sub_zero, map_one, one_mul]
      refine mul_ne_zero (mul_ne_zero (f2_lowerA_ne_zero h 1)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ f2_lowerA_ne_zero h _))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      rw [hNC j]; exact hW j
    · intro m hm0 hmk g c
      have hm1 : m = 1 := by
        revert m hm0 hmk; decide
      subst hm1
      rw [upSlot_zero_one']
      exact eval_update_wronskianSub_self hMA _ g c
    · intro a haG hlow
      have hlow' : ∀ k : Fin 5, k ≠ 0 → eval (a ∘ f2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        intro k hk
        by_cases hk1 : k = 1
        · subst hk1; rwa [eval_rename] at haG
        · have hk' : k = 2 ∨ k = 3 ∨ k = 4 := by revert k hk hk1; decide
          rcases hk' with rfl | rfl | rfl
          · exact hlow 0
          · exact hlow 1
          · exact hlow 2
      have hprod : (∏ k ∈ Finset.univ.erase (0 : Fin 5),
          eval (a ∘ f2Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow' k (Finset.mem_erase.mp hk).1
      have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
        degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
      have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
        degreeOf_restrictNonTop_le hMA v
      have hA := congrArg (MvPolynomial.eval a) hdeg.1
      have hB := congrArg (MvPolynomial.eval a) hdeg.2
      rw [eval_clearedCollapseUpper_erase f2Collapse5 0 _ hAdeg a hlow', map_zero] at hA
      rw [eval_clearedCollapseUpper_erase f2Collapse5 0 _ hBdeg a hlow', map_zero] at hB
      have hA0 := (mul_eq_zero.mp hA).resolve_left hprod
      have hB0 := (mul_eq_zero.mp hB).resolve_left hprod
      rw [wronskianSub, map_sub, map_mul, map_mul, hA0, hB0, mul_zero, zero_mul, sub_zero]
  exact h13Alive_y0 h hzero

end LeafBetaH13Y2

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
