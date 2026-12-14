module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafWallZero
public import IntegrableSystems.BHCC.GlobalO1LevelInf.TripleNVCrux

/-!
# `y₁` is alive on `T₀`, and `y₂` is alive on `N₀` (`LeafBetaTripleY1`)

Input (T) of `docs/conjectures/o1-level-inf-beta.md` (§7.5, §7.8 item 1), kernel-checked for every
`AllDegCandidate` over an infinite field. Derivation found by the closure model of lane BETA
(`scripts/research/o1-nv-closure-s1/results/beta_core_T0_y1.txt`: EDGE in `a₀₂ = a₀₃`, then the
dead-direction rule in `a₀₂ = a₀₃ = a₀₄`).

* `clearedUpperW_ne_zero_of_skip3`: three-lower sweep of upper `r` for the Wronskian at the slot of
  `Z_m` of the lower `m` that is not swept (`W_{slot}(P)` does not depend on its own slot).
* `n0Alive_y2`: `y₂` is alive on `N₀ = {w₀₂ = w₀₃}`. Placement `a₀₃ ↦ a₀₂` (`f3Collapse5`): lower `1`
  lies on `N₃`, lower `4` on `N₀`, lowers `0, 2, 3` are free. If `y₂` is dead on `N₀`, lower `4` is
  dead at the vertex `{0,1,3} = edgeY5 4 2`, which is alive in the free lower `2`; upper `4` is swept
  by `[5] ∖ {4, k}` (slot `y₃` of lower `1` on `N₃`, `not_wronskianZeroOnPair_N3`), and upper `2` is
  nondegenerate (lowers `0, 1, 3` swept at `y₁, y₁, y₂`, lower `4` skipped). `false_of_edge`.
* `n0Alive_y3`: `y₃` is alive on `N₀` (EDGE at `{0,1,2}`, comparison upper `3`).
* `tripleAlive_y1`: `y₁` is alive on `T₀`. Placement `F` (`a₀₃, a₀₄ ↦ a₀₂`). If `y₁` is dead on
  `T₀`, the dead-direction rule with `m₀ = 0`, `r₁ = 2`, `e = {1,3,4}` (comparison upper `2` swept at
  `y₁` of the free lower `0`, `y₁` of lower `1` on `Block3(0)` (`Wall(1)`), and `y₂` of lowers `3, 4`
  on `N₀` (`n0Alive_y2`)) makes upper `0` degenerate; the sweep of Theorem A⁺⁺ then gives `P ≡ 0` on
  `T₀`, hence Regime `I₁`, against `gapRegimeI1`.
* `hypTripleNV1 : HypTripleNV1 K`, `hypTripleNV : HypTripleNV K` (with `tripleAlive_y0`).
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

section LeafBetaTripleY1

variable {K : Type*} [Field K]

/-! ## 1. Three-lower sweep skipping the lower of the slot -/

/-- **Sweep skipping one lower.** The cleared Wronskian of upper `r` at the slot of `Z_m` is
nonzero if the three other lowers are swept triangularly at alive slots. Lower `m` is not swept:
`W_{slot}(P)` does not depend on that slot. -/
theorem clearedUpperW_ne_zero_of_skip3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (r m : Fin 5)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (hcover : ∀ m' : Fin 5, m' ≠ r → m' ≠ m → ∃ j, k j = m')
    (v : Fin 3 → InitialVertex 4)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 3, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hAm : rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hA : ∀ j, rename φ (lowerA4 (polyFn P) (k j)) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0) :
    clearedUpperW P φ r (upSlot r m) ≠ 0 := by
  have hP : rename φ (lowerA4 (polyFn P) m) * ((∏ j : Fin 3, rename φ (lowerA4 (polyFn P) (k j))) *
      ∏ j : Fin 3, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j))) ≠ 0 :=
    mul_ne_zero hAm (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA j)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW j))
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP
  rw [map_mul, map_mul, map_prod, map_prod] at hb
  have hbm : eval b (rename φ (lowerA4 (polyFn P) m)) ≠ 0 := (mul_ne_zero_iff.mp hb).1
  have hb' := (mul_ne_zero_iff.mp hb).2
  have hb1 (j : Fin 3) : eval (b ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb').1) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have hb2 (j : Fin 3) : eval (b ∘ φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb').2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  intro h0
  apply wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine (upSlot r m)
  refine eval_zero_of_sweepN h.multiAffine φ r k hk_inj hk_ne v hφ_inj hv_not_up hv_tri
    (rename φ (lowerA4 (polyFn P) m)) b hbm hb1
    (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine φ (k j) (v j) (s j) (hv_slot j) b
      (hb2 j)) _ ?_ ?_
  · intro m' hm'r hm'k g c
    by_cases hm' : m' = m
    · subst hm'; exact eval_update_wronskianSub_self h.multiAffine _ g c
    · obtain ⟨j, hj⟩ := hcover m' hm'r hm'
      exact absurd hj (hm'k j)
  · intro a ha hlow
    have hlow' (m' : Fin 5) (hm' : m' ≠ r) : eval (a ∘ φ) (lowerA4 (polyFn P) m') ≠ 0 := by
      by_cases hmm : m' = m
      · subst hmm; rwa [eval_rename] at ha
      · obtain ⟨j, rfl⟩ := hcover m' hm' hmm; exact hlow j
    have h1 := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, eval_clearedUpperW h.multiAffine φ r _ a hlow'] at h1
    refine (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.mpr fun m' hm ↦ hlow' m' (Finset.mem_erase.mp hm).1

/-! ## 2. `y₂` is alive on `N₀` (placement `a₀₃ ↦ a₀₂`) -/

theorem f3_lower1_fac : ∀ u : NonTop4,
    f3Collapse5 (lowerInitSub 1 u) = collEmb f3Collapse5 n3c 1 (n3c u) := by decide

theorem collEmb_f3_1_injective : Injective (collEmb f3Collapse5 n3c 1) := by decide

theorem f3_lower4_fac : ∀ u : NonTop4,
    f3Collapse5 (lowerInitSub 4 u) = collEmb f3Collapse5 n0c 4 (n0c u) := by decide

theorem collEmb_f3_4_injective : Injective (collEmb f3Collapse5 n0c 4) := by decide

theorem f3_lower_injective : ∀ k : Fin 5, (k = 0 ∨ k = 2 ∨ k = 3) →
    Injective (fun u : NonTop4 ↦ f3Collapse5 (lowerInitSub k u)) := by decide

theorem f3_upper4_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4} ↦
      f3Collapse5 ⟨Fin.insertNth (4 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem f3_upper2_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4} ↦
      f3Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem f3_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) : rename f3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq h.multiAffine]
  by_cases hk1 : k = 1
  · subst hk1
    exact lower_rename_ne_zero_of_fac f3_lower1_fac collEmb_f3_1_injective (n3c_topASub_ne_zero h)
  by_cases hk4 : k = 4
  · subst hk4
    exact lower_rename_ne_zero_of_fac f3_lower4_fac collEmb_f3_4_injective (n0c_topASub_ne_zero h)
  have hk : k = 0 ∨ k = 2 ∨ k = 3 := by revert k hk1 hk4; decide
  exact lower_rename_ne_zero_of_inj (f3_lower_injective k hk)
    (fun h0 ↦ n0c_topASub_ne_zero h (by rw [h0, map_zero]))

theorem f3_lowerW_free [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) (hk : k = 0 ∨ k = 2 ∨ k = 3) (s : NonTop4) :
    rename (f3Collapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 :=
  lower_rename_ne_zero_of_inj (f3_lower_injective k hk)
    (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)

/-- **`y₂` is alive on `N₀ = {w₀₂ = w₀₃}`** for every `AllDegCandidate`. -/
theorem n0Alive_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename n0c (wronskianSub P (w3Sub 2)) ≠ 0 := by
  intro hdead
  have hMA := h.multiAffine
  refine false_of_edge h f3Collapse5 (r₁ := 4) (r₂ := 2) (by decide) (by decide) ?_
    (f3_lowerA_ne_zero h) (f3_lowerW_free h 2 (by decide) _) ?_ ?_
  · intro a t
    exact lowerIndep_of_dead hMA f3Collapse5 4 _ f3_lower4_fac (w3Sub 2) (by decide) (by decide)
      hdead a t
  · refine clearedUpperW_ne_zero_of_slots h f3Collapse5 4 _ ![0, 1, 2, 3] (by decide) (by decide)
      (by decide)
      ![edgeY5 4 0 (by decide), edgeY5 4 1 (by decide), edgeY5 4 2 (by decide),
        edgeY5 4 3 (by decide)] f3_upper4_inj (by decide) (by decide)
      ![w3Sub 3, w3Sub 3, w3Sub 3, w3Sub 3] (by decide) (fun _ ↦ f3_lowerA_ne_zero h _) ?_
    intro j; fin_cases j
    · exact f3_lowerW_free h 0 (by decide) _
    · exact lower_rename_ne_zero_of_fac f3_lower1_fac collEmb_f3_1_injective
        (not_wronskianZeroOnPair_N3 h)
    · exact f3_lowerW_free h 2 (by decide) _
    · exact f3_lowerW_free h 3 (by decide) _
  · refine clearedAB_ne_zero_of_clearedUpperW (u := upSlot 2 4)
      (clearedUpperW_ne_zero_of_skip3 h f3Collapse5 2 4 ![0, 1, 3] (by decide) (by decide)
        (by decide)
        ![edgeY5 2 0 (by decide), edgeY5 2 1 (by decide), edgeY5 2 3 (by decide)] f3_upper2_inj
        (by decide) (by decide) ![w3Sub 1, w3Sub 1, w3Sub 2] (by decide) (f3_lowerA_ne_zero h 4)
        (fun _ ↦ f3_lowerA_ne_zero h _) ?_)
    intro j; fin_cases j
    · exact f3_lowerW_free h 0 (by decide) _
    · exact lower_rename_ne_zero_of_fac f3_lower1_fac collEmb_f3_1_injective
        (not_wronskianZeroOnPair_N3_slot1 h)
    · exact f3_lowerW_free h 3 (by decide) _

theorem f3_upper3_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4} ↦
      f3Collapse5 ⟨Fin.insertNth (3 : Fin 5) true u.1.1, u.2⟩) := by decide

/-- **`y₃` is alive on `N₀ = {w₀₂ = w₀₃}`** for every `AllDegCandidate` (input (N0y) of the round
`o1-leaf-beta-y0-dead-20261201`, draft 0). EDGE in `a₀₃ ↦ a₀₂` at `{0,1,2} = edgeY5 4 3`: dead slot
`y₃` of lower `4` on `N₀`, alive slot `y₃` of the free lower `3`; upper `3` is nondegenerate (lowers
`0, 1, 2` swept at `y₂`, lower `4` skipped). -/
theorem n0Alive_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename n0c (wronskianSub P (w3Sub 3)) ≠ 0 := by
  intro hdead
  have hMA := h.multiAffine
  refine false_of_edge h f3Collapse5 (r₁ := 4) (r₂ := 3) (by decide) (by decide) ?_
    (f3_lowerA_ne_zero h) (f3_lowerW_free h 3 (by decide) _) ?_ ?_
  · intro a t
    exact lowerIndep_of_dead hMA f3Collapse5 4 _ f3_lower4_fac (w3Sub 3) (by decide) (by decide)
      hdead a t
  · refine clearedUpperW_ne_zero_of_slots h f3Collapse5 4 _ ![0, 1, 2, 3] (by decide) (by decide)
      (by decide)
      ![edgeY5 4 0 (by decide), edgeY5 4 1 (by decide), edgeY5 4 2 (by decide),
        edgeY5 4 3 (by decide)] f3_upper4_inj (by decide) (by decide)
      ![w3Sub 3, w3Sub 3, w3Sub 3, w3Sub 3] (by decide) (fun _ ↦ f3_lowerA_ne_zero h _) ?_
    intro j; fin_cases j
    · exact f3_lowerW_free h 0 (by decide) _
    · exact lower_rename_ne_zero_of_fac f3_lower1_fac collEmb_f3_1_injective
        (not_wronskianZeroOnPair_N3 h)
    · exact f3_lowerW_free h 2 (by decide) _
    · exact f3_lowerW_free h 3 (by decide) _
  · refine clearedAB_ne_zero_of_clearedUpperW (u := upSlot 3 4)
      (clearedUpperW_ne_zero_of_skip3 h f3Collapse5 3 4 ![0, 1, 2] (by decide) (by decide)
        (by decide)
        ![edgeY5 3 0 (by decide), edgeY5 3 1 (by decide), edgeY5 3 2 (by decide)] f3_upper3_inj
        (by decide) (by decide) ![w3Sub 2, w3Sub 2, w3Sub 2] (by decide) (f3_lowerA_ne_zero h 4)
        (fun _ ↦ f3_lowerA_ne_zero h _) ?_)
    intro j; fin_cases j
    · exact f3_lowerW_free h 0 (by decide) _
    · exact lower_rename_ne_zero_of_fac f3_lower1_fac collEmb_f3_1_injective
        (not_wronskianZeroOnPair_N3_slot2 h)
    · exact f3_lowerW_free h 2 (by decide) _

/-! ## 3. `y₁` is alive on `T₀` (placement `F`) -/

theorem f_upper2_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4} ↦
      fCollapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1.1, u.2⟩) := by decide

/-- Upper `2` under placement `F` has a nonzero cleared Wronskian at every slot. -/
theorem f_clearedUpperW2_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P fCollapse5 2 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h fCollapse5 2 u ![0, 1, 3, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 2 0 (by decide), edgeY5 2 1 (by decide), edgeY5 2 3 (by decide),
      edgeY5 2 4 (by decide)] f_upper2_inj (by decide) (by decide)
    ![w3Sub 1, w3Sub 1, w3Sub 2, w3Sub 2] (by decide) (fun _ ↦ f_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact f_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)) (fun hk ↦ absurd hk (by decide))
  · exact f_lowerW_ne_zero h 1 _ (fun _ ↦ blk0_w3_ne h 1 (by decide))
      (fun hk ↦ absurd hk (by decide))
  · exact f_lowerW_ne_zero h 3 _ (fun hk ↦ absurd hk (by decide)) (fun _ ↦ n0Alive_y2 h)
  · exact f_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide)) (fun _ ↦ n0Alive_y2 h)

theorem upSlot_zero_two : upSlot 0 2 = w3Sub 1 := by decide

/-- If `y₁` is dead on `T₀`, upper `0` is degenerate under placement `F`. -/
theorem f_upper0_degenerate_of_y1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy1 : TripleDead P (w3Sub 1)) :
    clearedCollapseUpper P fCollapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P fCollapse5 0 (topBSub P) = 0 := by
  have hMA := h.multiAffine
  refine clearedCollapseUpper_eq_zero_of_dead_direction h fCollapse5 (m₀ := 0) (r₁ := 2)
    (by decide) (edgeY5 0 2 (by decide)) (by decide) (by decide) (by decide) (w3Sub 1)
    (by decide) ?_ (f_lowerA_ne_zero h)
    (f_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)) (fun hk ↦ absurd hk (by decide)))
    (f_clearedUpperW2_ne_zero h _)
  intro a x
  have hcv : ∀ y, tripleCollapse y = w3Sub 1 ↔ y = w3Sub 1 := by decide
  set f := collapseUpperProf P fCollapse5 a 0 with hf
  have hfc : f ∘ tripleCollapse = f := f_prof0_comp a
  have hfu : update f (w3Sub 1) x ∘ tripleCollapse = update f (w3Sub 1) x := by
    funext y
    by_cases hy : y = w3Sub 1
    · subst hy; rw [comp_apply, (hcv _).mpr rfl]
    · rw [comp_apply, update_of_ne hy, update_of_ne (fun h' ↦ hy ((hcv y).mp h'))]
      exact congrFun hfc y
  have hi := collapse_indep_of_wronskian_zero hMA hcv hy1 f x
  rw [hfu, hfc] at hi
  rw [upSlot_zero_two]
  exact hi

/-- The sweep of Theorem A⁺⁺: upper `0` degenerate under placement `F` gives `P ≡ 0` on `T₀`. -/
theorem tripleZero_of_f_upper0_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hdeg : clearedCollapseUpper P fCollapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P fCollapse5 0 (topBSub P) = 0) : TripleZero P := by
  have hN0 (s : Fin 5) (hs : 2 ≤ s.val) :
      rename (fCollapse5 ∘ lowerInitSub s) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    f_lowerW_ne_zero h s _ (fun hk ↦ by subst hk; exact absurd hs (by decide))
      (fun _ ↦ hypN0SharedNV P h)
  exact rename_topAB_eq_zero_of_sweep4_collapse h fCollapse5 0 4 (by decide) ![1, 2, 3]
    (by decide) (by decide) (by decide) (by decide)
    ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide)
    (edgeY5 0 4 (by decide)) tripleCollapse (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (w3Sub 0) (by decide)
    (f_lowerA_ne_zero h)
    (by
      intro j; fin_cases j
      · exact f_lowerW_ne_zero h 1 _ (fun _ ↦ rename_blk0_wronskian_y0_ne h)
          (fun hk ↦ absurd hk (by decide))
      · exact hN0 2 (by decide)
      · exact hN0 3 (by decide))
    (hN0 4 (by decide)) hdeg

/-- **`y₁` is alive on `T₀ = {u₁ = u₂ = u₃}`** for every `AllDegCandidate`. -/
theorem tripleAlive_y1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    TripleAlive P (w3Sub 1) := fun hd ↦
  gapRegimeI1 P h (inRegimeI1_of_tripleZero h.multiAffine
    (tripleZero_of_f_upper0_degenerate h (f_upper0_degenerate_of_y1 h hd)))

/-- **`HypTripleNV1` (kernel-checked).** -/
theorem hypTripleNV1 [Infinite K] : HypTripleNV1 K := fun _ h ↦ tripleAlive_y1 h

/-- **`HypTripleNV` (kernel-checked).** -/
theorem hypTripleNV [Infinite K] : HypTripleNV K := fun _ h ↦ ⟨tripleAlive_y0 h, tripleAlive_y1 h⟩

end LeafBetaTripleY1

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
