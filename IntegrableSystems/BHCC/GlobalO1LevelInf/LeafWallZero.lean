module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.JetProportional
public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallZero

/-!
# `Wall(0)` for every `AllDegCandidate` (`LeafWallZero`)

`HypBlock3WallZero` (`y₀` alive on `Block3(0) = {w₀₁ = w₀₂ = w₀₃}`) was reduced in `Block3WallZero`
(`rename_blk0_wronskian_zero_ne`) to two statements, `HypN3SharedNV K` and `HypTripleNVLow K`. Both are
kernel-checked here, for every `AllDegCandidate` (no Regime hypothesis):

* `hypN3SharedNV : HypN3SharedNV K` (`y₀` alive on `N₃ = {w₀₁ = w₀₂}`). The proof is Theorem E of lane
  L8y (`N0SharedNV`) transported to the placement `a₀₂ = a₀₁` (`n3Collapse5`). Lowers `3, 4` lie on
  `N₃`, lowers `0, 1, 2` are free, upper `0` lies on `{u₀ = u₁}`, upper `4` is injective.
  1. If `y₀` is dead on `N₃`, upper `0` is degenerate (`false_of_compensation_self`, `V = {1,2,4}`, the
     slot `y₀` of lower `3` and the slot `w₁₂` of upper `4`; `W = {1,2,3}`, the slot `y₀` of lower `4`).
     Upper `4` is dense: the top of lower `3` is swept by `{0,1,2}` at its slot `y₃`, alive on `N₃`
     (`not_wronskianZeroOnPair_N3`), then the free lowers `0, 1, 2` by `[5] ∖ {4, k}`.
  2. Then `u₃` is dead on `N₃`: otherwise the four-lower sweep of upper `0` on `{u₀ = u₁}` (vertices
     `{4}`, `{3}` at the slots `u₃` of lowers `3, 4`, `{2,3,4}`, `{1,3,4}` at the slots `y₀` of the free
     lowers `1, 2`) makes `A` and `B` vanish on `{u₀ = u₁}`, against `not_topABSub_both_zero_on_pair`.
  3. `y₀` and `u₃` are then dead on `Block3(0) ⊂ N₃`, against `block3_not_dead_y0_u3`.
* `block3_not_dead_y0_u3`: on `Block3(0)` the slots `y₀` and `u₃` are not both dead (Theorem D.2 of
  L8y with `u₃` for `u₁`: placement `G`, compensation with `V = {1,2,4}`, `W = {4}`, uppers `1, 3`).
* `tripleAlive_y0`: `y₀` is alive on `T₀ = {u₁ = u₂ = u₃}`, from `hypTripleDeadY0Zero` (a dead `y₀`
  gives `P ≡ 0` on `T₀`), `inRegimeI1_of_tripleZero` (`D ⊂ T₀`) and `gapRegimeI1`.
* `hypTripleNVLow : HypTripleNVLow K`: the same for `revDirPoly P`.
* `rename_blk0_wronskian_y0_ne`: `Wall(0)` holds for every `AllDegCandidate`.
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

section LeafWallZero

variable {K : Type*} [Field K]

/-! ## 1. `y₀` and `u₃` on `Block3(0)` -/

/-- **Theorem D.2 (`y₀, u₃`).** On `Block3(0)` the slots `y₀` and `u₃` are not both dead. -/
theorem block3_not_dead_y0_u3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename blk0 (wronskianSub P (w3Sub 0)) = 0)
    (hu3 : rename blk0 (wronskianSub P (w1Sub 3)) = 0) : False := by
  have hMA := h.multiAffine
  refine false_of_compensation h gCollapse5 (m₀ := 0) (r₁ := 1) (r₂ := 3) (by decide) (by decide)
    (edgeY5 0 3 (by decide)) (w1Init 4) (w2Sub 1 3 (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (w1Sub 3) (by decide) ?_ ?_
    (g_lowerA_ne_zero h) (g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)))
    (g_clearedUpperW1_ne_zero h _)
    (clearedAB_ne_zero_of_clearedUpperW (g_clearedUpperW3_ne_zero h bSub))
  · intro k hk a t
    by_cases hk3 : k = 3
    · subst hk3
      exact g_lowerIndep_of_dead hMA 3 (by decide) _ (w3Sub 0) (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA gCollapse5 k _
        (by revert k; decide) a t
  · intro k hk a t
    by_cases hk4 : k = 4
    · subst hk4
      exact lowerIndep_of_not_mem hMA gCollapse5 4 _ (by decide) a t
    · exact g_lowerIndep_of_dead hMA k hk _ (w1Sub 3) (by decide) (by revert k; decide) hu3 a t

/-! ## 2. Placement `a₀₂ = a₀₁` -/

/-- `Q₅` collapse `a₀₂ ↦ a₀₁`. -/
def n3Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 2 (by decide) then w2Init 0 1 (by decide) else w

/-- The collapse `N₃ = {w₀₁ = w₀₂}` on `NonTop4`. -/
abbrev n3c : NonTop4 → NonTop4 := pairCollapse4 (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide))

/-- The collapse `{u₀ = u₁}` on `NonTop4`. -/
abbrev pairCollapse01 : NonTop4 → NonTop4 := pairCollapse4 (w1Sub 0) (w1Sub 1)

theorem n3_lower_fac : ∀ k : Fin 5, (k = 3 ∨ k = 4) → ∀ u : NonTop4,
    n3Collapse5 (lowerInitSub k u) = collEmb n3Collapse5 n3c k (n3c u) := by decide

theorem collEmb_n3_injective : ∀ k : Fin 5, (k = 3 ∨ k = 4) →
    Injective (collEmb n3Collapse5 n3c k) := by decide

theorem n3_lower_injective : ∀ k : Fin 5, ¬ (k = 3 ∨ k = 4) →
    Injective (fun u : NonTop4 ↦ n3Collapse5 (lowerInitSub k u)) := by decide

theorem n3_upper4_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4} ↦
      n3Collapse5 ⟨Fin.insertNth (4 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem n3c_topASub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename n3c (topASub P) ≠ 0 := fun h0 ↦
  not_wronskianZeroOnPair_N3 h (rename_wronskianSub_eq_zero_of_topA h.multiAffine (by decide) h0)

theorem n3_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) : rename n3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq h.multiAffine]
  by_cases hk : k = 3 ∨ k = 4
  · exact lower_rename_ne_zero_of_fac (n3_lower_fac k hk) (collEmb_n3_injective k hk)
      (n3c_topASub_ne_zero h)
  · exact lower_rename_ne_zero_of_inj (n3_lower_injective k hk)
      (fun h0 ↦ n3c_topASub_ne_zero h (by rw [h0, map_zero]))

theorem n3_lowerW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) (s : NonTop4) (hs : (k = 3 ∨ k = 4) → rename n3c (wronskianSub P s) ≠ 0) :
    rename (n3Collapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 := by
  by_cases hk : k = 3 ∨ k = 4
  · exact lower_rename_ne_zero_of_fac (n3_lower_fac k hk) (collEmb_n3_injective k hk) (hs hk)
  · exact lower_rename_ne_zero_of_inj (n3_lower_injective k hk)
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)

/-- `y₃` is alive on `N₃`. -/
theorem n3_w3_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename n3c (wronskianSub P (w3Sub 3)) ≠ 0 :=
  not_wronskianZeroOnPair_N3 h

/-- Upper `4` under placement `a₀₂ = a₀₁` has a nonzero cleared Wronskian at every slot. -/
theorem n3_clearedUpperW4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P n3Collapse5 4 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h n3Collapse5 4 u ![3, 0, 1, 2] (by decide) (by decide)
    (by decide)
    ![edgeY5 3 4 (by decide), edgeY5 4 0 (by decide), edgeY5 4 1 (by decide),
      edgeY5 4 2 (by decide)] n3_upper4_inj (by decide) (by decide)
    ![w3Sub 3, w3Sub 3, w3Sub 3, w3Sub 3] (by decide) (fun _ ↦ n3_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact n3_lowerW_ne_zero h 3 _ (fun _ ↦ n3_w3_ne h)
  · exact n3_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide))
  · exact n3_lowerW_ne_zero h 1 _ (fun hk ↦ absurd hk (by decide))
  · exact n3_lowerW_ne_zero h 2 _ (fun hk ↦ absurd hk (by decide))

theorem n3_lowerIndep_of_dead [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (k : Fin 5) (hk : k = 3 ∨ k = 4) (e : InitialVertex 4) (v₀ : NonTop4)
    (hcv : ∀ y, n3c y = v₀ ↔ y = v₀) (hι : ∀ u, collEmb n3Collapse5 n3c k u = e ↔ u = v₀)
    (hW : rename n3c (wronskianSub P v₀) = 0) (a : InitialData 4 K) (t : K) :
    eval (update a e t ∘ n3Collapse5) (lowerB4 (polyFn P) k) *
        eval (a ∘ n3Collapse5) (lowerA4 (polyFn P) k) =
      eval (a ∘ n3Collapse5) (lowerB4 (polyFn P) k) *
        eval (update a e t ∘ n3Collapse5) (lowerA4 (polyFn P) k) :=
  lowerIndep_of_dead hMA n3Collapse5 k e (n3_lower_fac k hk) v₀ hcv hι hW a t

/-- Step 1: if `y₀` is dead on `N₃`, upper `0` is degenerate under placement `a₀₂ = a₀₁`. -/
theorem n3_upper0_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hy0 : rename n3c (wronskianSub P (w3Sub 0)) = 0) :
    clearedCollapseUpper P n3Collapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P n3Collapse5 0 (topBSub P) = 0 := by
  have hMA := h.multiAffine
  by_contra hnd
  have hnd' : clearedCollapseUpper P n3Collapse5 0 (topASub P) ≠ 0 ∨
      clearedCollapseUpper P n3Collapse5 0 (topBSub P) ≠ 0 := by
    by_contra hc; push Not at hc; exact hnd hc
  refine false_of_compensation_self h n3Collapse5 (m₀ := 0) (r₁ := 4) (by decide)
    (edgeY5 0 3 (by decide)) (edgeY5 0 4 (by decide)) (w2Sub 1 2 (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (w3Sub 3) (by decide) ?_ ?_
    (n3_lowerA_ne_zero h) (n3_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)))
    (n3_clearedUpperW4_ne_zero h _) hnd'
  · intro k hk a t
    by_cases hk3 : k = 3
    · subst hk3
      exact n3_lowerIndep_of_dead hMA 3 (by decide) _ (w3Sub 0) (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA n3Collapse5 k _ (by revert k; decide) a t
  · intro k hk a t
    by_cases hk4 : k = 4
    · subst hk4
      exact n3_lowerIndep_of_dead hMA 4 (by decide) _ (w3Sub 0) (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA n3Collapse5 k _ (by revert k; decide) a t

/-- Step 2: if `y₀` is dead on `N₃`, so is `u₃`. -/
theorem n3_dead_u3_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename n3c (wronskianSub P (w3Sub 0)) = 0) :
    rename n3c (wronskianSub P (w1Sub 3)) = 0 := by
  by_contra hu3
  have hAB := rename_topAB_eq_zero_of_sweep4_collapse h n3Collapse5 0 2 (by decide) ![3, 4, 1]
    (by decide) (by decide) (by decide) (by decide)
    ![w1Init 4, w1Init 3, edgeY5 0 1 (by decide)] (by decide) (edgeY5 0 2 (by decide))
    pairCollapse01 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![w1Sub 3, w1Sub 3, w3Sub 0] (by decide) (w3Sub 0) (by decide) (n3_lowerA_ne_zero h) ?_
    (n3_lowerW_ne_zero h 2 _ (fun hk ↦ absurd hk (by decide))) (n3_upper0_degenerate h hy0)
  · rcases not_topABSub_both_zero_on_pair h (u₁ := w1Sub 0) (u₂ := w1Sub 1) (by decide) with
      hA | hB
    · exact hA hAB.1
    · exact hB hAB.2
  · intro j; fin_cases j
    · exact n3_lowerW_ne_zero h 3 _ (fun _ ↦ hu3)
    · exact n3_lowerW_ne_zero h 4 _ (fun _ ↦ hu3)
    · exact n3_lowerW_ne_zero h 1 _ (fun hk ↦ absurd hk (by decide))

theorem blk0_comp_n3c : blk0 ∘ n3c = blk0 := by funext v; revert v; decide

theorem rename_blk0_eq_zero_of_n3c {F : MvPolynomial NonTop4 K} (hF : rename n3c F = 0) :
    rename blk0 F = 0 := by
  rw [← blk0_comp_n3c, ← rename_rename, hF, map_zero]

/-- **`HypN3SharedNV` (kernel-checked).** For every `AllDegCandidate`, `y₀` is alive on
`N₃ = {w₀₁ = w₀₂}`. -/
theorem hypN3SharedNV [Infinite K] : HypN3SharedNV K := by
  intro P h hy0
  exact block3_not_dead_y0_u3 h (rename_blk0_eq_zero_of_n3c hy0)
    (rename_blk0_eq_zero_of_n3c (n3_dead_u3_of_dead_y0 h hy0))

/-! ## 3. `y₀` alive on `T₀`, and `HypTripleNVLow` -/

/-- `P ≡ 0` on `T₀` puts `P` in Regime `I₁` (`D ⊂ T₀`). -/
theorem inRegimeI1_of_tripleZero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hZ : TripleZero P) : InRegimeI1 P := by
  classical
  intro x hx
  set f : NonTop4 → K := fun v ↦ x v.1 with hfdef
  have hf : f ∘ tripleCollapse = f := by
    funext v
    simp only [comp_apply, hfdef, tripleCollapse]
    split_ifs with hv
    · rw [hx _ hv.1, hx _ (w1Sub_weight 1)]
    · rfl
  have hA : eval f (topASub P) = 0 := by
    rw [← hf, ← eval_rename, hZ.1, map_zero]
  have hB : eval f (topBSub P) = 0 := by
    rw [← hf, ← eval_rename, hZ.2, map_zero]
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

/-- `y₀` is alive on `T₀ = {u₁ = u₂ = u₃}` for every `AllDegCandidate`. -/
theorem tripleAlive_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename tripleCollapse (wronskianSub P (w3Sub 0)) ≠ 0 := fun hd ↦
  gapRegimeI1 P h (inRegimeI1_of_tripleZero h.multiAffine (hypTripleDeadY0Zero P h hd))

private def tripleCollapseLowRev'' (v : NonTop4) : NonTop4 :=
  revNonTop4 (tripleCollapse (revNonTop4 v))

private theorem tripleCollapse_comp_rev'' :
    tripleCollapse ∘ revNonTop4 = revNonTop4 ∘ tripleCollapseLowRev'' := by
  funext v; simp only [Function.comp_apply, tripleCollapseLowRev'', revNonTop4_involutive]

private theorem tripleCollapseLowRev_comp'' :
    tripleCollapseLowRev'' ∘ tripleCollapseLow = tripleCollapseLowRev'' := by
  funext v; revert v; decide

private theorem revNonTop4_w3Sub0'' : revNonTop4 (w3Sub 0) = lag3 3 := by decide

/-- **`HypTripleNVLow` (kernel-checked).** `y₃` is alive on `{u₀ = u₁ = u₂}`. -/
theorem hypTripleNVLow [Infinite K] : HypTripleNVLow K := by
  intro P h h0
  have hQ := tripleAlive_y0 (GlobalO1Branch2.allDegCandidate_revDirPoly h)
  rw [wronskianSub_revDirPoly, rename_rename, tripleCollapse_comp_rev'', ← rename_rename,
    revNonTop4_w3Sub0''] at hQ
  exact hQ (by rw [rename_eq_zero_of_comp_eq tripleCollapseLowRev_comp'' h0, map_zero])

/-- **`Wall(0)` (kernel-checked).** For every `AllDegCandidate`, `y₀` is alive on `Block3(0)`. -/
theorem rename_blk0_wronskian_y0_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename blk0 (wronskianSub P (w3Sub 0)) ≠ 0 :=
  rename_blk0_wronskian_zero_ne hypN3SharedNV hypTripleNVLow h

/-- **`HypBlock3WallZero` (kernel-checked).** -/
theorem hypBlock3WallZero [Infinite K] : HypBlock3WallZero K :=
  hypBlock3WallZero_of_hyps hypN3SharedNV hypTripleNVLow

end LeafWallZero

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
