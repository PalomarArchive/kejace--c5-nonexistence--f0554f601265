module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.CompensationEngine

/-!
# Theorem D.2 of lane L8y: two dead slots on `Block3(0)` (`Block3DeadPairs`)

Dossier `docs/conjectures/o1-level-inf-l8y.md`, §2c. Placement `G`: `a₀₁ = a₀₂ = a₀₃ = a₀₄`
(`gCollapse5`). Lowers `1, …, 4` lie on `Block3(0) = {w₀₁ = w₀₂ = w₀₃}`, lower `0` is free, and uppers
`1, …, 4` are injective with dense profiles: in upper `r` the tops of the lowers `k ∉ {0, r}` are swept
by the vertices `[5] ∖ {r, k}` at the slots `y_s`, `s ≠ 0`, of `Block3(0)` (alive by
`rename_blk0_wronskian_ne`), and the top of lower `0` by `[5] ∖ {0, r}`.

* `hypBlock3DeadY0B : HypBlock3DeadY0B K`: `y₀` and `b` are not both dead on `Block3(0)`
  (compensation with `V = {1,3,4}`, `W = ∅`, uppers `1, 2`).
* `block3_not_dead_y0_u1`: `y₀` and `u₁` are not both dead on `Block3(0)`
  (compensation with `V = {1,2,3}`, `W = {1}`, uppers `3, 4`).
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

section Block3DeadPairs

variable {K : Type*} [Field K]

/-- `Q₅` collapse `a₀₂, a₀₃, a₀₄ ↦ a₀₁` (placement `G`). -/
def gCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 2 (by decide) ∨ w = w2Init 0 3 (by decide) ∨ w = w2Init 0 4 (by decide) then
    w2Init 0 1 (by decide) else w

theorem g_lower_fac : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    gCollapse5 (lowerInitSub k u) = collEmb gCollapse5 blk0 k (blk0 u) := by decide

theorem collEmb_g_injective : ∀ k : Fin 5, k ≠ 0 → Injective (collEmb gCollapse5 blk0 k) := by
  decide

theorem g_lower0_injective : Injective (fun u : NonTop4 ↦ gCollapse5 (lowerInitSub 0 u)) := by
  decide

theorem g_upper_inj : ∀ r : Fin 5, r ≠ 0 →
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      gCollapse5 ⟨Fin.insertNth r true u.1.1, u.2⟩) := by decide

/-- `A ≢ 0` on `Block3(0)`: otherwise `y₁` would be dead there. -/
theorem blk0_topASub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename blk0 (topASub P) ≠ 0 := fun h0 ↦
  rename_blk0_wronskian_ne h 1 (by decide)
    (rename_wronskianSub_eq_zero_of_topA h.multiAffine (by decide) h0)

theorem g_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) : rename gCollapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq h.multiAffine]
  by_cases hk : k = 0
  · subst hk
    exact lower_rename_ne_zero_of_inj g_lower0_injective
      (fun h0 ↦ blk0_topASub_ne_zero h (by rw [h0, map_zero]))
  · exact lower_rename_ne_zero_of_fac (g_lower_fac k hk) (collEmb_g_injective k hk)
      (blk0_topASub_ne_zero h)

theorem g_lowerW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) (s : NonTop4) (hs : k ≠ 0 → rename blk0 (wronskianSub P s) ≠ 0) :
    rename (gCollapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 := by
  by_cases hk : k = 0
  · subst hk
    exact lower_rename_ne_zero_of_inj g_lower0_injective
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)
  · exact lower_rename_ne_zero_of_fac (g_lower_fac k hk) (collEmb_g_injective k hk) (hs hk)

theorem blk0_w3_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (s : Fin 4) (hs : s ≠ 0) : rename blk0 (wronskianSub P (w3Sub s)) ≠ 0 :=
  rename_blk0_wronskian_ne h s hs

/-- Upper `1` has a nonzero cleared Wronskian at every slot. -/
theorem g_clearedUpperW1_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P gCollapse5 1 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h gCollapse5 1 u ![0, 2, 3, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 1 0 (by decide), edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
      edgeY5 1 4 (by decide)] (g_upper_inj 1 (by decide)) (by decide) (by decide)
    ![w3Sub 0, w3Sub 1, w3Sub 1, w3Sub 1] (by decide) (fun _ ↦ g_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide))
  · exact g_lowerW_ne_zero h 2 _ (fun _ ↦ blk0_w3_ne h 1 (by decide))
  · exact g_lowerW_ne_zero h 3 _ (fun _ ↦ blk0_w3_ne h 1 (by decide))
  · exact g_lowerW_ne_zero h 4 _ (fun _ ↦ blk0_w3_ne h 1 (by decide))

/-- Upper `2` has a nonzero cleared Wronskian at every slot. -/
theorem g_clearedUpperW2_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P gCollapse5 2 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h gCollapse5 2 u ![0, 1, 3, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 2 0 (by decide), edgeY5 2 1 (by decide), edgeY5 2 3 (by decide),
      edgeY5 2 4 (by decide)] (g_upper_inj 2 (by decide)) (by decide) (by decide)
    ![w3Sub 1, w3Sub 1, w3Sub 2, w3Sub 2] (by decide) (fun _ ↦ g_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide))
  · exact g_lowerW_ne_zero h 1 _ (fun _ ↦ blk0_w3_ne h 1 (by decide))
  · exact g_lowerW_ne_zero h 3 _ (fun _ ↦ blk0_w3_ne h 2 (by decide))
  · exact g_lowerW_ne_zero h 4 _ (fun _ ↦ blk0_w3_ne h 2 (by decide))

/-- Upper `3` has a nonzero cleared Wronskian at every slot. -/
theorem g_clearedUpperW3_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P gCollapse5 3 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h gCollapse5 3 u ![0, 1, 2, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 3 0 (by decide), edgeY5 3 1 (by decide), edgeY5 3 2 (by decide),
      edgeY5 3 4 (by decide)] (g_upper_inj 3 (by decide)) (by decide) (by decide)
    ![w3Sub 2, w3Sub 2, w3Sub 2, w3Sub 3] (by decide) (fun _ ↦ g_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide))
  · exact g_lowerW_ne_zero h 1 _ (fun _ ↦ blk0_w3_ne h 2 (by decide))
  · exact g_lowerW_ne_zero h 2 _ (fun _ ↦ blk0_w3_ne h 2 (by decide))
  · exact g_lowerW_ne_zero h 4 _ (fun _ ↦ blk0_w3_ne h 3 (by decide))

/-- Upper `4` has a nonzero cleared Wronskian at every slot. -/
theorem g_clearedUpperW4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P gCollapse5 4 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h gCollapse5 4 u ![0, 1, 2, 3] (by decide) (by decide)
    (by decide)
    ![edgeY5 4 0 (by decide), edgeY5 4 1 (by decide), edgeY5 4 2 (by decide),
      edgeY5 4 3 (by decide)] (g_upper_inj 4 (by decide)) (by decide) (by decide)
    ![w3Sub 3, w3Sub 3, w3Sub 3, w3Sub 3] (by decide) (fun _ ↦ g_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide))
  · exact g_lowerW_ne_zero h 1 _ (fun _ ↦ blk0_w3_ne h 3 (by decide))
  · exact g_lowerW_ne_zero h 2 _ (fun _ ↦ blk0_w3_ne h 3 (by decide))
  · exact g_lowerW_ne_zero h 3 _ (fun _ ↦ blk0_w3_ne h 3 (by decide))

/-- A slot dead on `Block3(0)` does not move the top of a lower `k ≠ 0` under placement `G`. -/
theorem g_lowerIndep_of_dead [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (k : Fin 5) (hk : k ≠ 0) (e : InitialVertex 4) (v₀ : NonTop4)
    (hcv : ∀ y, blk0 y = v₀ ↔ y = v₀) (hι : ∀ u, collEmb gCollapse5 blk0 k u = e ↔ u = v₀)
    (hW : rename blk0 (wronskianSub P v₀) = 0) (a : InitialData 4 K) (t : K) :
    eval (update a e t ∘ gCollapse5) (lowerB4 (polyFn P) k) *
        eval (a ∘ gCollapse5) (lowerA4 (polyFn P) k) =
      eval (a ∘ gCollapse5) (lowerB4 (polyFn P) k) *
        eval (update a e t ∘ gCollapse5) (lowerA4 (polyFn P) k) :=
  lowerIndep_of_dead hMA gCollapse5 k e (g_lower_fac k hk) v₀ hcv hι hW a t

/-- **Theorem D.2 (`y₀, b`), kernel-checked.** On `Block3(0)` the slots `y₀` and `b` are not both
dead. -/
theorem hypBlock3DeadY0B [Infinite K] : HypBlock3DeadY0B K := by
  intro P h hy0 hb
  have hMA := h.multiAffine
  refine false_of_compensation h gCollapse5 (m₀ := 0) (r₁ := 1) (r₂ := 2) (by decide) (by decide)
    (edgeY5 0 2 (by decide)) emptyInit (w2Sub 2 3 (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) bSub (by decide) ?_ ?_
    (g_lowerA_ne_zero h) (g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)))
    (g_clearedUpperW1_ne_zero h _)
    (clearedAB_ne_zero_of_clearedUpperW (g_clearedUpperW2_ne_zero h bSub))
  · intro k hk a t
    by_cases hk2 : k = 2
    · subst hk2
      exact g_lowerIndep_of_dead hMA 2 (by decide) _ (w3Sub 0) (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA gCollapse5 k _
        (by revert k; decide) a t
  · intro k hk a t
    exact g_lowerIndep_of_dead hMA k hk _ bSub (by decide) (by revert k; decide) hb a t

/-- **Theorem D.2 (`y₀, u₁`), kernel-checked.** On `Block3(0)` the slots `y₀` and `u₁` are not
both dead. -/
theorem block3_not_dead_y0_u1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename blk0 (wronskianSub P (w3Sub 0)) = 0)
    (hu1 : rename blk0 (wronskianSub P (w1Sub 1)) = 0) : False := by
  have hMA := h.multiAffine
  refine false_of_compensation h gCollapse5 (m₀ := 0) (r₁ := 3) (r₂ := 4) (by decide) (by decide)
    (edgeY5 0 4 (by decide)) (w1Init 1) (w2Sub 1 2 (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (w1Sub 0) (by decide) ?_ ?_
    (g_lowerA_ne_zero h) (g_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)))
    (g_clearedUpperW3_ne_zero h _)
    (clearedAB_ne_zero_of_clearedUpperW (g_clearedUpperW4_ne_zero h bSub))
  · intro k hk a t
    by_cases hk4 : k = 4
    · subst hk4
      exact g_lowerIndep_of_dead hMA 4 (by decide) _ (w3Sub 0) (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA gCollapse5 k _
        (by revert k; decide) a t
  · intro k hk a t
    by_cases hk1 : k = 1
    · subst hk1
      exact lowerIndep_of_not_mem hMA gCollapse5 1 _ (by decide) a t
    · exact g_lowerIndep_of_dead hMA k hk _ (w1Sub 1) (by decide) (by revert k; decide) hu1 a t

end Block3DeadPairs

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
