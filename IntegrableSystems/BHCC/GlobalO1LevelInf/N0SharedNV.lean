module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.SweepCollapse4
public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3DeadPairs

/-!
# Theorem E of lane L8y: `y₀` is alive on `N₀ = {w₀₂ = w₀₃}` (`N0SharedNV`)

Dossier `docs/conjectures/o1-level-inf-l8y.md`, §2d. Placement `H`: `a₀₃ = a₀₄` (`hCollapse5`).
Lowers `1, 2` lie on `N₀`, lowers `0, 3, 4` are free, upper `0` lies on `{u₂ = u₃}`, uppers
`1, …, 4` are injective.

Suppose `y₀` is dead on `N₀`.

1. Upper `0` is degenerate on `H` (`false_of_compensation_self`): `V = {1,3,4}` is the slot `y₀` of
   lower `2` and the slot `w₂₃` of upper `1`, `W = {2,3,4}` is the slot `y₀` of lower `1`; both are
   dead, neither is in upper `0`, `W` is not in upper `1`, and both are alive slots of the free lower
   `0`. Upper `1` is dense (slots `y₀` of lower `0`, `y₁` of lower `2` on `N₀`, alive by
   `not_wronskianZeroOnPair_w02_w03`, and the free lowers `3, 4`).
2. Then `u₁` is dead on `N₀`: otherwise the four-lower sweep of upper `0` on `{u₂ = u₃}`
   (`rename_topAB_eq_zero_of_sweep4_collapse`; vertices `{2}`, `{1}` at the slots `u₁` of lowers `1, 2`,
   `{1,2,3}`, `{1,2,4}` at the slots `y₀` of the free lowers `4, 3`) makes `A` and `B` vanish on
   `{u₂ = u₃}`, which `not_topABSub_both_zero_on_pair` excludes.
3. `y₀` and `u₁` are then dead on `Block3(0) ⊂ N₀`, against `block3_not_dead_y0_u1` (Theorem D.2).

Result: `hypN0SharedNV : HypN0SharedNV K`.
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

section N0SharedNV

variable {K : Type*} [Field K]

/-- `Q₅` collapse `a₀₄ ↦ a₀₃` (placement `H`). -/
def hCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 4 (by decide) then w2Init 0 3 (by decide) else w

/-- The collapse `N₀ = {w₀₂ = w₀₃}` on `NonTop4`. -/
abbrev n0c : NonTop4 → NonTop4 := pairCollapse4 (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide))

theorem h_lower_fac : ∀ k : Fin 5, (k = 1 ∨ k = 2) → ∀ u : NonTop4,
    hCollapse5 (lowerInitSub k u) = collEmb hCollapse5 n0c k (n0c u) := by decide

theorem collEmb_h_injective : ∀ k : Fin 5, (k = 1 ∨ k = 2) →
    Injective (collEmb hCollapse5 n0c k) := by decide

theorem h_lower_injective : ∀ k : Fin 5, ¬ (k = 1 ∨ k = 2) →
    Injective (fun u : NonTop4 ↦ hCollapse5 (lowerInitSub k u)) := by decide

theorem h_upper1_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4} ↦
      hCollapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem n0c_topASub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename n0c (topASub P) ≠ 0 := fun h0 ↦
  not_wronskianZeroOnPair_w02_w03 h
    (rename_wronskianSub_eq_zero_of_topA h.multiAffine (by decide) h0)

theorem h_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) : rename hCollapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq h.multiAffine]
  by_cases hk : k = 1 ∨ k = 2
  · exact lower_rename_ne_zero_of_fac (h_lower_fac k hk) (collEmb_h_injective k hk)
      (n0c_topASub_ne_zero h)
  · exact lower_rename_ne_zero_of_inj (h_lower_injective k hk)
      (fun h0 ↦ n0c_topASub_ne_zero h (by rw [h0, map_zero]))

theorem h_lowerW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) (s : NonTop4) (hs : (k = 1 ∨ k = 2) → rename n0c (wronskianSub P s) ≠ 0) :
    rename (hCollapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 := by
  by_cases hk : k = 1 ∨ k = 2
  · exact lower_rename_ne_zero_of_fac (h_lower_fac k hk) (collEmb_h_injective k hk) (hs hk)
  · exact lower_rename_ne_zero_of_inj (h_lower_injective k hk)
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)

/-- Upper `1` under placement `H` has a nonzero cleared Wronskian at every slot. -/
theorem h_clearedUpperW1_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P hCollapse5 1 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h hCollapse5 1 u ![0, 2, 3, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 1 0 (by decide), edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
      edgeY5 1 4 (by decide)] h_upper1_inj (by decide) (by decide)
    ![w3Sub 0, w3Sub 1, w3Sub 1, w3Sub 1] (by decide) (fun _ ↦ h_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact h_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide))
  · exact h_lowerW_ne_zero h 2 _ (fun _ ↦ not_wronskianZeroOnPair_w02_w03 h)
  · exact h_lowerW_ne_zero h 3 _ (fun hk ↦ absurd hk (by decide))
  · exact h_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide))

theorem h_lowerIndep_of_dead [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (k : Fin 5) (hk : k = 1 ∨ k = 2) (e : InitialVertex 4) (v₀ : NonTop4)
    (hcv : ∀ y, n0c y = v₀ ↔ y = v₀) (hι : ∀ u, collEmb hCollapse5 n0c k u = e ↔ u = v₀)
    (hW : rename n0c (wronskianSub P v₀) = 0) (a : InitialData 4 K) (t : K) :
    eval (update a e t ∘ hCollapse5) (lowerB4 (polyFn P) k) *
        eval (a ∘ hCollapse5) (lowerA4 (polyFn P) k) =
      eval (a ∘ hCollapse5) (lowerB4 (polyFn P) k) *
        eval (update a e t ∘ hCollapse5) (lowerA4 (polyFn P) k) :=
  lowerIndep_of_dead hMA hCollapse5 k e (h_lower_fac k hk) v₀ hcv hι hW a t

/-- Step 1: if `y₀` is dead on `N₀`, upper `0` is degenerate under placement `H`. -/
theorem h_upper0_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hy0 : rename n0c (wronskianSub P (w3Sub 0)) = 0) :
    clearedCollapseUpper P hCollapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P hCollapse5 0 (topBSub P) = 0 := by
  have hMA := h.multiAffine
  by_contra hnd
  have hnd' : clearedCollapseUpper P hCollapse5 0 (topASub P) ≠ 0 ∨
      clearedCollapseUpper P hCollapse5 0 (topBSub P) ≠ 0 := by
    by_contra hc; push Not at hc; exact hnd hc
  refine false_of_compensation_self h hCollapse5 (m₀ := 0) (r₁ := 1) (by decide)
    (edgeY5 0 2 (by decide)) (edgeY5 0 1 (by decide)) (w2Sub 2 3 (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (w3Sub 0) (by decide) ?_ ?_
    (h_lowerA_ne_zero h) (h_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)))
    (h_clearedUpperW1_ne_zero h _) hnd'
  · intro k hk a t
    by_cases hk2 : k = 2
    · subst hk2
      exact h_lowerIndep_of_dead hMA 2 (by decide) _ (w3Sub 0) (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA hCollapse5 k _ (by revert k; decide) a t
  · intro k hk a t
    by_cases hk1 : k = 1
    · subst hk1
      exact h_lowerIndep_of_dead hMA 1 (by decide) _ (w3Sub 0) (by decide) (by decide) hy0 a t
    · exact lowerIndep_of_not_mem hMA hCollapse5 k _ (by revert k; decide) a t

/-- Step 2: if `y₀` is dead on `N₀`, so is `u₁`. -/
theorem n0_dead_u1_of_dead_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : rename n0c (wronskianSub P (w3Sub 0)) = 0) :
    rename n0c (wronskianSub P (w1Sub 1)) = 0 := by
  by_contra hu1
  have hAB := rename_topAB_eq_zero_of_sweep4_collapse h hCollapse5 0 3 (by decide) ![1, 2, 4]
    (by decide) (by decide) (by decide) (by decide)
    ![w1Init 2, w1Init 1, edgeY5 0 4 (by decide)] (by decide) (edgeY5 0 3 (by decide))
    pairCollapse23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![w1Sub 1, w1Sub 1, w3Sub 0] (by decide) (w3Sub 0) (by decide) (h_lowerA_ne_zero h) ?_
    (h_lowerW_ne_zero h 3 _ (fun hk ↦ absurd hk (by decide))) (h_upper0_degenerate h hy0)
  · rcases not_topABSub_both_zero_on_pair h (u₁ := w1Sub 2) (u₂ := w1Sub 3) (by decide) with
      hA | hB
    · exact hA hAB.1
    · exact hB hAB.2
  · intro j; fin_cases j
    · exact h_lowerW_ne_zero h 1 _ (fun _ ↦ hu1)
    · exact h_lowerW_ne_zero h 2 _ (fun _ ↦ hu1)
    · exact h_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide))

theorem blk0_comp_n0c : blk0 ∘ n0c = blk0 := by funext v; revert v; decide

theorem rename_blk0_eq_zero_of_n0c {F : MvPolynomial NonTop4 K} (hF : rename n0c F = 0) :
    rename blk0 F = 0 := by
  rw [← blk0_comp_n0c, ← rename_rename, hF, map_zero]

/-- **Theorem E (kernel-checked).** For every `AllDegCandidate`, `y₀` is alive on
`N₀ = {w₀₂ = w₀₃}`. -/
theorem hypN0SharedNV [Infinite K] : HypN0SharedNV K := by
  intro P h hy0
  exact block3_not_dead_y0_u1 h (rename_blk0_eq_zero_of_n0c hy0)
    (rename_blk0_eq_zero_of_n0c (n0_dead_u1_of_dead_y0 h hy0))

end N0SharedNV

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
