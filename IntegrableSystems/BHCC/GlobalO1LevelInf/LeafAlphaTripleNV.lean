module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3NonvanishCore
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfGaps

/-!
# Leaf `(α)` from Wronskian nonvanishing on a weight-1 triple locus (`LeafAlphaTripleNV`)

This module does **not** prove that Leaf `(α)` is empty. It proves that Leaf `(α)` is empty for
every `AllDegCandidate P` for which two Wronskians do not vanish on the weight-1 triple locus
`T₀ = {u₁ = u₂ = u₃}` (`u₀` free):

* `TripleNV P`: `W_{lagW3 0}(P)` and `W_{lagW3 1}(P)` restricted to `T₀` are nonzero.
* `leafAlpha_false_of_tripleNV`: `AllDegCandidate P`, `VanishFourS1Blocks P`, `w1DiagAlpha P ≠ 0`
  and `TripleNV P` give `False`.
* `HypTripleNV K` (every `AllDegCandidate` satisfies `TripleNV`) implies `GapLeafAlphaC1Const K`
  and `GapLeafAlphaC2 K` (`gapLeafAlphaC1Const_of_hypTripleNV`, `gapLeafAlphaC2_of_hypTripleNV`).

`HypTripleNV K` is open.

Proof (the pattern of `wronskian_zero_propagate_pair`, with another collapse). Place the full
weight-1 diagonal `D` on lower `0` of `Q₅` (`φ` identifies `e₂, e₃, e₄` with `e₁`). Each lower
`k ≥ 1` then lies on `T₀`. In Leaf `(α)` the top solve on `D` does not depend on the weight-3
coordinates (`w1Diag_eq_mul_omega6`, `exists_const_ratio_alpha_beta`). So the top of lower `0`
does not depend on `edgeY5 0 1`, and `wronskian_zero_at_collapseUpper_of_edgeY5` (`r₁ = 0`,
`r₂ = 1`) kills `W_{lagW3 0}` at upper `0`. Upper `1` is nondegenerate by
`exists_upper_AB_ne_zero_of_sweep3` (lowers `2, 3, 4`, slot `lagW3 1` on `T₀`). The diagonal sweep
`eval_zero_of_triangular_sweep` on upper `0` (lowers `1, …, 4`, slot `lagW3 0` on `T₀`) then
gives `wronskianSub P (lagW3 0) = 0`, which contradicts `wronskianSub_ne_zero`.
Informal check: round `docs/research/rounds/o1-leaf-alpha-triple-nv-20261129/`.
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

section LeafAlphaTripleNV

variable {K : Type*} [Field K]

/-! ## 1. The collapses -/

/-- Triple collapse `T₀ = {u₁ = u₂ = u₃}` on `NonTop4`: weight-1 vertices with bit `0` unset go to `{1}`. -/
def tripleCollapse (v : NonTop4) : NonTop4 :=
  if Cube.weight v.1 = 1 ∧ v.1 0 = false then w1Sub 1 else v

/-- Diagonal collapse `D = {u₀ = u₁ = u₂ = u₃}` on `NonTop4`: all weight-1 vertices go to `{0}`. -/
def diagCollapse (v : NonTop4) : NonTop4 :=
  if Cube.weight v.1 = 1 then w1Sub 0 else v

/-- The `Q₅` vertex `e₁`. -/
def e1Init : InitialVertex 4 := ⟨![false, true, false, false, false], by decide⟩

/-- `Q₅` collapse `e₂, e₃, e₄ ↦ e₁` (lower `0` lands on `D`, lowers `1, …, 4` on `T₀`). -/
def diagCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if Cube.weight w.1 = 1 ∧ w.1 0 = false ∧ w.1 1 = false then e1Init else w

/-- Embedding used to factor `diagCollapse5 ∘ lowerInitSub k` through `tripleCollapse`. -/
def tripleEmb (k : Fin 5) (u : NonTop4) : InitialVertex 4 :=
  if tripleCollapse u = u then diagCollapse5 (lowerInitSub k u) else lowerInitSub k u

/-- Embedding used to factor `diagCollapse5 ∘ lowerInitSub 0` through `diagCollapse`. -/
def diagEmb (u : NonTop4) : InitialVertex 4 :=
  if diagCollapse u = u then diagCollapse5 (lowerInitSub 0 u) else lowerInitSub 0 u

theorem diagCollapse5_lower0 :
    diagCollapse5 ∘ lowerInitSub 0 = diagEmb ∘ diagCollapse := by
  funext u; revert u; decide

theorem diagEmb_injective : Injective diagEmb := by decide

theorem diagCollapse5_lower_succ (i : Fin 4) :
    diagCollapse5 ∘ lowerInitSub (Fin.succ i) = tripleEmb (Fin.succ i) ∘ tripleCollapse := by
  funext u; revert i u; decide

theorem tripleEmb_injective (i : Fin 4) : Injective (tripleEmb (Fin.succ i)) := by
  revert i; decide


/-! ## 2. Generic collapse lemmas -/

theorem update_comp_of_iff {α β : Type*} [DecidableEq α] [DecidableEq β] {c : α → β} {v : α} {e : β}
    (hc : ∀ w, c w = e ↔ w = v) (f : β → K) (t : K) :
    update f e t ∘ c = update (f ∘ c) v t := by
  funext w; dsimp only [Function.comp_apply]
  by_cases hw : w = v
  · rw [hw, update_self, (hc v).mpr rfl, update_self]
  · rw [update_of_ne hw, update_of_ne (fun h ↦ hw ((hc w).mp h))]; rfl

private theorem degA_le {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (v : NonTop4) :
    (topASub P).degreeOf v ≤ 1 :=
  degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v

/-- If `topASub P` vanishes on a collapse `c` that fixes `v` (and sends nothing else to `v`), so does `W_v`. -/
theorem rename_wronskianSub_eq_zero_of_topA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {c : NonTop4 → NonTop4} {v : NonTop4} (hc : ∀ w, c w = v ↔ w = v)
    (hA0 : rename c (topASub P) = 0) : rename c (wronskianSub P v) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
  rw [eval_rename]
  have hA_at (t : K) : eval (update (f ∘ c) v t) (topASub P) = 0 := by
    rw [← update_comp_of_iff hc, ← eval_rename, hA0, map_zero]
  have h0 := hA_at 0
  have h1 := hA_at 1
  have hlin := eval_update_of_degreeOf_le_one (degA_le hMA v) (f ∘ c) 1
  rw [h0, h1, one_mul, add_zero] at hlin
  have hAs : eval (f ∘ c) (topASub P) = 0 := by rw [← eval_rename, hA0, map_zero]
  rw [wronskianSub, map_sub, map_mul, map_mul, hAs, ← hlin, zero_mul, zero_mul, sub_self]

theorem rename_comp_eq_rename_rename {σ τ ρ : Type*} {L : σ → τ} {ι : ρ → τ} {c : σ → ρ}
    (h : L = ι ∘ c) (F : MvPolynomial σ K) : rename L F = rename ι (rename c F) := by
  rw [rename_rename, h]

theorem rename_ne_zero_of_factor {σ τ ρ : Type*} {L : σ → τ} {ι : ρ → τ} {c : σ → ρ}
    (h : L = ι ∘ c) (hι : Injective ι) {F : MvPolynomial σ K} (hF : rename c F ≠ 0) :
    rename L F ≠ 0 := by
  rw [rename_comp_eq_rename_rename h]
  intro h0; exact hF (rename_injective ι hι (by rw [h0, map_zero]))

/-! ## 3. Leaf `(α)`: the top solve on `D` does not depend on `y₀` -/

/-- The weight-0 vertex of `NonTop4`. -/
def bot4Sub : NonTop4 := ⟨fun _ ↦ false, by decide⟩

theorem comp_diagCollapse_eq (g : NonTop4 → K) :
    g ∘ diagCollapse = w1DiagProfile (g bot4Sub) (g (w1Sub 0)) (fun i ↦ g (lagW2Sub i))
      (fun m ↦ g (w3Sub m)) := by
  have h0 : ∀ v : NonTop4, Cube.weight v.1 = 0 → v = bot4Sub := by decide
  have h1 : ∀ v : NonTop4, Cube.weight v.1 = 1 → diagCollapse v = w1Sub 0 := by decide
  have hn1 : ∀ v : NonTop4, Cube.weight v.1 ≠ 1 → diagCollapse v = v := by decide
  have h2 : ∀ v : NonTop4, Cube.weight v.1 = 2 → lagW2Sub (lagW2Idx v.1) = v := by decide
  have h3 : ∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 →
      w3Sub (lagW3Idx v.1) = v := by decide
  funext v
  dsimp only [Function.comp_apply, w1DiagProfile]
  split_ifs with ha hb hc
  · rw [hn1 v (by omega), h0 v ha]
  · rw [h1 v hb]
  · rw [hn1 v (by omega), h2 v hc]
  · rw [hn1 v hb, h3 v ha hb hc]

theorem w1DiagProfile_comp_diagCollapse (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
    w1DiagProfile x₀ x₁ w y ∘ diagCollapse = w1DiagProfile x₀ x₁ w y := by
  have h1 : ∀ v : NonTop4, Cube.weight v.1 = 1 → diagCollapse v = w1Sub 0 := by decide
  have hn1 : ∀ v : NonTop4, Cube.weight v.1 ≠ 1 → diagCollapse v = v := by decide
  have hw : Cube.weight (w1Sub 0).1 = 1 := by decide
  funext v
  dsimp only [Function.comp_apply]
  by_cases hv : Cube.weight v.1 = 1
  · rw [h1 v hv]; simp [w1DiagProfile, hv, hw]
  · rw [hn1 v hv]

/-- In Leaf `(α)`, `-B/A` on `D` does not depend on the weight-3 coordinate `lagW3 0`. -/
theorem leafAlpha_diag_indep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h4S1 : VanishFourS1Blocks P) (hα : w1DiagAlpha P ≠ 0)
    (g : NonTop4 → K) (t : K) :
    eval (update g (w3Sub 0) t ∘ diagCollapse) (topBSub P) * eval (g ∘ diagCollapse) (topASub P) =
      eval (g ∘ diagCollapse) (topBSub P) *
        eval (update g (w3Sub 0) t ∘ diagCollapse) (topASub P) := by
  obtain ⟨hS0, hS1, hS2, hS3⟩ := h4S1
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := degA_le h.multiAffine
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  have hfac (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
      eval (w1DiagProfile x₀ x₁ w y) (topASub P) =
        eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) * eval w omega6Poly ∧
      eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
        eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly := by
    constructor
    · rw [eval_w1DiagAlpha]
      exact w1Diag_eq_mul_omega6 hA1 x₀ x₁ y
        (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 y).1)
        (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 y).1)
        (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 y).1)
        (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 y).1) w
    · rw [eval_w1DiagBeta]
      exact w1Diag_eq_mul_omega6 hB1 x₀ x₁ y
        (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 y).2)
        (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 y).2)
        (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 y).2)
        (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 y).2) w
  have aux (x₀ x₁ : K) (w : Fin 6 → K) (y y' : Fin 4 → K) :
      eval (w1DiagProfile x₀ x₁ w y') (topBSub P) * eval (w1DiagProfile x₀ x₁ w y) (topASub P) =
        eval (w1DiagProfile x₀ x₁ w y) (topBSub P) *
          eval (w1DiagProfile x₀ x₁ w y') (topASub P) := by
    rw [(hfac x₀ x₁ w y).1, (hfac x₀ x₁ w y).2, (hfac x₀ x₁ w y').1, (hfac x₀ x₁ w y').2]
    by_cases hpt : ∃ y₀ : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0
    · obtain ⟨c, hc⟩ := exists_const_ratio_alpha_beta h ⟨hS0, hS1, hS2, hS3⟩ hα x₀ x₁ hpt
      rw [hc y, hc y']; ring
    · push Not at hpt
      rw [hpt y, hpt y']; ring
  have e0 : update g (w3Sub 0) t bot4Sub = g bot4Sub := update_of_ne (by decide) _ _
  have e1 : update g (w3Sub 0) t (w1Sub 0) = g (w1Sub 0) := update_of_ne (by decide) _ _
  have ew : (fun i ↦ update g (w3Sub 0) t (lagW2Sub i)) = fun i ↦ g (lagW2Sub i) :=
    funext fun i ↦ update_of_ne (show lagW2Sub i ≠ w3Sub 0 by revert i; decide) _ _
  rw [comp_diagCollapse_eq, comp_diagCollapse_eq, e0, e1, ew]
  exact aux _ _ _ _ _

/-! ## 4. Main theorem -/

/-- `W_{lagW3 0}(P)` and `W_{lagW3 1}(P)` do not vanish identically on `T₀ = {u₁ = u₂ = u₃}`. -/
def TripleNV (P : MvPolynomial (Vertex 4) K) : Prop :=
  rename tripleCollapse (wronskianSub P (w3Sub 0)) ≠ 0 ∧
    rename tripleCollapse (wronskianSub P (w3Sub 1)) ≠ 0

/-- **Open statement (triple locus).** Every `AllDegCandidate` satisfies `TripleNV`. -/
def HypTripleNV (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → TripleNV P

/-! ## 5. Placement facts on `Q₅` (finite checks) -/

/-- The three lowers `2, 3, 4` swept for upper `1`. -/
def k3T (i : Fin 3) : Fin 5 := Fin.succ (![1, 2, 3] i)

theorem one_ne_k3T (i : Fin 3) : (1 : Fin 5) ≠ k3T i := by revert i; decide

/-- Sweep variables for upper `1`: `edgeY5 1 k`, private to lowers `1` and `k`. -/
def v3T (i : Fin 3) : InitialVertex 4 := edgeY5 1 (k3T i) (one_ne_k3T i)

/-- Sweep variables for upper `0`: `edgeY5 0 k`, private to lowers `0` and `k`. -/
def v4T (i : Fin 4) : InitialVertex 4 := edgeY5 0 (Fin.succAbove 0 i) (Fin.succAbove_ne 0 i).symm

theorem k3T_injective : Injective k3T := by decide
theorem k3T_ne_one (i : Fin 3) : k3T i ≠ 1 := by revert i; decide
theorem k3T_ne_zero (i : Fin 3) : k3T i ≠ 0 := by revert i; decide
theorem v3T_injective : Injective v3T := by decide
theorem v4T_injective : Injective v4T := by decide

theorem diagCollapse5_upper0_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      diagCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩) := by
  decide

theorem diagCollapse5_upper1_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4} ↦
      diagCollapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1.1, u.2⟩) := by
  decide

theorem diagCollapse5_upper1_ne_v3T (i : Fin 3) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) :
    diagCollapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ v3T i := by
  revert i u hw; decide

theorem diagCollapse5_lower_ne_v3T (i j : Fin 3) (hij : i < j) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (k3T i) u) ≠ v3T j := by
  revert i j hij u; decide

theorem diagCollapse5_lower_eq_v3T_iff (i : Fin 3) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (k3T i) u) = v3T i ↔ u = w3Sub 1 := by
  revert i u; decide

theorem diagCollapse5_upper0_ne_v4T (i : Fin 4) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
    diagCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ v4T i := by
  revert i u hw; decide

theorem diagCollapse5_lower_ne_v4T (i j : Fin 4) (hij : i < j) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (Fin.succAbove 0 i) u) ≠ v4T j := by
  revert i j hij u; decide

theorem diagCollapse5_lower_eq_v4T_iff (i : Fin 4) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (Fin.succAbove 0 i) u) = v4T i ↔ u = w3Sub 0 := by
  revert i u; decide

theorem diagCollapse5_eq_edge_iff (w : InitialVertex 4) :
    diagCollapse5 w = edgeY5 0 1 (by decide) ↔ w = edgeY5 0 1 (by decide) := by
  revert w; decide

theorem diagEmb_eq_edge_iff (x : NonTop4) :
    diagEmb x = edgeY5 0 1 (by decide) ↔ x = w3Sub 0 := by
  revert x; decide

theorem tripleCollapse_eq_w3Sub0_iff (w : NonTop4) : tripleCollapse w = w3Sub 0 ↔ w = w3Sub 0 := by
  revert w; decide

theorem slot_dIdx_one_zero : (⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩ : NonTop4) = w3Sub 0 := by decide

/-! ## 6. Leaf `(α)` is empty under `TripleNV` -/

/-- **Leaf `(α)` from the triple locus.** An `AllDegCandidate P` with `VanishFourS1Blocks P`,
`w1DiagAlpha P ≠ 0` and `TripleNV P` does not exist. -/
theorem leafAlpha_false_of_tripleNV [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h4S1 : VanishFourS1Blocks P) (hα : w1DiagAlpha P ≠ 0)
    (hT : TripleNV P) : False := by
  letI := Classical.decEq (MvPolynomial (InitialVertex 4) K)
  have hr : (0 : Fin 5) ≠ 1 := by decide
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := degA_le h.multiAffine
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  -- `A` does not vanish on `D` (Leaf `(α)`) nor on `T₀` (`TripleNV`).
  have hAD : rename diagCollapse (topASub P) ≠ 0 := by
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
    have hxe : x = Sum.elim ![x (Sum.inl 0), x (Sum.inl 1)] (fun m ↦ x (Sum.inr m)) := by
      funext s; rcases s with i | m
      · fin_cases i <;> rfl
      · rfl
    rw [hxe, eval_w1DiagAlpha, ← w1DiagProfile_comp_diagCollapse, ← eval_rename] at hx
    intro h0; rw [h0, map_zero] at hx; exact hx rfl
  have hAT : rename tripleCollapse (topASub P) ≠ 0 := fun h0 ↦
    hT.1 (rename_wronskianSub_eq_zero_of_topA h.multiAffine tripleCollapse_eq_w3Sub0_iff h0)
  have hlowA (m : Fin 5) : rename diagCollapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename]
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨i, rfl⟩
    · exact rename_ne_zero_of_factor diagCollapse5_lower0 diagEmb_injective hAD
    · exact rename_ne_zero_of_factor (diagCollapse5_lower_succ i) (tripleEmb_injective i) hAT
  have hW0low (i : Fin 4) :
      rename (diagCollapse5 ∘ lowerInitSub (Fin.succAbove 0 i)) (wronskianSub P (w3Sub 0)) ≠ 0 := by
    rw [Fin.succAbove_zero]
    exact rename_ne_zero_of_factor (diagCollapse5_lower_succ i) (tripleEmb_injective i) hT.1
  have hW1low (i : Fin 3) :
      rename (diagCollapse5 ∘ lowerInitSub (k3T i)) (wronskianSub P (w3Sub 1)) ≠ 0 :=
    rename_ne_zero_of_factor (diagCollapse5_lower_succ _) (tripleEmb_injective _) hT.2
  -- Upper `1` is nondegenerate (sweep of lowers `2, 3, 4`, skipping lower `0`).
  have hAB_r2 : clearedCollapseUpper P diagCollapse5 1 (topASub P) ≠ 0 ∨
      clearedCollapseUpper P diagCollapse5 1 (topBSub P) ≠ 0 := by
    let ProdW : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename diagCollapse5 (lowerA4 (polyFn P) m)) *
      (∏ i : Fin 3, rename (diagCollapse5 ∘ lowerInitSub (k3T i)) (wronskianSub P (w3Sub 1)))
    have hProdW_ne : ProdW ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlowA m)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hW1low i)
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
    dsimp only [ProdW] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
    have ha₀_low (m : Fin 5) : eval (a₀ ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) m (Finset.mem_univ m)
      rwa [eval_rename] at hm
    have ha₀_W (i : Fin 3) : eval (a₀ ∘ diagCollapse5 ∘ lowerInitSub (k3T i))
        (wronskianSub P (w3Sub 1)) ≠ 0 := by
      have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
      rw [eval_rename] at hi; exact hi
    refine exists_upper_AB_ne_zero_of_sweep3 h diagCollapse5 1 0 hr k3T k3T_injective
      k3T_ne_one k3T_ne_zero v3T v3T_injective diagCollapse5_upper1_inj
      diagCollapse5_upper1_ne_v3T diagCollapse5_lower_ne_v3T a₀ ha₀_low (fun i ↦ ?_)
    exact exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (k3T i) (v3T i) (w3Sub 1)
      (diagCollapse5_lower_eq_v3T_iff i) a₀ (ha₀_W i)
  let G_r2 : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P diagCollapse5 1 (topASub P) ≠ 0 then
      clearedCollapseUpper P diagCollapse5 1 (topASub P)
    else clearedCollapseUpper P diagCollapse5 1 (topBSub P)
  have hGr2_ne : G_r2 ≠ 0 := by
    dsimp only [G_r2]; split_ifs with h1
    · exact h1
    · exact hAB_r2.resolve_left h1
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    G_r2 * rename (diagCollapse5 ∘ lowerInitSub (Fin.succAbove 0 0)) (wronskianSub P (w3Sub 0))
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hGr2_ne (hW0low 0)
  -- Diagonal sweep of upper `0` through `edgeY5 0 k`.
  let ProdW : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ m : Fin 5, rename diagCollapse5 (lowerA4 (polyFn P) m)) *
    (∏ i : Fin 4, rename (diagCollapse5 ∘ lowerInitSub (Fin.succAbove 0 i)) (wronskianSub P (w3Sub 0)))
  have hProdW_ne : ProdW ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlowA m))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hW0low i)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
  dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_prod, map_prod] at ha₀
  have ha₀_G : eval a₀ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1
  have ha₀_low (m : Fin 5) : eval (a₀ ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
    have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2) m
      (Finset.mem_univ m)
    rwa [eval_rename] at hm
  have ha₀_W (i : Fin 4) : eval (a₀ ∘ diagCollapse5 ∘ lowerInitSub (Fin.succAbove 0 i))
      (wronskianSub P (w3Sub 0)) ≠ 0 := by
    have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
    rw [eval_rename] at hi; exact hi
  -- The top of lower `0` (on `D`) does not depend on `edgeY5 0 1`.
  have hZ1_indep (a0 : InitialData 4 K) (val : K) :
      eval (update a0 (edgeY5 0 1 hr) val ∘ diagCollapse5) (lowerB4 (polyFn P) 0) *
        eval (a0 ∘ diagCollapse5) (lowerA4 (polyFn P) 0) =
      eval (a0 ∘ diagCollapse5) (lowerB4 (polyFn P) 0) *
        eval (update a0 (edgeY5 0 1 hr) val ∘ diagCollapse5) (lowerA4 (polyFn P) 0) := by
    rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
      eval_rename, eval_rename, eval_rename, eval_rename]
    have hb : (a0 ∘ diagCollapse5) ∘ lowerInitSub 0 = (a0 ∘ diagEmb) ∘ diagCollapse := by
      rw [Function.comp_assoc, diagCollapse5_lower0]; rfl
    have hu : (update a0 (edgeY5 0 1 hr) val ∘ diagCollapse5) ∘ lowerInitSub 0 =
        update (a0 ∘ diagEmb) (w3Sub 0) val ∘ diagCollapse := by
      rw [Function.comp_assoc, diagCollapse5_lower0, ← Function.comp_assoc,
        update_comp_of_iff diagEmb_eq_edge_iff]
    rw [hb, hu]
    exact leafAlpha_diag_indep h h4S1 hα _ val
  have hW_r10 : wronskianSub P ⟨lagW3 (dIdx 0 1), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep h.multiAffine diagCollapse5 0 (Equiv.refl (Fin 4)) v4T
      diagCollapse5_upper0_inj v4T_injective diagCollapse5_upper0_ne_v4T
      diagCollapse5_lower_ne_v4T Gopen a₀ ha₀_G ha₀_low (fun i ↦ ?_)
      (wronskianSub P ⟨lagW3 (dIdx 0 1), lagW3_ne_top4V _⟩) ?_
    · exact exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (Fin.succAbove 0 i) (v4T i)
        (w3Sub 0) (diagCollapse5_lower_eq_v4T_iff i) a₀ (ha₀_W i)
    · intro a0 ha0_G ha0_low
      dsimp only [Gopen] at ha0_G; rw [map_mul, eval_rename] at ha0_G
      have hGr2_a : eval a0 G_r2 ≠ 0 := (mul_ne_zero_iff.mp ha0_G).1
      have hWr2_a : eval (a0 ∘ diagCollapse5 ∘ lowerInitSub 1)
          (wronskianSub P ⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩) ≠ 0 := by
        rw [slot_dIdx_one_zero]; exact (mul_ne_zero_iff.mp ha0_G).2
      have hABr2_a : eval (collapseUpperProf P diagCollapse5 a0 1) (topASub P) ≠ 0 ∨
          eval (collapseUpperProf P diagCollapse5 a0 1) (topBSub P) ≠ 0 := by
        dsimp only [G_r2] at hGr2_a; split_ifs at hGr2_a with h1
        · rw [eval_clearedCollapseUpper diagCollapse5 1 _ hAdeg a0 ha0_low] at hGr2_a
          exact Or.inl (right_ne_zero_of_mul hGr2_a)
        · rw [eval_clearedCollapseUpper diagCollapse5 1 _ hBdeg a0 ha0_low] at hGr2_a
          exact Or.inr (right_ne_zero_of_mul hGr2_a)
      exact wronskian_zero_at_collapseUpper_of_edgeY5 h diagCollapse5 hr diagCollapse5_eq_edge_iff
        hZ1_indep a0 ha0_low hWr2_a hABr2_a
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_r10

/-! ## 7. The two Leaf `(α)` gaps -/

theorem w1DiagAlpha_ne_zero_of_leafAlpha0_ne_zero {P : MvPolynomial (Vertex 4) K} {y₀ : Fin 4 → K}
    (h : leafAlpha0 P y₀ ≠ 0) : w1DiagAlpha P ≠ 0 := by
  intro h0; apply h; rw [leafAlpha0, h0, map_zero]

/-- `HypTripleNV K` closes the case `(C1)` with `c` independent of `x₀`. -/
theorem gapLeafAlphaC1Const_of_hypTripleNV [Infinite K] (H : HypTripleNV K) :
    GapLeafAlphaC1Const K :=
  fun P _ h h4S1 _ _ hα _ _ ↦ leafAlpha_false_of_tripleNV h h4S1
    (w1DiagAlpha_ne_zero_of_leafAlpha0_ne_zero hα) (H P h)

/-- `HypTripleNV K` closes the case `(C2)`. -/
theorem gapLeafAlphaC2_of_hypTripleNV [Infinite K] (H : HypTripleNV K) :
    GapLeafAlphaC2 K :=
  fun P _ h h4S1 _ hα _ ↦ leafAlpha_false_of_tripleNV h h4S1
    (w1DiagAlpha_ne_zero_of_leafAlpha0_ne_zero hα) (H P h)

end LeafAlphaTripleNV

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
