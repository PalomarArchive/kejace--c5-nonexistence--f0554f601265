module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.VandermondeKill
public import IntegrableSystems.BHCC.GlobalO1LevelProp.PinCombinatorics

/-!
# Indeterminate Blowup Engine & 4 Master Pin-Combinatorics Exclusions (`IndetBlowup.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!
Connects `VandermondeKill` and the 4 pure-kernel UNSAT certificates in `PinCombinatorics`
to prove 4 unconditional all-degree (`d ≤ 16`) exclusions for any `AllDegCandidate P`:
1. `not_pinComb_K4`: `topA` has partner graph `K4` and `OmegaZeroOnPin P Finset.univ 0`.
2. `not_pinComb_K2K2`: `topA = f * (y_0 - y_1) * (y_2 - y_3)` (both pairs have `M = id`)
   and `OmegaZeroOnPin P Finset.univ 0`.
3. `not_pinComb_hC4_K3`: `{0, 1, 2}` is `K3` in `topA`, `∀ F, ¬ OmegaZeroOnPin P F 3`,
   and `OmegaZeroOnPin P Finset.univ 0`.
4. `not_pinComb_hC4_K2`: `0 ↔ 1` with `y_0 - y_1 ∣ topA`, `∀ F, ¬ OmegaZeroOnPin P F 3`,
   and `OmegaZeroOnPin P Finset.univ 0`.

Together with `TriangularBlowup.lean` (for order-1 `ExactTopProp`) and `permPoly σ P`,
these 4 theorems completely close Strata 1, 2, 5a, and 5b of `layerPoly P = 0`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1LevelProp.PinComb

section PinGeometry

/-! ## Section 1: `V10` Pinning Geometry & Exact Bridges to `PinComb` -/

/-- The 10 weight-1 and weight-2 vertices of the 4-cube: `Sum.inl j` is `lagW1 j`, `Sum.inr s` is `lagW2 s`. -/
abbrev V10 := Fin 4 ⊕ Fin 6

def v10Vertex : V10 → Vertex 4
  | .inl j => lagW1 j
  | .inr s => lagW2 s

lemma v10Vertex_injective : Function.Injective v10Vertex := by
  intro u v h; rcases u with a | a <;> rcases v with b | b <;> revert a b h <;> decide

/-- Weight-1 index inverse to `lagW1`. -/
def lagW1Idx (v : Vertex 4) : Fin 4 :=
  if v 0 then 0 else if v 1 then 1 else if v 2 then 2 else 3

lemma weight_lagW1_eq (j : Fin 4) : Cube.weight (lagW1 j) = 1 := by revert j; decide
lemma weight_lagW3_eq (m : Fin 4) : Cube.weight (lagW3 m) = 3 := by revert m; decide
lemma weight_top4V_eq : Cube.weight top4V = 4 := by decide
lemma weight_insertNth_false_lt (r : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight (Fin.insertNth r false v) < 4 := by revert r v hv; decide
lemma weight_insertNth_false_eq (r : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth r false v) = Cube.weight v := by revert r v; decide
lemma weight_wEdge5_eq (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    Cube.weight (wEdge5 k₁ k₂ hne).1 = 3 := by revert k₁ k₂ hne; decide
lemma slotOfFace_succAbove_self (k₀ : Fin 5) (m : Fin 4) :
    slotOfFace k₀ (k₀.succAbove m) = m := by revert k₀ m; decide
lemma tri3_distinct (d a b c : Fin 4) (h : tri3 d = (a, b, c)) :
    d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by revert d a b c h; decide

lemma weight_v10Vertex (u : V10) :
    Cube.weight (v10Vertex u) = match u with | .inl _ => 1 | .inr _ => 2 := by
  rcases u with j | j <;> revert j <;> decide

lemma v10Vertex_ne_top4V (u : V10) : v10Vertex u ≠ top4V := by
  rcases u with j | j <;> revert j <;> decide

lemma v10Vertex_ne_lagW3 (u : V10) (m : Fin 4) : v10Vertex u ≠ lagW3 m := by
  rcases u with j | j <;> revert j m <;> decide

/-- Inverse map from weight-1/weight-2 vertices of `Vertex 4` to `V10`. -/
def v10OfVertex (v : Vertex 4) : Option V10 :=
  if Cube.weight v = 1 then some (.inl (lagW1Idx v))
  else if Cube.weight v = 2 then some (.inr (lagW2Idx v))
  else none

lemma v10OfVertex_v10Vertex (u : V10) : v10OfVertex (v10Vertex u) = some u := by
  rcases u with j | j <;> revert j <;> decide

lemma v10OfVertex_lagW3 (m : Fin 4) : v10OfVertex (lagW3 m) = none := by revert m; decide
lemma v10OfVertex_top4V : v10OfVertex top4V = none := by decide
lemma v10OfVertex_bot4V : v10OfVertex (fun _ : Fin 4 ↦ false) = none := by decide
lemma eq_bot4V_of_weight_zero (v : Vertex 4) (h : Cube.weight v = 0) : v = fun _ ↦ false := by
  revert v h; decide
lemma v10OfVertex_eq_some_inl_of_weight_one (v : Vertex 4) (h : Cube.weight v = 1) :
    v10OfVertex v = some (.inl (lagW1Idx v)) := by simp [v10OfVertex, h]
lemma v10OfVertex_eq_some_inr_of_weight_two (v : Vertex 4) (h : Cube.weight v = 2) :
    v10OfVertex v = some (.inr (lagW2Idx v)) := by simp [v10OfVertex, h]
lemma v10OfVertex_eq_none_of_weight_three (v : Vertex 4) (h : Cube.weight v = 3) :
    v10OfVertex v = none := by simp [v10OfVertex, h]
lemma weight_bot4V_eq : Cube.weight (fun _ : Fin 4 ↦ false) = 0 := by decide
lemma succAbove_slotOfFace' {r a : Fin 5} (h : a ≠ r) : r.succAbove (slotOfFace r a) = a := by
  revert r a h; decide
lemma slotOfFace_succAbove' (r : Fin 5) (j : Fin 4) : slotOfFace r (r.succAbove j) = j := by
  revert r j; decide
lemma card_U4_w2_union_ge_three (s₁ s₂ : Fin 6) (h : s₁ ≠ s₂) :
    3 ≤ (({(w2Pair s₁).1, (w2Pair s₁).2} : Finset (Fin 4)) ∪ {(w2Pair s₂).1, (w2Pair s₂).2}).card := by
  revert s₁ s₂ h; decide

lemma v10Vertex_of_v10OfVertex {v : Vertex 4} {u : V10} (h : v10OfVertex v = some u) :
    v10Vertex u = v := by
  revert v u h; decide

/-- Pin all vertices in `F ⊆ V10` to `x₁` (for weight-1) or `x₂` (for weight-2), keeping other vertices at `a`. -/
def pinProfile {K : Type*} (F : Finset V10) (x₁ x₂ : K) (a : Vertex 4 → K) : Vertex 4 → K :=
  fun v ↦ match v10OfVertex v with
  | some (.inl j) => if (.inl j : V10) ∈ F then x₁ else a v
  | some (.inr s) => if (.inr s : V10) ∈ F then x₂ else a v
  | none => a v

lemma pinProfile_empty {K : Type*} (x₁ x₂ : K) (a : Vertex 4 → K) :
    pinProfile ∅ x₁ x₂ a = a := by
  funext v; unfold pinProfile; cases v10OfVertex v with
  | none => rfl
  | some u => cases u <;> simp

lemma pinProfile_v10 {K : Type*} (F : Finset V10) (x₁ x₂ : K) (a : Vertex 4 → K) (u : V10) :
    pinProfile F x₁ x₂ a (v10Vertex u) =
      if u ∈ F then (match u with | .inl _ => x₁ | .inr _ => x₂) else a (v10Vertex u) := by
  unfold pinProfile; rw [v10OfVertex_v10Vertex]; cases u <;> simp

lemma pinProfile_lagW3 {K : Type*} (F : Finset V10) (x₁ x₂ : K) (a : Vertex 4 → K) (m : Fin 4) :
    pinProfile F x₁ x₂ a (lagW3 m) = a (lagW3 m) := by
  unfold pinProfile; rw [v10OfVertex_lagW3]

lemma pinProfile_top4V {K : Type*} (F : Finset V10) (x₁ x₂ : K) (a : Vertex 4 → K) :
    pinProfile F x₁ x₂ a top4V = a top4V := by
  unfold pinProfile; rw [v10OfVertex_top4V]

lemma pinProfile_update_lagW3 {K : Type*} (F : Finset V10) (x₁ x₂ : K) (a : Vertex 4 → K)
    (m : Fin 4) (t : K) :
    pinProfile F x₁ x₂ (Function.update a (lagW3 m) t) =
      Function.update (pinProfile F x₁ x₂ a) (lagW3 m) t := by
  funext v; by_cases hv : v = lagW3 m
  · subst hv; rw [pinProfile_lagW3, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hv]; unfold pinProfile
    cases h : v10OfVertex v with
    | none => exact Function.update_of_ne hv _ _
    | some u =>
      cases u with
      | inl j => dsimp only; split_ifs <;> simp [Function.update_of_ne hv]
      | inr s => dsimp only; split_ifs <;> simp [Function.update_of_ne hv]

lemma pinProfile_univ {K : Type*} (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) :
    pinProfile Finset.univ x₁ x₂ (topProfile x₀ x₁ x₂ y z) = topProfile x₀ x₁ x₂ y z := by
  funext v; unfold pinProfile; cases h : v10OfVertex v with
  | none => rfl
  | some u =>
    have hv := (v10Vertex_of_v10OfVertex h).symm
    subst hv
    cases u with
    | inl j => simp [v10Vertex, topProfile, weight_lagW1_eq j]
    | inr s => simp [v10Vertex, topProfile, weight_lagW2 s]

lemma pinProfile_univ_eq_topProfile {K : Type*} (x₁ x₂ : K) (a : Vertex 4 → K) :
    pinProfile Finset.univ x₁ x₂ a =
      topProfile (a (fun _ ↦ false)) x₁ x₂ (fun m ↦ a (lagW3 m)) (a top4V) := by
  funext v
  by_cases h0 : Cube.weight v = 0
  · have hv0 : v = fun _ ↦ false := eq_bot4V_of_weight_zero v h0
    subst hv0; simp [pinProfile, topProfile, v10OfVertex_bot4V, weight_bot4V_eq]
  · by_cases h1 : Cube.weight v = 1
    · simp [pinProfile, topProfile, h1, v10OfVertex_eq_some_inl_of_weight_one v h1]
    · by_cases h2 : Cube.weight v = 2
      · simp [pinProfile, topProfile, h2, v10OfVertex_eq_some_inr_of_weight_two v h2]
      · by_cases h3 : Cube.weight v = 3
        · simp [pinProfile, topProfile, h3, v10OfVertex_eq_none_of_weight_three v h3, lagW3_lagW3Idx h3]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v = 4 := by omega
          have hv : v = top4V := (weight_eq_four_iff v).mp h4
          subst hv; simp [pinProfile_top4V, topProfile, weight_top4V_eq]

/-- Core predicate: `solveWronskian P (lagW3 m)` vanishes identically on the pin subspace `F`. -/
def OmegaZeroOnPin {K : Type*} [Field K] (P : MvPolynomial (Vertex 4) K)
    (F : Finset V10) (m : Fin 4) : Prop :=
  ∀ (x₁ x₂ : K) (a : Vertex 4 → K),
    eval (pinProfile F x₁ x₂ a) (solveWronskian P (lagW3 m)) = 0

lemma omegaZeroOnPin_mono {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K}
    {F₁ F₂ : Finset V10} (hsub : F₁ ⊆ F₂) {m : Fin 4}
    (h : OmegaZeroOnPin P F₁ m) : OmegaZeroOnPin P F₂ m := by
  intro x₁ x₂ a
  have heq : pinProfile F₂ x₁ x₂ a = pinProfile F₁ x₁ x₂ (pinProfile F₂ x₁ x₂ a) := by
    funext v; unfold pinProfile; cases hu : v10OfVertex v with
    | none => rfl
    | some u =>
      cases u with
      | inl j =>
        dsimp only
        by_cases h1 : (.inl j : V10) ∈ F₁
        · simp [h1, hsub h1]
        · simp [h1]
      | inr s =>
        dsimp only
        by_cases h1 : (.inr s : V10) ∈ F₁
        · simp [h1, hsub h1]
        · simp [h1]
  rw [heq]; exact h x₁ x₂ _

/-- `F` is pin-valid when it has neither exactly 1 weight-1 vertex nor exactly 1 weight-2 vertex. -/
def PinValid (F : Finset V10) : Prop :=
  (F.filter fun u ↦ u.isLeft).card ≠ 1 ∧ (F.filter fun u ↦ u.isRight).card ≠ 1

/-- Strip singleton weight-1 or weight-2 parts of `F` (which do not constrain `pinProfile`). -/
def stripSingletons (F : Finset V10) : Finset V10 :=
  let F1 := if (F.filter fun u ↦ u.isLeft).card = 1 then F.filter (fun u ↦ !u.isLeft) else F
  if (F1.filter fun u ↦ u.isRight).card = 1 then F1.filter (fun u ↦ !u.isRight) else F1

lemma stripSingletons_subset (F : Finset V10) : stripSingletons F ⊆ F := by
  unfold stripSingletons; dsimp only
  split_ifs <;> intro x hx
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · exact (Finset.mem_filter.mp hx).1
  · exact (Finset.mem_filter.mp hx).1
  · exact hx

lemma pinValid_stripSingletons (F : Finset V10) : PinValid (stripSingletons F) := by
  unfold PinValid stripSingletons; dsimp only
  split_ifs with h1 h2
  · refine ⟨?_, ?_⟩
    · have : ((F.filter fun u ↦ !u.isLeft).filter fun u ↦ !u.isRight).filter (fun u ↦ u.isLeft) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨⟨⟨_, hnl⟩, _⟩, hl⟩; simp [hl] at hnl
      rw [this]; simp
    · have : ((F.filter fun u ↦ !u.isLeft).filter fun u ↦ !u.isRight).filter (fun u ↦ u.isRight) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨⟨_, hnr⟩, hr⟩; simp [hr] at hnr
      rw [this]; simp
  · refine ⟨?_, h2⟩
    have : (F.filter fun u ↦ !u.isLeft).filter (fun u ↦ u.isLeft) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨⟨_, hnl⟩, hl⟩; simp [hl] at hnl
    rw [this]; simp
  · refine ⟨?_, ?_⟩
    · have heq : (F.filter fun u ↦ !u.isRight).filter (fun u ↦ u.isLeft) = F.filter (fun u ↦ u.isLeft) := by
        ext u; cases u <;> simp
      rw [heq]; exact h1
    · have : (F.filter fun u ↦ !u.isRight).filter (fun u ↦ u.isRight) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨⟨_, hnr⟩, hr⟩; simp [hr] at hnr
      rw [this]; simp
  · exact ⟨h1, ‹_›⟩

lemma omegaZeroOnPin_stripSingletons {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K}
    {F : Finset V10} {m : Fin 4} (h : OmegaZeroOnPin P F m) :
    OmegaZeroOnPin P (stripSingletons F) m := by
  intro x₁ x₂ a
  let w1S := F.filter fun u ↦ u.isLeft
  let w2S := F.filter fun u ↦ u.isRight
  let y₁ : K := if hc : w1S.card = 1 then
      a (v10Vertex (Classical.choose (Finset.card_eq_one.mp hc)))
    else x₁
  let y₂ : K := if hc : w2S.card = 1 then
      a (v10Vertex (Classical.choose (Finset.card_eq_one.mp hc)))
    else x₂
  have heq : pinProfile (stripSingletons F) x₁ x₂ a = pinProfile F y₁ y₂ a := by
    funext v; unfold pinProfile stripSingletons
    cases hv : v10OfVertex v with
    | none => rfl
    | some u =>
      have hvv := (v10Vertex_of_v10OfVertex hv).symm
      cases u with
      | inl j =>
        dsimp only
        by_cases hc1 : w1S.card = 1
        · set c1 := Classical.choose (Finset.card_eq_one.mp hc1)
          have hu1 : w1S = {c1} := Classical.choose_spec (Finset.card_eq_one.mp hc1)
          have hmem_iff : (.inl j : V10) ∈ F ↔ (.inl j : V10) = c1 := by
            have h1 : (.inl j : V10) ∈ w1S ↔ (.inl j : V10) ∈ F := by simp [w1S]
            rw [← h1, hu1, Finset.mem_singleton]
          have hnot2 : (.inl j : V10) ∉ (let F1 := if (F.filter fun u ↦ u.isLeft).card = 1 then F.filter (fun u ↦ !u.isLeft) else F
              if (F1.filter fun u ↦ u.isRight).card = 1 then F1.filter (fun u ↦ !u.isRight) else F1) := by
            intro hm; dsimp only at hm
            have hc1' : (F.filter fun u ↦ u.isLeft).card = 1 := hc1
            rw [ite_eq_left hc1'] at hm
            split_ifs at hm
            · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2; simp at this
            · have := (Finset.mem_filter.mp hm).2; simp at this
          rw [ite_eq_right hnot2]
          by_cases hF : (.inl j : V10) ∈ F
          · rw [ite_eq_left hF]; simp only [y₁, hc1, ↓reduceDIte]
            change a v = a (v10Vertex c1); rw [← hmem_iff.mp hF, ← hvv]
          · rw [ite_eq_right hF]
        · have hy1 : y₁ = x₁ := by simp [y₁, hc1]
          rw [hy1]
          have hiff : (.inl j : V10) ∈ (let F1 := if (F.filter fun u ↦ u.isLeft).card = 1 then F.filter (fun u ↦ !u.isLeft) else F
              if (F1.filter fun u ↦ u.isRight).card = 1 then F1.filter (fun u ↦ !u.isRight) else F1) ↔ (.inl j : V10) ∈ F := by
            dsimp only; rw [ite_eq_right hc1]; split_ifs <;> simp
          by_cases hF : (.inl j : V10) ∈ F
          · rw [ite_eq_left (hiff.mpr hF), ite_eq_left hF]
          · rw [ite_eq_right (fun hm ↦ hF (hiff.mp hm)), ite_eq_right hF]
      | inr s =>
        dsimp only
        have hF1_w2 : (if (F.filter fun u ↦ u.isLeft).card = 1 then F.filter (fun u ↦ !u.isLeft) else F).filter
            (fun u ↦ u.isRight) = w2S := by
          split_ifs <;> (ext u; cases u <;> simp [w2S])
        by_cases hc2 : w2S.card = 1
        · set c2 := Classical.choose (Finset.card_eq_one.mp hc2)
          have hu2 : w2S = {c2} := Classical.choose_spec (Finset.card_eq_one.mp hc2)
          have hmem_iff : (.inr s : V10) ∈ F ↔ (.inr s : V10) = c2 := by
            have h2 : (.inr s : V10) ∈ w2S ↔ (.inr s : V10) ∈ F := by simp [w2S]
            rw [← h2, hu2, Finset.mem_singleton]
          have hnot2 : (.inr s : V10) ∉ (let F1 := if (F.filter fun u ↦ u.isLeft).card = 1 then F.filter (fun u ↦ !u.isLeft) else F
              if (F1.filter fun u ↦ u.isRight).card = 1 then F1.filter (fun u ↦ !u.isRight) else F1) := by
            dsimp only; rw [hF1_w2, ite_eq_left hc2]; simp
          rw [ite_eq_right hnot2]
          by_cases hF : (.inr s : V10) ∈ F
          · rw [ite_eq_left hF]; simp only [y₂, hc2, ↓reduceDIte]
            change a v = a (v10Vertex c2); rw [← hmem_iff.mp hF, ← hvv]
          · rw [ite_eq_right hF]
        · have hy2 : y₂ = x₂ := by simp [y₂, hc2]
          rw [hy2]
          have hiff : (.inr s : V10) ∈ (let F1 := if (F.filter fun u ↦ u.isLeft).card = 1 then F.filter (fun u ↦ !u.isLeft) else F
              if (F1.filter fun u ↦ u.isRight).card = 1 then F1.filter (fun u ↦ !u.isRight) else F1) ↔ (.inr s : V10) ∈ F := by
            dsimp only; rw [hF1_w2, ite_eq_right hc2]; split_ifs <;> simp
          by_cases hF : (.inr s : V10) ∈ F
          · rw [ite_eq_left (hiff.mpr hF), ite_eq_left hF]
          · rw [ite_eq_right (fun hm ↦ hF (hiff.mp hm)), ite_eq_right hF]
  rw [heq]; exact h y₁ y₂ a

lemma not_omegaZeroOnPin_empty {K : Type*} [Field K] [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hIrr : Irreducible P) (hFS : FullSupport P)
    (hMA : IsMultiAffine P) (m : Fin 4) : ¬ OmegaZeroOnPin P ∅ m := by
  intro h
  apply solveWronskian_ne_zero hIrr hFS hMA (lagW3_ne_top4V m)
  apply mv_eq_zero_of_eval_eq_zero; intro a
  have h0 := h 0 0 a
  rwa [pinProfile_empty] at h0

/-- The 4-cube vertices touched by `F ⊆ V10`. -/
def U4OfV10 : V10 → Finset (Fin 4)
  | .inl j => {j}
  | .inr s => let (a, b) := w2Pair s; {a, b}

def U4OfPin (F : Finset V10) : Finset (Fin 4) := F.biUnion U4OfV10

/-- The size-2 `Finset V10` corresponding to `p : Fin 21`. -/
def pair21Set (p : Fin 21) : Finset V10 :=
  match pair21 p with
  | .inl (a, b) => {.inl a, .inl b}
  | .inr (s1, s2) => {.inr s1, .inr s2}

/-- The boolean predicate `ZOf P : Fin 21 → Fin 4 → Prop` fed into `PinComb.AuditBHyp`. -/
def ZOf {K : Type*} [Field K] (P : MvPolynomial (Vertex 4) K) (p : Fin 21) (m : Fin 4) : Prop :=
  OmegaZeroOnPin P (pair21Set p) m

/-- `ExactYOf P p m mp`: on `pin(pair21Set p)`, `y_m = y_{mp}` makes BOTH `A` and `B` vanish!
Equivalently, `P|_{y_m = y_{mp}}` vanishes identically on `pin(pair21Set p)`. -/
def ExactYOf {K : Type*} [Field K] (P : MvPolynomial (Vertex 4) K)
    (p : Fin 21) (m mp : Fin 4) : Prop :=
  ∀ (x₁ x₂ : K) (a : Vertex 4 → K),
    a (lagW3 m) = a (lagW3 mp) → eval (pinProfile (pair21Set p) x₁ x₂ a) P = 0

lemma omegaZeroOnPin_pair21_iff_eq {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K}
    {u v : V10} (huv : u ≠ v) (hside : u.isLeft = v.isLeft) (m : Fin 4) :
    OmegaZeroOnPin P {u, v} m ↔
      ∀ a : Vertex 4 → K, a (v10Vertex u) = a (v10Vertex v) →
        eval a (solveWronskian P (lagW3 m)) = 0 := by
  constructor
  · intro h a heq
    cases u with
    | inl a1 =>
      cases v with
      | inl b1 =>
        have h0 := h (a (lagW1 a1)) 0 a
        have hp : pinProfile ({.inl a1, .inl b1} : Finset V10) (a (lagW1 a1)) 0 a = a := by
          funext w; unfold pinProfile; cases hw : v10OfVertex w with
          | none => rfl
          | some t =>
            have hww := v10Vertex_of_v10OfVertex hw
            cases t with
            | inl j =>
              dsimp only
              by_cases hm : (.inl j : V10) ∈ ({.inl a1, .inl b1} : Finset V10)
              · rw [ite_eq_left hm]; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at hm
                rcases hm with rfl | rfl
                · rw [← hww]; rfl
                · rw [← hww]; exact heq
              · rw [ite_eq_right hm]
            | inr s => simp
        rwa [hp] at h0
      | inr _ => simp at hside
    | inr s1 =>
      cases v with
      | inl _ => simp at hside
      | inr s2 =>
        have h0 := h 0 (a (lagW2 s1)) a
        have hp : pinProfile ({.inr s1, .inr s2} : Finset V10) 0 (a (lagW2 s1)) a = a := by
          funext w; unfold pinProfile; cases hw : v10OfVertex w with
          | none => rfl
          | some t =>
            have hww := v10Vertex_of_v10OfVertex hw
            cases t with
            | inl j => simp
            | inr s =>
              dsimp only
              by_cases hm : (.inr s : V10) ∈ ({.inr s1, .inr s2} : Finset V10)
              · rw [ite_eq_left hm]; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hm
                rcases hm with rfl | rfl
                · rw [← hww]; rfl
                · rw [← hww]; exact heq
              · rw [ite_eq_right hm]
        rwa [hp] at h0
  · intro h x₁ x₂ a
    apply h
    rw [pinProfile_v10, pinProfile_v10, ite_eq_left (by simp), ite_eq_left (by simp)]
    cases u <;> cases v <;> simp at hside ⊢

lemma pair21Set_w1PairIdx {a b : Fin 4} (hab : a ≠ b) :
    pair21Set (w1PairIdx a b) = {.inl a, .inl b} := by
  revert a b hab; decide

lemma pair21Set_w2PairIdx {s1 s2 : Fin 6} (h : s1 ≠ s2) :
    pair21Set (w2PairIdx s1 s2) = {.inr s1, .inr s2} := by
  revert s1 s2 h; decide

lemma ZOf_w1PairIdx_iff {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K}
    {a b : Fin 4} (hab : a ≠ b) (m : Fin 4) :
    ZOf P (w1PairIdx a b) m ↔
      ∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 b) → eval f (solveWronskian P (lagW3 m)) = 0 := by
  unfold ZOf
  rw [pair21Set_w1PairIdx hab]
  exact omegaZeroOnPin_pair21_iff_eq (u := .inl a) (v := .inl b) (by simp [hab]) rfl m

lemma exists_pair21_of_subset_U4_card_two {F : Finset V10} (hval : PinValid F)
    (hne : F.Nonempty) (hcard : (U4OfPin F).card ≤ 2) :
    ∃ p : Fin 21, pair21Set p = F := by
  -- Any valid nonempty `F` with `|U4OfPin F| ≤ 2` must be a `w1`-pair `{.inl a, .inl b}`!
  have hno_w2 : ∀ s : Fin 6, (.inr s : V10) ∉ F := by
    intro s hs
    have h2 : (F.filter fun u ↦ u.isRight).card ≥ 2 := by
      have hpos : 0 < (F.filter fun u ↦ u.isRight).card :=
        Finset.card_pos.mpr ⟨.inr s, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
      have hne1 := hval.2
      omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.filter fun u ↦ u.isRight).card)
    rcases u₁ with _ | s₁
    · simp at hu₁
    rcases u₂ with _ | s₂
    · simp at hu₂
    have hs12 : s₁ ≠ s₂ := fun h ↦ hne12 (by rw [h])
    have hsub : U4OfV10 (.inr s₁) ∪ U4OfV10 (.inr s₂) ⊆ U4OfPin F := by
      intro x hx; rw [Finset.mem_union] at hx
      rcases hx with h1 | h2
      · exact Finset.mem_biUnion.mpr ⟨.inr s₁, (Finset.mem_filter.mp hu₁).1, h1⟩
      · exact Finset.mem_biUnion.mpr ⟨.inr s₂, (Finset.mem_filter.mp hu₂).1, h2⟩
    have hge3 : 3 ≤ (U4OfV10 (.inr s₁) ∪ U4OfV10 (.inr s₂)).card := by
      have h1 (s : Fin 6) : U4OfV10 (.inr s) = {(w2Pair s).1, (w2Pair s).2} := by revert s; decide
      rw [h1 s₁, h1 s₂]; exact card_U4_w2_union_ge_three s₁ s₂ hs12
    have hle := Finset.card_le_card hsub
    omega
  have hall_w1 : ∀ u ∈ F, u.isLeft := fun u hu ↦ by
    cases u with
    | inl _ => rfl
    | inr s => exact absurd hu (hno_w2 s)
  have hfilt : F.filter (fun u ↦ u.isLeft) = F := Finset.filter_true_of_mem hall_w1
  have hcard_ge2 : 2 ≤ F.card := by
    have h1 := Finset.card_pos.mpr hne
    have h2 := hval.1; rw [hfilt] at h2; omega
  have hcard_le2 : F.card ≤ 2 := by
    have hinj : F.card ≤ (U4OfPin F).card := by
      calc F.card = (F.image fun u ↦ match u with | .inl j => j | .inr _ => 0).card := by
            symm; apply Finset.card_image_of_injOn
            intro u hu v hv heq
            rcases u with a | s
            · rcases v with b | t
              · simp at heq; rw [heq]
              · exact absurd hv (hno_w2 t)
            · exact absurd hu (hno_w2 s)
        _ ≤ (U4OfPin F).card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
            rcases u with a | s
            · exact Finset.mem_biUnion.mpr ⟨.inl a, hu, by simp [U4OfV10]⟩
            · exact absurd hu (hno_w2 s)
    omega
  have hc2 : F.card = 2 := by omega
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
  rcases u with a | s
  · rcases v with b | t
    · have hab : a ≠ b := fun h ↦ huv (by rw [h])
      exact ⟨w1PairIdx a b, pair21Set_w1PairIdx hab⟩
    · exact absurd (by simp : (.inr t : V10) ∈ ({.inl a, .inr t} : Finset V10)) (hno_w2 t)
  · exact absurd (by simp : (.inr s : V10) ∈ ({.inr s, v} : Finset V10)) (hno_w2 s)

/-- Embed `u : V10` on lower face `k₀ : Fin 5` into `Cube.InitialVertex 4`! -/
def embedV10On5 (k₀ : Fin 5) (u : V10) : Cube.InitialVertex 4 :=
  ⟨Fin.insertNth k₀ false (v10Vertex u), by
    cases u with
    | inl j => revert k₀ j; decide
    | inr s => revert k₀ s; decide⟩

lemma weight_embedV10On5 (k₀ : Fin 5) (u : V10) :
    Cube.weight (embedV10On5 k₀ u).1 = match u with | .inl _ => 1 | .inr _ => 2 := by
  cases u with
  | inl j => revert k₀ j; decide
  | inr s => revert k₀ s; decide

/-- 5-cube vertices in `Fin 5` touched by `F` embedded on lower face `k₀`. -/
def U5OfPin (F : Finset V10) (k₀ : Fin 5) : Finset (Fin 5) :=
  (U4OfPin F).image (k₀.succAbove)

/-- Pin the 5-cube initial data `a` along `embedV10On5 k₀ F` to `x₁` (w1) / `x₂` (w2). -/
def pin5 {K : Type*} (k₀ : Fin 5) (F : Finset V10) (x₁ x₂ : K) (a : Cube.InitialData 4 K) :
    Cube.InitialData 4 K :=
  fun w ↦
    if ∃ u ∈ F, embedV10On5 k₀ u = w then
      if Cube.weight w.1 = 1 then x₁ else x₂
    else a w

/-- Project `F` from lower face `k₀` to lower face `r : Fin 5`. -/
def faceF (F : Finset V10) (k₀ r : Fin 5) : Finset V10 :=
  Finset.univ.filter fun u' ↦ ∃ u ∈ F, embedV10On5 r u' = embedV10On5 k₀ u

/-- Project weight-2 elements of `F` from lower face `k₀` to weight-1 elements of upper face `i : Fin 5`. -/
def upperF (F : Finset V10) (k₀ i : Fin 5) : Finset V10 :=
  Finset.univ.filter fun u' ↦
    u'.isLeft ∧ ∃ u ∈ F, (embedV10On5 k₀ u).1 = Fin.insertNth i true (v10Vertex u')

lemma pin5_lower4 {K : Type*} [Field K] (k₀ r : Fin 5) (F : Finset V10) (x₁ x₂ : K)
    (a : Cube.InitialData 4 K) :
    lower4 (pin5 k₀ F x₁ x₂ a) r = pinProfile (faceF F k₀ r) x₁ x₂ (lower4 a r) := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [lower4, ext0, weight_insertNth_false_top, pinProfile_top4V]
  · have hlt : Cube.weight (Fin.insertNth r false v) < 4 := weight_insertNth_false_lt r v hv
    have hl : lower4 (pin5 k₀ F x₁ x₂ a) r v = pin5 k₀ F x₁ x₂ a ⟨Fin.insertNth r false v, hlt⟩ := by
      simp [lower4, ext0, hlt]
    have hl2 : lower4 a r v = a ⟨Fin.insertNth r false v, hlt⟩ := by simp [lower4, ext0, hlt]
    rw [hl, pinProfile]
    cases hu' : v10OfVertex v with
    | none =>
      rw [hl2]; unfold pin5
      have hno : ¬ ∃ u ∈ F, embedV10On5 k₀ u = ⟨Fin.insertNth r false v, hlt⟩ := by
        rintro ⟨u, _, heq⟩
        have hvw : Cube.weight (Fin.insertNth r false v) = Cube.weight (embedV10On5 k₀ u).1 :=
          congrArg (fun w : Cube.InitialVertex 4 ↦ Cube.weight w.1) heq.symm
        rw [weight_insertNth_false_eq, weight_embedV10On5] at hvw
        cases u with
        | inl _ => simp [v10OfVertex, hvw] at hu'
        | inr _ => simp [v10OfVertex, hvw] at hu'
      rw [ite_eq_right hno]
    | some u' =>
      have hvv : v10Vertex u' = v := v10Vertex_of_v10OfVertex hu'
      have hemb : (⟨Fin.insertNth r false v, hlt⟩ : Cube.InitialVertex 4) = embedV10On5 r u' := by
        apply Subtype.ext; simp [embedV10On5, hvv]
      rw [hemb, hl2, hemb]; unfold pin5
      have hiff : (∃ u ∈ F, embedV10On5 k₀ u = embedV10On5 r u') ↔ u' ∈ faceF F k₀ r := by
        simp only [faceF, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩⟩
      cases u' with
      | inl j =>
        dsimp only
        by_cases hm : (.inl j : V10) ∈ faceF F k₀ r
        · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, weight_embedV10On5]; simp
        · rw [ite_eq_right (fun h ↦ hm (hiff.mp h)), ite_eq_right hm]
      | inr s =>
        dsimp only
        by_cases hm : (.inr s : V10) ∈ faceF F k₀ r
        · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, weight_embedV10On5]; simp
        · rw [ite_eq_right (fun h ↦ hm (hiff.mp h)), ite_eq_right hm]

lemma pin5_update_wEdge5 {K : Type*} {k₀ k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂)
    (F : Finset V10) (x₁ x₂ : K) (a : Cube.InitialData 4 K) (t : K) :
    pin5 k₀ F x₁ x₂ (Function.update a (wEdge5 k₁ k₂ hne) t) =
      Function.update (pin5 k₀ F x₁ x₂ a) (wEdge5 k₁ k₂ hne) t := by
  funext w; by_cases hw : w = wEdge5 k₁ k₂ hne
  · subst hw; rw [Function.update_self]; unfold pin5
    have hno : ¬ ∃ u ∈ F, embedV10On5 k₀ u = wEdge5 k₁ k₂ hne := by
      rintro ⟨u, _, heq⟩
      have h1 := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) heq
      rw [weight_embedV10On5, weight_wEdge5_eq] at h1
      cases u <;> simp at h1
    rw [ite_eq_right hno, Function.update_self]
  · rw [Function.update_of_ne hw]; unfold pin5
    split_ifs <;> simp [Function.update_of_ne hw]

lemma faceF_self (F : Finset V10) (k₀ : Fin 5) : faceF F k₀ k₀ = F := by
  ext u'; simp only [faceF, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, heq⟩
    have h1 : u' = u := by
      have hv : v10Vertex u' = v10Vertex u := by
        have h2 := congrArg Subtype.val heq
        funext i; have h3 := congrFun h2 (k₀.succAbove i); simpa [embedV10On5] using h3
      exact v10Vertex_injective hv
    rwa [h1]
  · intro hu; exact ⟨u', hu, rfl⟩

lemma embedV10On5_proj_inl (k₀ r : Fin 5) (j : Fin 4) (hj : r ≠ k₀.succAbove j) :
    embedV10On5 r (.inl (slotOfFace r (k₀.succAbove j))) = embedV10On5 k₀ (.inl j) := by
  revert k₀ r j hj; decide

lemma embedV10On5_proj_inr (k₀ r : Fin 5) (s : Fin 6) (a b : Fin 4)
    (hs : w2Pair s = (a, b)) (ha : r ≠ k₀.succAbove a) (hb : r ≠ k₀.succAbove b) :
    embedV10On5 r (.inr (w2Idx (slotOfFace r (k₀.succAbove a)) (slotOfFace r (k₀.succAbove b)))) =
      embedV10On5 k₀ (.inr s) := by
  revert k₀ r s a b hs ha hb; decide

lemma embedV10On5_inl_apply_succAbove (r : Fin 5) (j : Fin 4) :
    (embedV10On5 r (.inl j)).1 (r.succAbove j) = true := by
  revert r j; decide

lemma v10Vertex_inr_apply_of_mem_U4 (s : Fin 6) (j : Fin 4) (hj : j ∈ U4OfV10 (.inr s)) :
    v10Vertex (.inr s) j = true := by
  revert s j hj; decide

lemma succAbove_eq_of_embed_inl_true (k₀ r : Fin 5) (a j : Fin 4)
    (ht : (embedV10On5 k₀ (.inl a)).1 (r.succAbove j) = true) :
    k₀.succAbove a = r.succAbove j := by
  revert k₀ r a j ht; decide

lemma exists_mem_U4_of_embed_inr_true (k₀ r : Fin 5) (s : Fin 6) (j : Fin 4)
    (ht : (embedV10On5 k₀ (.inr s)).1 (r.succAbove j) = true) :
    ∃ x ∈ U4OfV10 (.inr s), k₀.succAbove x = r.succAbove j := by
  revert k₀ r s j ht; decide

lemma slotOfFace_mem_U4_w2Idx (k₀ r : Fin 5) (s : Fin 6) (a b x : Fin 4)
    (hs : w2Pair s = (a, b)) (hx : x ∈ U4OfV10 (.inr s))
    (ha : r ≠ k₀.succAbove a) (hb : r ≠ k₀.succAbove b) :
    slotOfFace r (k₀.succAbove x) ∈
      U4OfV10 (.inr (w2Idx (slotOfFace r (k₀.succAbove a)) (slotOfFace r (k₀.succAbove b)))) := by
  revert k₀ r s a b x hs hx ha hb; decide

lemma faceF_eq_empty_of_mem_U5 {F : Finset V10} {k₀ r : Fin 5} :
    r ∉ U5OfPin F k₀ → (faceF F k₀ r).card = F.card := by
  intro hr
  have hbij : ∀ u ∈ F, ∃ u' : V10, embedV10On5 r u' = embedV10On5 k₀ u := by
    intro u hu
    have hru : ∀ x ∈ U4OfV10 u, r ≠ k₀.succAbove x := fun x hx hEq ↦
      hr (Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨u, hu, hx⟩, hEq.symm⟩)
    cases u with
    | inl j =>
      exact ⟨.inl (slotOfFace r (k₀.succAbove j)), embedV10On5_proj_inl k₀ r j (hru j (by simp [U4OfV10]))⟩
    | inr s =>
      rcases hs : w2Pair s with ⟨a, b⟩
      exact ⟨.inr (w2Idx (slotOfFace r (k₀.succAbove a)) (slotOfFace r (k₀.succAbove b))),
        embedV10On5_proj_inr k₀ r s a b hs (hru a (by simp [U4OfV10, hs])) (hru b (by simp [U4OfV10, hs]))⟩
  have hinj : ∀ u₁ u₂ : V10, embedV10On5 k₀ u₁ = embedV10On5 k₀ u₂ → u₁ = u₂ := by
    intro u₁ u₂ h
    have hv : v10Vertex u₁ = v10Vertex u₂ := by
      have h2 := congrArg Subtype.val h
      funext i; have h3 := congrFun h2 (k₀.succAbove i); simpa [embedV10On5] using h3
    exact v10Vertex_injective hv
  have hinj_r : ∀ u₁ u₂ : V10, embedV10On5 r u₁ = embedV10On5 r u₂ → u₁ = u₂ := by
    intro u₁ u₂ h
    have hv : v10Vertex u₁ = v10Vertex u₂ := by
      have h2 := congrArg Subtype.val h
      funext i; have h3 := congrFun h2 (r.succAbove i); simpa [embedV10On5] using h3
    exact v10Vertex_injective hv
  symm
  refine Finset.card_bij (fun u hu ↦ Classical.choose (hbij u hu)) ?_ ?_ ?_
  · intro u hu; simp only [faceF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hu, Classical.choose_spec (hbij u hu)⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := Classical.choose_spec (hbij u₁ hu₁)
    have h2 := Classical.choose_spec (hbij u₂ hu₂)
    rw [heq] at h1; exact hinj u₁ u₂ (h1.symm.trans h2)
  · intro u' hu'
    simp only [faceF, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    obtain ⟨u, hu, heq⟩ := hu'
    exact ⟨u, hu, hinj_r _ _ ((Classical.choose_spec (hbij u hu)).trans heq.symm)⟩

-- Exact `decide` bridges between `IndetBlowup` geometry and `PinComb`!
lemma slot5_eq_slotOfFace {r x : Fin 5} (hne : r ≠ x) : slot5 r x = slotOfFace r x := by
  revert r x hne; decide

lemma touchedByPair21_iff (p : Fin 21) (k₀ r : Fin 5) :
    touchedByPair21 p k₀ r = true ↔ r ∈ U5OfPin (pair21Set p) k₀ := by
  revert p k₀ r; decide

lemma touchedU4_iff (p : Fin 21) (m : Fin 4) :
    touchedU4 p m = true ↔ m ∈ U4OfPin (pair21Set p) := by
  revert p m; decide

lemma faceF_pair21_eq {p : Fin 21} {k₀ r : Fin 5} (hnot : touchedByPair21 p k₀ r = false) :
    faceF (pair21Set p) k₀ r = pair21Set (faceF21 p k₀ r) := by
  revert p k₀ r hnot; decide

lemma upperF_pair21_eq_some {p : Fin 21} {k₀ i : Fin 5} {uf : Fin 21}
    (h : upperF21 p k₀ i = some uf) :
    upperF (pair21Set p) k₀ i = pair21Set uf := by
  revert p k₀ i uf h; decide

lemma upperF_pair21_card_le_one_of_none {p : Fin 21} {k₀ i : Fin 5}
    (h : upperF21 p k₀ i = none) :
    (upperF (pair21Set p) k₀ i).card ≤ 1 := by
  revert p k₀ i h; decide

lemma pinValid_faceF_of_not_mem_U5 {F : Finset V10} {k₀ r : Fin 5}
    (hval : PinValid F) (hr : r ∉ U5OfPin F k₀) : PinValid (faceF F k₀ r) := by
  -- `faceF` preserves `isLeft` and `isRight` counts identically when `r ∉ U5OfPin F k₀`!
  have hcard_side (b : Bool) : ((faceF F k₀ r).filter fun u ↦ u.isLeft == b).card =
      (F.filter fun u ↦ u.isLeft == b).card := by
    have hbij : ∀ u ∈ F.filter (fun u ↦ u.isLeft == b),
        ∃ u' : V10, embedV10On5 r u' = embedV10On5 k₀ u ∧ u'.isLeft = u.isLeft := by
      intro u hu
      have huF := (Finset.mem_filter.mp hu).1
      have hru : ∀ x ∈ U4OfV10 u, r ≠ k₀.succAbove x := fun x hx hEq ↦
        hr (Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨u, huF, hx⟩, hEq.symm⟩)
      cases u with
      | inl j =>
        exact ⟨.inl (slotOfFace r (k₀.succAbove j)), embedV10On5_proj_inl k₀ r j (hru j (by simp [U4OfV10])), rfl⟩
      | inr s =>
        rcases hs : w2Pair s with ⟨a, b'⟩
        exact ⟨.inr (w2Idx (slotOfFace r (k₀.succAbove a)) (slotOfFace r (k₀.succAbove b'))),
          embedV10On5_proj_inr k₀ r s a b' hs (hru a (by simp [U4OfV10, hs])) (hru b' (by simp [U4OfV10, hs])), rfl⟩
    have hinj (k : Fin 5) : Function.Injective (embedV10On5 k) := fun u₁ u₂ h ↦ by
      have hv : v10Vertex u₁ = v10Vertex u₂ := by
        have h2 := congrArg Subtype.val h
        funext i; have h3 := congrFun h2 (k.succAbove i); simpa [embedV10On5] using h3
      exact v10Vertex_injective hv
    symm
    refine Finset.card_bij (fun u hu ↦ Classical.choose (hbij u hu)) ?_ ?_ ?_
    · intro u hu
      obtain ⟨heq, hs⟩ := Classical.choose_spec (hbij u hu)
      simp only [Finset.mem_filter, faceF, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨⟨u, hu.1, heq⟩, by rw [hs]; exact hu.2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (Classical.choose_spec (hbij u₁ hu₁)).1
      have h2 := (Classical.choose_spec (hbij u₂ hu₂)).1
      rw [heq] at h1; exact hinj k₀ (h1.symm.trans h2)
    · intro u' hu'
      simp only [Finset.mem_filter, faceF, Finset.mem_univ, true_and] at hu'
      obtain ⟨⟨u, huF, heq⟩, hsb⟩ := hu'
      have hwt : u'.isLeft = u.isLeft := by
        have h1 := congrArg (fun w : Cube.InitialVertex 4 ↦ Cube.weight w.1) heq
        rw [weight_embedV10On5, weight_embedV10On5] at h1
        cases u' <;> cases u <;> simp at h1 ⊢
      have huM : u ∈ F.filter (fun u ↦ u.isLeft == b) :=
        Finset.mem_filter.mpr ⟨huF, by rw [← hwt]; exact hsb⟩
      exact ⟨u, huM, hinj r ((Classical.choose_spec (hbij u huM)).1.trans heq.symm)⟩
  refine ⟨?_, ?_⟩
  · have h1 := hcard_side true
    have heq1 : (faceF F k₀ r).filter (fun u ↦ u.isLeft) = (faceF F k₀ r).filter (fun u ↦ u.isLeft == true) := by
      ext u; simp
    have heq2 : F.filter (fun u ↦ u.isLeft) = F.filter (fun u ↦ u.isLeft == true) := by
      ext u; simp
    rw [heq1, h1, ← heq2]; exact hval.1
  · have h1 := hcard_side false
    have heq1 : (faceF F k₀ r).filter (fun u ↦ u.isRight) = (faceF F k₀ r).filter (fun u ↦ u.isLeft == false) := by
      ext u; cases u <;> simp
    have heq2 : F.filter (fun u ↦ u.isRight) = F.filter (fun u ↦ u.isLeft == false) := by
      ext u; cases u <;> simp
    rw [heq1, h1, ← heq2]; exact hval.2

lemma U4OfPin_faceF_of_not_mem_U5 {F : Finset V10} {k₀ r : Fin 5}
    (hr : r ∉ U5OfPin F k₀) :
    U4OfPin (faceF F k₀ r) = (U5OfPin F k₀).image (slotOfFace r) := by
  ext j; simp only [U4OfPin, U5OfPin, Finset.mem_biUnion, Finset.mem_image, faceF, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u', ⟨u, huF, heq⟩, hju'⟩
    have hru : ∀ x ∈ U4OfV10 u, r ≠ k₀.succAbove x := fun x hx hEq ↦
      hr (Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨u, huF, hx⟩, hEq.symm⟩)
    -- `r.succAbove j` is a true coordinate of `embedV10On5 r u' = embedV10On5 k₀ u`, hence in `U5OfPin F k₀`!
    have htrue : (embedV10On5 k₀ u).1 (r.succAbove j) = true := by
      rw [← heq]; cases u' with
      | inl j' =>
        have hjj : j = j' := by simpa [U4OfV10] using hju'
        subst hjj; exact embedV10On5_inl_apply_succAbove r j
      | inr s' =>
        simpa [embedV10On5] using v10Vertex_inr_apply_of_mem_U4 s' j hju'
    have hmem : ∃ x ∈ U4OfV10 u, k₀.succAbove x = r.succAbove j := by
      cases u with
      | inl a => exact ⟨a, by simp [U4OfV10], succAbove_eq_of_embed_inl_true k₀ r a j htrue⟩
      | inr s => exact exists_mem_U4_of_embed_inr_true k₀ r s j htrue
    obtain ⟨x, hxu, hkx⟩ := hmem
    refine ⟨k₀.succAbove x, ⟨x, ⟨u, huF, hxu⟩, rfl⟩, ?_⟩
    rw [hkx]; exact slotOfFace_succAbove' r j
  · rintro ⟨v5, ⟨x, ⟨u, huF, hxu⟩, rfl⟩, rfl⟩
    have hru : ∀ y ∈ U4OfV10 u, r ≠ k₀.succAbove y := fun y hy hEq ↦
      hr (Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨u, huF, hy⟩, hEq.symm⟩)
    cases u with
    | inl a =>
      have hxa : x = a := by simpa [U4OfV10] using hxu
      subst hxa
      exact ⟨.inl (slotOfFace r (k₀.succAbove x)), ⟨.inl x, huF,
        embedV10On5_proj_inl k₀ r x (hru x (by simp [U4OfV10]))⟩, by simp [U4OfV10]⟩
    | inr s =>
      rcases hs : w2Pair s with ⟨a, b⟩
      have ha : r ≠ k₀.succAbove a := hru a (by simp [U4OfV10, hs])
      have hb : r ≠ k₀.succAbove b := hru b (by simp [U4OfV10, hs])
      exact ⟨.inr (w2Idx (slotOfFace r (k₀.succAbove a)) (slotOfFace r (k₀.succAbove b))),
        ⟨.inr s, huF, embedV10On5_proj_inr k₀ r s a b hs ha hb⟩,
        slotOfFace_mem_U4_w2Idx k₀ r s a b x hs hxu ha hb⟩

lemma card_U4OfPin_faceF_of_not_mem_U5 {F : Finset V10} {k₀ r : Fin 5}
    (hr : r ∉ U5OfPin F k₀) :
    (U4OfPin (faceF F k₀ r)).card = (U4OfPin F).card := by
  rw [U4OfPin_faceF_of_not_mem_U5 hr]
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_image_of_injective _ (k₀.succAbove_right_injective)
  · intro a ha b hb heq
    have har : a ≠ r := fun h ↦ hr (h ▸ ha)
    have hbr : b ≠ r := fun h ↦ hr (h ▸ hb)
    have h1 := congrArg (r.succAbove) heq
    rw [succAbove_slotOfFace' har, succAbove_slotOfFace' hbr] at h1
    exact h1

lemma w2OfEdge5_eq_lagW2Idx {i k₀ s : Fin 5} (hik : i ≠ k₀) (his : i ≠ s) (hks : k₀ ≠ s) :
    Fin.insertNth i true (lagW2 (w2OfEdge5 i k₀ s)) = (wEdge5 k₀ s hks).1 := by
  revert i k₀ s hik his hks; decide

lemma w2OfEdge5_ne {i k₀ s₀ s₁ : Fin 5} (hik : i ≠ k₀) (his0 : i ≠ s₀) (his1 : i ≠ s₁)
    (hk0 : k₀ ≠ s₀) (hk1 : k₀ ≠ s₁) (h01 : s₀ ≠ s₁) :
    w2OfEdge5 i k₀ s₀ ≠ w2OfEdge5 i k₀ s₁ := by
  revert i k₀ s₀ s₁ hik his0 his1 hk0 hk1 h01; decide

end PinGeometry

section PartnerAndVandermonde

/-! ## Section 2: Partner-Graph Closure (`omegaZeroOnPin_partner_closure`), Strong Vandermonde & Star Bounds -/

variable {K : Type*} [Field K]

private lemma pderiv_comm' {σ : Type*} [DecidableEq σ] (u v : σ) (Q : MvPolynomial σ K) :
    pderiv u (pderiv v Q) = pderiv v (pderiv u Q) := by
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · rw [add_assoc, add_comm (Finsupp.single u 1) (Finsupp.single v 1), ← add_assoc,
      Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne (Ne.symm huv)]
    ring

private lemma degreeOf_pderiv_le' {σ : Type*} [DecidableEq σ] (Q : MvPolynomial σ K) (u v : σ) :
    (pderiv u Q).degreeOf v ≤ Q.degreeOf v := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have hm : d + Finsupp.single u 1 ∈ Q.support := mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have hle := monomial_le_degreeOf v hm
  simp only [Finsupp.add_apply] at hle; omega

private lemma degreeOf_eq_zero_of_forall_support' {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K} {v : σ}
    (h : ∀ d ∈ Q.support, d v = 0) : Q.degreeOf v = 0 := by
  rw [degreeOf_eq_sup]; exact Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ by rw [h d hd])

private def sharedV10 (p₁ p₂ : Fin 21) : V10 × V10 × V10 :=
  match pair21 p₁, pair21 p₂ with
  | .inl (a, b), .inl (c, d) =>
    if a = c then (.inl a, .inl b, .inl d)
    else if a = d then (.inl a, .inl b, .inl c)
    else if b = c then (.inl b, .inl a, .inl d)
    else (.inl b, .inl a, .inl c)
  | .inr (a, b), .inr (c, d) =>
    if a = c then (.inr a, .inr b, .inr d)
    else if a = d then (.inr a, .inr b, .inr c)
    else if b = c then (.inr b, .inr a, .inr d)
    else (.inr b, .inr a, .inr c)
  | _, _ => (.inl 0, .inl 1, .inl 2)

private lemma sharedV10_spec (p₁ p₂ : Fin 21) (hsh : pairsShareElem p₁ p₂ = true) :
    let (a, b₁, b₂) := sharedV10 p₁ p₂
    a ≠ b₁ ∧ a ≠ b₂ ∧ b₁ ≠ b₂ ∧ a.isLeft = b₁.isLeft ∧ a.isLeft = b₂.isLeft ∧
    pair21Set p₁ = {a, b₁} ∧ pair21Set p₂ = {a, b₂} := by
  revert p₁ p₂ hsh; decide

private lemma pairsShareElem_extract (p₁ p₂ : Fin 21) (hsh : pairsShareElem p₁ p₂ = true) :
    ∃ a b₁ b₂ : V10, a ≠ b₁ ∧ a ≠ b₂ ∧ b₁ ≠ b₂ ∧
      a.isLeft = b₁.isLeft ∧ a.isLeft = b₂.isLeft ∧
      pair21Set p₁ = {a, b₁} ∧ pair21Set p₂ = {a, b₂} :=
  ⟨(sharedV10 p₁ p₂).1, (sharedV10 p₁ p₂).2.1, (sharedV10 p₁ p₂).2.2, sharedV10_spec p₁ p₂ hsh⟩

/-- `m₁` and `m₂` are distinct partners in `topA P`: `m₁ ≠ m₂` and
`∂_{m₁} topA * ∂_{m₂} topA ≠ topA * ∂_{m₁} ∂_{m₂} topA` at some `(x₀, x₁, x₂) ∈ K³`! -/
def TopAPartner (P : MvPolynomial (Vertex 4) K) (m₁ m₂ : Fin 4) : Prop :=
  m₁ ≠ m₂ ∧ ∃ x₀ x₁ x₂ : K,
    pderiv m₁ (topA P x₀ x₁ x₂) * pderiv m₂ (topA P x₀ x₁ x₂) ≠
    topA P x₀ x₁ x₂ * pderiv m₁ (pderiv m₂ (topA P x₀ x₁ x₂))

lemma topAPartner_symm {P : MvPolynomial (Vertex 4) K} {m₁ m₂ : Fin 4}
    (h : TopAPartner P m₁ m₂) : TopAPartner P m₂ m₁ := by
  obtain ⟨hne, x₀, x₁, x₂, hp⟩ := h
  refine ⟨hne.symm, x₀, x₁, x₂, fun h0 ↦ hp ?_⟩
  rw [mul_comm (pderiv m₁ _), pderiv_comm']; exact h0

lemma topAPartner_pderiv_ne_zero {P : MvPolynomial (Vertex 4) K} {m₁ m₂ : Fin 4}
    (h : TopAPartner P m₁ m₂) : ∃ x₀ x₁ x₂ : K, pderiv m₁ (topA P x₀ x₁ x₂) ≠ 0 := by
  obtain ⟨_, x₀, x₁, x₂, hp⟩ := h
  refine ⟨x₀, x₁, x₂, fun h0 ↦ hp ?_⟩
  rw [h0, zero_mul, pderiv_comm', h0, map_zero, mul_zero]

/-- **15-Line Basis-Determinant Proof of Partner-Graph Closure (`omegaZeroOnPin_partner_closure`)**:
For EVERY multiaffine `P`, EVERY `F ⊆ V10`, and EVERY partner pair `m₁ ↔ m₂` in `topA P`:
`OmegaZeroOnPin P F m₁ → OmegaZeroOnPin P F m₂`! -/
theorem omegaZeroOnPin_partner_closure [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {F : Finset V10} {m₁ m₂ : Fin 4}
    (hpart : TopAPartner P m₁ m₂) (h1 : OmegaZeroOnPin P F m₁) :
    OmegaZeroOnPin P F m₂ := by
  have hne : m₁ ≠ m₂ := hpart.1
  have hvne : lagW3 m₁ ≠ lagW3 m₂ := fun h ↦ hne (lagW3_injective h)
  have hAMA := isMultiAffine_pderiv_top4V hMA
  have hBMA := isMultiAffine_topFreeB hMA
  set A := pderiv top4V P
  set B := topFreeB P
  set detA : MvPolynomial (Vertex 4) K :=
    pderiv (lagW3 m₁) A * pderiv (lagW3 m₂) A - A * pderiv (lagW3 m₁) (pderiv (lagW3 m₂) A)
  -- Pointwise: at any `f = pinProfile F x₁ x₂ a`, `eval f detA * eval f (solveWronskian P (lagW3 m₂)) = 0`!
  have hprod_zero : ∀ (x₁ x₂ : K) (a : Vertex 4 → K),
      eval (pinProfile F x₁ x₂ a) (detA * solveWronskian P (lagW3 m₂)) = 0 := by
    intro x₁ x₂ a
    rw [map_mul]
    set f := pinProfile F x₁ x₂ a
    -- Fix all coordinates of `f` except `v₁ = lagW3 m₁` and `v₂ = lagW3 m₂`:
    let f00 : Vertex 4 → K := Function.update (Function.update f (lagW3 m₁) 0) (lagW3 m₂) 0
    let a00 : K := eval f00 A
    let a10 : K := eval f00 (pderiv (lagW3 m₁) A)
    let a01 : K := eval f00 (pderiv (lagW3 m₂) A)
    let a11 : K := eval f00 (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) A))
    let b00 : K := eval f00 B
    let b10 : K := eval f00 (pderiv (lagW3 m₁) B)
    let b01 : K := eval f00 (pderiv (lagW3 m₂) B)
    let b11 : K := eval f00 (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) B))
    -- Multiaffine expansion of any multiaffine polynomial `Q` in `(v₁, v₂)`:
    have hexp (Q : MvPolynomial (Vertex 4) K) (hQ : IsMultiAffine Q) (y₁ y₂ : K) :
        eval (Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂) Q =
          eval f00 Q + eval f00 (pderiv (lagW3 m₁) Q) * y₁ +
          eval f00 (pderiv (lagW3 m₂) Q) * y₂ +
          eval f00 (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) Q)) * y₁ * y₂ := by
      set g := Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂
      have hQ2 := eval_update_of_degreeOf_le_one (hQ (lagW3 m₂)) (Function.update f (lagW3 m₁) y₁) y₂
      have hQ1 := eval_update_of_degreeOf_le_one (hQ (lagW3 m₁)) (Function.update f (lagW3 m₂) 0) y₁
      have hswap : Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) 0 =
          Function.update (Function.update f (lagW3 m₂) 0) (lagW3 m₁) y₁ :=
        Function.update_comm hvne y₁ 0 f
      have hf00' : Function.update (Function.update f (lagW3 m₂) 0) (lagW3 m₁) 0 = f00 :=
        (Function.update_comm hvne 0 0 f).symm
      have hp2MA : IsMultiAffine (pderiv (lagW3 m₂) Q) := fun v ↦
        (degreeOf_pderiv_le' Q (lagW3 m₂) v).trans (hQ v)
      have hp2_1 := eval_update_of_degreeOf_le_one (hp2MA (lagW3 m₁)) (Function.update f (lagW3 m₂) 0) y₁
      have hp2_v2 : eval (Function.update f (lagW3 m₁) y₁) (pderiv (lagW3 m₂) Q) =
          eval (Function.update (Function.update f (lagW3 m₂) 0) (lagW3 m₁) y₁) (pderiv (lagW3 m₂) Q) := by
        rw [← hswap, eval_pderiv_of_isMultiAffine hQ, eval_pderiv_of_isMultiAffine hQ]
        simp [Function.update_idem]
      have hp1_f00 : eval (Function.update f (lagW3 m₂) 0) (pderiv (lagW3 m₁) Q) =
          eval f00 (pderiv (lagW3 m₁) Q) := by
        rw [← hf00', eval_pderiv_of_isMultiAffine hQ, eval_pderiv_of_isMultiAffine hQ]
        simp [Function.update_idem]
      have hp12_f00 : eval (Function.update f (lagW3 m₂) 0) (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) Q)) =
          eval f00 (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) Q)) := by
        rw [← hf00', eval_pderiv_of_isMultiAffine hp2MA, eval_pderiv_of_isMultiAffine hp2MA]
        simp [Function.update_idem]
      rw [hQ2, hswap, hQ1, hf00', hp1_f00, hp2_v2, hp2_1, hf00', hp12_f00]; ring
    have hexp_pd1 (Q : MvPolynomial (Vertex 4) K) (hQ : IsMultiAffine Q) (y₁ y₂ : K) :
        eval (Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂) (pderiv (lagW3 m₁) Q) =
          eval f00 (pderiv (lagW3 m₁) Q) +
          eval f00 (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) Q)) * y₂ := by
      have h1 := hexp Q hQ 1 y₂
      have h0 := hexp Q hQ 0 y₂
      have hpd := eval_pderiv_of_isMultiAffine hQ (lagW3 m₁)
        (Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂)
      have hs (c : K) : Function.update (Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂) (lagW3 m₁) c =
          Function.update (Function.update f (lagW3 m₁) c) (lagW3 m₂) y₂ := by
        funext v; by_cases h2 : v = lagW3 m₂
        · subst h2; simp [hvne.symm]
        · by_cases h1' : v = lagW3 m₁
          · subst h1'; simp [hvne]
          · simp [h1', h2]
      rw [hpd, hs 1, hs 0, h1, h0]; ring
    have hexp_pd2 (Q : MvPolynomial (Vertex 4) K) (hQ : IsMultiAffine Q) (y₁ y₂ : K) :
        eval (Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂) (pderiv (lagW3 m₂) Q) =
          eval f00 (pderiv (lagW3 m₂) Q) +
          eval f00 (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) Q)) * y₁ := by
      have h1 := hexp Q hQ y₁ 1
      have h0 := hexp Q hQ y₁ 0
      have hpd := eval_pderiv_of_isMultiAffine hQ (lagW3 m₂)
        (Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂)
      simp only [Function.update_idem] at hpd
      rw [hpd, h1, h0]; ring
    have hexp_pd12 (Q : MvPolynomial (Vertex 4) K) (hQ : IsMultiAffine Q) (y₁ y₂ : K) :
        eval (Function.update (Function.update f (lagW3 m₁) y₁) (lagW3 m₂) y₂)
          (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) Q)) =
          eval f00 (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) Q)) := by
      have h1 := hexp_pd1 Q hQ y₁ 1
      have h0 := hexp_pd1 Q hQ y₁ 0
      have hp1MA : IsMultiAffine (pderiv (lagW3 m₁) Q) := fun v ↦
        (degreeOf_pderiv_le' Q (lagW3 m₁) v).trans (hQ v)
      conv_lhs => rw [pderiv_comm']
      rw [eval_pderiv_of_isMultiAffine hp1MA (lagW3 m₂)]
      simp only [Function.update_idem]
      rw [h1, h0]; ring
    have hf_self : Function.update (Function.update f (lagW3 m₁) (f (lagW3 m₁))) (lagW3 m₂) (f (lagW3 m₂)) = f := by
      simp [Function.update_eq_self]
    -- Compute `eval f detA = a10 * a01 - a00 * a11`:
    have hdetA_val : eval f detA = a10 * a01 - a00 * a11 := by
      rw [← hf_self]; dsimp only [detA]
      simp only [map_sub, map_mul, hexp A hAMA, hexp_pd1 A hAMA, hexp_pd2 A hAMA, hexp_pd12 A hAMA]
      ring
    -- Compute `h1` at `y₂`:
    have hom1 (y₂ : K) :
        (b10 + b11 * y₂) * (a00 + a01 * y₂) - (b00 + b01 * y₂) * (a10 + a11 * y₂) = 0 := by
      have h0 := h1 x₁ x₂ (Function.update (Function.update a (lagW3 m₁) 0) (lagW3 m₂) y₂)
      rw [pinProfile_update_lagW3, pinProfile_update_lagW3] at h0
      dsimp only [solveWronskian] at h0; simp only [map_sub, map_mul] at h0
      have hAeq : pderiv top4V P = A := rfl
      have hBeq : topFreeB P = B := rfl
      have hfeq : pinProfile F x₁ x₂ a = f := rfl
      rw [hAeq, hBeq, hfeq] at h0
      simp only [hexp A hAMA, hexp B hBMA, hexp_pd1 A hAMA, hexp_pd1 B hBMA] at h0
      dsimp only [a00, a10, a01, a11, b00, b10, b01, b11]
      linear_combination -h0
    -- Extract the 3 quadratic coefficients in `y₂`:
    let q : Polynomial K :=
      Polynomial.C (b10 * a00 - b00 * a10) +
      Polynomial.C (b10 * a01 + b11 * a00 - b00 * a11 - b01 * a10) * Polynomial.X +
      Polynomial.C (b11 * a01 - b01 * a11) * Polynomial.X ^ 2
    have hq0 : q = 0 := Polynomial.funext fun y₂ ↦ by
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, Polynomial.eval_zero]
      linear_combination hom1 y₂
    have hc0 : b10 * a00 - b00 * a10 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 0) hq0
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      simpa using this
    have hc1 : b10 * a01 + b11 * a00 - b00 * a11 - b01 * a10 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hq0
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      simpa using this
    have hc2 : b11 * a01 - b01 * a11 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 2) hq0
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      simpa using this
    -- Now compute `eval f detA * eval f (solveWronskian P (lagW3 m₂))`!
    by_cases hD : a10 * a01 - a00 * a11 = 0
    · rw [hdetA_val, hD, zero_mul]
    · have hkill0 : (a10 * a01 - a00 * a11) * (b01 * a00 - b00 * a01) = 0 := by
        linear_combination -(a00 * a01 * hc1 - a01 ^ 2 * hc0 - a00 ^ 2 * hc2)
      have hkill1 : (a10 * a01 - a00 * a11) * (b11 * a10 - b10 * a11) = 0 := by
        linear_combination -(a10 * a11 * hc1 - a11 ^ 2 * hc0 - a10 ^ 2 * hc2)
      have hkillM : (a10 * a01 - a00 * a11) * (b11 * a00 + b01 * a10 - b10 * a01 - b00 * a11) = 0 := by
        linear_combination -((a10 * a01 + a00 * a11) * hc1 - 2 * a01 * a11 * hc0 - 2 * a00 * a10 * hc2)
      have hm2 : eval f (solveWronskian P (lagW3 m₂)) =
          -((b01 * a00 - b00 * a01) +
            (b11 * a00 + b01 * a10 - b10 * a01 - b00 * a11) * f (lagW3 m₁) +
            (b11 * a10 - b10 * a11) * f (lagW3 m₁) ^ 2) := by
        conv_lhs => rw [← hf_self]
        dsimp only [solveWronskian]; simp only [map_sub, map_mul]
        have hAeq : pderiv top4V P = A := rfl
        have hBeq : topFreeB P = B := rfl
        rw [hAeq, hBeq]
        simp only [hexp A hAMA, hexp B hBMA, hexp_pd2 A hAMA, hexp_pd2 B hBMA]
        dsimp only [a00, a10, a01, a11, b00, b10, b01, b11]
        ring
      rw [hdetA_val, hm2]
      linear_combination -(hkill0 + f (lagW3 m₁) * hkillM + f (lagW3 m₁) ^ 2 * hkill1)
  -- Pull back `detA` and `solveWronskian P (lagW3 m₂)` via `aeval` to `MvPolynomial (Vertex 4 ⊕ Fin 2) K`!
  let subPin : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Fin 2) K := fun v ↦
    match v10OfVertex v with
    | some (.inl j) => if (.inl j : V10) ∈ F then X (.inr 0) else X (.inl v)
    | some (.inr s) => if (.inr s : V10) ∈ F then X (.inr 1) else X (.inl v)
    | none => X (.inl v)
  have hsub_ev (x₁ x₂ : K) (a : Vertex 4 → K) (Q : MvPolynomial (Vertex 4) K) :
      eval (Sum.elim a ![x₁, x₂]) (aeval subPin Q) = eval (pinProfile F x₁ x₂ a) Q := by
    rw [eval_aeval_eq]; congr 2; funext v; dsimp only [subPin, pinProfile]
    cases v10OfVertex v with
    | none => simp
    | some u =>
      cases u with
      | inl j => dsimp only; split_ifs <;> simp
      | inr s => dsimp only; split_ifs <;> simp
  have hmul0 : aeval subPin detA * aeval subPin (solveWronskian P (lagW3 m₂)) = 0 := by
    apply mv_eq_zero_of_eval_eq_zero; intro g
    have hg : g = Sum.elim (g ∘ Sum.inl) ![g (.inr 0), g (.inr 1)] := by
      funext x; rcases x with v | i
      · rfl
      · fin_cases i <;> rfl
    rw [hg, map_mul, hsub_ev, hsub_ev, ← map_mul]
    exact hprod_zero (g (.inr 0)) (g (.inr 1)) (g ∘ Sum.inl)
  rcases mul_eq_zero.mp hmul0 with hdet0 | hom0
  · -- Contradict `hpart` by specializing `pinProfile F` to `topProfile x₀ x₁ x₂ y 0`!
    exfalso
    obtain ⟨_, x₀, x₁, x₂, hp⟩ := hpart
    apply hp; apply sub_eq_zero.mp; apply mv_eq_zero_of_eval_eq_zero; intro y
    rw [map_sub]
    have h0 := congrArg (eval (Sum.elim (topProfile x₀ x₁ x₂ y 0) ![x₁, x₂])) hdet0
    rw [map_zero, hsub_ev] at h0
    have htp : pinProfile F x₁ x₂ (topProfile x₀ x₁ x₂ y 0) = topProfile x₀ x₁ x₂ y 0 := by
      have h1 := pinProfile_univ x₀ x₁ x₂ y 0
      funext v; unfold pinProfile; cases hu : v10OfVertex v with
      | none => rfl
      | some u =>
        have hvv := (v10Vertex_of_v10OfVertex hu).symm; subst hvv
        cases u with
        | inl j =>
          dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW1_eq j]
        | inr s =>
          dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW2 s]
    rw [htp] at h0
    -- Identify `eval (topProfile x₀ x₁ x₂ y 0) detA` with `eval y (∂_{m₁} topA * ∂_{m₂} topA - topA * ∂_{m₁} ∂_{m₂} topA)`:
    have hpdA (m : Fin 4) (u : Fin 4 → K) :
        eval u (pderiv m (topA P x₀ x₁ x₂)) = eval (topProfile x₀ x₁ x₂ u 0) (pderiv (lagW3 m) A) := by
      have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update u m c) 0 =
          Function.update (topProfile x₀ x₁ x₂ u 0) (lagW3 m) c := by
        funext v; by_cases hv : v = lagW3 m
        · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; unfold topProfile
          split_ifs with h0' h1' h2' h3' <;> try rfl
          have hne' : lagW3Idx v ≠ m := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
          exact Function.update_of_ne hne' c u
      have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ m) u 1
      rw [eval_pderiv_of_isMultiAffine hAMA (lagW3 m), ← hup 1, ← hup 0, ← eval_topA, ← eval_topA]
      linear_combination -e1
    have hpd12 : eval y (pderiv m₁ (pderiv m₂ (topA P x₀ x₁ x₂))) =
        eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) A)) := by
      have hp2deg : (pderiv m₂ (topA P x₀ x₁ x₂)).degreeOf m₁ ≤ 1 :=
        (degreeOf_pderiv_le' _ m₂ m₁).trans (isMultiAffine_topA hMA x₀ x₁ x₂ m₁)
      have hp2AMA : IsMultiAffine (pderiv (lagW3 m₂) A) := fun v ↦
        (degreeOf_pderiv_le' _ (lagW3 m₂) v).trans (hAMA v)
      have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y m₁ c) 0 =
          Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m₁) c := by
        funext v; by_cases hv : v = lagW3 m₁
        · subst hv; simp [topProfile, weight_lagW3_eq m₁, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; unfold topProfile
          split_ifs with h0' h1' h2' h3' <;> try rfl
          have hne' : lagW3Idx v ≠ m₁ := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
          exact Function.update_of_ne hne' c y
      have e1 := eval_update_of_degreeOf_le_one hp2deg y 1
      rw [eval_pderiv_of_isMultiAffine hp2AMA (lagW3 m₁), ← hup 1, ← hup 0, ← hpdA m₂, ← hpdA m₂]
      linear_combination -e1
    dsimp only [detA] at h0
    simp only [map_sub, map_mul, eval_topA, hpdA m₁ y, hpdA m₂ y, hpd12] at h0 ⊢
    exact h0
  · intro x₁ x₂ a
    have h0 := congrArg (eval (Sum.elim a ![x₁, x₂])) hom0
    rwa [map_zero, hsub_ev] at h0

/-- **Strong Vandermonde Transfer (`vandermonde_transfer_all`)**:
Extends `VandermondeKill.vandermonde_exists_w1_pair_indep` to transfer `Z({w, x}, mp) → Z({u, v}, mp)`
for **ALL THREE** `x ∈ Fin 4 \ {w}` (not only `x = d`)! -/
theorem vandermonde_transfer_all [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    (htop_ne : (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0) ∨ (∃ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ ≠ 0))
    (m d : Fin 4) :
    let (a, b, c) := tri3 d
    ZOf P (w1PairIdx a b) m → ZOf P (w1PairIdx a c) m → ZOf P (w1PairIdx b c) m →
    ∃ bi : Fin 3, let (w, u, v) := vandSplit d bi
      ∀ (x mp : Fin 4), x ≠ w → ZOf P (w1PairIdx w x) mp → ZOf P (w1PairIdx u v) mp := by
  -- Helper: given `solveWronskian P (lagW1 w)|_{w1_u = w1_v} = 0`, transfer holds for ALL `x ≠ w`!
  have htr : ∀ {w u v : Fin 4}, u ≠ v → w ≠ u → w ≠ v →
      (∀ f : Vertex 4 → K, f (lagW1 u) = f (lagW1 v) → eval f (solveWronskian P (lagW1 w)) = 0) →
      ∀ (x mp : Fin 4), x ≠ w → ZOf P (w1PairIdx w x) mp → ZOf P (w1PairIdx u v) mp := by
    intro w u v huv hwu hwv hWw x mp hxw hwx
    rw [ZOf_w1PairIdx_iff hxw.symm] at hwx
    rw [ZOf_w1PairIdx_iff huv]
    have hWw_indep := (solveWronskian_vanish_iff_cross_indep hMA
      (fun h ↦ hwu (lagW1_injective h)) (fun h ↦ hwv (lagW1_injective h)) (lagW1_ne_top4V w)).mp hWw
    -- Case 1: `x ∉ {u, v}`: direct substitution `w1_w := w1_x` preserves `w1_u = w1_v`!
    -- Case 2: `x = u` or `x = v`: direct substitution `w1_w := w1_u (= w1_v)` ALSO preserves `w1_u = w1_v`!
    -- Both cases use the EXACT SAME 10-line proof!
    set A := pderiv top4V P; set B := topFreeB P
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    have hWx : lagW1 w ≠ lagW1 x := fun h ↦ hxw (lagW1_injective h.symm)
    -- Show `eval f (solveWronskian P (lagW3 mp)) = 0` whenever `f (lagW1 u) = f (lagW1 v)`!
    -- First verify at all `f` with `f (lagW1 u) = f (lagW1 v)` where `eval f' A ≠ 0 ∨ eval f' B ≠ 0`
    -- (for `f' := Function.update f (lagW1 w) (f (lagW1 x))`):
    have hmul_zero (f : Vertex 4 → K) (hfuv : f (lagW1 u) = f (lagW1 v)) :
        eval (Function.update f (lagW1 w) (f (lagW1 x))) A * eval f (solveWronskian P (lagW3 mp)) = 0 ∧
        eval (Function.update f (lagW1 w) (f (lagW1 x))) B * eval f (solveWronskian P (lagW3 mp)) = 0 := by
      set f' := Function.update f (lagW1 w) (f (lagW1 x))
      have hf'wx : f' (lagW1 w) = f' (lagW1 x) := by
        simp [f', Function.update_self, Function.update_of_ne hWx.symm]
      have hOm_f' : eval f' (solveWronskian P (lagW3 mp)) = 0 := hwx f' hf'wx
      -- From `hWw_indep`: for ANY `t : K`, `eval (update f (lagW3 mp) t)` satisfies the proportionality with `f'`!
      have hprop_t (t : K) :
          eval (Function.update f (lagW3 mp) t) A * eval (Function.update f' (lagW3 mp) t) B =
          eval (Function.update f (lagW3 mp) t) B * eval (Function.update f' (lagW3 mp) t) A := by
        have htuv : Function.update f (lagW3 mp) t (lagW1 u) = Function.update f (lagW3 mp) t (lagW1 v) := by
          simp [Function.update_of_ne (lagW1_ne_lagW3 _ _), hfuv]
        have h1 := hWw_indep (Function.update f (lagW3 mp) t) htuv (f (lagW1 x))
        have hu2 : Function.update (Function.update f (lagW3 mp) t) (lagW1 w) (f (lagW1 x)) =
            Function.update f' (lagW3 mp) t := by
          dsimp only [f']; exact Function.update_comm (lagW1_ne_lagW3 w mp).symm t (f (lagW1 x)) f
        rw [hu2] at h1; linear_combination -h1
      -- Differentiate `hprop_t` in `t` (`t = 1` minus `t = 0`, linear in `t` at `t = f (lagW3 mp)`)!
      have h0 := hprop_t (f (lagW3 mp))
      have h1 := hprop_t (f (lagW3 mp) + 1)
      have hup_self : Function.update f (lagW3 mp) (f (lagW3 mp)) = f := Function.update_eq_self _ _
      have hup_self' : Function.update f' (lagW3 mp) (f (lagW3 mp)) = f' := by
        have heq : f' (lagW3 mp) = f (lagW3 mp) := Function.update_of_ne (lagW1_ne_lagW3 w mp).symm _ _
        rw [← heq]; exact Function.update_eq_self _ _
      rw [hup_self, hup_self'] at h0
      have hexp1 (Q : MvPolynomial (Vertex 4) K) (hQ : IsMultiAffine Q) (g : Vertex 4 → K) :
          eval (Function.update g (lagW3 mp) (g (lagW3 mp) + 1)) Q =
            eval g Q + eval g (pderiv (lagW3 mp) Q) := by
        have e1 := eval_update_of_degreeOf_le_one (hQ (lagW3 mp)) g (g (lagW3 mp) + 1)
        have e0 := eval_update_of_degreeOf_le_one (hQ (lagW3 mp)) g (g (lagW3 mp))
        rw [Function.update_eq_self] at e0
        linear_combination e1 - e0
      have heq' : f' (lagW3 mp) = f (lagW3 mp) := Function.update_of_ne (lagW1_ne_lagW3 w mp).symm _ _
      have h1A := hexp1 A hAMA f; have h1B := hexp1 B hBMA f
      have h1A' := hexp1 A hAMA f'; rw [heq'] at h1A'
      have h1B' := hexp1 B hBMA f'; rw [heq'] at h1B'
      rw [h1A, h1B, h1A', h1B'] at h1
      -- Notice `h1 - h0` ALSO holds with `+ 2` instead of `+ 1`, giving the `t`-linear and `t`-quadratic terms!
      have h2 := hprop_t (f (lagW3 mp) + 2)
      have hexp2 (Q : MvPolynomial (Vertex 4) K) (hQ : IsMultiAffine Q) (g : Vertex 4 → K) :
          eval (Function.update g (lagW3 mp) (g (lagW3 mp) + 2)) Q =
            eval g Q + 2 * eval g (pderiv (lagW3 mp) Q) := by
        have e2 := eval_update_of_degreeOf_le_one (hQ (lagW3 mp)) g (g (lagW3 mp) + 2)
        have e0 := eval_update_of_degreeOf_le_one (hQ (lagW3 mp)) g (g (lagW3 mp))
        rw [Function.update_eq_self] at e0
        linear_combination e2 - e0
      have h2A := hexp2 A hAMA f; have h2B := hexp2 B hBMA f
      have h2A' := hexp2 A hAMA f'; rw [heq'] at h2A'
      have h2B' := hexp2 B hBMA f'; rw [heq'] at h2B'
      rw [h2A, h2B, h2A', h2B'] at h2
      have hlin : eval f A * eval f' (pderiv (lagW3 mp) B) + eval f (pderiv (lagW3 mp) A) * eval f' B =
          eval f B * eval f' (pderiv (lagW3 mp) A) + eval f (pderiv (lagW3 mp) B) * eval f' A := by
        have h2lin : 2 * (eval f A * eval f' (pderiv (lagW3 mp) B) + eval f (pderiv (lagW3 mp) A) * eval f' B -
            (eval f B * eval f' (pderiv (lagW3 mp) A) + eval f (pderiv (lagW3 mp) B) * eval f' A)) = 0 := by
          linear_combination 4 * h1 - h2 - 3 * h0
        have h2ne : (2 : K) ≠ 0 := by norm_num
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2lin).resolve_left h2ne)
      dsimp only [solveWronskian] at hOm_f' ⊢
      simp only [map_sub, map_mul] at hOm_f' ⊢
      constructor
      · by_cases hA' : eval f' A = 0
        · rw [hA', zero_mul]
        · have hdB' : eval f' B * eval f' (pderiv (lagW3 mp) A) = eval f' (pderiv (lagW3 mp) B) * eval f' A :=
            sub_eq_zero.mp hOm_f'
          have hsq : eval f' A * (eval f' A * (eval f B * eval f (pderiv (lagW3 mp) A) -
              eval f (pderiv (lagW3 mp) B) * eval f A)) = 0 := by
            linear_combination eval f A * eval f' A * hlin + eval f A * eval f A * hdB' -
              (eval f (pderiv (lagW3 mp) A) * eval f' A + eval f A * eval f' (pderiv (lagW3 mp) A)) * h0
          exact (mul_eq_zero.mp hsq).resolve_left hA'
      · by_cases hB' : eval f' B = 0
        · rw [hB', zero_mul]
        · have hdB' : eval f' B * eval f' (pderiv (lagW3 mp) A) = eval f' (pderiv (lagW3 mp) B) * eval f' A :=
            sub_eq_zero.mp hOm_f'
          have hsq : eval f' B * (eval f' B * (eval f B * eval f (pderiv (lagW3 mp) A) -
              eval f (pderiv (lagW3 mp) B) * eval f A)) = 0 := by
            linear_combination eval f B * eval f' B * hlin + eval f B * eval f B * hdB' -
              (eval f (pderiv (lagW3 mp) B) * eval f' B + eval f B * eval f' (pderiv (lagW3 mp) B)) * h0
          exact (mul_eq_zero.mp hsq).resolve_left hB'
    -- Now cancel the nonzero polynomial `aeval subUV (aeval subWX A)` (or `B`):
    let subUV : Vertex 4 → MvPolynomial (Vertex 4) K :=
      Function.update X (lagW1 u) (X (lagW1 v))
    let subWX : Vertex 4 → MvPolynomial (Vertex 4) K :=
      Function.update X (lagW1 w) (X (lagW1 x))
    have hprodA : aeval subUV (aeval subWX A) * aeval subUV (solveWronskian P (lagW3 mp)) = 0 := by
      apply mv_eq_zero_of_eval_eq_zero; intro g
      rw [map_mul, eval_aeval_eq, eval_aeval_eq, eval_aeval_eq]
      have h1 := (hmul_zero (fun q ↦ eval g (subUV q)) (by simp [subUV, Function.update_of_ne (fun h0 ↦ huv (lagW1_injective h0).symm)])).1
      have harg : (fun q ↦ eval (fun q' ↦ eval g (subUV q')) (subWX q)) =
          Function.update (fun q ↦ eval g (subUV q)) (lagW1 w) (eval g (subUV (lagW1 x))) := by
        funext q; by_cases hq : q = lagW1 w
        · subst hq; simp [subWX]
        · simp [subWX, hq]
      rw [harg]; exact h1
    have hprodB : aeval subUV (aeval subWX B) * aeval subUV (solveWronskian P (lagW3 mp)) = 0 := by
      apply mv_eq_zero_of_eval_eq_zero; intro g
      rw [map_mul, eval_aeval_eq, eval_aeval_eq, eval_aeval_eq]
      have h1 := (hmul_zero (fun q ↦ eval g (subUV q)) (by simp [subUV, Function.update_of_ne (fun h0 ↦ huv (lagW1_injective h0).symm)])).2
      have harg : (fun q ↦ eval (fun q' ↦ eval g (subUV q')) (subWX q)) =
          Function.update (fun q ↦ eval g (subUV q)) (lagW1 w) (eval g (subUV (lagW1 x))) := by
        funext q; by_cases hq : q = lagW1 w
        · subst hq; simp [subWX]
        · simp [subWX, hq]
      rw [harg]; exact h1
    have hOm_sub : aeval subUV (solveWronskian P (lagW3 mp)) = 0 := by
      rcases htop_ne with ⟨x₀, x₁, x₂, hAne⟩ | ⟨x₀, x₁, x₂, hBne⟩
      · have hAne' : aeval subUV (aeval subWX A) ≠ 0 := by
          intro h0
          obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAne
          have hev := congrArg (eval (topProfile x₀ x₁ x₂ y 0)) h0
          rw [map_zero, eval_aeval_eq, eval_aeval_eq] at hev
          have htp : (fun q ↦ eval (fun q' ↦ eval (topProfile x₀ x₁ x₂ y 0) (subUV q')) (subWX q)) =
              topProfile x₀ x₁ x₂ y 0 := by
            funext q
            have hw1 (j : Fin 4) : topProfile x₀ x₁ x₂ y 0 (lagW1 j) = x₁ := by
              simp [topProfile, weight_lagW1_eq j]
            by_cases hqw : q = lagW1 w
            · subst hqw; simp only [subWX, Function.update_self]
              by_cases hxu : lagW1 x = lagW1 u
              · rw [hxu]; simp [subUV, hw1]
              · simp [subUV, hxu, hw1]
            · simp only [subWX, Function.update_of_ne hqw, eval_X]
              by_cases hqu : q = lagW1 u
              · subst hqu; simp [subUV, hw1]
              · simp [subUV, hqu]
          rw [htp, ← eval_topA] at hev; exact hy hev
        exact (mul_eq_zero.mp hprodA).resolve_left hAne'
      · have hBne' : aeval subUV (aeval subWX B) ≠ 0 := by
          intro h0
          obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hBne
          have hev := congrArg (eval (topProfile x₀ x₁ x₂ y 0)) h0
          rw [map_zero, eval_aeval_eq, eval_aeval_eq] at hev
          have htp : (fun q ↦ eval (fun q' ↦ eval (topProfile x₀ x₁ x₂ y 0) (subUV q')) (subWX q)) =
              topProfile x₀ x₁ x₂ y 0 := by
            funext q
            have hw1 (j : Fin 4) : topProfile x₀ x₁ x₂ y 0 (lagW1 j) = x₁ := by
              simp [topProfile, weight_lagW1_eq j]
            by_cases hqw : q = lagW1 w
            · subst hqw; simp only [subWX, Function.update_self]
              by_cases hxu : lagW1 x = lagW1 u
              · rw [hxu]; simp [subUV, hw1]
              · simp [subUV, hxu, hw1]
            · simp only [subWX, Function.update_of_ne hqw, eval_X]
              by_cases hqu : q = lagW1 u
              · subst hqu; simp [subUV, hw1]
              · simp [subUV, hqu]
          rw [htp, eval_topFreeB] at hev
          have hup0 : Function.update (topProfile x₀ x₁ x₂ y 0) top4V 0 = topProfile x₀ x₁ x₂ y 0 := by
            funext q; by_cases hq : q = top4V
            · subst hq; simp [topProfile, weight_top4V_eq]
            · simp [hq]
          rw [hup0, ← eval_topB] at hev; exact hy hev
        exact (mul_eq_zero.mp hprodB).resolve_left hBne'
    intro f hfuv
    have hev := congrArg (eval f) hOm_sub
    rw [map_zero, eval_aeval_eq] at hev
    have hfarg : (fun q ↦ eval f (subUV q)) = f := by
      funext q; by_cases hqu : q = lagW1 u
      · subst hqu; simp [subUV, hfuv]
      · simp [subUV, hqu]
    rwa [hfarg] at hev
  -- Now instantiate `vandermonde_exists_w1_pair_indep` on `tri3 d`!
  rcases htri : tri3 d with ⟨a, b, c⟩
  dsimp only
  have hdist := tri3_distinct d a b c htri
  intro hab hac hbc
  rw [ZOf_w1PairIdx_iff hdist.2.2.2.1] at hab
  rw [ZOf_w1PairIdx_iff hdist.2.2.2.2.1] at hac
  rw [ZOf_w1PairIdx_iff hdist.2.2.2.2.2] at hbc
  rcases vandermonde_exists_w1_pair_indep hIrr hFS hMA htop_ne hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2 hab hac hbc with
    ha | hb | hc
  · refine ⟨0, ?_⟩
    have hsp : vandSplit d 0 = (a, b, c) := by simp [vandSplit, htri]
    rw [hsp]; exact htr hdist.2.2.2.2.2 hdist.2.2.2.1 hdist.2.2.2.2.1 ha
  · refine ⟨1, ?_⟩
    have hsp : vandSplit d 1 = (b, a, c) := by simp [vandSplit, htri]
    rw [hsp]; exact htr hdist.2.2.2.2.1 hdist.2.2.2.1.symm hdist.2.2.2.2.2 hb
  · refine ⟨2, ?_⟩
    have hsp : vandSplit d 2 = (c, a, b) := by simp [vandSplit, htri]
    rw [hsp]; exact htr hdist.2.2.2.1 hdist.2.2.2.2.1.symm hdist.2.2.2.2.2.symm hc

lemma no3_of_allDegCandidate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (m a : Fin 4) :
    let (x, y, z) := tri3 a
    ¬ (ZOf P (w1PairIdx a x) m ∧ ZOf P (w1PairIdx a y) m ∧ ZOf P (w1PairIdx a z) m) := by
  rcases htri : tri3 a with ⟨x, y, z⟩
  dsimp only
  have hdist := tri3_distinct a x y z htri
  rintro ⟨hx, hy, hz⟩
  rw [ZOf_w1PairIdx_iff hdist.1] at hx
  rw [ZOf_w1PairIdx_iff hdist.2.1] at hy
  rw [ZOf_w1PairIdx_iff hdist.2.2.1] at hz
  exact not_three_star_of_solveWronskian h.irreducible h.fullSupport h.multiAffine (lagW3_ne_top4V m)
    (fun h0 ↦ hdist.1 (lagW1_injective h0))
    (fun h0 ↦ hdist.2.1 (lagW1_injective h0))
    (fun h0 ↦ hdist.2.2.1 (lagW1_injective h0))
    (fun h0 ↦ hdist.2.2.2.1 (lagW1_injective h0))
    (fun h0 ↦ hdist.2.2.2.2.1 (lagW1_injective h0))
    (fun h0 ↦ hdist.2.2.2.2.2 (lagW1_injective h0)) hx hy hz

lemma exactY_symm {P : MvPolynomial (Vertex 4) K} {p : Fin 21} {m mp : Fin 4}
    (h : ExactYOf P p m mp) : ExactYOf P p mp m :=
  fun x₁ x₂ a heq ↦ h x₁ x₂ a heq.symm

lemma exactY_iff_eq {P : MvPolynomial (Vertex 4) K} {p : Fin 21} {u v : V10}
    (hp : pair21Set p = {u, v}) (huv : u ≠ v) (hside : u.isLeft = v.isLeft) {m mp : Fin 4} :
    ExactYOf P p m mp ↔
      ∀ a : Vertex 4 → K, a (v10Vertex u) = a (v10Vertex v) → a (lagW3 m) = a (lagW3 mp) →
        eval a P = 0 := by
  unfold ExactYOf; rw [hp]
  constructor
  · intro h a huv_eq hm_eq
    cases u with
    | inl a1 =>
      cases v with
      | inl b1 =>
        have h0 := h (a (lagW1 a1)) 0 a hm_eq
        have heq : pinProfile ({.inl a1, .inl b1} : Finset V10) (a (lagW1 a1)) 0 a = a := by
          funext w; unfold pinProfile; cases hw : v10OfVertex w with
          | none => rfl
          | some t =>
            have hww := v10Vertex_of_v10OfVertex hw
            cases t with
            | inl j =>
              dsimp only
              by_cases hm : (.inl j : V10) ∈ ({.inl a1, .inl b1} : Finset V10)
              · rw [ite_eq_left hm]; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at hm
                rcases hm with rfl | rfl
                · rw [← hww]; rfl
                · rw [← hww]; exact huv_eq
              · rw [ite_eq_right hm]
            | inr s => simp
        rwa [heq] at h0
      | inr _ => simp at hside
    | inr s1 =>
      cases v with
      | inl _ => simp at hside
      | inr s2 =>
        have h0 := h 0 (a (lagW2 s1)) a hm_eq
        have heq : pinProfile ({.inr s1, .inr s2} : Finset V10) 0 (a (lagW2 s1)) a = a := by
          funext w; unfold pinProfile; cases hw : v10OfVertex w with
          | none => rfl
          | some t =>
            have hww := v10Vertex_of_v10OfVertex hw
            cases t with
            | inl j => simp
            | inr s =>
              dsimp only
              by_cases hm : (.inr s : V10) ∈ ({.inr s1, .inr s2} : Finset V10)
              · rw [ite_eq_left hm]; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hm
                rcases hm with rfl | rfl
                · rw [← hww]; rfl
                · rw [← hww]; exact huv_eq
              · rw [ite_eq_right hm]
        rwa [heq] at h0
  · intro h x₁ x₂ a hm_eq
    apply h
    · rw [pinProfile_v10, pinProfile_v10, ite_eq_left (by simp), ite_eq_left (by simp)]
      cases u <;> cases v <;> simp at hside ⊢
    · rw [pinProfile_lagW3, pinProfile_lagW3]; exact hm_eq

/-- **No-2-Star for `ExactYOf` (`ex_no_star_of_allDegCandidate`)**:
For irreducible, full-support, multiaffine `P`, `P|_{y_m = y_{mp}}` is nonzero and multiaffine,
so it cannot vanish on two pairs sharing a vertex! -/
theorem ex_no_star_of_allDegCandidate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {p₁ p₂ : Fin 21} {m₁ mp₁ m₂ mp₂ : Fin 4}
    (hne1 : m₁ ≠ mp₁)
    (h1 : ExactYOf P p₁ m₁ mp₁) (h2 : ExactYOf P p₂ m₂ mp₂)
    (hm : (m₁ = m₂ ∧ mp₁ = mp₂) ∨ (m₁ = mp₂ ∧ mp₁ = m₂))
    (hsh : pairsShareElem p₁ p₂ = true) : False := by
  have h2' : ExactYOf P p₂ m₁ mp₁ := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exact exactY_symm h2
  -- Extract shared vertex `a` and two distinct neighbors `b₁, b₂` in `V10`:
  obtain ⟨a, b₁, b₂, hab1, hab2, hb12, hs1, hs2, hp1, hp2⟩ := pairsShareElem_extract p₁ p₂ hsh
  have h1eq := (exactY_iff_eq hp1 hab1 hs1).mp h1
  have h2eq := (exactY_iff_eq hp2 hab2 hs2).mp h2'
  -- Build `Q := aeval (update X (lagW3 m₁) (X (lagW3 mp₁))) P`: multiaffine in `v10Vertex a`, and nonzero!
  let subY : Vertex 4 → MvPolynomial (Vertex 4) K :=
    Function.update X (lagW3 m₁) (X (lagW3 mp₁))
  let Q : MvPolynomial (Vertex 4) K := aeval subY P
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    -- `(X (lagW3 m₁) - X (lagW3 mp₁)) ∣ P`, contradicting `Irreducible P` + `FullSupport P`!
    have hvan : ∀ f : Vertex 4 → K, f (lagW3 m₁) = f (lagW3 mp₁) → eval f P = 0 := fun f hfeq ↦ by
      have h0 := congrArg (eval f) hQ0
      rw [map_zero, eval_aeval_eq] at h0
      have harg : (fun v ↦ eval f (subY v)) = f := by
        funext v; by_cases hv : v = lagW3 m₁
        · subst hv; simp [subY, hfeq]
        · simp [subY, hv]
      rwa [harg] at h0
    have hvne : lagW3 m₁ ≠ lagW3 mp₁ := fun h0 ↦ hne1 (lagW3_injective h0)
    obtain ⟨R, hR⟩ := sub_X_dvd_of_eval_eq_zero hvne hvan
    have hnu : ¬ IsUnit (X (lagW3 m₁) - X (lagW3 mp₁) : MvPolynomial (Vertex 4) K) := by
      intro hu
      have h0 := hu.map (MvPolynomial.eval (fun _ : Vertex 4 ↦ (0 : K)))
      simp at h0
    have hRu : IsUnit R := (h.irreducible.isUnit_or_isUnit hR).resolve_left hnu
    have hRdeg : R.totalDegree = 0 := by
      obtain ⟨u, hu⟩ := hRu
      have hmul : R * (u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) = 1 := by rw [← hu]; exact Units.mul_inv u
      have hRne : R ≠ 0 := by rw [← hu]; exact Units.ne_zero u
      have hinvne : ((u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) : MvPolynomial (Vertex 4) K) ≠ 0 := Units.ne_zero u⁻¹
      by_contra hpos
      have hpos' : 0 < R.totalDegree := Nat.pos_of_ne_zero hpos
      rw [MvPolynomial.totalDegree] at hpos'
      obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ R.support, 0 < m.sum (fun _ e ↦ e) := by
        by_contra hall; push Not at hall
        have := Finset.sup_le fun m hm ↦ hall m hm
        omega
      obtain ⟨w, hwm⟩ : ∃ w, w ∈ m.support := by
        by_contra hempty
        have hm0 : m = 0 := Finsupp.support_eq_empty.mp
          (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hempty ⟨w, hw⟩)
        simp [hm0] at hmpos
      have hdeg_pos : 0 < R.degreeOf w :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm))
          (monomial_le_degreeOf w hm)
      have hmul_deg := degreeOf_mul_eq hRne hinvne (n := w)
      rw [hmul, degreeOf_one] at hmul_deg; omega
    have hRC : R = C (R.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hRdeg
    have hnot : top4V ∉ P.vars := by
      rw [hR, hRC]
      intro hw
      have h1 := vars_mul (X (lagW3 m₁) - X (lagW3 mp₁)) (C (R.coeff 0)) hw
      rw [vars_C, Finset.union_empty, sub_eq_add_neg] at h1
      have h2 := vars_add_subset (X (lagW3 m₁) : MvPolynomial (Vertex 4) K) (-X (lagW3 mp₁)) h1
      rw [vars_neg] at h2
      simp [vars_X, (lagW3_ne_top4V m₁).symm, (lagW3_ne_top4V mp₁).symm] at h2
    exact hnot (h.fullSupport top4V)
  have hQ_deg : Q.degreeOf (v10Vertex a) ≤ 1 := by
    have hsub_ne (v : Vertex 4) (hv : v ≠ v10Vertex a) : (subY v).degreeOf (v10Vertex a) = 0 := by
      dsimp only [subY]; by_cases hvm : v = lagW3 m₁
      · subst hvm; rw [Function.update_self, degreeOf_X, ite_eq_right (v10Vertex_ne_lagW3 a mp₁)]
      · rw [Function.update_of_ne hvm, degreeOf_X, ite_eq_right hv.symm]
    have hsub_eq : (subY (v10Vertex a)).degreeOf (v10Vertex a) ≤ 1 := by
      dsimp only [subY]; rw [Function.update_of_ne (v10Vertex_ne_lagW3 a m₁), degreeOf_X]; simp
    have hle : ∀ S : MvPolynomial (Vertex 4) K, (aeval subY S).degreeOf (v10Vertex a) ≤ S.degreeOf (v10Vertex a) := by
      intro S
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
      rw [aeval_def, eval₂_eq'] at hd
      obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (support_sum hd)
      have hdeg_term : (C (S.coeff m) * ∏ i ∈ m.support, subY i ^ m i).degreeOf (v10Vertex a) ≤ m (v10Vertex a) := by
        have h1 := degreeOf_mul_le (v10Vertex a) (C (S.coeff m)) (∏ i ∈ m.support, subY i ^ m i)
        rw [degreeOf_C, zero_add] at h1
        have hprod : ∀ s : Finset (Vertex 4),
            (∏ i ∈ s, subY i ^ m i).degreeOf (v10Vertex a) ≤ ∑ i ∈ s, (if i = v10Vertex a then m i else 0) := by
          intro s; induction s using Finset.induction with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.prod_insert hx, Finset.sum_insert hx]
            have hm1 := degreeOf_mul_le (v10Vertex a) (subY x ^ m x) (∏ i ∈ s, subY i ^ m i)
            have hp1 : (subY x ^ m x).degreeOf (v10Vertex a) ≤ m x * (subY x).degreeOf (v10Vertex a) := by
              induction (m x) with
              | zero => simp
              | succ n ihn =>
                rw [pow_succ]; have := degreeOf_mul_le (v10Vertex a) (subY x ^ n) (subY x)
                have : (n + 1) * (subY x).degreeOf (v10Vertex a) = n * (subY x).degreeOf (v10Vertex a) + (subY x).degreeOf (v10Vertex a) := by ring
                omega
            by_cases hxa : x = v10Vertex a
            · subst hxa; simp only [↓reduceIte]; have := Nat.mul_le_mul_left (m (v10Vertex a)) hsub_eq; omega
            · simp only [hxa, ↓reduceIte, zero_add]; rw [hsub_ne x hxa, mul_zero] at hp1; omega
        have hsum_le : (∑ i ∈ m.support, if i = v10Vertex a then m i else 0) ≤ m (v10Vertex a) := by
          by_cases hmem : v10Vertex a ∈ m.support
          · rw [Finset.sum_ite_eq' m.support (v10Vertex a) m, ite_eq_left hmem]
          · rw [Finset.sum_ite_eq' m.support (v10Vertex a) m, ite_eq_right hmem]; exact Nat.zero_le _
        exact h1.trans ((hprod m.support).trans hsum_le)
      change d (v10Vertex a) ≤ S.degreeOf (v10Vertex a)
      have hdm' : d ∈ (C (S.coeff m) * ∏ i ∈ m.support, subY i ^ m i).support := by
        have hpeq : (∏ i : Vertex 4, subY i ^ m i) = ∏ i ∈ m.support, subY i ^ m i :=
          (Finset.prod_subset (Finset.subset_univ m.support) (fun v _ hnv ↦ by
            simp [Finsupp.notMem_support_iff.mp hnv])).symm
        rwa [← hpeq]
      exact (monomial_le_degreeOf (v10Vertex a) hdm').trans (hdeg_term.trans (monomial_le_degreeOf (v10Vertex a) hm))
    exact (hle P).trans (h.multiAffine (v10Vertex a))
  have hQ_van (b : V10) (hb : ∀ f : Vertex 4 → K, f (v10Vertex a) = f (v10Vertex b) → f (lagW3 m₁) = f (lagW3 mp₁) → eval f P = 0) :
      ∀ f : Vertex 4 → K, f (v10Vertex a) = f (v10Vertex b) → eval f Q = 0 := fun f hfab ↦ by
    dsimp only [Q]; rw [eval_aeval_eq]
    apply hb
    · simp only [subY, Function.update_of_ne (v10Vertex_ne_lagW3 a m₁),
        Function.update_of_ne (v10Vertex_ne_lagW3 b m₁), eval_X]; exact hfab
    · simp [subY, Function.update_of_ne (fun h0 ↦ hne1 (lagW3_injective h0.symm))]
  exact hQ_ne (not_two_star_of_multiaffine
    (fun h0 ↦ hab1 (v10Vertex_injective h0))
    (fun h0 ↦ hab2 (v10Vertex_injective h0))
    (fun h0 ↦ hb12 (v10Vertex_injective h0))
    hQ_deg (hQ_van b₁ h1eq) (hQ_van b₂ h2eq))

end PartnerAndVandermonde

section BlowupEngine

/-! ## Section 3: `exists_upperW_ne_zero_updating_private_edges`, `clearEval`, `indet_blowup_dichotomy` -/

variable {K : Type*} [Field K]

private lemma weight_insertNth_true_eq' (k₁ : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k₁ true v) = Cube.weight v + 1 := by
  revert k₁ v; decide

private lemma missCoord_insertNth_true_lagW3' (k₁ : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k₁ true (lagW3 m)) = k₁.succAbove m := by
  revert k₁ m; decide

private lemma weight_cases' (v : Vertex 5) :
    Cube.weight v < 4 ∨ Cube.weight v = 4 ∨ v = top5V := by
  revert v; decide

private lemma weight_insertNth_true_top4V' (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide

private lemma upperN4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (Cube.InitialVertex 4) K)
    (k : Fin 5) : upperN4 Q c k top4V = c := by
  unfold upperN4; simp [weight_insertNth_true_top4V' k]

private lemma upperD4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (Cube.InitialVertex 4) K)
    (k : Fin 5) : upperD4 Q c k top4V = c := by
  unfold upperD4; simp [weight_insertNth_true_top4V' k]

private lemma upperN4_of_ne_top4V' (Q : (Vertex 4 → K) → K)
    (c₁ c₂ : MvPolynomial (Cube.InitialVertex 4) K) (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperN4 Q c₁ k v = upperN4 Q c₂ k v := by
  unfold upperN4
  rcases weight_cases' (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp [hw3]
  · simp [hw4]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

private lemma upperD4_of_ne_top4V' (Q : (Vertex 4 → K) → K)
    (c₁ c₂ : MvPolynomial (Cube.InitialVertex 4) K) (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperD4 Q c₁ k v = upperD4 Q c₂ k v := by
  unfold upperD4
  rcases weight_cases' (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp [hw3]
  · simp [hw4]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

private lemma homog4_slope4_of_scaled' {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {n d f : Vertex 4 → K} (hnT : n top4V = 1) (hdT : d top4V = 0)
    (hmatch : ∀ v : Vertex 4, v ≠ top4V → n v = d v * f v) :
    homog4 Q n d = (∏ v ∈ Finset.univ.erase top4V, d v) * slope4 Q f := by
  have hsp := homog4_split_slot Q (Function.update n top4V 1) (Function.update d top4V 1) top4V
  simp only [Function.update_self, one_mul, Function.update_idem] at hsp
  have h1 : Function.update n top4V 1 = n := funext fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; simp [hnT]
    · simp [hv]
  have h2 : Function.update d top4V 0 = d := funext fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; simp [hdT]
    · simp [hv]
  rw [h1, h2] at hsp
  have hsc1 := homog4_scaled hQ (n := n) (d := Function.update d top4V 1)
    (f := Function.update f top4V 1) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [hnT]
      · simp [hv, hmatch v hv])
  have hsc0 := homog4_scaled hQ (n := Function.update n top4V 0) (d := Function.update d top4V 1)
    (f := Function.update f top4V 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hmatch v hv])
  have hprod : (∏ v : Vertex 4, Function.update d top4V 1 v) = ∏ v ∈ Finset.univ.erase top4V, d v := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), Function.update_self, one_mul]
    exact Finset.prod_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
  rw [hprod] at hsc1 hsc0
  unfold slope4; linear_combination -hsp + hsc1 - hsc0

private lemma eval_aeval_poly' {σ : Type*} (ε : K) (f : σ → Polynomial K) (Q : MvPolynomial σ K) :
    (aeval f Q).eval ε = eval (fun w ↦ (f w).eval ε) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

private lemma degreeOf_solveWronskian_top4V' {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (v₀ : Vertex 4) :
    (solveWronskian P v₀).degreeOf top4V = 0 := by
  have h1 : (pderiv top4V P).degreeOf top4V = 0 := by
    apply degreeOf_eq_zero_of_forall_support'; intro d hd
    have hm : d + Finsupp.single top4V 1 ∈ P.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    have hle := (monomial_le_degreeOf top4V hm).trans (hMA top4V)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hB0 : (topFreeB P).degreeOf top4V = 0 := by
    unfold topFreeB
    let sub0 : Vertex 4 → MvPolynomial (Vertex 4) K := Function.update X top4V (C 0)
    have hstep : ∀ S : MvPolynomial (Vertex 4) K, (aeval sub0 S).degreeOf top4V = 0 := by
      intro S; induction S using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add]; have := degreeOf_add_le top4V (aeval sub0 p) (aeval sub0 q); omega
      | mul_X p v hp =>
        rw [map_mul, aeval_X]
        by_cases hv : v = top4V
        · subst hv; simp [sub0]
        · rw [show sub0 v = X v by simp [sub0, hv]]
          have := degreeOf_mul_le top4V (aeval sub0 p) (X v)
          rw [degreeOf_X, ite_eq_right (Ne.symm hv)] at this; omega
    exact hstep P
  have h3 : (pderiv v₀ (topFreeB P)).degreeOf top4V = 0 := by
    have := (degreeOf_pderiv_le' (topFreeB P) v₀ top4V).trans hB0.le; omega
  have h4 : (pderiv v₀ (pderiv top4V P)).degreeOf top4V = 0 := by
    have := (degreeOf_pderiv_le' (pderiv top4V P) v₀ top4V).trans h1.le; omega
  unfold solveWronskian
  have hsub := degreeOf_sub_le top4V (topFreeB P * pderiv v₀ (pderiv top4V P)) (pderiv v₀ (topFreeB P) * pderiv top4V P)
  have hm1 := (degreeOf_mul_le top4V (topFreeB P) (pderiv v₀ (pderiv top4V P))).trans (by rw [hB0, h4])
  have hm2 := (degreeOf_mul_le top4V (pderiv v₀ (topFreeB P)) (pderiv top4V P)).trans (by rw [h3, h1])
  omega

/-- Upper-face `k₁` initialization of vertices of weight `< 3`. -/
def upperInit5 (k₁ : Fin 5) (v : Vertex 4) (hv : Cube.weight v < 3) : Cube.InitialVertex 4 :=
  ⟨Fin.insertNth k₁ true v, by have := weight_insertNth_true_eq' k₁ v; omega⟩

/-- **Universal Private-Edge `upperW` Nonvanishing Lemma (`exists_upperW_ne_zero_updating_private_edges`)**:
Given `k₁ ≠ k₂ : Fin 5` and ANY `a₀ : InitialData 4 K` where:
1. `solveWronskian P (lagW3 (slotOfFace k₁ k₂))` does not vanish identically when weights `< 3` are fixed to
   upper face `k₁` of `a₀` and weight-3 slots are free, AND
2. for every `m ≠ slotOfFace k₁ k₂`, `eval a₀ (lowerOmega P k₁ (k₁.succAbove m)) ≠ 0`,
then modifying **ONLY** the 3 private weight-3 edges `wEdge5 k₁ (k₁.succAbove m)` (`m ≠ slotOfFace k₁ k₂`)
yields `a : InitialData 4 K` with `eval a (upperW (polyFn P) k₁ k₂) ≠ 0`! -/
theorem exists_upperW_ne_zero_updating_private_edges [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) (a₀ : Cube.InitialData 4 K)
    (hU_ne : ∃ z₀ : Fin 4 → K,
      eval (fun v ↦ if hv : Cube.weight v < 3 then a₀ (upperInit5 k₁ v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0)
        (solveWronskian P (lagW3 (slotOfFace k₁ k₂))) ≠ 0)
    (hOm_ne : ∀ m ∈ Finset.univ.erase (slotOfFace k₁ k₂),
      eval a₀ (lowerOmega P k₁ (k₁.succAbove m)) ≠ 0) :
    ∃ a : Cube.InitialData 4 K,
      (∀ w : Cube.InitialVertex 4,
        (∀ m ∈ Finset.univ.erase (slotOfFace k₁ k₂),
          w ≠ wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) → a w = a₀ w) ∧
      eval a (upperW (polyFn P) k₁ k₂) ≠ 0 := by
  have _ := hne
  classical
  set v₀ := lagW3 (slotOfFace k₁ k₂)
  set W := solveWronskian P v₀
  let remW3 : Finset (Fin 4) := Finset.univ.erase (slotOfFace k₁ k₂)
  let R : MvPolynomial (Fin 4) K :=
    aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then C (a₀ (upperInit5 k₁ v hv))
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) W
  have hR_ne : R ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := hU_ne
    intro h0
    have hev := congrArg (eval z₀) h0
    rw [map_zero] at hev; dsimp only [R] at hev; rw [eval_aeval_eq] at hev
    have hfun : (fun v ↦ eval z₀ (if hv : Cube.weight v < 3 then C (a₀ (upperInit5 k₁ v hv))
        else if Cube.weight v = 3 then X (lagW3Idx v) else 0)) =
        (fun v ↦ if hv : Cube.weight v < 3 then a₀ (upperInit5 k₁ v hv)
          else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) := by
      funext v; split_ifs <;> simp
    rw [hfun] at hev; exact hz₀ hev
  have hmob (m : Fin 4) (hm : m ∈ remW3) :
      ∃ y_bad : K, ∀ y : K, y ≠ y_bad →
        ∃ t : K,
          eval (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) t)
            (lowerA4 (polyFn P) (k₁.succAbove m)) ≠ 0 ∧
          -eval (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) t)
            (lowerB4 (polyFn P) (k₁.succAbove m)) =
          y * eval (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) t)
            (lowerA4 (polyFn P) (k₁.succAbove m)) := by
    set j := k₁.succAbove m
    have hne_j : k₁ ≠ j := (Fin.succAbove_ne k₁ m).symm
    set v_j := lagW3 (slotOfFace j k₁)
    set f := lower4 a₀ j
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    have hOm := hOm_ne m hm
    rw [← eval_lowerOmega_update_wEdge5 hMA hne_j a₀ 0, eval_lowerOmega, lower4_update_wEdge5 hne_j] at hOm
    have hdA0 : eval (Function.update f v_j 0) (pderiv v_j (pderiv top4V P)) =
        eval f (pderiv v_j (pderiv top4V P)) := by
      rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
    have hdB0 : eval (Function.update f v_j 0) (pderiv v_j (topFreeB P)) =
        eval f (pderiv v_j (topFreeB P)) := by
      rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]; simp
    dsimp only [v_j, f] at hdA0 hdB0
    simp only [solveWronskian, map_sub, map_mul, hdA0, hdB0] at hOm
    obtain ⟨yb, hyb⟩ := mobius_range_cofinite hOm
    refine ⟨yb, fun y hy ↦ ?_⟩
    obtain ⟨t, ht1, ht2⟩ := hyb y hy
    refine ⟨t, ?_, ?_⟩
    · rw [eval_lowerA4_eq_pderiv hMA, lower4_update_wEdge5 hne_j]
      have h1 := eval_update_of_degreeOf_le_one (hAMA v_j) f t
      have heq : eval (Function.update f v_j t) (pderiv top4V P) =
          eval (Function.update f v_j 0) (pderiv top4V P) + eval f (pderiv v_j (pderiv top4V P)) * t := by
        linear_combination h1
      dsimp only [v_j, f] at heq; rw [heq]; exact ht1
    · rw [eval_lowerA4_eq_pderiv hMA, eval_lowerB4_eq_topFreeB hMA, lower4_update_wEdge5 hne_j]
      have h1 := eval_update_of_degreeOf_le_one (hAMA v_j) f t
      have h2 := eval_update_of_degreeOf_le_one (hBMA v_j) f t
      dsimp only [v_j, f] at h1 h2; linear_combination ht2 - h2 - y * h1
  let y_bad : Fin 4 → K := fun m ↦ if hm : m ∈ remW3 then Classical.choose (hmob m hm) else 0
  have hprod_ne : R * ∏ m ∈ remW3, (X m - C (y_bad m)) ≠ 0 :=
    mul_ne_zero hR_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
      intro h0; have h1 := congrArg (eval (fun _ ↦ y_bad m + 1)) h0; simp at h1)
  obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hy
  have hyR : eval y R ≠ 0 := left_ne_zero_of_mul hy
  have hy_ne : ∀ m ∈ remW3, y m ≠ y_bad m := fun m hm ↦
    sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) m hm)
  have ht_ex (m : Fin 4) (hm : m ∈ remW3) :=
    Classical.choose_spec (hmob m hm) (y m) (by simpa only [y_bad, hm, ↓reduceDIte] using hy_ne m hm)
  let t_val (m : Fin 4) (hm : m ∈ remW3) : K := Classical.choose (ht_ex m hm)
  have he_inj : ∀ m₁ ∈ remW3, ∀ m₂ ∈ remW3,
      wEdge5 k₁ (k₁.succAbove m₁) (Fin.succAbove_ne k₁ m₁).symm =
      wEdge5 k₁ (k₁.succAbove m₂) (Fin.succAbove_ne k₁ m₂).symm → m₁ = m₂ := by
    intro m₁ _ m₂ _ heq
    have h1 := congrArg (fun w : Cube.InitialVertex 4 ↦ w.1 (k₁.succAbove m₁)) heq
    simp only [wEdge5, ne_eq, decide_eq_decide] at h1
    by_contra hne12
    exact (h1.mpr ⟨Fin.succAbove_ne k₁ m₁, fun h ↦ hne12 (k₁.succAbove_right_injective h)⟩).2 trivial
  let a : Cube.InitialData 4 K := fun w ↦
    if h : ∃ m : Fin 4, ∃ hm : m ∈ remW3,
        wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm = w
    then t_val (Classical.choose h) (Classical.choose_spec h).1
    else a₀ w
  refine ⟨a, fun w hw ↦ ?_, ?_⟩
  · dsimp only [a]; split_ifs with hex
    · obtain ⟨m, hm, heq⟩ := hex; exact absurd heq.symm (hw m hm)
    · rfl
  · have ha_upper (v : Vertex 4) (hv : Cube.weight v < 3) : a (upperInit5 k₁ v hv) = a₀ (upperInit5 k₁ v hv) := by
      dsimp only [a]; split_ifs with hex
      · obtain ⟨m, _, heq⟩ := hex
        exact absurd heq.symm (wEdge5_ne_upperInit (Fin.succAbove_ne k₁ m).symm v (upperInit5 k₁ v hv).2)
      · rfl
    have ha_lower (m : Fin 4) (hm : m ∈ remW3) :
        lower4 a (k₁.succAbove m) =
          lower4 (Function.update a₀ (wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm) (t_val m hm))
            (k₁.succAbove m) := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
      · have hlt : Cube.weight (Fin.insertNth (k₁.succAbove m) false v) < 4 :=
          weight_insertNth_false_lt (k₁.succAbove m) v hv
        simp only [lower4, ext0, hlt, ↓reduceDIte]
        set w := (⟨Fin.insertNth (k₁.succAbove m) false v, hlt⟩ : Cube.InitialVertex 4)
        by_cases hw : w = wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm
        · rw [hw, Function.update_self]; dsimp only [a]
          have hex : ∃ m' : Fin 4, ∃ hm' : m' ∈ remW3,
              wEdge5 k₁ (k₁.succAbove m') (Fin.succAbove_ne k₁ m').symm =
              wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm := ⟨m, hm, rfl⟩
          simp only [hex, ↓reduceDIte]
          have heqm := he_inj _ (Classical.choose_spec hex).1 m hm (Classical.choose_spec hex).2
          have ht_congr : ∀ {m₁ m₂ : Fin 4} (h₁ : m₁ ∈ remW3) (h₂ : m₂ ∈ remW3), m₁ = m₂ → t_val m₁ h₁ = t_val m₂ h₂ := by
            intro m₁ m₂ h₁ h₂ h; subst h; rfl
          exact ht_congr (Classical.choose_spec hex).1 hm heqm
        · rw [Function.update_of_ne hw]; dsimp only [a]; split_ifs with hex
          · obtain ⟨m', hm', heq⟩ := hex; exfalso
            by_cases hm'm : m' = m
            · subst hm'm; exact hw heq.symm
            · exact wEdge5_ne_lowerInit_of_ne (Fin.succAbove_ne k₁ m').symm (Fin.succAbove_ne k₁ m)
                (fun h ↦ hm'm (k₁.succAbove_right_injective h).symm) v hv heq.symm
          · rfl
    have hlA_ne (m : Fin 4) (hm : m ∈ remW3) : eval a (lowerA4 (polyFn P) (k₁.succAbove m)) ≠ 0 := by
      rw [eval_lowerA4_eq_pderiv hMA, ha_lower m hm, ← eval_lowerA4_eq_pderiv hMA]
      exact (Classical.choose_spec (ht_ex m hm)).1
    have hlB_eq (m : Fin 4) (hm : m ∈ remW3) :
        -eval a (lowerB4 (polyFn P) (k₁.succAbove m)) =
          y m * eval a (lowerA4 (polyFn P) (k₁.succAbove m)) := by
      rw [eval_lowerA4_eq_pderiv hMA, eval_lowerB4_eq_topFreeB hMA, ha_lower m hm,
        ← eval_lowerA4_eq_pderiv hMA, ← eval_lowerB4_eq_topFreeB hMA]
      exact (Classical.choose_spec (ht_ex m hm)).2
    let u_prof : Vertex 4 → K := fun v ↦
      if hv : Cube.weight v < 3 then a₀ (upperInit5 k₁ v hv)
      else if Cube.weight v = 3 then y (lagW3Idx v)
      else 0
    have hD_prod_ne : (∏ v ∈ (Finset.univ.erase top4V).erase v₀, eval a (upperD4 (polyFn P) 1 k₁ v)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
        have hv_ne0 : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        have hv_neT : v ≠ top4V := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        unfold upperD4
        rcases weight_cases' (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceIte, map_one]; exact one_ne_zero
        · simp only [hw4, lt_irrefl, ↓reduceIte]
          have hv3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' k₁ v; omega
          have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
          have hm_mem : lagW3Idx v ∈ remW3 := Finset.mem_erase.mpr ⟨fun h ↦ hv_ne0 (by rw [hv_eq, h]), Finset.mem_univ _⟩
          have hmiss : missCoord (Fin.insertNth k₁ true v) = k₁.succAbove (lagW3Idx v) := by
            conv_lhs => rw [hv_eq]; exact missCoord_insertNth_true_lagW3' k₁ (lagW3Idx v)
          rw [hmiss]; exact hlA_ne _ hm_mem
        · exact absurd ((insertNth_eq_top5_iff k₁ true v).mp hw5).2 hv_neT
    have hmatch_other (v : Vertex 4) (hvT : v ≠ top4V) (hv0 : v ≠ v₀) :
        eval a (upperN4 (polyFn P) 0 k₁ v) = eval a (upperD4 (polyFn P) 1 k₁ v) * u_prof v := by
      unfold upperN4 upperD4
      rcases weight_cases' (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
      · have hlt3 : Cube.weight v < 3 := by have := weight_insertNth_true_eq' k₁ v; omega
        simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, u_prof, hlt3]
        exact ha_upper v hlt3
      · have hv3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' k₁ v; omega
        have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        have hm_mem : lagW3Idx v ∈ remW3 := Finset.mem_erase.mpr ⟨fun h ↦ hv0 (by rw [hv_eq, h]), Finset.mem_univ _⟩
        have hmiss : missCoord (Fin.insertNth k₁ true v) = k₁.succAbove (lagW3Idx v) := by
          conv_lhs => rw [hv_eq]; exact missCoord_insertNth_true_lagW3' k₁ (lagW3Idx v)
        simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hmiss, u_prof, hv3]
        rw [hlB_eq _ hm_mem]; ring
      · exact absurd ((insertNth_eq_top5_iff k₁ true v).mp hw5).2 hvT
    set D_prod := ∏ v ∈ (Finset.univ.erase top4V).erase v₀, eval a (upperD4 (polyFn P) 1 k₁ v)
    have hQ := multiAffine4_polyFn hMA
    have hD_prod_eq_B (d0 : K) :
        (∏ v : Vertex 4, eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ (C d0) v)) = d0 * D_prod := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
      have hT : eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ (C d0) top4V) = 1 := by
        rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperD4_top4V', map_one]
      rw [hT, one_mul]
      have hv0_mem : v₀ ∈ Finset.univ.erase top4V := Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase top4V) _ hv0_mem, Function.update_self, eval_C]
      congr 1; exact Finset.prod_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
    have hB0_ev : eval a (upperB0 (polyFn P) k₁ k₂) = D_prod * eval (Function.update u_prof v₀ 0) (topFreeB P) := by
      rw [upperB0, eval_homog4]
      have hsc := homog4_scaled hQ
        (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v))
        (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v))
        (f := Function.update (Function.update u_prof v₀ 0) top4V 0) (fun v ↦ by
          by_cases hvT : v = top4V
          · subst hvT; rw [Function.update_of_ne (lagW3_ne_top4V _).symm, Function.update_of_ne (lagW3_ne_top4V _).symm,
              upperN4_top4V', upperD4_top4V', Function.update_self]; simp
          · by_cases hv0 : v = v₀
            · subst hv0; rw [Function.update_of_ne (lagW3_ne_top4V _), Function.update_self, Function.update_self,
                Function.update_self]; simp
            · simp only [Function.update_of_ne hvT, Function.update_of_ne hv0]; exact hmatch_other v hvT hv0)
      rw [hsc, eval_topFreeB]
      have hp := hD_prod_eq_B 1; simp only [map_one, one_mul] at hp; rw [hp]; rfl
    have hB1_ev : eval a (upperB1 (polyFn P) k₁ k₂) = D_prod * eval u_prof (pderiv v₀ (topFreeB P)) := by
      rw [upperB1, eval_homog4]
      have hsp := homog4_split_slot (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) v₀
      simp only [Function.update_self, map_one, one_mul] at hsp
      have hsub : homog4 (polyFn P)
          (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
          (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 0 v)) =
        homog4 (polyFn P)
          (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
          (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) -
        homog4 (polyFn P)
          (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v))
          (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) := by
        have hfu1 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 0 =
            fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        have hfu2 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 0 =
            fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 0 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        have hfu3 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 1 =
            fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        have hfu4 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 1 =
            fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        rw [hfu1, hfu2, hfu3, hfu4] at hsp; linear_combination -hsp
      rw [hsub]
      have hsc1 := homog4_scaled hQ
        (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 1 v))
        (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v))
        (f := Function.update (Function.update u_prof v₀ 1) top4V 0) (fun v ↦ by
          by_cases hvT : v = top4V
          · subst hvT; rw [Function.update_of_ne (lagW3_ne_top4V _).symm, Function.update_of_ne (lagW3_ne_top4V _).symm,
              upperN4_top4V', upperD4_top4V', Function.update_self]; simp
          · by_cases hv0 : v = v₀
            · subst hv0; rw [Function.update_of_ne (lagW3_ne_top4V _), Function.update_self, Function.update_self,
                Function.update_self]; simp
            · simp only [Function.update_of_ne hvT, Function.update_of_ne hv0]; exact hmatch_other v hvT hv0)
      have hsc0 := homog4_scaled hQ
        (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 0 k₁) v₀ 0 v))
        (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 1 k₁) v₀ 1 v))
        (f := Function.update (Function.update u_prof v₀ 0) top4V 0) (fun v ↦ by
          by_cases hvT : v = top4V
          · subst hvT; rw [Function.update_of_ne (lagW3_ne_top4V _).symm, Function.update_of_ne (lagW3_ne_top4V _).symm,
              upperN4_top4V', upperD4_top4V', Function.update_self]; simp
          · by_cases hv0 : v = v₀
            · subst hv0; rw [Function.update_of_ne (lagW3_ne_top4V _), Function.update_self, Function.update_self,
                Function.update_self]; simp
            · simp only [Function.update_of_ne hvT, Function.update_of_ne hv0]; exact hmatch_other v hvT hv0)
      rw [hsc1, hsc0]
      have hp := hD_prod_eq_B 1; simp only [map_one, one_mul] at hp; rw [hp]
      rw [eval_pderiv_of_isMultiAffine (isMultiAffine_topFreeB hMA), eval_topFreeB, eval_topFreeB]
      dsimp only [polyFn]; ring
    have hA0_ev : eval a (upperA0 (polyFn P) k₁ k₂) = D_prod * eval (Function.update u_prof v₀ 0) (pderiv top4V P) := by
      rw [upperA0, eval_homog4]
      have hsc := homog4_slope4_of_scaled' hQ
        (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 0 v))
        (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v))
        (f := Function.update u_prof v₀ 0)
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperN4_top4V', map_one])
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperD4_top4V', map_zero])
        (fun v hvT ↦ by
          by_cases hv0 : v = v₀
          · subst hv0; simp
          · simp only [Function.update_of_ne hv0]
            rw [upperN4_of_ne_top4V' _ 1 0 k₁ hvT, upperD4_of_ne_top4V' _ 0 1 k₁ hvT]
            exact hmatch_other v hvT hv0)
      rw [hsc]
      have hpe : (∏ v ∈ Finset.univ.erase top4V, eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) = D_prod := by
        have hv0_mem : v₀ ∈ Finset.univ.erase top4V := Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase top4V) _ hv0_mem, Function.update_self, map_one, one_mul]
        exact Finset.prod_congr rfl fun v hv ↦ by
          have hv0 : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          have hvT : v ≠ top4V := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          rw [Function.update_of_ne hv0, upperD4_of_ne_top4V' _ 0 1 k₁ hvT]
      rw [hpe]; unfold slope4 polyFn
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (Function.update u_prof v₀ 0) 1
      have h0 := eval_update_of_degreeOf_le_one (hMA top4V) (Function.update u_prof v₀ 0) 0
      linear_combination D_prod * (h1 - h0)
    have hA1_ev : eval a (upperA1 (polyFn P) k₁ k₂) = D_prod * eval u_prof (pderiv v₀ (pderiv top4V P)) := by
      rw [upperA1, eval_homog4]
      have hsp := homog4_split_slot (polyFn P)
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v))
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) v₀
      simp only [Function.update_self, map_one, one_mul] at hsp
      have hsub : homog4 (polyFn P)
          (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v))
          (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 0 v)) =
        homog4 (polyFn P)
          (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v))
          (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) -
        homog4 (polyFn P)
          (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 0 v))
          (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) := by
        have hfu1 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 0 =
            fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 0 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        have hfu2 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 0 =
            fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 0 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        have hfu3 : Function.update (fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v)) v₀ 1 =
            fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        have hfu4 : Function.update (fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) v₀ 1 =
            fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v) := by
          funext v; by_cases hv : v = v₀ <;> simp [hv]
        rw [hfu1, hfu2, hfu3, hfu4] at hsp; linear_combination -hsp
      rw [hsub]
      have hsc1 := homog4_slope4_of_scaled' hQ
        (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 1 v))
        (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v))
        (f := Function.update u_prof v₀ 1)
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperN4_top4V', map_one])
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperD4_top4V', map_zero])
        (fun v hvT ↦ by
          by_cases hv0 : v = v₀
          · subst hv0; simp
          · simp only [Function.update_of_ne hv0]
            rw [upperN4_of_ne_top4V' _ 1 0 k₁ hvT, upperD4_of_ne_top4V' _ 0 1 k₁ hvT]
            exact hmatch_other v hvT hv0)
      have hsc0 := homog4_slope4_of_scaled' hQ
        (n := fun v ↦ eval a (Function.update (upperN4 (polyFn P) 1 k₁) v₀ 0 v))
        (d := fun v ↦ eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v))
        (f := Function.update u_prof v₀ 0)
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperN4_top4V', map_one])
        (by rw [Function.update_of_ne (lagW3_ne_top4V _).symm, upperD4_top4V', map_zero])
        (fun v hvT ↦ by
          by_cases hv0 : v = v₀
          · subst hv0; simp
          · simp only [Function.update_of_ne hv0]
            rw [upperN4_of_ne_top4V' _ 1 0 k₁ hvT, upperD4_of_ne_top4V' _ 0 1 k₁ hvT]
            exact hmatch_other v hvT hv0)
      rw [hsc1, hsc0]
      have hpe : (∏ v ∈ Finset.univ.erase top4V, eval a (Function.update (upperD4 (polyFn P) 0 k₁) v₀ 1 v)) = D_prod := by
        have hv0_mem : v₀ ∈ Finset.univ.erase top4V := Finset.mem_erase.mpr ⟨lagW3_ne_top4V _, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase top4V) _ hv0_mem, Function.update_self, map_one, one_mul]
        exact Finset.prod_congr rfl fun v hv ↦ by
          have hv0 : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          have hvT : v ≠ top4V := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          rw [Function.update_of_ne hv0, upperD4_of_ne_top4V' _ 0 1 k₁ hvT]
      rw [hpe]; unfold slope4 polyFn
      have h1a := eval_update_of_degreeOf_le_one (hMA top4V) (Function.update u_prof v₀ 1) 1
      have h0a := eval_update_of_degreeOf_le_one (hMA top4V) (Function.update u_prof v₀ 0) 1
      have hpd := eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA) v₀ u_prof
      linear_combination D_prod * (h1a - h0a - hpd)
    -- Combine into `eval a (upperW (polyFn P) k₁ k₂) = D_prod ^ 2 * eval u_prof W`!
    have hW_eq : eval a (upperW (polyFn P) k₁ k₂) = D_prod ^ 2 * eval u_prof W := by
      unfold upperW; simp only [map_sub, map_mul, hB0_ev, hB1_ev, hA0_ev, hA1_ev]
      dsimp only [W, solveWronskian]; simp only [map_sub, map_mul]
      have hA_exp := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA v₀) u_prof (u_prof v₀)
      have hB_exp := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA v₀) u_prof (u_prof v₀)
      rw [Function.update_eq_self] at hA_exp hB_exp
      linear_combination D_prod ^ 2 * (eval u_prof (pderiv v₀ (topFreeB P)) * hA_exp -
        eval u_prof (pderiv v₀ (pderiv top4V P)) * hB_exp)
    rw [hW_eq]
    have huR : eval u_prof W = eval y R := by
      dsimp only [R]; rw [eval_aeval_eq]; congr 2; funext v
      dsimp only [u_prof]; split_ifs <;> simp
    rw [huR]
    exact mul_ne_zero (pow_ne_zero 2 hD_prod_ne) hyR

/-- Helper: evaluate a `MvPolynomial σ K` at a rational curve `w ↦ num w / den` (with `den : Polynomial K`),
clearing the denominator `den ^ totalDegree Q` into a `Polynomial K`! -/
noncomputable def clearEval {σ : Type*} [DecidableEq σ] (num : σ → Polynomial K) (den : Polynomial K)
    (Q : MvPolynomial σ K) : Polynomial K :=
  ∑ m ∈ Q.support,
    Polynomial.C (Q.coeff m) * den ^ (Q.totalDegree - ∑ v ∈ m.support, m v) *
    ∏ v ∈ m.support, (num v) ^ (m v)

lemma clearEval_eval [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (num : σ → Polynomial K) (den : Polynomial K) (Q : MvPolynomial σ K)
    (t : K) (hden : den.eval t ≠ 0) :
    (clearEval num den Q).eval t =
      (den.eval t) ^ Q.totalDegree * eval (fun v ↦ (num v).eval t / den.eval t) Q := by
  unfold clearEval
  rw [Polynomial.eval_finsetSum, MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_prod]
  have hle : (∑ v ∈ m.support, m v) ≤ Q.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  have hfin : (∏ i : σ, ((num i).eval t / den.eval t) ^ m i) =
      ∏ v ∈ m.support, ((num v).eval t / den.eval t) ^ m v :=
    (Finset.prod_subset (Finset.subset_univ m.support) (fun v _ hnv ↦ by
      simp [Finsupp.notMem_support_iff.mp hnv])).symm
  have hdiv : (∏ v ∈ m.support, ((num v).eval t / den.eval t) ^ m v) =
      (∏ v ∈ m.support, (num v).eval t ^ m v) / (den.eval t) ^ (∑ v ∈ m.support, m v) := by
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hfin, hdiv]
  have hpow : (den.eval t) ^ Q.totalDegree =
      (den.eval t) ^ (Q.totalDegree - ∑ v ∈ m.support, m v) * (den.eval t) ^ (∑ v ∈ m.support, m v) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hdp : (den.eval t) ^ (∑ v ∈ m.support, m v) ≠ 0 := pow_ne_zero _ hden
  rw [hpow]; field_simp [hdp]

/-- **Pointwise Indeterminate Blowup Dichotomy (`indet_blowup_dichotomy`)**:
For ANY `AllDegCandidate P`, ANY `k₀ : Fin 5`, ANY `m : Fin 4` (`s₀ := k₀.succAbove m`, `e := wEdge5 k₀ s₀`),
ANY `i : Fin 5` (`i ≠ k₀`), and ANY point `a₀ : InitialData 4 K` such that:
- `eval a₀ (lowerOmega P s₀ k₀) = 0`,
- `β_A := eval (lower4 a₀ k₀) (pderiv (lagW3 m) (pderiv top4V P)) ≠ 0`,
let `t₀ := -eval (Function.update (lower4 a₀ k₀) (lagW3 m) 0) (pderiv top4V P) / β_A` and
`a* := Function.update a₀ e t₀`.
Then:
- EITHER `(eval a* (upperA4 (polyFn P) k₀) = 0 ∧ eval a* (upperB4 (polyFn P) k₀) = 0)`,
- OR `eval a* (upperW (polyFn P) i k₀) = 0`! -/
theorem indet_blowup_dichotomy [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {k₀ : Fin 5} {m : Fin 4} {i : Fin 5} (hik : i ≠ k₀)
    (a₀ : Cube.InitialData 4 K)
    (hOm0 : eval a₀ (lowerOmega P (k₀.succAbove m) k₀) = 0)
    (hβA : eval (lower4 a₀ k₀) (pderiv (lagW3 m) (pderiv top4V P)) ≠ 0) :
    let s₀ := k₀.succAbove m
    let e := wEdge5 k₀ s₀ (Fin.succAbove_ne k₀ m).symm
    let t₀ := -eval (Function.update (lower4 a₀ k₀) (lagW3 m) 0) (pderiv top4V P) /
                eval (lower4 a₀ k₀) (pderiv (lagW3 m) (pderiv top4V P))
    let aStar := Function.update a₀ e t₀
    (eval aStar (upperA4 (polyFn P) k₀) = 0 ∧ eval aStar (upperB4 (polyFn P) k₀) = 0) ∨
    eval aStar (upperW (polyFn P) i k₀) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAMA := isMultiAffine_pderiv_top4V hMA
  have hBMA := isMultiAffine_topFreeB hMA
  set s₀ := k₀.succAbove m
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  set e := wEdge5 k₀ s₀ hks
  have he_symm : wEdge5 s₀ k₀ hks.symm = e := wEdge5_symm s₀ k₀ hks.symm
  have hsl : slotOfFace k₀ s₀ = m := slotOfFace_succAbove_self k₀ m
  set β_A0 := eval (lower4 a₀ k₀) (pderiv (lagW3 m) (pderiv top4V P))
  set α_A0 := eval (Function.update (lower4 a₀ k₀) (lagW3 m) 0) (pderiv top4V P)
  set t₀ := -α_A0 / β_A0
  set aStar := Function.update a₀ e t₀
  dsimp only
  -- Pick `a₁ : InitialData 4 K` where `eval a₁ (lowerOmega P s₀ k₀) ≠ 0`:
  obtain ⟨a₁, ha₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (lowerOmega_ne_zero h.irreducible h.fullSupport hMA s₀ k₀)
  -- Linear family `L : InitialVertex 4 → Polynomial K` from `aStar` (at `δ = 0`) to `a₁` (at `δ = 1`):
  let L : Cube.InitialVertex 4 → Polynomial K :=
    fun w ↦ Polynomial.C (aStar w) + Polynomial.C (a₁ w - aStar w) * Polynomial.X
  have hL_eval (w : Cube.InitialVertex 4) (δ : K) : (L w).eval δ = aStar w + (a₁ w - aStar w) * δ := by
    simp [L]
  let linePt (δ : K) : Cube.InitialData 4 K := fun w ↦ (L w).eval δ
  have hline0 : linePt 0 = aStar := funext fun w ↦ by simp [linePt, hL_eval]
  have hline1 : linePt 1 = a₁ := funext fun w ↦ by simp [linePt, hL_eval]
  -- Define `pOm(δ) := lowerOmega P s₀ k₀` along `L`, `pβA(δ)`, `pαA(δ)`, `pβB(δ)`, `pαB(δ)`:
  let pOm : Polynomial K := aeval L (lowerOmega P s₀ k₀)
  have hpOm_eval (δ : K) : pOm.eval δ = eval (linePt δ) (lowerOmega P s₀ k₀) := by
    dsimp only [pOm, linePt]; rw [eval_aeval_poly']
  have hpOm_ne : pOm ≠ 0 := fun h0 ↦ ha₁ (by
    have := congrArg (Polynomial.eval 1) h0; rwa [Polynomial.eval_zero, hpOm_eval, hline1] at this)
  have hpOm_0 : pOm.eval 0 = 0 := by
    rw [hpOm_eval, hline0]
    have h1 := eval_lowerOmega_update_wEdge5 hMA hks.symm a₀ t₀
    rw [he_symm] at h1; rw [h1]; exact hOm0
  set k := pOm.natTrailingDegree
  have hk_pos : 1 ≤ k := by
    by_contra hlt; have hk0 : k = 0 := by omega
    have hc : pOm.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hpOm_ne
    rw [hk0, Polynomial.coeff_zero_eq_eval_zero] at hc; exact hc hpOm_0
  have hOm_ck : pOm.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hpOm_ne
  -- Polynomials for `α_A(δ)`, `β_A(δ)`, `α_B(δ)`, `β_B(δ)` on `lower_{k₀}` with `e := 0`:
  let L_low (v : Vertex 4) : Polynomial K :=
    if hv : v = top4V then 0 else L ⟨Fin.insertNth k₀ false v, weight_insertNth_false_lt k₀ v hv⟩
  have hL_low_eval (δ : K) (v : Vertex 4) : (L_low v).eval δ = lower4 (linePt δ) k₀ v := by
    by_cases hv : v = top4V
    · subst hv; simp [L_low, lower4, ext0, weight_insertNth_false_top]
    · have hlt : Cube.weight (Fin.insertNth k₀ false v) < 4 := weight_insertNth_false_lt k₀ v hv
      simp [L_low, hv, lower4, ext0, hlt, linePt]
  let pβA : Polynomial K := aeval L_low (pderiv (lagW3 m) (pderiv top4V P))
  let pαA : Polynomial K := aeval (Function.update L_low (lagW3 m) 0) (pderiv top4V P)
  let pβB : Polynomial K := aeval L_low (pderiv (lagW3 m) (topFreeB P))
  let pαB : Polynomial K := aeval (Function.update L_low (lagW3 m) 0) (topFreeB P)
  have hpβA_eval (δ : K) : pβA.eval δ = eval (lower4 (linePt δ) k₀) (pderiv (lagW3 m) (pderiv top4V P)) := by
    dsimp only [pβA]; rw [eval_aeval_poly']; congr 2; funext v; exact hL_low_eval δ v
  have hpαA_eval (δ : K) : pαA.eval δ = eval (Function.update (lower4 (linePt δ) k₀) (lagW3 m) 0) (pderiv top4V P) := by
    dsimp only [pαA]; rw [eval_aeval_poly']; congr 2; funext v
    by_cases hv : v = lagW3 m <;> simp [hv, hL_low_eval]
  have hpβB_eval (δ : K) : pβB.eval δ = eval (lower4 (linePt δ) k₀) (pderiv (lagW3 m) (topFreeB P)) := by
    dsimp only [pβB]; rw [eval_aeval_poly']; congr 2; funext v; exact hL_low_eval δ v
  have hpαB_eval (δ : K) : pαB.eval δ = eval (Function.update (lower4 (linePt δ) k₀) (lagW3 m) 0) (topFreeB P) := by
    dsimp only [pαB]; rw [eval_aeval_poly']; congr 2; funext v
    by_cases hv : v = lagW3 m <;> simp [hv, hL_low_eval]
  have hpβA_0 : pβA.eval 0 = β_A0 := by
    rw [hpβA_eval, hline0]; dsimp only [aStar, β_A0]
    rw [← he_symm, lower4_update_wEdge5 hks.symm, hsl,
        eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]
    simp
  have hpβA_0_ne : pβA.eval 0 ≠ 0 := by rw [hpβA_0]; exact hβA
  have hpαA_0 : pαA.eval 0 = α_A0 := by
    rw [hpαA_eval, hline0]; dsimp only [aStar, α_A0]
    rw [← he_symm, lower4_update_wEdge5 hks.symm, hsl, Function.update_idem]
  -- Exact identity `pOm = pαB * pβA - pβB * pαA` in `Polynomial K`!
  have hpOm_eq : pOm = pαB * pβA - pβB * pαA := by
    apply Polynomial.funext; intro δ
    simp only [hpOm_eval, Polynomial.eval_sub, Polynomial.eval_mul, hpβB_eval, hpαA_eval, hpαB_eval, hpβA_eval]
    rw [← eval_lowerOmega_update_wEdge5 hMA hks.symm (linePt δ) 0, eval_lowerOmega,
        lower4_update_wEdge5 hks.symm, hsl]
    dsimp only [solveWronskian]; simp only [map_sub, map_mul]
    have hdA : eval (Function.update (lower4 (linePt δ) k₀) (lagW3 m) 0) (pderiv (lagW3 m) (pderiv top4V P)) =
        eval (lower4 (linePt δ) k₀) (pderiv (lagW3 m) (pderiv top4V P)) := by
      rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
    have hdB : eval (Function.update (lower4 (linePt δ) k₀) (lagW3 m) 0) (pderiv (lagW3 m) (topFreeB P)) =
        eval (lower4 (linePt δ) k₀) (pderiv (lagW3 m) (topFreeB P)) := by
      rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]; simp
    rw [hdA, hdB]
  -- For ANY `lam : K`, define the cleared rational curve `num_lam w / pβA` where `e` is `(-pαA + lam * X^k * pβA) / pβA`!
  have hcross_eq (lam : K) :
      eval aStar (upperA4 (polyFn P) k₀) *
        ((lam * β_A0 ^ 2) * eval aStar (upperB0 (polyFn P) i k₀) -
         (pOm.coeff k + lam * β_A0 * pβB.eval 0) * eval aStar (upperB1 (polyFn P) i k₀)) =
      eval aStar (upperB4 (polyFn P) k₀) *
        ((lam * β_A0 ^ 2) * eval aStar (upperA0 (polyFn P) i k₀) -
         (pOm.coeff k + lam * β_A0 * pβB.eval 0) * eval aStar (upperA1 (polyFn P) i k₀)) := by
    let num : Cube.InitialVertex 4 → Polynomial K :=
      Function.update (fun w ↦ L w * pβA) e (-pαA + Polynomial.C lam * Polynomial.X ^ k * pβA)
    have hnum_eval (δ : K) (hδ : pβA.eval δ ≠ 0) :
        (fun w ↦ (num w).eval δ / pβA.eval δ) =
          Function.update (linePt δ) e (-pαA.eval δ / pβA.eval δ + lam * δ ^ k) := by
      funext w; by_cases hw : w = e
      · subst hw; simp only [num, Function.update_self, Polynomial.eval_add, Polynomial.eval_neg,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        field_simp [hδ]
      · simp only [num, Function.update_of_ne hw, Polynomial.eval_mul, linePt]
        field_simp [hδ]
    have hnum_at0 : (fun w ↦ (num w).eval 0 / pβA.eval 0) = aStar := by
      rw [hnum_eval 0 hpβA_0_ne, hline0, hpαA_0, hpβA_0, zero_pow (by omega : k ≠ 0), mul_zero, add_zero]
      funext w; by_cases hw : w = e
      · subst hw; simp [aStar, t₀]
      · simp [aStar, hw]
    -- Build the 6 cleared `Polynomial K` pieces:
    let cUAk := clearEval num pβA (upperA4 (polyFn P) k₀)
    let cUBk := clearEval num pβA (upperB4 (polyFn P) k₀)
    let cA0i := clearEval num pβA (upperA0 (polyFn P) i k₀)
    let cA1i := clearEval num pβA (upperA1 (polyFn P) i k₀)
    let cB0i := clearEval num pβA (upperB0 (polyFn P) i k₀)
    let cB1i := clearEval num pβA (upperB1 (polyFn P) i k₀)
    -- And the EXACT polynomials for `pβA * lA_{k₀}` and `pβA * lB_{k₀}`!
    let pLA : Polynomial K := Polynomial.C lam * Polynomial.X ^ k * pβA ^ 2
    let pLB : Polynomial K := pOm + Polynomial.C lam * Polynomial.X ^ k * pβA * pβB
    set dA := (upperA4 (polyFn P) k₀).totalDegree
    set dB := (upperB4 (polyFn P) k₀).totalDegree
    set dA0 := (upperA0 (polyFn P) i k₀).totalDegree
    set dA1 := (upperA1 (polyFn P) i k₀).totalDegree
    set dB0 := (upperB0 (polyFn P) i k₀).totalDegree
    set dB1 := (upperB1 (polyFn P) i k₀).totalDegree
    set M := max (dA + max dB0 dB1) (dB + max dA0 dA1)
    let bigP : Polynomial K :=
      cUAk * (pβA ^ (M - dA - dB0) * (pLA * cB0i) - pβA ^ (M - dA - dB1) * (pLB * cB1i)) -
      cUBk * (pβA ^ (M - dB - dA0) * (pLA * cA0i) - pβA ^ (M - dB - dA1) * (pLB * cA1i))
    have hbigP_zero : bigP = 0 := by
      have hpβA_ne : pβA ≠ 0 := fun h0 ↦ hpβA_0_ne (by rw [h0, Polynomial.eval_zero])
      have hmul0 : pβA * bigP = 0 := by
        apply Polynomial.funext; intro δ; rw [Polynomial.eval_mul, Polynomial.eval_zero]
        by_cases hδ : pβA.eval δ = 0
        · rw [hδ, zero_mul]
        · set pt := Function.update (linePt δ) e (-pαA.eval δ / pβA.eval δ + lam * δ ^ k)
          have hpt : (fun w ↦ (num w).eval δ / pβA.eval δ) = pt := hnum_eval δ hδ
          have hlA_val : pLA.eval δ = pβA.eval δ * eval pt (lowerA4 (polyFn P) k₀) := by
            rw [eval_lowerA4_eq_pderiv hMA]
            have hl4 : lower4 pt k₀ = Function.update (lower4 (linePt δ) k₀) (lagW3 m)
                (-pαA.eval δ / pβA.eval δ + lam * δ ^ k) := by
              dsimp only [pt]; rw [← he_symm, lower4_update_wEdge5 hks.symm, hsl]
            rw [hl4]
            have hexp := eval_update_of_degreeOf_le_one (hAMA (lagW3 m)) (lower4 (linePt δ) k₀)
              (-pαA.eval δ / pβA.eval δ + lam * δ ^ k)
            rw [← hpαA_eval, ← hpβA_eval] at hexp
            dsimp only [pLA]; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            rw [hexp]; field_simp [hδ]; ring
          have hlB_val : pLB.eval δ = pβA.eval δ * eval pt (lowerB4 (polyFn P) k₀) := by
            rw [eval_lowerB4_eq_topFreeB hMA]
            have hl4 : lower4 pt k₀ = Function.update (lower4 (linePt δ) k₀) (lagW3 m)
                (-pαA.eval δ / pβA.eval δ + lam * δ ^ k) := by
              dsimp only [pt]; rw [← he_symm, lower4_update_wEdge5 hks.symm, hsl]
            rw [hl4]
            have hexp := eval_update_of_degreeOf_le_one (hBMA (lagW3 m)) (lower4 (linePt δ) k₀)
              (-pαA.eval δ / pβA.eval δ + lam * δ ^ k)
            rw [← hpαB_eval, ← hpβB_eval] at hexp
            have hom_v := congrArg (Polynomial.eval δ) hpOm_eq
            simp only [Polynomial.eval_sub, Polynomial.eval_mul] at hom_v
            dsimp only [pLB]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            rw [hexp, hom_v]; field_simp [hδ]; ring
          have hcr := congrArg (eval pt)
            (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent i k₀)
          rw [map_zero] at hcr
          simp only [crossPoly4, map_sub, map_mul] at hcr
          have hsA := congrArg (eval pt) (upperA4_split_edge (polyFn P) hik)
          have hsB := congrArg (eval pt) (upperB4_split_edge (polyFn P) hik)
          simp only [map_sub, map_mul] at hsA hsB
          rw [hsA, hsB] at hcr
          dsimp only [bigP, cUAk, cUBk, cA0i, cA1i, cB0i, cB1i]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            clearEval_eval num pβA _ δ hδ, hpt, hlA_val, hlB_val]
          have hM1 : dA + (M - dA - dB0 + dB0) = M := by omega
          have hM2 : dA + (M - dA - dB1 + dB1) = M := by omega
          have hM3 : dB + (M - dB - dA0 + dA0) = M := by omega
          have hM4 : dB + (M - dB - dA1 + dA1) = M := by omega
          have hp1 : pβA.eval δ ^ dA * (pβA.eval δ ^ (M - dA - dB0) * (pβA.eval δ * eval pt (lowerA4 (polyFn P) k₀) *
              (pβA.eval δ ^ dB0 * eval pt (upperB0 (polyFn P) i k₀)))) =
              pβA.eval δ ^ (M + 1) * (eval pt (lowerA4 (polyFn P) k₀) * eval pt (upperB0 (polyFn P) i k₀)) := by
            rw [show M + 1 = dA + (M - dA - dB0 + dB0) + 1 by omega]; simp only [pow_add, pow_one]; ring
          have hp2 : pβA.eval δ ^ dA * (pβA.eval δ ^ (M - dA - dB1) * (pβA.eval δ * eval pt (lowerB4 (polyFn P) k₀) *
              (pβA.eval δ ^ dB1 * eval pt (upperB1 (polyFn P) i k₀)))) =
              pβA.eval δ ^ (M + 1) * (eval pt (lowerB4 (polyFn P) k₀) * eval pt (upperB1 (polyFn P) i k₀)) := by
            rw [show M + 1 = dA + (M - dA - dB1 + dB1) + 1 by omega]; simp only [pow_add, pow_one]; ring
          have hp3 : pβA.eval δ ^ dB * (pβA.eval δ ^ (M - dB - dA0) * (pβA.eval δ * eval pt (lowerA4 (polyFn P) k₀) *
              (pβA.eval δ ^ dA0 * eval pt (upperA0 (polyFn P) i k₀)))) =
              pβA.eval δ ^ (M + 1) * (eval pt (lowerA4 (polyFn P) k₀) * eval pt (upperA0 (polyFn P) i k₀)) := by
            rw [show M + 1 = dB + (M - dB - dA0 + dA0) + 1 by omega]; simp only [pow_add, pow_one]; ring
          have hp4 : pβA.eval δ ^ dB * (pβA.eval δ ^ (M - dB - dA1) * (pβA.eval δ * eval pt (lowerB4 (polyFn P) k₀) *
              (pβA.eval δ ^ dA1 * eval pt (upperA1 (polyFn P) i k₀)))) =
              pβA.eval δ ^ (M + 1) * (eval pt (lowerB4 (polyFn P) k₀) * eval pt (upperA1 (polyFn P) i k₀)) := by
            rw [show M + 1 = dB + (M - dB - dA1 + dA1) + 1 by omega]; simp only [pow_add, pow_one]; ring
          -- Factor out `pβA.eval δ ^ (M + 2) * hcr`!
          have hinner :
              pβA.eval δ ^ dA * eval pt (upperA4 (polyFn P) k₀) *
                (pβA.eval δ ^ (M - dA - dB0) * (pβA.eval δ * eval pt (lowerA4 (polyFn P) k₀) * (pβA.eval δ ^ dB0 * eval pt (upperB0 (polyFn P) i k₀))) -
                 pβA.eval δ ^ (M - dA - dB1) * (pβA.eval δ * eval pt (lowerB4 (polyFn P) k₀) * (pβA.eval δ ^ dB1 * eval pt (upperB1 (polyFn P) i k₀)))) -
              pβA.eval δ ^ dB * eval pt (upperB4 (polyFn P) k₀) *
                (pβA.eval δ ^ (M - dB - dA0) * (pβA.eval δ * eval pt (lowerA4 (polyFn P) k₀) * (pβA.eval δ ^ dA0 * eval pt (upperA0 (polyFn P) i k₀))) -
                 pβA.eval δ ^ (M - dB - dA1) * (pβA.eval δ * eval pt (lowerB4 (polyFn P) k₀) * (pβA.eval δ ^ dA1 * eval pt (upperA1 (polyFn P) i k₀)))) = 0 := by
            linear_combination
              eval pt (upperA4 (polyFn P) k₀) * hp1 - eval pt (upperA4 (polyFn P) k₀) * hp2 -
              eval pt (upperB4 (polyFn P) k₀) * hp3 + eval pt (upperB4 (polyFn P) k₀) * hp4 +
              pβA.eval δ ^ (M + 1) * hcr
          rw [hinner, mul_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hpβA_ne
    -- Extract `.coeff k` of `bigP = 0`!
    -- Since `pLA` and `pLB` have all coefficients `< k` equal to `0`, `coeff k (p * q) = p.eval 0 * q.coeff k`!
    have hcoeff_mul_of_van {f g : Polynomial K} (hg : ∀ j < k, g.coeff j = 0) :
        (f * g).coeff k = f.eval 0 * g.coeff k := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsingle : ∀ j ∈ Finset.range (k + 1), j ≠ 0 → f.coeff j * g.coeff (k - j) = 0 := fun j hj hne0 ↦ by
        rw [Finset.mem_range] at hj
        rw [hg (k - j) (by omega), mul_zero]
      rw [Finset.sum_eq_single 0 (fun j hj hne ↦ hsingle j hj hne) (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp [Polynomial.coeff_zero_eq_eval_zero]
    have hpLA_lt (j : ℕ) (hj : j < k) : pLA.coeff j = 0 := by
      dsimp only [pLA]
      rw [show Polynomial.C lam * Polynomial.X ^ k * pβA ^ 2 = (Polynomial.C lam * pβA ^ 2) * Polynomial.X ^ k by ring]
      rw [Polynomial.coeff_mul_X_pow']; simp [Nat.not_le.mpr hj]
    have hpLB_lt (j : ℕ) (hj : j < k) : pLB.coeff j = 0 := by
      dsimp only [pLB]; rw [Polynomial.coeff_add]
      have h1 : pOm.coeff j = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
      have h2 : (Polynomial.C lam * Polynomial.X ^ k * pβA * pβB).coeff j = 0 := by
        rw [show Polynomial.C lam * Polynomial.X ^ k * pβA * pβB = (Polynomial.C lam * pβA * pβB) * Polynomial.X ^ k by ring]
        rw [Polynomial.coeff_mul_X_pow']; simp [Nat.not_le.mpr hj]
      rw [h1, h2]; simp
    have hpLA_ck : pLA.coeff k = lam * β_A0 ^ 2 := by
      dsimp only [pLA]
      rw [show Polynomial.C lam * Polynomial.X ^ k * pβA ^ 2 = (Polynomial.C lam * pβA ^ 2) * Polynomial.X ^ k by ring]
      rw [Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
      simp [hpβA_0]
    have hpLB_ck : pLB.coeff k = pOm.coeff k + lam * β_A0 * pβB.eval 0 := by
      dsimp only [pLB]; rw [Polynomial.coeff_add]
      rw [show Polynomial.C lam * Polynomial.X ^ k * pβA * pβB = (Polynomial.C lam * pβA * pβB) * Polynomial.X ^ k by ring]
      rw [Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
      simp [hpβA_0]
    have hmul_lt {f g : Polynomial K} (hg : ∀ j < k, g.coeff j = 0) :
        ∀ j < k, (f * g).coeff j = 0 := fun j hj ↦ by
      rw [Polynomial.coeff_mul]; apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [hg x.2 (by omega), mul_zero]
    have hmul_lt_l {f g : Polynomial K} (hf : ∀ j < k, f.coeff j = 0) :
        ∀ j < k, (f * g).coeff j = 0 := fun j hj ↦ by
      rw [mul_comm]; exact hmul_lt hf j hj
    have hck := congrArg (fun p : Polynomial K ↦ p.coeff k) hbigP_zero
    rw [Polynomial.coeff_zero] at hck
    dsimp only [bigP] at hck
    rw [Polynomial.coeff_sub,
        hcoeff_mul_of_van (fun j hj ↦ by
          rw [Polynomial.coeff_sub, hmul_lt (hmul_lt_l hpLA_lt) j hj, hmul_lt (hmul_lt_l hpLB_lt) j hj, sub_self]),
        hcoeff_mul_of_van (fun j hj ↦ by
          rw [Polynomial.coeff_sub, hmul_lt (hmul_lt_l hpLA_lt) j hj, hmul_lt (hmul_lt_l hpLB_lt) j hj, sub_self])] at hck
    simp only [Polynomial.coeff_sub] at hck
    rw [hcoeff_mul_of_van (hmul_lt_l hpLA_lt), hcoeff_mul_of_van (hmul_lt_l hpLB_lt),
        hcoeff_mul_of_van (hmul_lt_l hpLA_lt), hcoeff_mul_of_van (hmul_lt_l hpLB_lt),
        mul_comm pLA cB0i, hcoeff_mul_of_van hpLA_lt,
        mul_comm pLB cB1i, hcoeff_mul_of_van hpLB_lt,
        mul_comm pLA cA0i, hcoeff_mul_of_van hpLA_lt,
        mul_comm pLB cA1i, hcoeff_mul_of_van hpLB_lt,
        hpLA_ck, hpLB_ck] at hck
    dsimp only [cUAk, cUBk, cA0i, cA1i, cB0i, cB1i] at hck
    simp only [Polynomial.eval_pow, clearEval_eval num pβA _ 0 hpβA_0_ne] at hck
    rw [hnum_at0] at hck
    simp only [hpβA_0] at hck
    -- Factor out `β_A0 ^ M ≠ 0`!
    have hβM : β_A0 ^ M ≠ 0 := pow_ne_zero M hβA
    have hfact : β_A0 ^ M * (
        eval aStar (upperA4 (polyFn P) k₀) *
          (lam * β_A0 ^ 2 * eval aStar (upperB0 (polyFn P) i k₀) -
           (pOm.coeff k + lam * β_A0 * pβB.eval 0) * eval aStar (upperB1 (polyFn P) i k₀)) -
        eval aStar (upperB4 (polyFn P) k₀) *
          (lam * β_A0 ^ 2 * eval aStar (upperA0 (polyFn P) i k₀) -
           (pOm.coeff k + lam * β_A0 * pβB.eval 0) * eval aStar (upperA1 (polyFn P) i k₀))) = 0 := by
      have hp1 : β_A0 ^ dA * (β_A0 ^ (M - dA - dB0) * β_A0 ^ dB0) = β_A0 ^ M := by
        rw [← pow_add, ← pow_add, show dA + (M - dA - dB0 + dB0) = M by omega]
      have hp2 : β_A0 ^ dA * (β_A0 ^ (M - dA - dB1) * β_A0 ^ dB1) = β_A0 ^ M := by
        rw [← pow_add, ← pow_add, show dA + (M - dA - dB1 + dB1) = M by omega]
      have hp3 : β_A0 ^ dB * (β_A0 ^ (M - dB - dA0) * β_A0 ^ dA0) = β_A0 ^ M := by
        rw [← pow_add, ← pow_add, show dB + (M - dB - dA0 + dA0) = M by omega]
      have hp4 : β_A0 ^ dB * (β_A0 ^ (M - dB - dA1) * β_A0 ^ dA1) = β_A0 ^ M := by
        rw [← pow_add, ← pow_add, show dB + (M - dB - dA1 + dA1) = M by omega]
      linear_combination hck -
        eval aStar (upperA4 (polyFn P) k₀) * (lam * β_A0 ^ 2 * eval aStar (upperB0 (polyFn P) i k₀)) * hp1 +
        eval aStar (upperA4 (polyFn P) k₀) * ((pOm.coeff k + lam * β_A0 * pβB.eval 0) * eval aStar (upperB1 (polyFn P) i k₀)) * hp2 +
        eval aStar (upperB4 (polyFn P) k₀) * (lam * β_A0 ^ 2 * eval aStar (upperA0 (polyFn P) i k₀)) * hp3 -
        eval aStar (upperB4 (polyFn P) k₀) * ((pOm.coeff k + lam * β_A0 * pβB.eval 0) * eval aStar (upperA1 (polyFn P) i k₀)) * hp4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hβM)
  -- Instantiate `hcross_eq` at `lam = 0` and `lam = 1`!
  have h0 := hcross_eq 0
  have h1 := hcross_eq 1
  simp only [zero_mul, zero_sub, add_zero] at h0
  have heq1 : eval aStar (upperA4 (polyFn P) k₀) * eval aStar (upperB1 (polyFn P) i k₀) =
      eval aStar (upperB4 (polyFn P) k₀) * eval aStar (upperA1 (polyFn P) i k₀) := by
    have hmul : pOm.coeff k * (eval aStar (upperA4 (polyFn P) k₀) * eval aStar (upperB1 (polyFn P) i k₀) -
        eval aStar (upperB4 (polyFn P) k₀) * eval aStar (upperA1 (polyFn P) i k₀)) = 0 := by
      linear_combination -h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hOm_ck)
  have heq0 : eval aStar (upperA4 (polyFn P) k₀) * eval aStar (upperB0 (polyFn P) i k₀) =
      eval aStar (upperB4 (polyFn P) k₀) * eval aStar (upperA0 (polyFn P) i k₀) := by
    have hmul : β_A0 ^ 2 * (eval aStar (upperA4 (polyFn P) k₀) * eval aStar (upperB0 (polyFn P) i k₀) -
        eval aStar (upperB4 (polyFn P) k₀) * eval aStar (upperA0 (polyFn P) i k₀)) = 0 := by
      linear_combination h1 - h0 + β_A0 * pβB.eval 0 * heq1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hβA))
  -- Deduce `(upperA4 k₀ = 0 ∧ upperB4 k₀ = 0) ∨ upperW i k₀ = 0`!
  by_cases hA : eval aStar (upperA4 (polyFn P) k₀) = 0
  · by_cases hB : eval aStar (upperB4 (polyFn P) k₀) = 0
    · exact Or.inl ⟨hA, hB⟩
    · right; unfold upperW; simp only [map_sub, map_mul]
      rw [hA, zero_mul] at heq0 heq1
      have hA0 : eval aStar (upperA0 (polyFn P) i k₀) = 0 := (mul_eq_zero.mp heq0.symm).resolve_left hB
      have hA1 : eval aStar (upperA1 (polyFn P) i k₀) = 0 := (mul_eq_zero.mp heq1.symm).resolve_left hB
      rw [hA0, hA1]; ring
  · right; unfold upperW; simp only [map_sub, map_mul]
    have hmul : eval aStar (upperA4 (polyFn P) k₀) *
        (eval aStar (upperB0 (polyFn P) i k₀) * eval aStar (upperA1 (polyFn P) i k₀) -
         eval aStar (upperB1 (polyFn P) i k₀) * eval aStar (upperA0 (polyFn P) i k₀)) = 0 := by
      linear_combination eval aStar (upperA1 (polyFn P) i k₀) * heq0 -
        eval aStar (upperA0 (polyFn P) i k₀) * heq1
    exact (mul_eq_zero.mp hmul).resolve_left hA

end BlowupEngine

section BlowupClauses

/-! ## Section 4: `clearStar`, Master Pin-Blowup Theorem, and 100%-Sound `PinComb` Clause Instantiations -/

variable {K : Type*} [Field K]

private lemma insertNth_false_lagW3_slotOfFace_eq_wEdge5 (k₀ s₀ : Fin 5) (hks : k₀ ≠ s₀) :
    Fin.insertNth s₀ false (lagW3 (slotOfFace s₀ k₀)) = (wEdge5 k₀ s₀ hks).1 := by
  revert k₀ s₀ hks; decide

private lemma insertNth_false_lagW3_apply_ne (k₀ s₀ : Fin 5) (r : Fin 4)
    (hks : k₀ ≠ s₀) (hne : r ≠ slotOfFace s₀ k₀) :
    (Fin.insertNth s₀ false (lagW3 r) : Vertex 5) k₀ = true := by
  revert k₀ s₀ r hks hne; decide

private lemma faceF_pair21_card_le_one (p : Fin 21) (k₀ r : Fin 5)
    (ht : touchedByPair21 p k₀ r = true) : (faceF (pair21Set p) k₀ r).card ≤ 1 := by
  revert p k₀ r ht; decide

private lemma insertNth_true_v10_inl_apply (s₀ : Fin 5) (j : Fin 4) :
    (Fin.insertNth s₀ true (v10Vertex (.inl j)) : Vertex 5) (s₀.succAbove j) = true := by
  revert s₀ j; decide

private lemma eq_of_embedV10On5_inl_apply_succAbove (k₀ : Fin 5) (a m : Fin 4)
    (h : (embedV10On5 k₀ (.inl a)).1 (k₀.succAbove m) = true) : a = m := by
  revert k₀ a m h; decide

private lemma card_U4OfV10_inr (s : Fin 6) : (U4OfV10 (.inr s)).card = 2 := by
  revert s; decide

private lemma pinValid_univ : PinValid Finset.univ := by unfold PinValid; decide

private lemma eval_update_top4V_zero {K : Type*} [Field K] {Q : MvPolynomial (Vertex 4) K}
    (h0 : Q.degreeOf top4V = 0) (f : Vertex 4 → K) :
    eval (Function.update f top4V 0) Q = eval f Q := by
  have e1 := eval_update_of_degreeOf_le_one (by omega : Q.degreeOf top4V ≤ 1) f 0
  have e2 := eval_update_of_degreeOf_le_one (by omega : Q.degreeOf top4V ≤ 1) f (f top4V)
  rw [Function.update_eq_self] at e2
  have hp0 : pderiv top4V Q = 0 := by
    ext d
    change (pderiv top4V Q).coeff d = (0 : MvPolynomial (Vertex 4) K).coeff d
    rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have hm := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hle := monomial_le_degreeOf top4V hm
    have hdm : (d + Finsupp.single top4V (1 : ℕ)) top4V = d top4V + 1 := by simp
    omega
  rw [hp0, map_zero] at e1 e2; linear_combination e1 - e2

private lemma eval_congr_fun {σ K : Type*} [CommSemiring K] {f g : σ → K}
    (h : ∀ x, f x = g x) (Q : MvPolynomial σ K) : eval f Q = eval g Q := by
  rw [funext h]

private lemma insertNth_false_lagW3_self_eq_wEdge5 (k₀ : Fin 5) (m : Fin 4) :
    Fin.insertNth k₀ false (lagW3 m) = (wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm).1 := by
  revert k₀ m; decide

private lemma removeNth_wEdge5_self (k₀ : Fin 5) (m : Fin 4) :
    Fin.removeNth k₀ (wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm).1 = lagW3 m := by
  revert k₀ m; decide

private lemma pair21Set_isLeft_of_lt_six (p : Fin 21) (hp6 : p.1 < 6) :
    ∀ u ∈ pair21Set p, u.isLeft := by revert p hp6; decide

private lemma otherTwo_props (m mp q₁ q₂ : Fin 4) (hne : m ≠ mp) (hot : otherTwo m mp = (q₁, q₂)) :
    q₁ ≠ m ∧ q₁ ≠ mp ∧ q₂ ≠ m ∧ q₂ ≠ mp ∧ q₁ ≠ q₂ := by revert m mp q₁ q₂ hne hot; decide

private lemma lagW1_of_weight_one_apply_true (v : Vertex 4) (q : Fin 4) (h1 : Cube.weight v = 1)
    (hvq : v q = true) : v = lagW1 q := by revert v q h1 hvq; decide

private lemma both_present_w2_or_w3 (u₁ u₂ : Fin 4) (v : Vertex 4) (hne : u₁ ≠ u₂)
    (h1 : (v = lagW1 u₁ ∨ (Cube.weight v = 2 ∧ v u₁ = true) ∨ (Cube.weight v = 3 ∧ v u₁ = true)))
    (h2 : (v = lagW1 u₂ ∨ (Cube.weight v = 2 ∧ v u₂ = true) ∨ (Cube.weight v = 3 ∧ v u₂ = true))) :
    v = lagW2 (w2Idx u₁ u₂) ∨ Cube.weight v = 3 := by revert u₁ u₂ v hne h1 h2; decide

/-- Polynomial parameterization of `pin5 k₀ F x₁ x₂ a` in `MvPolynomial (InitialVertex 4 ⊕ Fin 2) K`. -/
noncomputable def subPin5 (k₀ : Fin 5) (F : Finset V10) :
    Cube.InitialVertex 4 → MvPolynomial (Cube.InitialVertex 4 ⊕ Fin 2) K :=
  fun w ↦
    if ∃ u ∈ F, embedV10On5 k₀ u = w then
      if Cube.weight w.1 = 1 then X (.inr 0) else X (.inr 1)
    else X (.inl w)

lemma eval_aeval_subPin5 (k₀ : Fin 5) (F : Finset V10) (a : Cube.InitialData 4 K) (x₁ x₂ : K)
    (Q : MvPolynomial (Cube.InitialVertex 4) K) :
    eval (Sum.elim a ![x₁, x₂]) (aeval (subPin5 k₀ F) Q) = eval (pin5 k₀ F x₁ x₂ a) Q := by
  rw [eval_aeval_eq]; congr 2; funext w
  unfold subPin5 pin5
  split_ifs <;> simp

/-- Embed `Vertex 4` into `MvPolynomial (InitialVertex 4) K` along lower face `k₀` (with `top4V ↦ 0`). -/
noncomputable def lowEmbed5 (k₀ : Fin 5) : Vertex 4 → MvPolynomial (Cube.InitialVertex 4) K :=
  fun v ↦ if hv : v = top4V then 0 else X ⟨Fin.insertNth k₀ false v, weight_insertNth_false_lt k₀ v hv⟩

lemma eval_aeval_lowEmbed5 (k₀ : Fin 5) (a : Cube.InitialData 4 K) (Q : MvPolynomial (Vertex 4) K) :
    eval a (aeval (lowEmbed5 k₀) Q) = eval (lower4 a k₀) Q := by
  rw [eval_aeval_eq]; congr 2; funext v; unfold lowEmbed5 lower4 ext0
  by_cases hv : v = top4V
  · subst hv; simp [weight_insertNth_false_top]
  · simp [hv, weight_insertNth_false_lt k₀ v hv]

noncomputable def βA5 (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  aeval (lowEmbed5 k₀) (pderiv (lagW3 m) (pderiv top4V P))

noncomputable def αA5 (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  aeval (Function.update (lowEmbed5 k₀) (lagW3 m) 0) (pderiv top4V P)

lemma eval_βA5 (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4) (a : Cube.InitialData 4 K) :
    eval a (βA5 P k₀ m) = eval (lower4 a k₀) (pderiv (lagW3 m) (pderiv top4V P)) :=
  eval_aeval_lowEmbed5 k₀ a _

lemma eval_αA5 (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4) (a : Cube.InitialData 4 K) :
    eval a (αA5 P k₀ m) = eval (Function.update (lower4 a k₀) (lagW3 m) 0) (pderiv top4V P) := by
  unfold αA5; rw [eval_aeval_eq]; congr 2; funext v
  by_cases hv : v = lagW3 m
  · subst hv; simp
  · rw [Function.update_of_ne hv, Function.update_of_ne hv]
    unfold lowEmbed5 lower4 ext0
    by_cases ht : v = top4V
    · subst ht; simp [weight_insertNth_false_top]
    · simp [ht, weight_insertNth_false_lt k₀ v ht]

/-- Pointwise blown-up target `aStar5 P k₀ m b := Function.update b e (-α_A / β_A)`. -/
noncomputable def aStar5 (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4)
    (b : Cube.InitialData 4 K) : Cube.InitialData 4 K :=
  Function.update b (wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm)
    (-eval b (αA5 P k₀ m) / eval b (βA5 P k₀ m))

/-- Multivariate denominator-clearing evaluator `clearEvalMv num den Q`. -/
noncomputable def clearEvalMv {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (num : σ → MvPolynomial τ K) (den : MvPolynomial τ K) (Q : MvPolynomial σ K) :
    MvPolynomial τ K :=
  ∑ m ∈ Q.support,
    C (Q.coeff m) * den ^ (Q.totalDegree - ∑ v ∈ m.support, m v) *
    ∏ v ∈ m.support, (num v) ^ (m v)

lemma clearEvalMv_eval {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (num : σ → MvPolynomial τ K) (den : MvPolynomial τ K) (Q : MvPolynomial σ K)
    (g : τ → K) (hden : eval g den ≠ 0) :
    eval g (clearEvalMv num den Q) =
      (eval g den) ^ Q.totalDegree * eval (fun v ↦ eval g (num v) / eval g den) Q := by
  unfold clearEvalMv
  rw [map_sum]
  conv_rhs => arg 2; rw [MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [map_mul, eval_C, map_pow, map_prod]
  have hle : (∑ v ∈ m.support, m v) ≤ Q.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  have hfin : (∏ i : σ, (eval g (num i) / eval g den) ^ m i) =
      ∏ v ∈ m.support, (eval g (num v) / eval g den) ^ m v :=
    (Finset.prod_subset (Finset.subset_univ m.support) (fun v _ hnv ↦ by
      simp [Finsupp.notMem_support_iff.mp hnv])).symm
  have hdiv : (∏ v ∈ m.support, (eval g (num v) / eval g den) ^ m v) =
      (∏ v ∈ m.support, (eval g (num v)) ^ m v) / (eval g den) ^ (∑ v ∈ m.support, m v) := by
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hfin, hdiv]
  have hpow : (eval g den) ^ Q.totalDegree =
      (eval g den) ^ (Q.totalDegree - ∑ v ∈ m.support, m v) * (eval g den) ^ (∑ v ∈ m.support, m v) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hdp : (eval g den) ^ (∑ v ∈ m.support, m v) ≠ 0 := pow_ne_zero _ hden
  rw [hpow]; field_simp [hdp]

/-- Denominator-cleared pullback of `Q : MvPolynomial (InitialVertex 4) K` along `aStar5` on `pin5 k₀ F`. -/
noncomputable def clearStar (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4)
    (F : Finset V10) (Q : MvPolynomial (Cube.InitialVertex 4) K) :
    MvPolynomial (Cube.InitialVertex 4 ⊕ Fin 2) K :=
  let den := aeval (subPin5 k₀ F) (βA5 P k₀ m)
  let e := wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm
  let num : Cube.InitialVertex 4 → MvPolynomial (Cube.InitialVertex 4 ⊕ Fin 2) K :=
    Function.update (fun w ↦ subPin5 k₀ F w * den) e (-aeval (subPin5 k₀ F) (αA5 P k₀ m))
  clearEvalMv num den Q

lemma clearStar_eval (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4) (F : Finset V10)
    (Q : MvPolynomial (Cube.InitialVertex 4) K) (a : Cube.InitialData 4 K) (x₁ x₂ : K)
    (hβ : eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) ≠ 0) :
    eval (Sum.elim a ![x₁, x₂]) (clearStar P k₀ m F Q) =
      (eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m)) ^ Q.totalDegree *
      eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) Q := by
  unfold clearStar
  have hden : eval (Sum.elim a ![x₁, x₂]) (aeval (subPin5 k₀ F) (βA5 P k₀ m)) =
      eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) := eval_aeval_subPin5 k₀ F a x₁ x₂ _
  rw [clearEvalMv_eval _ _ _ _ (by rwa [hden]), hden]
  congr 1; apply eval_congr_fun; intro w
  by_cases hw : w = wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm
  · subst hw
    simp only [aStar5, Function.update_self, map_neg, eval_aeval_subPin5]
  · simp only [aStar5, Function.update_of_ne hw, map_mul, eval_aeval_subPin5]
    have hsub : eval (Sum.elim a ![x₁, x₂]) (subPin5 k₀ F w) = pin5 k₀ F x₁ x₂ a w := by
      have := eval_aeval_subPin5 k₀ F a x₁ x₂ (X w); simpa using this
    rw [hsub]; field_simp [hβ]

lemma clearStar_ne_zero_of_exists (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4)
    (F : Finset V10) (Q : MvPolynomial (Cube.InitialVertex 4) K)
    (hex : ∃ (x₁ x₂ : K) (a : Cube.InitialData 4 K),
      eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) ≠ 0 ∧
      eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) Q ≠ 0) :
    clearStar P k₀ m F Q ≠ 0 := by
  obtain ⟨x₁, x₂, a, hβ, hQ⟩ := hex
  intro h0
  have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
  rw [map_zero, clearStar_eval P k₀ m F Q a x₁ x₂ hβ] at hev
  exact mul_ne_zero (pow_ne_zero _ hβ) hQ hev

lemma subPin5_βA5_ne_zero (P : MvPolynomial (Vertex 4) K) (k₀ : Fin 5) (m : Fin 4)
    (F : Finset V10) (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hMA : IsMultiAffine P) [Infinite K] :
    aeval (subPin5 (K := K) k₀ F) (βA5 P k₀ m) ≠ 0 := by
  obtain ⟨x₀, x₁, x₂, hne⟩ := hβ
  obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
  let a : Cube.InitialData 4 K := fun w ↦
    if Cube.weight w.1 = 0 then x₀
    else if Cube.weight w.1 = 1 then x₁
    else if Cube.weight w.1 = 2 then x₂
    else if w.1 k₀ = false then y (lagW3Idx (Fin.removeNth k₀ w.1))
    else 0
  have hl4 : lower4 (pin5 k₀ F x₁ x₂ a) k₀ = topProfile x₀ x₁ x₂ y 0 := by
    rw [pin5_lower4, faceF_self]
    have ha_l : lower4 a k₀ = topProfile x₀ x₁ x₂ y 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top, topProfile, weight_top4V_eq]
      · have hlt : Cube.weight (Fin.insertNth k₀ false v) < 4 := weight_insertNth_false_lt k₀ v hv
        simp only [lower4, ext0, hlt, ↓reduceDIte]
        simp only [a, weight_insertNth_false_eq, Fin.insertNth_apply_same, Fin.removeNth_insertNth, topProfile]
        split_ifs with h0 h1 h2 h3 <;> try rfl
        have hle := Cube.CountingCompletion.weight_le v
        have h4 : Cube.weight v = 4 := by omega
        exact absurd ((weight_eq_four_iff v).mp h4) hv
    rw [ha_l]
    funext v; unfold pinProfile; cases hu : v10OfVertex v with
    | none => rfl
    | some u =>
      have hvv := (v10Vertex_of_v10OfVertex hu).symm; subst hvv
      cases u with
      | inl j => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW1_eq j]
      | inr s => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW2 s]
  intro h0
  have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
  rw [map_zero, eval_aeval_subPin5, eval_βA5, hl4] at hev
  -- Identify `eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) = eval y (pderiv m (topA P x₀ x₁ x₂))`
  have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile
      split_ifs with h0' h1' h2' h3' <;> try rfl
      have hne' : lagW3Idx v ≠ m := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
      exact Function.update_of_ne hne' c y
  have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ m) y 1
  have e2 := eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA) (lagW3 m) (topProfile x₀ x₁ x₂ y 0)
  rw [← hup 1, ← hup 0, ← eval_topA, ← eval_topA] at e2
  apply hy; linear_combination hev - e2 - e1

/-- Key independence: `upperW (polyFn P) k₀ s₀` does NOT depend on `wEdge5 k₀ s₀`! -/
lemma eval_upperW_update_wEdge5_self {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {k₀ s₀ : Fin 5} (hks : k₀ ≠ s₀) (a : Cube.InitialData 4 K) (t : K) :
    eval (Function.update a (wEdge5 k₀ s₀ hks) t) (upperW (polyFn P) k₀ s₀) =
      eval a (upperW (polyFn P) k₀ s₀) := by
  set e := wEdge5 k₀ s₀ hks
  have hlow_eq (r : Fin 5) (hrk : r ≠ k₀) (hrs : r ≠ s₀) :
      lower4 (Function.update a e t) r = lower4 a r := by
    funext u; by_cases hu : u = top4V
    · subst hu; simp [lower4, ext0, weight_insertNth_false_top]
    · simp only [lower4, ext0, weight_insertNth_false_lt r u hu, ↓reduceDIte]
      exact Function.update_of_ne (wEdge5_ne_lowerInit_of_ne hks hrk hrs u hu) t a
  have hN (c : MvPolynomial (Cube.InitialVertex 4) K) (hc : ∀ b, eval (Function.update b e t) c = eval b c)
      (v : Vertex 4) (hv : v ≠ lagW3 (slotOfFace k₀ s₀)) :
      eval (Function.update a e t) (upperN4 (polyFn P) c k₀ v) = eval a (upperN4 (polyFn P) c k₀ v) := by
    unfold upperN4
    rcases weight_cases' (Fin.insertNth k₀ true v) with hw3 | hw4 | hw5
    · simp only [hw3, ↓reduceDIte, eval_X]
      exact Function.update_of_ne (wEdge5_ne_upperInit hks v hw3) t a
    · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]
      have hv3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' k₀ v; omega
      have hmiss : missCoord (Fin.insertNth k₀ true v) = k₀.succAbove (lagW3Idx v) := by
        have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        conv_lhs => rw [hveq]; exact missCoord_insertNth_true_lagW3' k₀ (lagW3Idx v)
      have hne_s : missCoord (Fin.insertNth k₀ true v) ≠ s₀ := by
        rw [hmiss]; intro hEq; apply hv
        have := congrArg (slotOfFace k₀) hEq
        rw [slotOfFace_succAbove_self] at this
        rw [← this, lagW3_lagW3Idx hv3]
      have hne_k : missCoord (Fin.insertNth k₀ true v) ≠ k₀ := by
        rw [hmiss]; exact Fin.succAbove_ne k₀ _
      rw [eval_lowerB4_eq_topFreeB hMA, eval_lowerB4_eq_topFreeB hMA, hlow_eq _ hne_k hne_s]
    · have h5 : Cube.weight (Fin.insertNth k₀ true v) = 5 := by rw [hw5]; decide
      simp only [h5, show ¬(5 < 4) by decide, show ¬(5 = 4) by decide, ↓reduceDIte]
      exact hc a
  have hD (c : MvPolynomial (Cube.InitialVertex 4) K) (hc : ∀ b, eval (Function.update b e t) c = eval b c)
      (v : Vertex 4) (hv : v ≠ lagW3 (slotOfFace k₀ s₀)) :
      eval (Function.update a e t) (upperD4 (polyFn P) c k₀ v) = eval a (upperD4 (polyFn P) c k₀ v) := by
    unfold upperD4
    rcases weight_cases' (Fin.insertNth k₀ true v) with hw3 | hw4 | hw5
    · simp [hw3]
    · simp only [hw4, lt_irrefl, ↓reduceIte]
      have hv3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' k₀ v; omega
      have hmiss : missCoord (Fin.insertNth k₀ true v) = k₀.succAbove (lagW3Idx v) := by
        have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        conv_lhs => rw [hveq]; exact missCoord_insertNth_true_lagW3' k₀ (lagW3Idx v)
      have hne_s : missCoord (Fin.insertNth k₀ true v) ≠ s₀ := by
        rw [hmiss]; intro hEq; apply hv
        have := congrArg (slotOfFace k₀) hEq
        rw [slotOfFace_succAbove_self] at this
        rw [← this, lagW3_lagW3Idx hv3]
      have hne_k : missCoord (Fin.insertNth k₀ true v) ≠ k₀ := by
        rw [hmiss]; exact Fin.succAbove_ne k₀ _
      rw [eval_lowerA4_eq_pderiv hMA, eval_lowerA4_eq_pderiv hMA, hlow_eq _ hne_k hne_s]
    · have h5 : Cube.weight (Fin.insertNth k₀ true v) = 5 := by rw [hw5]; decide
      simp only [h5, show ¬(5 < 4) by decide, show ¬(5 = 4) by decide, ↓reduceIte]
      exact hc a
  have hconst (c : K) : ∀ b : Cube.InitialData 4 K, eval (Function.update b e t) (C c) = eval b (C c) := by
    intro b; simp
  have hfunN (c : K) (u : K) :
      (fun v ↦ eval (Function.update a e t) (Function.update (upperN4 (polyFn P) (C c) k₀) (lagW3 (slotOfFace k₀ s₀)) (C u) v)) =
      (fun v ↦ eval a (Function.update (upperN4 (polyFn P) (C c) k₀) (lagW3 (slotOfFace k₀ s₀)) (C u) v)) := by
    funext v; by_cases hv : v = lagW3 (slotOfFace k₀ s₀)
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; exact hN (C c) (hconst c) v hv
  have hfunD (c : K) (u : K) :
      (fun v ↦ eval (Function.update a e t) (Function.update (upperD4 (polyFn P) (C c) k₀) (lagW3 (slotOfFace k₀ s₀)) (C u) v)) =
      (fun v ↦ eval a (Function.update (upperD4 (polyFn P) (C c) k₀) (lagW3 (slotOfFace k₀ s₀)) (C u) v)) := by
    funext v; by_cases hv : v = lagW3 (slotOfFace k₀ s₀)
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; exact hD (C c) (hconst c) v hv
  unfold upperW upperA0 upperA1 upperB0 upperB1
  simp only [map_sub, map_mul, eval_homog4]
  have h01 : (0 : MvPolynomial (Cube.InitialVertex 4) K) = C 0 := map_zero C |>.symm
  have h11 : (1 : MvPolynomial (Cube.InitialVertex 4) K) = C 1 := map_one C |>.symm
  rw [h01, h11, hfunN 0 0, hfunN 0 1, hfunN 1 0, hfunN 1 1, hfunD 1 1, hfunD 1 0, hfunD 0 1, hfunD 0 0]

/-- Key independence: `lowerOmega P i r` does NOT depend on `wEdge5 k₀ s₀` whenever `r ≠ k₀` and `r ≠ s₀`! -/
lemma eval_lowerOmega_update_wEdge5_of_ne {P : MvPolynomial (Vertex 4) K}
    {k₀ s₀ i r : Fin 5} (hks : k₀ ≠ s₀) (hrk : r ≠ k₀) (hrs : r ≠ s₀)
    (a : Cube.InitialData 4 K) (t : K) :
    eval (Function.update a (wEdge5 k₀ s₀ hks) t) (lowerOmega P i r) =
      eval a (lowerOmega P i r) := by
  rw [eval_lowerOmega, eval_lowerOmega]; congr 1; congr 1
  funext v; by_cases hv : v = top4V
  · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
  · simp only [lower4, ext0, weight_insertNth_false_lt r v hv, ↓reduceDIte]
    exact Function.update_of_ne (wEdge5_ne_lowerInit_of_ne hks hrk hrs v hv) t a

/-- `clearStar (lowerA4 s₀) ≠ 0` whenever `q := slotOfFace s₀ k₀` either has a partner in `topA`
or is a zero-slot of `topA` (with `topA ≢ 0`). -/
lemma clearStar_lowerA4_s0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (F : Finset V10) (k₀ : Fin 5) (m : Fin 4)
    (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hq_valid : (∃ mp : Fin 4, TopAPartner P (slotOfFace (k₀.succAbove m) k₀) mp) ∨
      ((∀ x₀ x₁ x₂ : K, pderiv (slotOfFace (k₀.succAbove m) k₀) (topA P x₀ x₁ x₂) = 0) ∧
       (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0))) :
    clearStar P k₀ m F (lowerA4 (polyFn P) (k₀.succAbove m)) ≠ 0 := by
  set s₀ := k₀.succAbove m
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  set q := slotOfFace s₀ k₀
  -- Find ONE `(x₀, x₁, x₂)` where `pderiv m (topA P x₀ x₁ x₂) ≠ 0` AND the `q`-condition holds!
  -- Build a `MvPolynomial (Fin 3 ⊕ Fin 4) K` for `topA`:
  let subTop : Vertex 4 → MvPolynomial (Fin 3 ⊕ Fin 4) K := fun v ↦
    if Cube.weight v = 0 then X (.inl 0)
    else if Cube.weight v = 1 then X (.inl 1)
    else if Cube.weight v = 2 then X (.inl 2)
    else if Cube.weight v = 3 then X (.inr (lagW3Idx v))
    else 0
  have hsubTop_ev (x₀ x₁ x₂ : K) (y : Fin 4 → K) (Q : MvPolynomial (Vertex 4) K) :
      eval (Sum.elim ![x₀, x₁, x₂] y) (aeval subTop Q) = eval (topProfile x₀ x₁ x₂ y 0) Q := by
    rw [eval_aeval_eq]; congr 2; funext v; unfold subTop topProfile
    split_ifs <;> simp
  have hpd_top (x₀ x₁ x₂ : K) (y : Fin 4 → K) (r : Fin 4) :
      eval y (pderiv r (topA P x₀ x₁ x₂)) = eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 r) (pderiv top4V P)) := by
    have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y r c) 0 =
        Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 r) c := by
      funext v; by_cases hv : v = lagW3 r
      · subst hv; simp [topProfile, weight_lagW3_eq r, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3' <;> try rfl
        have hne' : lagW3Idx v ≠ r := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
        exact Function.update_of_ne hne' c y
    have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ r) y 1
    have e2 := eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA) (lagW3 r) (topProfile x₀ x₁ x₂ y 0)
    rw [← hup 1, ← hup 0, ← eval_topA, ← eval_topA] at e2
    linear_combination -e2 - e1
  have hβ_poly : aeval subTop (pderiv (lagW3 m) (pderiv top4V P)) ≠ 0 := by
    obtain ⟨x₀, x₁, x₂, hne⟩ := hβ
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
    intro h0; have := congrArg (eval (Sum.elim ![x₀, x₁, x₂] y)) h0
    rw [map_zero, hsubTop_ev, ← hpd_top] at this; exact hy this
  -- Obtain ONE `(x₀, x₁, x₂)` where `pderiv m (topA P x₀ x₁ x₂) ≠ 0` AND `∀ t₀ : K, ∃ y_s, eval (update y_s q t₀) (topA P x₀ x₁ x₂) ≠ 0`!
  have hgood_x : ∃ x₀ x₁ x₂ : K,
      pderiv m (topA P x₀ x₁ x₂) ≠ 0 ∧
      ∀ t₀ : K, ∃ y_s : Fin 4 → K, eval (Function.update y_s q t₀) (topA P x₀ x₁ x₂) ≠ 0 := by
    rcases hq_valid with ⟨mp, hqmp, x₀', x₁', x₂', hdet'⟩ | ⟨hq0, x₀', x₁', x₂', hAne'⟩
    · set A := pderiv top4V P
      set detQ := pderiv (lagW3 q) A * pderiv (lagW3 mp) A - A * pderiv (lagW3 q) (pderiv (lagW3 mp) A)
      have hdet_poly : aeval subTop detQ ≠ 0 := by
        intro h0
        apply hdet'; apply sub_eq_zero.mp; apply mv_eq_zero_of_eval_eq_zero; intro y
        have hev := congrArg (eval (Sum.elim ![x₀', x₁', x₂'] y)) h0
        rw [map_zero, hsubTop_ev] at hev
        have hpd12 : eval y (pderiv q (pderiv mp (topA P x₀' x₁' x₂'))) =
            eval (topProfile x₀' x₁' x₂' y 0) (pderiv (lagW3 q) (pderiv (lagW3 mp) A)) := by
          have hp2deg : (pderiv mp (topA P x₀' x₁' x₂')).degreeOf q ≤ 1 :=
            (degreeOf_pderiv_le' _ mp q).trans (isMultiAffine_topA hMA x₀' x₁' x₂' q)
          have hp2AMA : IsMultiAffine (pderiv (lagW3 mp) A) := fun v ↦
            (degreeOf_pderiv_le' _ (lagW3 mp) v).trans (isMultiAffine_pderiv_top4V hMA v)
          have hup (c : K) : topProfile x₀' x₁' x₂' (Function.update y q c) 0 =
              Function.update (topProfile x₀' x₁' x₂' y 0) (lagW3 q) c := by
            funext v; by_cases hv : v = lagW3 q
            · subst hv; simp [topProfile, weight_lagW3_eq q, lagW3Idx_lagW3]
            · rw [Function.update_of_ne hv]; unfold topProfile
              split_ifs with h0' h1' h2' h3' <;> try rfl
              have hne' : lagW3Idx v ≠ q := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
              exact Function.update_of_ne hne' c y
          have e1 := eval_update_of_degreeOf_le_one hp2deg y 1
          rw [eval_pderiv_of_isMultiAffine hp2AMA (lagW3 q), ← hup 1, ← hup 0, ← hpd_top, ← hpd_top]
          linear_combination -e1
        dsimp only [detQ] at hev
        simp only [map_sub, map_mul, eval_topA, hpd_top, hpd12] at hev ⊢
        exact hev
      obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hβ_poly hdet_poly)
      rw [map_mul] at hg
      set x₀ := g (.inl 0); set x₁ := g (.inl 1); set x₂ := g (.inl 2); set y := g ∘ Sum.inr
      have hg_eq : g = Sum.elim ![x₀, x₁, x₂] y := by
        funext u; rcases u with i | j
        · fin_cases i <;> rfl
        · rfl
      rw [hg_eq, hsubTop_ev, hsubTop_ev] at hg
      refine ⟨x₀, x₁, x₂, fun h0 ↦ left_ne_zero_of_mul hg (by rw [← hpd_top, h0, map_zero]), fun t₀ ↦ ?_⟩
      by_contra hall; push Not at hall
      -- If `eval (update y_s q t₀) (topA P x₀ x₁ x₂) = 0` for ALL `y_s`, then `detQ` vanishes at `(x₀, x₁, x₂, y)`!
      set T := topA P x₀ x₁ x₂
      have hTMA := isMultiAffine_topA hMA x₀ x₁ x₂
      have hT_eq (u : Fin 4 → K) : eval u T = (u q - t₀) * eval u (pderiv q T) := by
        have e1 := eval_update_of_degreeOf_le_one (hTMA q) u (u q)
        have e0 := eval_update_of_degreeOf_le_one (hTMA q) u t₀
        rw [Function.update_eq_self] at e1; rw [hall u] at e0
        linear_combination e1 - e0
      have hpd_mp (u : Fin 4 → K) : eval u (pderiv mp T) = (u q - t₀) * eval u (pderiv q (pderiv mp T)) := by
        have e1 := eval_update_of_degreeOf_le_one (hTMA mp) u 1
        have e0 := eval_update_of_degreeOf_le_one (hTMA mp) u 0
        have hpd2 : eval u (pderiv q (pderiv mp T)) =
            eval (Function.update u mp 1) (pderiv q T) - eval (Function.update u mp 0) (pderiv q T) := by
          rw [pderiv_comm']
          have h1 := eval_update_of_degreeOf_le_one
            ((degreeOf_pderiv_le' T q mp).trans (hTMA mp)) u 1
          linear_combination -h1
        dsimp only [T] at hT_eq
        rw [hT_eq, hT_eq, Function.update_of_ne hqmp, Function.update_of_ne hqmp] at e1
        rw [hpd2]; linear_combination -e1
      have hdet0 : eval (topProfile x₀ x₁ x₂ y 0) detQ = 0 := by
        have hpd12 : eval y (pderiv q (pderiv mp T)) =
            eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 q) (pderiv (lagW3 mp) A)) := by
          have hp2deg : (pderiv mp T).degreeOf q ≤ 1 := (degreeOf_pderiv_le' _ mp q).trans (hTMA q)
          have hp2AMA : IsMultiAffine (pderiv (lagW3 mp) A) := fun v ↦
            (degreeOf_pderiv_le' _ (lagW3 mp) v).trans (isMultiAffine_pderiv_top4V hMA v)
          have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y q c) 0 =
              Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 q) c := by
            funext v; by_cases hv : v = lagW3 q
            · subst hv; simp [topProfile, weight_lagW3_eq q, lagW3Idx_lagW3]
            · rw [Function.update_of_ne hv]; unfold topProfile
              split_ifs with h0' h1' h2' h3' <;> try rfl
              have hne' : lagW3Idx v ≠ q := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
              exact Function.update_of_ne hne' c y
          have e1 := eval_update_of_degreeOf_le_one hp2deg y 1
          rw [eval_pderiv_of_isMultiAffine hp2AMA (lagW3 q), ← hup 1, ← hup 0, ← hpd_top, ← hpd_top]
          linear_combination -e1
        dsimp only [detQ, A]; simp only [map_sub, map_mul]
        rw [← eval_topA, ← hpd_top, ← hpd_top, ← hpd12]
        dsimp only [T] at hT_eq hpd_mp ⊢
        rw [hT_eq y, hpd_mp y]; ring
      exact right_ne_zero_of_mul hg hdet0
    · have hA_poly : aeval subTop (pderiv top4V P) ≠ 0 := by
        obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAne'
        intro h0; have := congrArg (eval (Sum.elim ![x₀', x₁', x₂'] y)) h0
        rw [map_zero, hsubTop_ev, ← eval_topA] at this; exact hy this
      obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hβ_poly hA_poly)
      rw [map_mul] at hg
      set x₀ := g (.inl 0); set x₁ := g (.inl 1); set x₂ := g (.inl 2); set y := g ∘ Sum.inr
      have hg_eq : g = Sum.elim ![x₀, x₁, x₂] y := by
        funext u; rcases u with i | j
        · fin_cases i <;> rfl
        · rfl
      rw [hg_eq, hsubTop_ev, hsubTop_ev] at hg
      refine ⟨x₀, x₁, x₂, fun h0 ↦ left_ne_zero_of_mul hg (by rw [← hpd_top, h0, map_zero]), fun t₀ ↦ ⟨y, ?_⟩⟩
      have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ q) y t₀
      have e0 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ q) y (y q)
      rw [Function.update_eq_self] at e0
      rw [hq0 x₀ x₁ x₂, map_zero] at e1 e0; simp only [mul_zero, zero_add] at e1 e0
      rw [e1, ← e0, eval_topA]; exact right_ne_zero_of_mul hg
  obtain ⟨x₀, x₁, x₂, hβx, hys_ex⟩ := hgood_x
  obtain ⟨y_k, hyk⟩ := CubeType.exists_eval_ne_zero_iff.mpr hβx
  -- Compute `t₀` at `(x₀, x₁, x₂, y_k)` and pick `y_s`!
  let aBase : Cube.InitialData 4 K := fun w ↦
    if Cube.weight w.1 = 0 then x₀
    else if Cube.weight w.1 = 1 then x₁
    else if Cube.weight w.1 = 2 then x₂
    else if w.1 k₀ = false then y_k (lagW3Idx (Fin.removeNth k₀ w.1))
    else 0
  have hl_k0 (a : Cube.InitialData 4 K) (hlow : ∀ w : Cube.InitialVertex 4, w.1 k₀ = false → a w = aBase w) :
      lower4 (pin5 k₀ F x₁ x₂ a) k₀ = topProfile x₀ x₁ x₂ y_k 0 := by
    rw [pin5_lower4, faceF_self]
    have ha_l : lower4 a k₀ = topProfile x₀ x₁ x₂ y_k 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top, topProfile, weight_top4V_eq]
      · have hlt : Cube.weight (Fin.insertNth k₀ false v) < 4 := weight_insertNth_false_lt k₀ v hv
        simp only [lower4, ext0, hlt, ↓reduceDIte]
        rw [hlow _ (by simp)]
        simp only [aBase, weight_insertNth_false_eq, Fin.insertNth_apply_same, Fin.removeNth_insertNth, topProfile]
        split_ifs with h0 h1 h2 h3 <;> try rfl
        have hle := Cube.CountingCompletion.weight_le v
        have h4 : Cube.weight v = 4 := by omega
        exact absurd ((weight_eq_four_iff v).mp h4) hv
    rw [ha_l]
    funext v; unfold pinProfile; cases hu : v10OfVertex v with
    | none => rfl
    | some u =>
      have hvv := (v10Vertex_of_v10OfVertex hu).symm; subst hvv
      cases u with
      | inl j => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW1_eq j]
      | inr s => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW2 s]
  set t₀_val := -eval (pin5 k₀ F x₁ x₂ aBase) (αA5 P k₀ m) / eval (pin5 k₀ F x₁ x₂ aBase) (βA5 P k₀ m)
  obtain ⟨y_s, hys⟩ := hys_ex t₀_val
  let a : Cube.InitialData 4 K := fun w ↦
    if Cube.weight w.1 = 0 then x₀
    else if Cube.weight w.1 = 1 then x₁
    else if Cube.weight w.1 = 2 then x₂
    else if w.1 k₀ = false then y_k (lagW3Idx (Fin.removeNth k₀ w.1))
    else if w.1 s₀ = false then y_s (lagW3Idx (Fin.removeNth s₀ w.1))
    else 0
  have ha_low : ∀ w : Cube.InitialVertex 4, w.1 k₀ = false → a w = aBase w := fun w hw ↦ by
    simp [a, aBase, hw]
  have ha_k0 : lower4 (pin5 k₀ F x₁ x₂ a) k₀ = topProfile x₀ x₁ x₂ y_k 0 := hl_k0 a ha_low
  have ha_k0_base : lower4 (pin5 k₀ F x₁ x₂ aBase) k₀ = topProfile x₀ x₁ x₂ y_k 0 := hl_k0 aBase (fun _ _ ↦ rfl)
  have ht0_eq : -eval (pin5 k₀ F x₁ x₂ a) (αA5 P k₀ m) / eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) = t₀_val := by
    dsimp only [t₀_val]; rw [eval_αA5, eval_βA5, eval_αA5, eval_βA5, ha_k0, ha_k0_base]
  apply clearStar_ne_zero_of_exists
  refine ⟨x₁, x₂, a, ?_, ?_⟩
  · rw [eval_βA5, ha_k0, ← hpd_top]; exact hyk
  · rw [eval_lowerA4_eq_pderiv hMA]
    have hl_s0 : lower4 (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) s₀ =
        topProfile x₀ x₁ x₂ (Function.update y_s q t₀_val) 0 := by
      unfold aStar5; rw [ht0_eq, lower4_update_wEdge5 hks]
      have hs0_base : lower4 (pin5 k₀ F x₁ x₂ a) s₀ = topProfile x₀ x₁ x₂ (Function.update y_s q (a (wEdge5 k₀ s₀ hks))) 0 := by
        rw [pin5_lower4]
        have ha_s : lower4 a s₀ = topProfile x₀ x₁ x₂ (Function.update y_s q (a (wEdge5 k₀ s₀ hks))) 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp [lower4, ext0, weight_insertNth_false_top, topProfile, weight_top4V_eq]
          · have hlt : Cube.weight (Fin.insertNth s₀ false v) < 4 := weight_insertNth_false_lt s₀ v hv
            simp only [lower4, ext0, hlt, ↓reduceDIte]
            by_cases h0 : Cube.weight v = 0
            · simp [a, weight_insertNth_false_eq, h0, topProfile]
            · by_cases h1 : Cube.weight v = 1
              · simp [a, weight_insertNth_false_eq, h1, topProfile]
              · by_cases h2 : Cube.weight v = 2
                · simp [a, weight_insertNth_false_eq, h2, topProfile]
                · have hle := Cube.CountingCompletion.weight_le v
                  have h3 : Cube.weight v = 3 := by
                    by_contra hne3; have h4 : Cube.weight v = 4 := by omega
                    exact hv ((weight_eq_four_iff v).mp h4)
                  by_cases hvq : v = lagW3 q
                  · subst hvq
                    have hew : (⟨Fin.insertNth s₀ false (lagW3 q), hlt⟩ : Cube.InitialVertex 4) = wEdge5 k₀ s₀ hks :=
                      Subtype.ext (insertNth_false_lagW3_slotOfFace_eq_wEdge5 k₀ s₀ hks)
                    rw [hew]; simp [topProfile, h3, lagW3Idx_lagW3]
                  · have hne_q : lagW3Idx v ≠ q := fun hEq ↦ hvq (by rw [← hEq, lagW3_lagW3Idx h3])
                    have htk : (Fin.insertNth s₀ false v : Vertex 5) k₀ = true := by
                      have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
                      rw [hveq]; exact insertNth_false_lagW3_apply_ne k₀ s₀ (lagW3Idx v) hks hne_q
                    simp [a, weight_insertNth_false_eq, h3, htk, Fin.insertNth_apply_same,
                      Fin.removeNth_insertNth, topProfile, hne_q]
        rw [ha_s]
        funext v; unfold pinProfile; cases hu : v10OfVertex v with
        | none => rfl
        | some u =>
          have hvv := (v10Vertex_of_v10OfVertex hu).symm; subst hvv
          cases u with
          | inl j => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW1_eq j]
          | inr s => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW2 s]
      rw [hs0_base]
      funext v; by_cases hv : v = lagW3 q
      · subst hv; rw [Function.update_self]; simp [topProfile, weight_lagW3_eq q, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3' <;> try rfl
        have hne' : lagW3Idx v ≠ q := fun hEq ↦ hv (by rw [← hEq, lagW3_lagW3Idx h3'])
        simp [hne']
    rw [hl_s0, ← eval_topA]; exact hys

/-- `clearStar (upperW k₀ s₀) ≠ 0` from `hd1`! -/
lemma clearStar_upperW_k0_s0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (F : Finset V10) (k₀ : Fin 5) (m : Fin 4)
    (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hd1 : ∀ r : Fin 5, r ≠ k₀ → r ≠ k₀.succAbove m →
      ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r k₀)) :
    clearStar P k₀ m F (upperW (polyFn P) k₀ (k₀.succAbove m)) ≠ 0 := by
  set s₀ := k₀.succAbove m
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  -- Step 1: Build ONE point `(a₀, x₁, x₂)` where `upper_{k₀}`'s `solveWronskian ≠ 0` (at some `z₀`)
  -- AND `lowerOmega P k₀ r ≠ 0` for all `r ∉ {k₀, s₀}`!
  have hMA := h.multiAffine
  set W := solveWronskian P (lagW3 (slotOfFace k₀ s₀))
  have hW_ne : W ≠ 0 := solveWronskian_ne_zero h.irreducible h.fullSupport hMA (lagW3_ne_top4V _)
  obtain ⟨u₀, hu₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW_ne
  let z₀ : Fin 4 → K := fun j ↦ u₀ (lagW3 j)
  let upPoly : MvPolynomial (Cube.InitialVertex 4 ⊕ Fin 2) K :=
    aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then subPin5 k₀ F (upperInit5 k₀ v hv)
      else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
      else 0) W
  have hupPoly_ne : upPoly ≠ 0 := by
    let a0 : Cube.InitialData 4 K := fun w ↦
      if w.1 k₀ = true then u₀ (Fin.removeNth k₀ w.1) else 0
    intro h0; have hev := congrArg (eval (Sum.elim a0 ![0, 0])) h0
    rw [map_zero] at hev; dsimp only [upPoly] at hev; rw [eval_aeval_eq] at hev
    have harg : (fun v ↦ eval (Sum.elim a0 ![0, 0]) (if hv : Cube.weight v < 3 then subPin5 k₀ F (upperInit5 k₀ v hv)
        else if Cube.weight v = 3 then C (z₀ (lagW3Idx v)) else 0)) = Function.update u₀ top4V 0 := by
      funext v; by_cases hv : Cube.weight v < 3
      · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv; omega
        rw [Function.update_of_ne hneT, dite_eq_left hv]
        have hnotF : ¬ ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 k₀ v hv := by
          rintro ⟨u, _, hEq⟩
          have h1 := congrArg (fun w : Cube.InitialVertex 4 ↦ w.1 k₀) hEq
          simp [embedV10On5, upperInit5] at h1
        dsimp only [subPin5]; rw [ite_eq_right hnotF]; simp [a0, upperInit5]
      · by_cases hv3 : Cube.weight v = 3
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
          rw [Function.update_of_ne hneT, dite_eq_right hv, ite_eq_left hv3, eval_C]
          simp [z₀, lagW3_lagW3Idx hv3]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v = 4 := by omega
          have hT : v = top4V := (weight_eq_four_iff v).mp h4
          subst hT; simp [hv, hv3]
    rw [harg] at hev
    rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' hMA _)] at hev; exact hu₀ hev
  have hOm_poly (r : Fin 5) (hrk : r ≠ k₀) (hrs : r ≠ s₀) :
      aeval (subPin5 (K := K) k₀ F) (lowerOmega P k₀ r) ≠ 0 := by
    intro h0; apply hd1 r hrk hrs
    intro x₁ x₂ a4
    let a : Cube.InitialData 4 K := fun w ↦
      if w.1 r = false then a4 (Fin.removeNth r w.1) else 0
    have hl : lower4 a r = Function.update a4 top4V 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
      · simp [lower4, ext0, weight_insertNth_false_lt r v hv, a, hv]
    have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
    rw [map_zero, eval_aeval_subPin5, eval_lowerOmega, pin5_lower4, hl] at hev
    have hpp : pinProfile (faceF F k₀ r) x₁ x₂ (Function.update a4 top4V 0) =
        Function.update (pinProfile (faceF F k₀ r) x₁ x₂ a4) top4V 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [pinProfile_top4V]
      · rw [Function.update_of_ne hv]; unfold pinProfile
        cases v10OfVertex v with
        | none => exact Function.update_of_ne hv _ _
        | some u => cases u <;> (dsimp only; split_ifs <;> simp [Function.update_of_ne hv])
    rw [hpp] at hev
    rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' hMA (lagW3 (slotOfFace r k₀)))] at hev; exact hev
  let rem5 : Finset (Fin 5) := (Finset.univ.erase k₀).erase s₀
  have hprod_ne : upPoly * ∏ r ∈ rem5, aeval (subPin5 k₀ F) (lowerOmega P k₀ r) ≠ 0 :=
    mul_ne_zero hupPoly_ne (Finset.prod_ne_zero_iff.mpr fun r hr ↦
      hOm_poly r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1)
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  set a0 : Cube.InitialData 4 K := g ∘ Sum.inl
  set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a0 ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, map_prod] at hg
  -- Apply `exists_upperW_ne_zero_updating_private_edges` at `(k₀, s₀)` to `pin5 k₀ F x₁ x₂ a0`!
  obtain ⟨a', ha'_eq, ha'_W⟩ := exists_upperW_ne_zero_updating_private_edges hMA hks (pin5 k₀ F x₁ x₂ a0)
    ⟨z₀, by
      have h1 := left_ne_zero_of_mul hg
      dsimp only [upPoly] at h1; rw [eval_aeval_eq] at h1
      have heq : eval (fun v ↦ if hv : Cube.weight v < 3 then pin5 k₀ F x₁ x₂ a0 (upperInit5 k₀ v hv)
          else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) (solveWronskian P (lagW3 (slotOfFace k₀ s₀))) =
          eval (fun v ↦ eval (Sum.elim a0 ![x₁, x₂]) (if hv : Cube.weight v < 3 then subPin5 k₀ F (upperInit5 k₀ v hv)
          else if Cube.weight v = 3 then C (z₀ (lagW3Idx v)) else 0)) (solveWronskian P (lagW3 (slotOfFace k₀ s₀))) := by
        apply eval_congr_fun; intro v; split_ifs with hv hv3
        · have := eval_aeval_subPin5 k₀ F a0 x₁ x₂ (X (upperInit5 k₀ v hv)); simpa using this.symm
        · simp
        · simp
      rwa [heq]⟩
    (fun m' hm' ↦ by
      have hmem : k₀.succAbove m' ∈ rem5 := Finset.mem_erase.mpr
        ⟨fun hEq ↦ (Finset.mem_erase.mp hm').1 (by rw [← slotOfFace_succAbove_self k₀ m', hEq]),
         Finset.mem_erase.mpr ⟨Fin.succAbove_ne k₀ m', Finset.mem_univ _⟩⟩
      have h1 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) _ hmem
      rwa [eval_aeval_subPin5] at h1)
  -- `a'` still lies in `pin5 k₀ F x₁ x₂ a'` because only weight-3 edges changed!
  have ha'_pin : pin5 k₀ F x₁ x₂ a' = a' := by
    funext w; unfold pin5
    by_cases hex : ∃ u ∈ F, embedV10On5 k₀ u = w
    · rw [ite_eq_left hex]
      have ⟨u, _, hEq⟩ := hex
      have hne_w3 : ∀ m' ∈ Finset.univ.erase (slotOfFace k₀ s₀),
          w ≠ wEdge5 k₀ (k₀.succAbove m') (Fin.succAbove_ne k₀ m').symm := fun m' _ hW ↦ by
        have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) (hEq.trans hW)
        rw [weight_embedV10On5, weight_wEdge5_eq] at hc; cases u <;> simp at hc
      rw [ha'_eq w hne_w3]
      conv_rhs => unfold pin5; rw [ite_eq_left hex]
    · rw [ite_eq_right hex]
  have hUW_ne : aeval (subPin5 (K := K) k₀ F) (upperW (polyFn P) k₀ s₀) ≠ 0 := by
    intro h0; have hev := congrArg (eval (Sum.elim a' ![x₁, x₂])) h0
    rw [map_zero, eval_aeval_subPin5, ha'_pin] at hev; exact ha'_W hev
  -- Combine `subPin5_βA5_ne_zero` with `hUW_ne`, using `eval_upperW_update_wEdge5_self`!
  obtain ⟨g', hg'⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (subPin5_βA5_ne_zero P k₀ m F hβ hMA) hUW_ne)
  set a1 : Cube.InitialData 4 K := g' ∘ Sum.inl
  set y₁ := g' (.inr 0); set y₂ := g' (.inr 1)
  have hg'_eq : g' = Sum.elim a1 ![y₁, y₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg'_eq, map_mul, eval_aeval_subPin5, eval_aeval_subPin5] at hg'
  apply clearStar_ne_zero_of_exists
  refine ⟨y₁, y₂, a1, left_ne_zero_of_mul hg', ?_⟩
  unfold aStar5; rw [eval_upperW_update_wEdge5_self hMA hks]; exact right_ne_zero_of_mul hg'

/-- **Master Pin-Blowup Exclusion (`pin_blow_master`)**:
If `OmegaZeroOnPin P F m`, `β_A ≠ 0`, `clearStar (lowerA4 s₀) ≠ 0`, `clearStar (upperW k₀ s₀) ≠ 0`,
AND `clearStar (upperW i k₀) ≠ 0` (`i ≠ k₀`), then `False`! -/
theorem pin_blow_master [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (F : Finset V10) (k₀ : Fin 5) (m : Fin 4) {i : Fin 5} (hik : i ≠ k₀)
    (hZ : OmegaZeroOnPin P F m)
    (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hlA : clearStar P k₀ m F (lowerA4 (polyFn P) (k₀.succAbove m)) ≠ 0)
    (hUk : clearStar P k₀ m F (upperW (polyFn P) k₀ (k₀.succAbove m)) ≠ 0)
    (hUi : clearStar P k₀ m F (upperW (polyFn P) i k₀) ≠ 0) : False := by
  set s₀ := k₀.succAbove m
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  have hden := subPin5_βA5_ne_zero P k₀ m F hβ h.multiAffine
  have hprod : aeval (subPin5 k₀ F) (βA5 P k₀ m) *
      clearStar P k₀ m F (lowerA4 (polyFn P) s₀) *
      clearStar P k₀ m F (upperW (polyFn P) k₀ s₀) *
      clearStar P k₀ m F (upperW (polyFn P) i k₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hden hlA) hUk) hUi
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  set a : Cube.InitialData 4 K := g ∘ Sum.inl
  set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, map_mul, map_mul, eval_aeval_subPin5] at hg
  have hβ_ne : eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have hlA_ne : eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (lowerA4 (polyFn P) s₀) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
    rw [clearStar_eval P k₀ m F _ a x₁ x₂ hβ_ne] at h1
    exact right_ne_zero_of_mul h1
  have hUk_ne : eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperW (polyFn P) k₀ s₀) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
    rw [clearStar_eval P k₀ m F _ a x₁ x₂ hβ_ne] at h1
    exact right_ne_zero_of_mul h1
  have hUi_ne : eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperW (polyFn P) i k₀) ≠ 0 := by
    have h1 := right_ne_zero_of_mul hg
    rw [clearStar_eval P k₀ m F _ a x₁ x₂ hβ_ne] at h1
    exact right_ne_zero_of_mul h1
  have hOm0 : eval (pin5 k₀ F x₁ x₂ a) (lowerOmega P s₀ k₀) = 0 := by
    rw [eval_lowerOmega, pin5_lower4, faceF_self, slotOfFace_succAbove_self]
    exact hZ x₁ x₂ (lower4 a k₀)
  have hβA0 : eval (lower4 (pin5 k₀ F x₁ x₂ a) k₀) (pderiv (lagW3 m) (pderiv top4V P)) ≠ 0 := by
    rwa [← eval_βA5]
  have hdich := indet_blowup_dichotomy h hik (pin5 k₀ F x₁ x₂ a) hOm0 hβA0
  dsimp only at hdich
  have haS : Function.update (pin5 k₀ F x₁ x₂ a) (wEdge5 k₀ s₀ hks)
      (-eval (Function.update (lower4 (pin5 k₀ F x₁ x₂ a) k₀) (lagW3 m) 0) (pderiv top4V P) /
        eval (lower4 (pin5 k₀ F x₁ x₂ a) k₀) (pderiv (lagW3 m) (pderiv top4V P))) =
      aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a) := by
    unfold aStar5; rw [eval_αA5, eval_βA5]
  rw [haS] at hdich
  rcases hdich with ⟨hUA, hUB⟩ | hUW
  · -- Resultant elimination: `hUA`, `hUB`, and `hlA_ne` force `eval aStar (upperW k₀ s₀) = 0`!
    apply hUk_ne
    have hsA := congrArg (eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a))) (upperA4_split_edge (polyFn P) hks)
    have hsB := congrArg (eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a))) (upperB4_split_edge (polyFn P) hks)
    simp only [map_sub, map_mul] at hsA hsB
    rw [hUA] at hsA; rw [hUB] at hsB
    unfold upperW; simp only [map_sub, map_mul]
    have hmul : eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (lowerA4 (polyFn P) s₀) *
        (eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperB0 (polyFn P) k₀ s₀) *
         eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperA1 (polyFn P) k₀ s₀) -
         eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperB1 (polyFn P) k₀ s₀) *
         eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperA0 (polyFn P) k₀ s₀)) = 0 := by
      linear_combination eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperA1 (polyFn P) k₀ s₀) * hsB.symm -
        eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (upperB1 (polyFn P) k₀ s₀) * hsA.symm
    exact (mul_eq_zero.mp hmul).resolve_left hlA_ne
  · exact hUi_ne hUW

/-- Lift `clearStar (upperW i k₀) ≠ 0` from `hOm_i` (all 3 `lowerOmega P i r` on `a*`) and
`hU_i` (`solveWronskian` of `upper_i` nonzero on `a*` at some `z₀`)! -/
lemma clearStar_upperW_i_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (F : Finset V10) (k₀ : Fin 5) (m : Fin 4) {i : Fin 5} (hik : i ≠ k₀)
    (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hOm_i : ∀ r : Fin 5, r ≠ k₀ → r ≠ i → clearStar P k₀ m F (lowerOmega P i r) ≠ 0)
    (hU_i : ∃ (x₁ x₂ : K) (a₀ : Cube.InitialData 4 K) (z₀ : Fin 4 → K),
      eval (pin5 k₀ F x₁ x₂ a₀) (βA5 P k₀ m) ≠ 0 ∧
      eval (fun v ↦ if hv : Cube.weight v < 3 then aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a₀) (upperInit5 i v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0)
        (solveWronskian P (lagW3 (slotOfFace i k₀))) ≠ 0) :
    clearStar P k₀ m F (upperW (polyFn P) i k₀) ≠ 0 := by
  obtain ⟨x₁₀, x₂₀, a₀, z₀, hβ₀, hU₀⟩ := hU_i
  set W := solveWronskian P (lagW3 (slotOfFace i k₀))
  let W_mv : MvPolynomial (Cube.InitialVertex 4) K :=
    aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then X (upperInit5 i v hv)
      else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
      else 0) W
  have hW_mv_ev (b : Cube.InitialData 4 K) : eval b W_mv =
      eval (fun v ↦ if hv : Cube.weight v < 3 then b (upperInit5 i v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) W := by
    dsimp only [W_mv]; rw [eval_aeval_eq]; congr 2; funext v; split_ifs <;> simp
  have hW_cs : clearStar P k₀ m F W_mv ≠ 0 :=
    clearStar_ne_zero_of_exists P k₀ m F W_mv ⟨x₁₀, x₂₀, a₀, hβ₀, by rw [hW_mv_ev]; exact hU₀⟩
  let rem_i : Finset (Fin 5) := (Finset.univ.erase k₀).erase i
  have hprod : aeval (subPin5 k₀ F) (βA5 P k₀ m) * clearStar P k₀ m F W_mv *
      ∏ r ∈ rem_i, clearStar P k₀ m F (lowerOmega P i r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (subPin5_βA5_ne_zero P k₀ m F hβ hMA) hW_cs)
      (Finset.prod_ne_zero_iff.mpr fun r hr ↦
        hOm_i r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1)
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  set a : Cube.InitialData 4 K := g ∘ Sum.inl
  set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, map_mul, map_prod, eval_aeval_subPin5] at hg
  have hβ_ne : eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hg)
  have hW_ne : eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) W_mv ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
    rw [clearStar_eval P k₀ m F W_mv a x₁ x₂ hβ_ne] at h1; exact right_ne_zero_of_mul h1
  have hOm_ne (m' : Fin 4) (hm' : m' ∈ Finset.univ.erase (slotOfFace i k₀)) :
      eval (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) (lowerOmega P i (i.succAbove m')) ≠ 0 := by
    have hmem : i.succAbove m' ∈ rem_i := Finset.mem_erase.mpr
      ⟨Fin.succAbove_ne i m', Finset.mem_erase.mpr
        ⟨fun hEq ↦ (Finset.mem_erase.mp hm').1 (by rw [← slotOfFace_succAbove_self i m', hEq]), Finset.mem_univ _⟩⟩
    have h1 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) _ hmem
    rw [clearStar_eval P k₀ m F _ a x₁ x₂ hβ_ne] at h1; exact right_ne_zero_of_mul h1
  -- Apply `exists_upperW_ne_zero_updating_private_edges` at `(i, k₀)` to `aStar5`!
  obtain ⟨a', ha'_eq, ha'_W⟩ := exists_upperW_ne_zero_updating_private_edges hMA hik
    (aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a)) ⟨z₀, by rwa [← hW_mv_ev]⟩ hOm_ne
  -- Since the 3 modified edges `wEdge5 i (i.succAbove m')` (`m' ≠ slotOfFace i k₀`) ALL have `true` at `k₀`,
  -- `a'` agrees with `pin5 k₀ F x₁ x₂ a` on ALL of `lower_{k₀}` (except `e`, which is ALREADY `t₀`!),
  -- AND `a'` agrees with `pin5 k₀ F x₁ x₂ a'`!
  have hpriv_tk (m' : Fin 4) (hm' : m' ∈ Finset.univ.erase (slotOfFace i k₀)) :
      (wEdge5 i (i.succAbove m') (Fin.succAbove_ne i m').symm).1 k₀ = true := by
    have hne_k : i.succAbove m' ≠ k₀ := fun hEq ↦
      (Finset.mem_erase.mp hm').1 (by rw [← slotOfFace_succAbove_self i m', hEq])
    simp [wEdge5, hik.symm, hne_k.symm]
  have ha'_pin : pin5 k₀ F x₁ x₂ a' = a' := by
    funext w; unfold pin5
    by_cases hex : ∃ u ∈ F, embedV10On5 k₀ u = w
    · obtain ⟨u, hu, hEq⟩ := hex
      have hex' : ∃ u ∈ F, embedV10On5 k₀ u = w := ⟨u, hu, hEq⟩
      rw [ite_eq_left hex']
      have hne_w3 : ∀ m' ∈ Finset.univ.erase (slotOfFace i k₀),
          w ≠ wEdge5 i (i.succAbove m') (Fin.succAbove_ne i m').symm := fun m' _ hW ↦ by
        have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) (hEq.trans hW)
        rw [weight_embedV10On5, weight_wEdge5_eq] at hc; cases u <;> simp at hc
      rw [ha'_eq w hne_w3]
      have hne_e : w ≠ wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm := fun hW ↦ by
        have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) (hEq.trans hW)
        rw [weight_embedV10On5, weight_wEdge5_eq] at hc; cases u <;> simp at hc
      unfold aStar5; rw [Function.update_of_ne hne_e]; unfold pin5; rw [ite_eq_left hex']
    · rw [ite_eq_right hex]
  have ha'_low : ∀ w : Cube.InitialVertex 4, w.1 k₀ = false →
      a' w = aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a) w := fun w hw ↦
    ha'_eq w fun m' hm' hEq ↦ by
      have := hpriv_tk m' hm'; rw [← hEq, hw] at this; simp at this
  have hβ_eq : eval a' (βA5 P k₀ m) = eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) := by
    rw [eval_βA5, eval_βA5]
    have h4 : lower4 a' k₀ = Function.update (lower4 (pin5 k₀ F x₁ x₂ a) k₀) (lagW3 m)
        (-eval (pin5 k₀ F x₁ x₂ a) (αA5 P k₀ m) / eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m)) := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top, (lagW3_ne_top4V m).symm]
      · have hlt := weight_insertNth_false_lt k₀ v hv
        simp only [lower4, ext0, hlt, ↓reduceDIte]
        rw [ha'_low _ (by simp)]
        unfold aStar5
        by_cases hvm : v = lagW3 m
        · subst hvm
          have hew : (⟨Fin.insertNth k₀ false (lagW3 m), hlt⟩ : Cube.InitialVertex 4) =
              wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm :=
            Subtype.ext (insertNth_false_lagW3_self_eq_wEdge5 k₀ m)
          rw [hew, Function.update_self, Function.update_self]
        · have hne : (⟨Fin.insertNth k₀ false v, hlt⟩ : Cube.InitialVertex 4) ≠
              wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm := fun hEq ↦ hvm (by
            have h1 := congrArg (fun x : Cube.InitialVertex 4 ↦ Fin.removeNth k₀ x.1) hEq
            simp only [Fin.removeNth_insertNth] at h1
            rw [h1]; exact removeNth_wEdge5_self k₀ m)
          rw [Function.update_of_ne hne, Function.update_of_ne hvm]; simp [lower4, ext0, hlt]
    rw [h4, eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA),
        eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA)]; simp
  have hα_eq : eval a' (αA5 P k₀ m) = eval (pin5 k₀ F x₁ x₂ a) (αA5 P k₀ m) := by
    rw [eval_αA5, eval_αA5]; apply eval_congr_fun; intro v
    by_cases hv : v = lagW3 m
    · subst hv; simp
    · rw [Function.update_of_ne hv, Function.update_of_ne hv]
      by_cases ht : v = top4V
      · subst ht; simp [lower4, ext0, weight_insertNth_false_top]
      · have hlt := weight_insertNth_false_lt k₀ v ht
        simp only [lower4, ext0, hlt, ↓reduceDIte]
        rw [ha'_low _ (by simp)]
        unfold aStar5
        have hne : (⟨Fin.insertNth k₀ false v, hlt⟩ : Cube.InitialVertex 4) ≠
            wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm := fun hEq ↦ hv (by
          have h1 := congrArg (fun x : Cube.InitialVertex 4 ↦ Fin.removeNth k₀ x.1) hEq
          simp only [Fin.removeNth_insertNth] at h1
          rw [h1]; exact removeNth_wEdge5_self k₀ m)
        rw [Function.update_of_ne hne]
  have ha'_star : aStar5 P k₀ m a' = a' := by
    unfold aStar5; rw [hα_eq, hβ_eq]
    funext w; by_cases hw : w = wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm
    · subst hw; rw [Function.update_self]
      have htk : (wEdge5 k₀ (k₀.succAbove m) (Fin.succAbove_ne k₀ m).symm).1 k₀ = false := by
        simp [wEdge5]
      rw [ha'_low _ htk]; simp [aStar5]
    · rw [Function.update_of_ne hw]
  apply clearStar_ne_zero_of_exists
  refine ⟨x₁, x₂, a', ?_, ?_⟩
  · rw [ha'_pin, hβ_eq]; exact hβ_ne
  · rw [ha'_pin, ha'_star]; exact ha'_W

/-- Helper: `clearStar (lowerOmega P i r) ≠ 0` when `r ≠ k₀, r ≠ s₀` and `¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r i)`! -/
lemma clearStar_lowerOmega_ne_zero_of_ne_s0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (F : Finset V10) (k₀ : Fin 5) (m : Fin 4) {i r : Fin 5}
    (hrk : r ≠ k₀) (hrs : r ≠ k₀.succAbove m)
    (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hOm : ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r i)) :
    clearStar P k₀ m F (lowerOmega P i r) ≠ 0 := by
  have hks : k₀ ≠ k₀.succAbove m := (Fin.succAbove_ne k₀ m).symm
  have hOm_poly : aeval (subPin5 (K := K) k₀ F) (lowerOmega P i r) ≠ 0 := by
    intro h0; apply hOm; intro x₁ x₂ a4
    let a : Cube.InitialData 4 K := fun w ↦ if w.1 r = false then a4 (Fin.removeNth r w.1) else 0
    have hl : lower4 a r = Function.update a4 top4V 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
      · simp [lower4, ext0, weight_insertNth_false_lt r v hv, a, hv]
    have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
    rw [map_zero, eval_aeval_subPin5, eval_lowerOmega, pin5_lower4, hl] at hev
    have hpp : pinProfile (faceF F k₀ r) x₁ x₂ (Function.update a4 top4V 0) =
        Function.update (pinProfile (faceF F k₀ r) x₁ x₂ a4) top4V 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [pinProfile_top4V]
      · rw [Function.update_of_ne hv]; unfold pinProfile
        cases v10OfVertex v with
        | none => exact Function.update_of_ne hv _ _
        | some u => cases u <;> (dsimp only; split_ifs <;> simp [Function.update_of_ne hv])
    rw [hpp] at hev
    rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' hMA (lagW3 (slotOfFace r i)))] at hev; exact hev
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (subPin5_βA5_ne_zero P k₀ m F hβ hMA) hOm_poly)
  set a : Cube.InitialData 4 K := g ∘ Sum.inl
  set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, eval_aeval_subPin5, eval_aeval_subPin5] at hg
  apply clearStar_ne_zero_of_exists
  refine ⟨x₁, x₂, a, left_ne_zero_of_mul hg, ?_⟩
  unfold aStar5; rw [eval_lowerOmega_update_wEdge5_of_ne hks hrk hrs]
  exact right_ne_zero_of_mul hg

/-- Helper: given `TopAPartner P m mp` and ANY polynomial `Q : MvPolynomial (InitialVertex 4) K` that
does NOT depend on `e_mp := wEdge5 k₀ (k₀.succAbove mp)` and does not vanish on `pin5 k₀ F`,
`clearStar P k₀ m F Q ≠ 0`! (Uses `mobius_range_cofinite` on `e_mp`!) -/
lemma clearStar_ne_zero_of_indep_partner [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (F : Finset V10) (k₀ : Fin 5) {m mp : Fin 4}
    (hpart : TopAPartner P m mp) (Q : MvPolynomial (Cube.InitialVertex 4) K)
    (hQ_indep : ∀ (b : Cube.InitialData 4 K) (lam : K),
      eval (Function.update b (wEdge5 k₀ (k₀.succAbove mp) (Fin.succAbove_ne k₀ mp).symm) lam) Q = eval b Q)
    (hQ_ne : aeval (subPin5 (K := K) k₀ F) Q ≠ 0) :
    clearStar P k₀ m F Q ≠ 0 := by
  have hne : m ≠ mp := hpart.1
  set s₀ := k₀.succAbove m
  set s_mp := k₀.succAbove mp
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  have hkmp : k₀ ≠ s_mp := (Fin.succAbove_ne k₀ mp).symm
  set e := wEdge5 k₀ s₀ hks
  set e_mp := wEdge5 k₀ s_mp hkmp
  have hemp_ne : e_mp ≠ e := fun hEq ↦ hne (by
    have h1 := congrArg (fun x : Cube.InitialVertex 4 ↦ x.1 s₀) hEq
    simp [e, e_mp, wEdge5, hks.symm] at h1
    exact k₀.succAbove_right_injective h1)
  -- `detA5 := aeval (lowEmbed5 k₀) (∂_m A * ∂_{mp} A - A * ∂_m ∂_{mp} A)` is nonzero on `pin5 k₀ F`!
  set A := pderiv top4V P
  have hAMA := isMultiAffine_pderiv_top4V hMA
  set detA : MvPolynomial (Vertex 4) K :=
    pderiv (lagW3 m) A * pderiv (lagW3 mp) A - A * pderiv (lagW3 m) (pderiv (lagW3 mp) A)
  have hdet_ne : aeval (subPin5 (K := K) k₀ F) (aeval (lowEmbed5 (K := K) k₀) detA) ≠ 0 := by
    obtain ⟨_, x₀, x₁, x₂, hdp⟩ := hpart
    have hsub_ne : pderiv m (topA P x₀ x₁ x₂) * pderiv mp (topA P x₀ x₁ x₂) -
        topA P x₀ x₁ x₂ * pderiv m (pderiv mp (topA P x₀ x₁ x₂)) ≠ 0 := sub_ne_zero.mpr hdp
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hsub_ne
    let a : Cube.InitialData 4 K := fun w ↦
      if Cube.weight w.1 = 0 then x₀
      else if Cube.weight w.1 = 1 then x₁
      else if Cube.weight w.1 = 2 then x₂
      else if w.1 k₀ = false then y (lagW3Idx (Fin.removeNth k₀ w.1))
      else 0
    have hl4 : lower4 (pin5 k₀ F x₁ x₂ a) k₀ = topProfile x₀ x₁ x₂ y 0 := by
      rw [pin5_lower4, faceF_self]
      have ha_l : lower4 a k₀ = topProfile x₀ x₁ x₂ y 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [lower4, ext0, weight_insertNth_false_top, topProfile, weight_top4V_eq]
        · have hlt := weight_insertNth_false_lt k₀ v hv
          simp only [lower4, ext0, hlt, ↓reduceDIte]
          simp only [a, weight_insertNth_false_eq, Fin.insertNth_apply_same, Fin.removeNth_insertNth, topProfile]
          split_ifs with h0 h1 h2 h3 <;> try rfl
          have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v = 4 := by omega
          exact absurd ((weight_eq_four_iff v).mp h4) hv
      rw [ha_l]; funext v; unfold pinProfile; cases hu : v10OfVertex v with
      | none => rfl
      | some u =>
        have hvv := (v10Vertex_of_v10OfVertex hu).symm; subst hvv
        cases u with
        | inl j => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW1_eq j]
        | inr s => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW2 s]
    intro h0; have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
    rw [map_zero, eval_aeval_subPin5, eval_aeval_lowEmbed5, hl4] at hev
    have hpdA (r : Fin 4) (u : Fin 4 → K) :
        eval u (pderiv r (topA P x₀ x₁ x₂)) = eval (topProfile x₀ x₁ x₂ u 0) (pderiv (lagW3 r) A) := by
      have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update u r c) 0 =
          Function.update (topProfile x₀ x₁ x₂ u 0) (lagW3 r) c := by
        funext v; by_cases hv : v = lagW3 r
        · subst hv; simp [topProfile, weight_lagW3_eq r, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; unfold topProfile
          split_ifs with h0' h1' h2' h3' <;> try rfl
          have hne' : lagW3Idx v ≠ r := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
          exact Function.update_of_ne hne' c u
      have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ r) u 1
      rw [eval_pderiv_of_isMultiAffine hAMA (lagW3 r), ← hup 1, ← hup 0, ← eval_topA, ← eval_topA]
      linear_combination -e1
    have hpd12 : eval y (pderiv m (pderiv mp (topA P x₀ x₁ x₂))) =
        eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv (lagW3 mp) A)) := by
      have hp2deg : (pderiv mp (topA P x₀ x₁ x₂)).degreeOf m ≤ 1 :=
        (degreeOf_pderiv_le' _ mp m).trans (isMultiAffine_topA hMA x₀ x₁ x₂ m)
      have hp2AMA : IsMultiAffine (pderiv (lagW3 mp) A) := fun v ↦
        (degreeOf_pderiv_le' _ (lagW3 mp) v).trans (hAMA v)
      have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
          Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
        funext v; by_cases hv : v = lagW3 m
        · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; unfold topProfile
          split_ifs with h0' h1' h2' h3' <;> try rfl
          have hne' : lagW3Idx v ≠ m := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
          exact Function.update_of_ne hne' c y
      have e1 := eval_update_of_degreeOf_le_one hp2deg y 1
      rw [eval_pderiv_of_isMultiAffine hp2AMA (lagW3 m), ← hup 1, ← hup 0, ← hpdA mp, ← hpdA mp]
      linear_combination -e1
    dsimp only [detA] at hev; simp only [map_sub, map_mul, eval_topA, hpdA, hpd12] at hev hy
    exact hy hev
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hdet_ne hQ_ne)
  set a : Cube.InitialData 4 K := g ∘ Sum.inl
  set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, eval_aeval_subPin5, eval_aeval_subPin5, eval_aeval_lowEmbed5] at hg
  set b := pin5 k₀ F x₁ x₂ a
  have hdet_b : eval (lower4 b k₀) detA ≠ 0 := left_ne_zero_of_mul hg
  have hQ_b : eval b Q ≠ 0 := right_ne_zero_of_mul hg
  -- `pQ(t) := eval (update b e t) Q` is a nonzero `Polynomial K`!
  let pQ : Polynomial K := aeval (Function.update (fun w ↦ Polynomial.C (b w)) e Polynomial.X) Q
  have hpQ_ev (t : K) : pQ.eval t = eval (Function.update b e t) Q := by
    dsimp only [pQ]; rw [eval_aeval_poly']; congr 2; funext w
    by_cases hw : w = e <;> simp [hw]
  have hpQ_ne : pQ ≠ 0 := fun h0 ↦ hQ_b (by
    have := congrArg (Polynomial.eval (b e)) h0
    rw [Polynomial.eval_zero, hpQ_ev, Function.update_eq_self] at this; exact this)
  -- Expand `αA5` and `βA5` linearly in `e_mp` (which is `lagW3 mp` on `lower_{k₀}`):
  set f := lower4 b k₀
  have hvne : lagW3 m ≠ lagW3 mp := fun h0 ↦ hne (lagW3_injective h0)
  have hf_emp (lam : K) : lower4 (Function.update b e_mp lam) k₀ = Function.update f (lagW3 mp) lam := by
    have h1 := lower4_update_wEdge5 hkmp.symm b lam
    rw [wEdge5_symm s_mp k₀ hkmp.symm, slotOfFace_succAbove_self] at h1; exact h1
  set f00 := Function.update (Function.update f (lagW3 m) 0) (lagW3 mp) 0
  set a00 := eval f00 A
  set a10 := eval f00 (pderiv (lagW3 m) A)
  set a01 := eval f00 (pderiv (lagW3 mp) A)
  set a11 := eval f00 (pderiv (lagW3 m) (pderiv (lagW3 mp) A))
  have hexp_A (u v : K) :
      eval (Function.update (Function.update f (lagW3 m) u) (lagW3 mp) v) A =
        a00 + a10 * u + a01 * v + a11 * u * v := by
    have h1 := eval_update_of_degreeOf_le_one (hAMA (lagW3 mp)) (Function.update f (lagW3 m) u) v
    have h2 := eval_update_of_degreeOf_le_one (hAMA (lagW3 m)) (Function.update f (lagW3 mp) 0) u
    have h3 := eval_update_of_degreeOf_le_one ((degreeOf_pderiv_le' A (lagW3 mp) (lagW3 m)).trans (hAMA (lagW3 m)))
      (Function.update f (lagW3 mp) 0) u
    have hc0 : Function.update (Function.update f (lagW3 m) u) (lagW3 mp) 0 =
        Function.update (Function.update f (lagW3 mp) 0) (lagW3 m) u :=
      Function.update_comm hvne u 0 f
    have hc00 : Function.update (Function.update f (lagW3 mp) 0) (lagW3 m) 0 = f00 :=
      (Function.update_comm hvne 0 0 f).symm
    have hdp_ind : eval (Function.update f (lagW3 m) u) (pderiv (lagW3 mp) A) =
        eval (Function.update (Function.update f (lagW3 mp) 0) (lagW3 m) u) (pderiv (lagW3 mp) A) := by
      rw [← hc0, eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
    have hdp2_ind : eval (Function.update f (lagW3 mp) 0) (pderiv (lagW3 m) (pderiv (lagW3 mp) A)) = a11 := by
      have hMA2 : IsMultiAffine (pderiv (lagW3 mp) A) := fun w ↦
        (degreeOf_pderiv_le' A (lagW3 mp) w).trans (hAMA w)
      dsimp only [a11]
      rw [eval_pderiv_of_isMultiAffine hMA2, eval_pderiv_of_isMultiAffine hMA2, ← hc00]; simp
    have hdp1_ind : eval (Function.update f (lagW3 mp) 0) (pderiv (lagW3 m) A) = a10 := by
      dsimp only [a10]
      rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA, ← hc00]; simp
    rw [hc0] at h1; rw [hc00] at h2 h3
    rw [hdp_ind] at h1; rw [hdp2_ind] at h3; rw [hdp1_ind] at h2
    dsimp only [a00, a01]; linear_combination h1 + h2 + v * h3
  have hexp_dm (v : K) : eval (Function.update f (lagW3 mp) v) (pderiv (lagW3 m) A) = a10 + a11 * v := by
    rw [eval_pderiv_of_isMultiAffine hAMA]
    have h1 := hexp_A 1 v; have h0 := hexp_A 0 v
    rw [Function.update_comm hvne 1 v f] at h1
    rw [Function.update_comm hvne 0 v f] at h0
    linear_combination h1 - h0
  have hexp_dmp (u : K) : eval (Function.update f (lagW3 m) u) (pderiv (lagW3 mp) A) = a01 + a11 * u := by
    rw [eval_pderiv_of_isMultiAffine hAMA]
    have h1 := hexp_A u 1; have h0 := hexp_A u 0
    linear_combination h1 - h0
  have hexp_d12 : eval f (pderiv (lagW3 m) (pderiv (lagW3 mp) A)) = a11 := by
    have hMA2 : IsMultiAffine (pderiv (lagW3 mp) A) := fun w ↦
      (degreeOf_pderiv_le' A (lagW3 mp) w).trans (hAMA w)
    rw [eval_pderiv_of_isMultiAffine hMA2, eval_pderiv_of_isMultiAffine hAMA,
        eval_pderiv_of_isMultiAffine hAMA]
    have h11 := hexp_A 1 1; have h10 := hexp_A 1 0; have h01 := hexp_A 0 1; have h00 := hexp_A 0 0
    linear_combination h11 - h10 - h01 + h00
  have hdet_eq : a10 * a01 - a00 * a11 = eval f detA := by
    dsimp only [detA]; simp only [map_sub, map_mul]
    have hA_f : eval f A = a00 + a10 * f (lagW3 m) + a01 * f (lagW3 mp) + a11 * f (lagW3 m) * f (lagW3 mp) := by
      have h1 := hexp_A (f (lagW3 m)) (f (lagW3 mp))
      rw [Function.update_eq_self, Function.update_eq_self] at h1; exact h1
    have hdm_f : eval f (pderiv (lagW3 m) A) = a10 + a11 * f (lagW3 mp) := by
      have h1 := hexp_dm (f (lagW3 mp)); rwa [Function.update_eq_self] at h1
    have hdmp_f : eval f (pderiv (lagW3 mp) A) = a01 + a11 * f (lagW3 m) := by
      have h1 := hexp_dmp (f (lagW3 m)); rwa [Function.update_eq_self] at h1
    rw [hA_f, hdm_f, hdmp_f, hexp_d12]; ring
  have hwr_ne : a00 * a11 - a01 * a10 ≠ 0 := fun h0 ↦ hdet_b (by linear_combination -h0 - hdet_eq)
  obtain ⟨y_bad, hyb⟩ := mobius_range_cofinite hwr_ne
  -- Pick `t ∈ K` with `pQ.eval t ≠ 0` and `t ≠ y_bad`!
  have hpoly_ne : pQ * (Polynomial.X - Polynomial.C y_bad) ≠ 0 :=
    mul_ne_zero hpQ_ne (Polynomial.X_sub_C_ne_zero y_bad)
  have hex_t : ∃ t : K, pQ.eval t ≠ 0 ∧ t ≠ y_bad := by
    by_contra hall; push Not at hall
    have h0 : pQ * (Polynomial.X - Polynomial.C y_bad) = 0 := Polynomial.funext fun t ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
      by_cases hp : pQ.eval t = 0
      · rw [hp, zero_mul]
      · rw [hall t hp, sub_self, mul_zero]
    exact hpoly_ne h0
  obtain ⟨t, htQ, htne⟩ := hex_t
  obtain ⟨lam, hβ_lam, ht_eq⟩ := hyb t htne
  -- Now `b' := Function.update b e_mp lam` STILL lies in `pin5 k₀ F` (`e_mp` is weight 3!)!
  apply clearStar_ne_zero_of_exists
  refine ⟨x₁, x₂, Function.update a e_mp lam, ?_, ?_⟩
  · rw [pin5_update_wEdge5, eval_βA5, hf_emp, hexp_dm]; exact hβ_lam
  · rw [pin5_update_wEdge5]
    have hβ_v : eval (Function.update b e_mp lam) (βA5 P k₀ m) = a10 + a11 * lam := by
      rw [eval_βA5, hf_emp, hexp_dm]
    have hα_v : eval (Function.update b e_mp lam) (αA5 P k₀ m) = a00 + a01 * lam := by
      rw [eval_αA5, hf_emp, Function.update_comm hvne.symm lam 0 f]; simpa using hexp_A 0 lam
    have ht_star : -eval (Function.update b e_mp lam) (αA5 P k₀ m) /
        eval (Function.update b e_mp lam) (βA5 P k₀ m) = t := by
      rw [hα_v, hβ_v, div_eq_iff hβ_lam]; exact ht_eq
    unfold aStar5; rw [ht_star, Function.update_comm hemp_ne lam t b, hQ_indep, ← hpQ_ev]
    exact htQ

/-- **100%-Sound `blowS0Clause` (`blowS0_clauseSat`)**:
For ANY `p : Fin 21`, `m : Fin 4`, `k₀ : Fin 5` with `pderiv m topA ≢ 0` and `q := slotOfFace s₀ k₀`
having a partner or being a zero-slot: `clauseSat (ZOf P) (blowS0Clause p m k₀)`! -/
theorem blowS0_clauseSat [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (p : Fin 21) (m : Fin 4) (k₀ : Fin 5)
    (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hq_valid : (∃ mp : Fin 4, TopAPartner P (slotOfFace (k₀.succAbove m) k₀) mp) ∨
      ((∀ x₀ x₁ x₂ : K, pderiv (slotOfFace (k₀.succAbove m) k₀) (topA P x₀ x₁ x₂) = 0) ∧
       (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0))) :
    clauseSat (ZOf P) (blowS0Clause p m k₀) := by
  by_contra hnot
  set F := pair21Set p
  set s₀ := k₀.succAbove m
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  -- From `¬ clauseSat`: `ZOf P p m` holds, ALL `d1Lits` are false, and ALL `d2Lits` are false!
  have hZ : ZOf P p m := by
    by_contra hnm; apply hnot
    exact ⟨(var84 p m, false), by simp [blowS0Clause], by simpa [litSat_var84] using hnm⟩
  have hno_d1 : ∀ r : Fin 5, r ≠ k₀ → r ≠ s₀ → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r k₀) := by
    intro r hrk hrs
    by_cases ht : touchedByPair21 p k₀ r = true
    · -- `|faceF F k₀ r| ≤ 1` → `stripSingletons = ∅`!
      have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
      intro hOm
      have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
        have hv := pinValid_stripSingletons (faceF F k₀ r)
        have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (faceF F k₀ r)).card =
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        have hc0 : (stripSingletons (faceF F k₀ r)).card = 0 := by omega
        exact Finset.card_eq_zero.mp hc0
      rw [hempty] at hst
      exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
      intro hOm; apply hnot
      have hmem_d1 : (var84 (faceF21 p k₀ r) (slot5 r k₀), true) ∈ d1Lits p m k₀ := by
        unfold d1Lits; rw [List.mem_filterMap]
        refine ⟨r, by fin_cases r <;> simp, ?_⟩
        simp [hrk, hrs, htf, succ5, s₀]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ hmem_d1), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hrk]
      exact hOm
  have hno_d2_face : ∀ r : Fin 5, r ≠ k₀ → r ≠ s₀ → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r s₀) := by
    intro r hrk hrs
    by_cases ht : touchedByPair21 p k₀ r = true
    · have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
      intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
        have hv := pinValid_stripSingletons (faceF F k₀ r)
        have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (faceF F k₀ r)).card =
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        exact Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
      intro hOm; apply hnot
      have hmem_d2 : (var84 (faceF21 p k₀ r) (slot5 r s₀), true) ∈ d2Lits p k₀ s₀ := by
        unfold d2Lits
        have hb : (var84 (faceF21 p k₀ r) (slot5 r s₀), true) ∈
            ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun r' ↦
              if r' != k₀ && r' != s₀ && !touchedByPair21 p k₀ r' then
                some (var84 (faceF21 p k₀ r') (slot5 r' s₀), true) else none := by
          rw [List.mem_filterMap]; refine ⟨r, by fin_cases r <;> simp, ?_⟩
          simp [hrk, hrs, htf]
        cases upperF21 p k₀ s₀ with
        | none => exact hb
        | some _ => exact List.mem_cons_of_mem _ hb
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hmem_d2), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hrs]
      exact hOm
  have hno_upper : ¬ OmegaZeroOnPin P (upperF F k₀ s₀) (slotOfFace s₀ k₀) := by
    cases huf : upperF21 p k₀ s₀ with
    | none =>
      have hcard := upperF_pair21_card_le_one_of_none huf
      intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (upperF F k₀ s₀) = ∅ := by
        have hv := pinValid_stripSingletons (upperF F k₀ s₀)
        have hle := (Finset.card_le_card (stripSingletons_subset (upperF F k₀ s₀))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (upperF F k₀ s₀)).card =
            ((stripSingletons (upperF F k₀ s₀)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (upperF F k₀ s₀)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        exact Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    | some uf =>
      intro hOm; apply hnot
      have hmem : (var84 uf (slot5 s₀ k₀), true) ∈ d2Lits p k₀ s₀ := by
        unfold d2Lits; rw [huf]; simp
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hmem), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← upperF_pair21_eq_some huf, slot5_eq_slotOfFace hks.symm]
      exact hOm
  -- Build `hU_i` for `i = s₀`: `e` does NOT appear in `upper_{s₀}` at all!
  have hU_s0 : ∃ (x₁ x₂ : K) (a₀ : Cube.InitialData 4 K) (z₀ : Fin 4 → K),
      eval (pin5 k₀ F x₁ x₂ a₀) (βA5 P k₀ m) ≠ 0 ∧
      eval (fun v ↦ if hv : Cube.weight v < 3 then aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a₀) (upperInit5 s₀ v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0)
        (solveWronskian P (lagW3 (slotOfFace s₀ k₀))) ≠ 0 := by
    -- From `hno_upper`: pick `(x₁', x₂', a4)` where `solveWronskian ≠ 0` on `pinProfile (upperF F k₀ s₀)`!
    have hex_u : ∃ (x₁' x₂' : K) (a4 : Vertex 4 → K),
        eval (pinProfile (upperF F k₀ s₀) x₁' x₂' a4) (solveWronskian P (lagW3 (slotOfFace s₀ k₀))) ≠ 0 := by
      by_contra hall; push Not at hall; exact hno_upper hall
    obtain ⟨x₁', x₂', a4, ha4⟩ := hex_u
    set z₀ : Fin 4 → K := fun j ↦ a4 (lagW3 j)
    let W := solveWronskian P (lagW3 (slotOfFace s₀ k₀))
    let W_mv : MvPolynomial (Cube.InitialVertex 4) K :=
      aeval (fun v : Vertex 4 ↦
        if hv : Cube.weight v < 3 then X (upperInit5 s₀ v hv)
        else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
        else 0) W
    have hW_ne : aeval (subPin5 (K := K) k₀ F) W_mv ≠ 0 := by
      -- Map `a4` onto `upper_{s₀}` (`w.1 s₀ = true`) and put `x₂ := x₁'` (since `upperF` maps w2 of `lower_{k₀}` to w1 of `upper_{s₀}`!)
      let a0 : Cube.InitialData 4 K := fun w ↦
        if w.1 s₀ = true then a4 (Fin.removeNth s₀ w.1) else 0
      intro h0; have hev := congrArg (eval (Sum.elim a0 ![a4 (fun _ ↦ false), x₁'])) h0
      rw [map_zero, eval_aeval_subPin5] at hev
      have harg : (fun v ↦ if hv : Cube.weight v < 3 then pin5 k₀ F (a4 (fun _ ↦ false)) x₁' a0 (upperInit5 s₀ v hv)
          else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) =
          Function.update (pinProfile (upperF F k₀ s₀) x₁' x₂' a4) top4V 0 := by
        funext v; by_cases hv : Cube.weight v < 3
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv; omega
          rw [dite_eq_left hv, Function.update_of_ne hneT]
          unfold pin5 pinProfile
          cases hu' : v10OfVertex v with
          | none =>
            by_cases hex : ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 s₀ v hv
            · rw [ite_eq_left hex]
              obtain ⟨u, _, hEq⟩ := hex
              have hwt := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
              rw [weight_embedV10On5] at hwt
              have hwt2 : Cube.weight (upperInit5 s₀ v hv).1 = Cube.weight v + 1 := weight_insertNth_true_eq' s₀ v
              rw [hwt2] at hwt
              cases u with
              | inl _ =>
                dsimp only at hwt
                have hw0 : Cube.weight v = 0 := by omega
                rw [ite_eq_left (by omega), eq_bot4V_of_weight_zero v hw0]
              | inr _ => dsimp only at hwt; simp [v10OfVertex, show Cube.weight v = 1 by omega] at hu'
            · rw [ite_eq_right hex]; simp [a0, upperInit5]
          | some u' =>
            have hvv := v10Vertex_of_v10OfVertex hu'
            cases u' with
            | inl j =>
              dsimp only
              have hiff : (∃ u ∈ F, embedV10On5 k₀ u = upperInit5 s₀ v hv) ↔ (.inl j : V10) ∈ upperF F k₀ s₀ := by
                simp only [upperF, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_inl, true_and]
                constructor
                · rintro ⟨u, hu, hEq⟩; exact ⟨u, hu, by rw [congrArg Subtype.val hEq, hvv]; rfl⟩
                · rintro ⟨u, hu, hEq⟩; exact ⟨u, hu, Subtype.ext (by rw [hEq, hvv]; rfl)⟩
              by_cases hm : (.inl j : V10) ∈ upperF F k₀ s₀
              · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
                have hwt2 : Cube.weight (upperInit5 s₀ v hv).1 = 2 := by
                  rw [upperInit5, weight_insertNth_true_eq', ← hvv, weight_v10Vertex]
                simp [hwt2]
              · rw [ite_eq_right (fun h1 ↦ hm (hiff.mp h1)), ite_eq_right hm]; simp [a0, upperInit5]
            | inr s =>
              dsimp only
              have hno : ¬ ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 s₀ v hv := by
                rintro ⟨u, _, hEq⟩
                have hwt := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
                rw [weight_embedV10On5] at hwt
                have hwt2 : Cube.weight (upperInit5 s₀ v hv).1 = 3 := by
                  rw [upperInit5, weight_insertNth_true_eq', ← hvv, weight_v10Vertex]
                rw [hwt2] at hwt; cases u <;> simp at hwt
              have hnot_u : (.inr s : V10) ∉ upperF F k₀ s₀ := by simp [upperF]
              rw [ite_eq_right hno, ite_eq_right hnot_u]; simp [a0, upperInit5]
        · by_cases hv3 : Cube.weight v = 3
          · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
            rw [dite_eq_right hv, ite_eq_left hv3, Function.update_of_ne hneT]
            have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
            conv_rhs => rw [hv_eq]
            rw [pinProfile_lagW3]
          · have hle := Cube.CountingCompletion.weight_le v
            have h4 : Cube.weight v = 4 := by omega
            have hT : v = top4V := (weight_eq_four_iff v).mp h4
            subst hT; simp [hv, hv3]
      dsimp only [W_mv] at hev; rw [eval_aeval_eq] at hev
      have hfun : (fun v ↦ eval (pin5 k₀ F (a4 (fun _ ↦ false)) x₁' a0) (if hv : Cube.weight v < 3 then X (upperInit5 s₀ v hv)
          else if Cube.weight v = 3 then C (z₀ (lagW3Idx v)) else 0)) =
          Function.update (pinProfile (upperF F k₀ s₀) x₁' x₂' a4) top4V 0 := by
        rw [← harg]; funext v; split_ifs <;> simp
      rw [hfun] at hev
      rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' h.multiAffine (lagW3 (slotOfFace s₀ k₀)))] at hev; exact ha4 hev
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (mul_ne_zero (subPin5_βA5_ne_zero P k₀ m F hβ h.multiAffine) hW_ne)
    set a := g ∘ Sum.inl; set x₁ := g (.inr 0); set x₂ := g (.inr 1)
    have hg_eq : g = Sum.elim a ![x₁, x₂] := by
      funext x; rcases x with w | j
      · rfl
      · fin_cases j <;> rfl
    rw [hg_eq, map_mul, eval_aeval_subPin5, eval_aeval_subPin5] at hg
    refine ⟨x₁, x₂, a, z₀, left_ne_zero_of_mul hg, ?_⟩
    have hW_r := right_ne_zero_of_mul hg
    dsimp only [W_mv] at hW_r; rw [eval_aeval_eq] at hW_r
    convert hW_r using 1; apply eval_congr_fun; intro v; split_ifs with hv hv3
    · simp only [eval_X]; unfold aStar5
      have hne : upperInit5 s₀ v hv ≠ wEdge5 k₀ s₀ hks := fun hEq ↦ by
        have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ x.1 s₀) hEq
        simp [upperInit5, wEdge5] at hc
      rw [Function.update_of_ne hne]
    · simp
    · simp
  exact pin_blow_master h F k₀ m hks.symm hZ hβ
    (clearStar_lowerA4_s0_ne_zero h.multiAffine F k₀ m hβ hq_valid)
    (clearStar_upperW_k0_s0_ne_zero h F k₀ m hβ hno_d1)
    (clearStar_upperW_i_ne_zero h.multiAffine F k₀ m hks.symm hβ
      (fun r hrk hrs ↦ clearStar_lowerOmega_ne_zero_of_ne_s0 h.multiAffine F k₀ m hrk hrs hβ (hno_d2_face r hrk hrs))
      hU_s0)

/-- **100%-Sound `blowPClause` (`blowP_clauseSat`)**:
For ANY `p : Fin 21`, `m mp : Fin 4`, `k₀ : Fin 5` with `TopAPartner P m mp` and `q := slotOfFace s₀ k₀`
having a partner or being a zero-slot: `clauseSat (ZOf P) (blowPClause p m k₀ mp)`! -/
theorem blowP_clauseSat [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (p : Fin 21) (m mp : Fin 4) (k₀ : Fin 5)
    (hpart : TopAPartner P m mp)
    (hq_valid : (∃ mp' : Fin 4, TopAPartner P (slotOfFace (k₀.succAbove m) k₀) mp') ∨
      ((∀ x₀ x₁ x₂ : K, pderiv (slotOfFace (k₀.succAbove m) k₀) (topA P x₀ x₁ x₂) = 0) ∧
       (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0))) :
    clauseSat (ZOf P) (blowPClause p m k₀ mp) := by
  by_contra hnot
  set F := pair21Set p
  set s₀ := k₀.succAbove m
  set i := k₀.succAbove mp
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  have hik : i ≠ k₀ := Fin.succAbove_ne k₀ mp
  have his : i ≠ s₀ := fun hEq ↦ hpart.1 (k₀.succAbove_right_injective hEq).symm
  have hβ := topAPartner_pderiv_ne_zero hpart
  have hZ : ZOf P p m := by
    by_contra hnm; apply hnot
    exact ⟨(var84 p m, false), by simp [blowPClause], by simpa [litSat_var84] using hnm⟩
  have hno_d1 : ∀ r : Fin 5, r ≠ k₀ → r ≠ s₀ → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r k₀) := by
    intro r hrk hrs
    by_cases ht : touchedByPair21 p k₀ r = true
    · have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
      intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
        have hv := pinValid_stripSingletons (faceF F k₀ r)
        have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (faceF F k₀ r)).card =
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        exact Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
      intro hOm; apply hnot
      have hmem_d1 : (var84 (faceF21 p k₀ r) (slot5 r k₀), true) ∈ d1Lits p m k₀ := by
        unfold d1Lits; rw [List.mem_filterMap]
        refine ⟨r, by fin_cases r <;> simp, ?_⟩
        simp [hrk, hrs, htf, succ5, s₀]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ hmem_d1), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hrk]
      exact hOm
  have hno_d2_face : ∀ r : Fin 5, r ≠ k₀ → r ≠ i → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r i) := by
    intro r hrk hri
    by_cases ht : touchedByPair21 p k₀ r = true
    · have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
      intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
        have hv := pinValid_stripSingletons (faceF F k₀ r)
        have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (faceF F k₀ r)).card =
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        exact Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
      intro hOm; apply hnot
      have hmem_d2 : (var84 (faceF21 p k₀ r) (slot5 r i), true) ∈ d2Lits p k₀ i := by
        unfold d2Lits
        have hb : (var84 (faceF21 p k₀ r) (slot5 r i), true) ∈
            ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun r' ↦
              if r' != k₀ && r' != i && !touchedByPair21 p k₀ r' then
                some (var84 (faceF21 p k₀ r') (slot5 r' i), true) else none := by
          rw [List.mem_filterMap]; refine ⟨r, by fin_cases r <;> simp, ?_⟩
          simp [hrk, hri, htf]
        cases upperF21 p k₀ i with
        | none => exact hb
        | some _ => exact List.mem_cons_of_mem _ hb
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hmem_d2), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hri]
      exact hOm
  have hno_upper : ¬ OmegaZeroOnPin P (upperF F k₀ i) (slotOfFace i k₀) := by
    cases huf : upperF21 p k₀ i with
    | none =>
      have hcard := upperF_pair21_card_le_one_of_none huf
      intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (upperF F k₀ i) = ∅ := by
        have hv := pinValid_stripSingletons (upperF F k₀ i)
        have hle := (Finset.card_le_card (stripSingletons_subset (upperF F k₀ i))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (upperF F k₀ i)).card =
            ((stripSingletons (upperF F k₀ i)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (upperF F k₀ i)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        exact Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    | some uf =>
      intro hOm; apply hnot
      have hmem : (var84 uf (slot5 i k₀), true) ∈ d2Lits p k₀ i := by
        unfold d2Lits; rw [huf]; simp
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hmem), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← upperF_pair21_eq_some huf, slot5_eq_slotOfFace hik]
      exact hOm
  -- `clearStar (lowerOmega P i r) ≠ 0` for ALL `r ∉ {k₀, i}` (using `clearStar_ne_zero_of_indep_partner` at `r = s₀`!):
  have hOm_i : ∀ r : Fin 5, r ≠ k₀ → r ≠ i → clearStar P k₀ m F (lowerOmega P i r) ≠ 0 := by
    intro r hrk hri
    by_cases hrs : r = s₀
    · subst hrs
      apply clearStar_ne_zero_of_indep_partner h.multiAffine F k₀ hpart (lowerOmega P i s₀)
      · intro b lam; exact eval_lowerOmega_update_wEdge5_of_ne hik.symm hks.symm his.symm b lam
      · intro h0; apply hno_d2_face s₀ hks.symm his.symm
        intro x₁ x₂ a4
        let a : Cube.InitialData 4 K := fun w ↦ if w.1 s₀ = false then a4 (Fin.removeNth s₀ w.1) else 0
        have hl : lower4 a s₀ = Function.update a4 top4V 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
          · simp [lower4, ext0, weight_insertNth_false_lt s₀ v hv, a, hv]
        have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
        rw [map_zero, eval_aeval_subPin5, eval_lowerOmega, pin5_lower4, hl] at hev
        have hpp : pinProfile (faceF F k₀ s₀) x₁ x₂ (Function.update a4 top4V 0) =
            Function.update (pinProfile (faceF F k₀ s₀) x₁ x₂ a4) top4V 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp [pinProfile_top4V]
          · rw [Function.update_of_ne hv]; unfold pinProfile
            cases v10OfVertex v with
            | none => exact Function.update_of_ne hv _ _
            | some u => cases u <;> (dsimp only; split_ifs <;> simp [Function.update_of_ne hv])
        rw [hpp] at hev
        rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' h.multiAffine (lagW3 (slotOfFace s₀ i)))] at hev; exact hev
    · exact clearStar_lowerOmega_ne_zero_of_ne_s0 h.multiAffine F k₀ m hrk hrs hβ (hno_d2_face r hrk hri)
  -- `hU_i` via `clearStar_ne_zero_of_indep_partner` (since `e_mp = wEdge5 k₀ i` has `false` at `i`, absent from `upper_i`!):
  have hex_u : ∃ (x₁' x₂' : K) (a4 : Vertex 4 → K),
      eval (pinProfile (upperF F k₀ i) x₁' x₂' a4) (solveWronskian P (lagW3 (slotOfFace i k₀))) ≠ 0 := by
    by_contra hall; push Not at hall; exact hno_upper hall
  obtain ⟨x₁', x₂', a4, ha4⟩ := hex_u
  set z₀ : Fin 4 → K := fun j ↦ a4 (lagW3 j)
  let W := solveWronskian P (lagW3 (slotOfFace i k₀))
  let W_mv : MvPolynomial (Cube.InitialVertex 4) K :=
    aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then X (upperInit5 i v hv)
      else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
      else 0) W
  have hW_ne : aeval (subPin5 (K := K) k₀ F) W_mv ≠ 0 := by
    let a0 : Cube.InitialData 4 K := fun w ↦ if w.1 i = true then a4 (Fin.removeNth i w.1) else 0
    intro h0; have hev := congrArg (eval (Sum.elim a0 ![a4 (fun _ ↦ false), x₁'])) h0
    rw [map_zero, eval_aeval_subPin5] at hev
    have harg : (fun v ↦ if hv : Cube.weight v < 3 then pin5 k₀ F (a4 (fun _ ↦ false)) x₁' a0 (upperInit5 i v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) =
        Function.update (pinProfile (upperF F k₀ i) x₁' x₂' a4) top4V 0 := by
      funext v; by_cases hv : Cube.weight v < 3
      · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv; omega
        rw [dite_eq_left hv, Function.update_of_ne hneT]; unfold pin5 pinProfile
        cases hu' : v10OfVertex v with
        | none =>
          by_cases hex : ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 i v hv
          · rw [ite_eq_left hex]
            obtain ⟨u, _, hEq⟩ := hex
            have hwt := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
            rw [weight_embedV10On5] at hwt
            have hwt2 : Cube.weight (upperInit5 i v hv).1 = Cube.weight v + 1 := weight_insertNth_true_eq' i v
            rw [hwt2] at hwt; cases u with
            | inl _ =>
              dsimp only at hwt
              have hw0 : Cube.weight v = 0 := by omega
              rw [ite_eq_left (by omega), eq_bot4V_of_weight_zero v hw0]
            | inr _ => dsimp only at hwt; simp [v10OfVertex, show Cube.weight v = 1 by omega] at hu'
          · rw [ite_eq_right hex]; simp [a0, upperInit5]
        | some u' =>
          have hvv := v10Vertex_of_v10OfVertex hu'
          cases u' with
          | inl j =>
            dsimp only
            have hiff : (∃ u ∈ F, embedV10On5 k₀ u = upperInit5 i v hv) ↔ (.inl j : V10) ∈ upperF F k₀ i := by
              simp only [upperF, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_inl, true_and]
              constructor
              · rintro ⟨u, hu, hEq⟩; exact ⟨u, hu, by rw [congrArg Subtype.val hEq, hvv]; rfl⟩
              · rintro ⟨u, hu, hEq⟩; exact ⟨u, hu, Subtype.ext (by rw [hEq, hvv]; rfl)⟩
            by_cases hm : (.inl j : V10) ∈ upperF F k₀ i
            · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
              have hwt2 : Cube.weight (upperInit5 i v hv).1 = 2 := by
                rw [upperInit5, weight_insertNth_true_eq', ← hvv, weight_v10Vertex]
              simp [hwt2]
            · rw [ite_eq_right (fun h1 ↦ hm (hiff.mp h1)), ite_eq_right hm]; simp [a0, upperInit5]
          | inr s =>
            dsimp only
            have hno : ¬ ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 i v hv := by
              rintro ⟨u, _, hEq⟩
              have hwt := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
              rw [weight_embedV10On5] at hwt
              have hwt2 : Cube.weight (upperInit5 i v hv).1 = 3 := by
                rw [upperInit5, weight_insertNth_true_eq', ← hvv, weight_v10Vertex]
              rw [hwt2] at hwt; cases u <;> simp at hwt
            have hnot_u : (.inr s : V10) ∉ upperF F k₀ i := by simp [upperF]
            rw [ite_eq_right hno, ite_eq_right hnot_u]; simp [a0, upperInit5]
      · by_cases hv3 : Cube.weight v = 3
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
          rw [dite_eq_right hv, ite_eq_left hv3, Function.update_of_ne hneT]
          have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
          conv_rhs => rw [hv_eq]; rw [pinProfile_lagW3]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v = 4 := by omega
          have hT : v = top4V := (weight_eq_four_iff v).mp h4
          subst hT; simp [hv, hv3]
    dsimp only [W_mv] at hev; rw [eval_aeval_eq] at hev
    have hfun : (fun v ↦ eval (pin5 k₀ F (a4 (fun _ ↦ false)) x₁' a0) (if hv : Cube.weight v < 3 then X (upperInit5 i v hv)
        else if Cube.weight v = 3 then C (z₀ (lagW3Idx v)) else 0)) =
        Function.update (pinProfile (upperF F k₀ i) x₁' x₂' a4) top4V 0 := by
      rw [← harg]; funext v; split_ifs <;> simp
    rw [hfun] at hev
    rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' h.multiAffine (lagW3 (slotOfFace i k₀)))] at hev; exact ha4 hev
  have hW_cs : clearStar P k₀ m F W_mv ≠ 0 :=
    clearStar_ne_zero_of_indep_partner h.multiAffine F k₀ hpart W_mv
      (fun b lam ↦ by
        dsimp only [W_mv]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext v
        split_ifs with hv hv3
        · simp only [eval_X]
          have hne : upperInit5 i v hv ≠ wEdge5 k₀ i hik.symm := fun hEq ↦ by
            have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ x.1 i) hEq
            simp [upperInit5, wEdge5] at hc
          exact Function.update_of_ne hne lam b
        · simp
        · rfl) hW_ne
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (subPin5_βA5_ne_zero P k₀ m F hβ h.multiAffine) hW_cs)
  set a := g ∘ Sum.inl; set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, eval_aeval_subPin5] at hg
  have hβ_ne := left_ne_zero_of_mul hg
  have hW_ev := right_ne_zero_of_mul hg
  rw [clearStar_eval P k₀ m F W_mv a x₁ x₂ hβ_ne] at hW_ev
  have hW_ev' := right_ne_zero_of_mul hW_ev
  dsimp only [W_mv] at hW_ev'; rw [eval_aeval_eq] at hW_ev'
  exact pin_blow_master h F k₀ m hik hZ hβ
    (clearStar_lowerA4_s0_ne_zero h.multiAffine F k₀ m hβ hq_valid)
    (clearStar_upperW_k0_s0_ne_zero h F k₀ m hβ hno_d1)
    (clearStar_upperW_i_ne_zero h.multiAffine F k₀ m hik hβ hOm_i
      ⟨x₁, x₂, a, z₀, hβ_ne, by convert hW_ev' using 1; apply eval_congr_fun; intro v; split_ifs <;> simp⟩)

/-- **100%-Sound `ex_blow_w2` (`ex_blowW2_clauseSat`)**:
For ANY `p : Fin 21` (`p.1 < 6`), `m mp : Fin 4`, `k₀ i : Fin 5` (`i ∉ {k₀, s₀, s_{mp}}`) with
`ExactYOf P p m mp` and `TopAPartner P m mp` (and `q := slotOfFace s₀ k₀` partner/zero-slot):
`clauseSat (ZOf P) (blowW2Clause p m k₀ mp i)`! -/
theorem ex_blowW2_clauseSat [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {p : Fin 21} {m mp : Fin 4} {k₀ i : Fin 5}
    (hEx : ExactYOf P p m mp) (hp6 : p.1 < 6)
    (hpart : TopAPartner P m mp)
    (hik : i ≠ k₀) (his : i ≠ k₀.succAbove m) (himp : i ≠ k₀.succAbove mp)
    (hq_valid : (∃ mp' : Fin 4, TopAPartner P (slotOfFace (k₀.succAbove m) k₀) mp') ∨
      ((∀ x₀ x₁ x₂ : K, pderiv (slotOfFace (k₀.succAbove m) k₀) (topA P x₀ x₁ x₂) = 0) ∧
       (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0))) :
    clauseSat (ZOf P) (blowW2Clause p m k₀ mp i) := by
  by_contra hnot
  set F := pair21Set p
  set s₀ := k₀.succAbove m
  set s_mp := k₀.succAbove mp
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  have hkmp : k₀ ≠ s_mp := (Fin.succAbove_ne k₀ mp).symm
  have hs_ne : s₀ ≠ s_mp := fun hEq ↦ hpart.1 (k₀.succAbove_right_injective hEq)
  have hβ := topAPartner_pderiv_ne_zero hpart
  have hZ : ZOf P p m := by
    by_contra hnm; apply hnot
    exact ⟨(var84 p m, false), by simp [blowW2Clause], by simpa [litSat_var84] using hnm⟩
  have hno_link : ¬ ZOf P (w2LinkPair21 i k₀ s₀ s_mp) (slotOfFace i k₀) := by
    intro hL; apply hnot
    refine ⟨(var84 (w2LinkPair21 i k₀ s₀ s_mp) (slot5 i k₀), true), by simp [blowW2Clause, succ5, s₀, s_mp], ?_⟩
    rw [litSat_var84]; simp only [↓reduceIte, slot5_eq_slotOfFace hik]; exact hL
  have hno_d1 : ∀ r : Fin 5, r ≠ k₀ → r ≠ s₀ → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r k₀) := by
    intro r hrk hrs
    by_cases ht : touchedByPair21 p k₀ r = true
    · have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
      intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
        have hv := pinValid_stripSingletons (faceF F k₀ r)
        have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (faceF F k₀ r)).card =
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        exact Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
      intro hOm; apply hnot
      have hmem_d1 : (var84 (faceF21 p k₀ r) (slot5 r k₀), true) ∈ d1Lits p m k₀ := by
        unfold d1Lits; rw [List.mem_filterMap]
        refine ⟨r, by fin_cases r <;> simp, ?_⟩
        simp [hrk, hrs, htf, succ5, s₀]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hmem_d1)), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hrk]
      exact hOm
  have hno_d2_face : ∀ r : Fin 5, r ≠ k₀ → r ≠ i → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r i) := by
    intro r hrk hri
    by_cases ht : touchedByPair21 p k₀ r = true
    · have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
      intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
      have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
        have hv := pinValid_stripSingletons (faceF F k₀ r)
        have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
        have h1 := hv.1; have h2 := hv.2
        have hsum : (stripSingletons (faceF F k₀ r)).card =
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
            ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; cases u <;> simp
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
            cases u <;> simp at a b
        exact Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
    · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
      intro hOm; apply hnot
      have hmem_d2 : (var84 (faceF21 p k₀ r) (slot5 r i), true) ∈
          ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun r' ↦
            if r' != k₀ && r' != i && !touchedByPair21 p k₀ r' then
              some (var84 (faceF21 p k₀ r') (slot5 r' i), true) else none := by
        rw [List.mem_filterMap]; refine ⟨r, by fin_cases r <;> simp, ?_⟩
        simp [hrk, hri, htf]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hmem_d2)), ?_⟩
      rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hri]
      exact hOm
  -- Key consequence of `ExactYOf P p m mp`: on `pin5 k₀ F`, whenever `β_A ≠ 0`, `t₀ = y_{mp}` (`wEdge5 k₀ s_mp`)!
  have haStar_eq_ymp (x₁ x₂ : K) (a : Cube.InitialData 4 K)
      (hβ_ne : eval (pin5 k₀ F x₁ x₂ a) (βA5 P k₀ m) ≠ 0) :
      aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a) =
        Function.update (pin5 k₀ F x₁ x₂ a) (wEdge5 k₀ s₀ hks) (pin5 k₀ F x₁ x₂ a (wEdge5 k₀ s_mp hkmp)) := by
    unfold aStar5; congr 1
    rw [div_eq_iff hβ_ne]
    set b := pin5 k₀ F x₁ x₂ a
    have hA0 : eval (Function.update (lower4 b k₀) (lagW3 m) (b (wEdge5 k₀ s_mp hkmp))) (pderiv top4V P) = 0 := by
      have h1 := eval_update_of_degreeOf_le_one (h.multiAffine top4V)
        (Function.update (lower4 b k₀) (lagW3 m) (b (wEdge5 k₀ s_mp hkmp))) 1
      have h0 := eval_update_of_degreeOf_le_one (h.multiAffine top4V)
        (Function.update (lower4 b k₀) (lagW3 m) (b (wEdge5 k₀ s_mp hkmp))) 0
      have hymp : lower4 b k₀ (lagW3 mp) = b (wEdge5 k₀ s_mp hkmp) := by
        have hlt := weight_insertNth_false_lt k₀ (lagW3 mp) (lagW3_ne_top4V mp)
        simp only [lower4, ext0, hlt, ↓reduceDIte]
        congr 1; exact Subtype.ext (insertNth_false_lagW3_self_eq_wEdge5 k₀ mp)
      have hev_P (c : K) : eval (Function.update (Function.update (lower4 b k₀) (lagW3 m) (b (wEdge5 k₀ s_mp hkmp))) top4V c) P = 0 := by
        have hpf : Function.update (Function.update (lower4 b k₀) (lagW3 m) (b (wEdge5 k₀ s_mp hkmp))) top4V c =
            pinProfile F x₁ x₂ (Function.update (Function.update (lower4 a k₀) (lagW3 m) (b (wEdge5 k₀ s_mp hkmp))) top4V c) := by
          dsimp only [b]; rw [pin5_lower4, faceF_self, ← pinProfile_update_lagW3]
          funext v; by_cases hv : v = top4V
          · subst hv; simp [pinProfile_top4V]
          · rw [Function.update_of_ne hv]; unfold pinProfile
            cases v10OfVertex v with
            | none => dsimp only; exact (Function.update_of_ne hv _ _).symm
            | some u => cases u <;> (dsimp only; split_ifs <;> simp [Function.update_of_ne hv])
        rw [hpf]; apply hEx x₁ x₂
        rw [Function.update_of_ne (lagW3_ne_top4V m), Function.update_of_ne (lagW3_ne_top4V mp),
            Function.update_self, Function.update_of_ne (fun h0 ↦ hpart.1 (lagW3_injective h0).symm)]
        have hl4_mp : lower4 a k₀ (lagW3 mp) = b (wEdge5 k₀ s_mp hkmp) := by
          rw [← hymp]; dsimp only [b]; rw [pin5_lower4, faceF_self, pinProfile_lagW3]
        exact hl4_mp.symm
      rw [hev_P 1, hev_P 0] at h1; linear_combination -h1
    have hexp := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V h.multiAffine (lagW3 m))
      (lower4 b k₀) (b (wEdge5 k₀ s_mp hkmp))
    rw [hA0, ← eval_αA5, ← eval_βA5] at hexp
    linear_combination hexp
  -- `hOm_i` for ALL `r ∉ {k₀, i}` (at `r = s₀`, use `clearStar_ne_zero_of_indep_partner`!):
  have hOm_i : ∀ r : Fin 5, r ≠ k₀ → r ≠ i → clearStar P k₀ m F (lowerOmega P i r) ≠ 0 := by
    intro r hrk hri
    by_cases hrs : r = s₀
    · subst hrs
      apply clearStar_ne_zero_of_indep_partner h.multiAffine F k₀ hpart (lowerOmega P i s₀)
      · intro b lam; exact eval_lowerOmega_update_wEdge5_of_ne hkmp hks.symm hs_ne b lam
      · intro h0; apply hno_d2_face s₀ hks.symm his.symm
        intro x₁ x₂ a4
        let a : Cube.InitialData 4 K := fun w ↦ if w.1 s₀ = false then a4 (Fin.removeNth s₀ w.1) else 0
        have hl : lower4 a s₀ = Function.update a4 top4V 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
          · simp [lower4, ext0, weight_insertNth_false_lt s₀ v hv, a, hv]
        have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
        rw [map_zero, eval_aeval_subPin5, eval_lowerOmega, pin5_lower4, hl] at hev
        have hpp : pinProfile (faceF F k₀ s₀) x₁ x₂ (Function.update a4 top4V 0) =
            Function.update (pinProfile (faceF F k₀ s₀) x₁ x₂ a4) top4V 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp [pinProfile_top4V]
          · rw [Function.update_of_ne hv]; unfold pinProfile
            cases v10OfVertex v with
            | none => exact Function.update_of_ne hv _ _
            | some u => cases u <;> (dsimp only; split_ifs <;> simp [Function.update_of_ne hv])
        rw [hpp] at hev
        rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' h.multiAffine (lagW3 (slotOfFace s₀ i)))] at hev; exact hev
    · exact clearStar_lowerOmega_ne_zero_of_ne_s0 h.multiAffine F k₀ m hrk hrs hβ (hno_d2_face r hrk hri)
  -- `hU_i`: since `p.1 < 6`, `F` has ONLY weight-1 pins (none on `upper_i`!), and `aStar` equates
  -- `w2OfEdge5 i k₀ s₀` and `w2OfEdge5 i k₀ s_mp` on `upper_i`!
  set sA := w2OfEdge5 i k₀ s₀
  set sB := w2OfEdge5 i k₀ s_mp
  have hsAB : sA ≠ sB := w2OfEdge5_ne hik his himp hks hkmp hs_ne
  have hlink_eq : pair21Set (w2LinkPair21 i k₀ s₀ s_mp) = {.inr sA, .inr sB} :=
    pair21Set_w2PairIdx hsAB
  have hex_u : ∃ a4 : Vertex 4 → K, a4 (lagW2 sA) = a4 (lagW2 sB) ∧
      eval a4 (solveWronskian P (lagW3 (slotOfFace i k₀))) ≠ 0 := by
    by_contra hall; push Not at hall; apply hno_link
    unfold ZOf; rw [hlink_eq, omegaZeroOnPin_pair21_iff_eq (u := .inr sA) (v := .inr sB) (by simp [hsAB]) rfl]
    exact hall
  obtain ⟨a4, ha4_eq, ha4_ne⟩ := hex_u
  set z₀ : Fin 4 → K := fun j ↦ a4 (lagW3 j)
  let W := solveWronskian P (lagW3 (slotOfFace i k₀))
  let W_link : MvPolynomial (Cube.InitialVertex 4) K :=
    aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then
        if v = lagW2 sA then X (wEdge5 k₀ s_mp hkmp) else X (upperInit5 i v hv)
      else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
      else 0) W
  have hW_link_ne : aeval (subPin5 (K := K) k₀ F) W_link ≠ 0 := by
    let a0 : Cube.InitialData 4 K := fun w ↦ if w.1 i = true then a4 (Fin.removeNth i w.1) else 0
    intro h0; have hev := congrArg (eval (Sum.elim a0 ![0, 0])) h0
    rw [map_zero, eval_aeval_subPin5] at hev
    -- Since `p.1 < 6`, every `u ∈ F` is `.inl j` (weight 1), while `upperInit5 i v hv` has weight `≥ 1` and `true` at `i`:
    -- WAIT: `v = bot4V` has `upperInit5 i bot4V = embedV10On5 k₀ (.inl (slotOfFace k₀ i))`!
    -- So set `x₁ := a4 (fun _ ↦ false)`!
    clear hev
    have hev := congrArg (eval (Sum.elim a0 ![a4 (fun _ ↦ false), 0])) h0
    rw [map_zero, eval_aeval_subPin5] at hev
    have hno_w2F : ∀ u ∈ F, u.isLeft := pair21Set_isLeft_of_lt_six p hp6
    have harg : (fun v ↦ eval (pin5 k₀ F (a4 (fun _ ↦ false)) 0 a0)
        (if hv : Cube.weight v < 3 then
          if v = lagW2 sA then X (wEdge5 k₀ s_mp hkmp) else X (upperInit5 i v hv)
        else if Cube.weight v = 3 then C (z₀ (lagW3Idx v)) else 0)) =
        Function.update a4 top4V 0 := by
      funext v; by_cases hv : Cube.weight v < 3
      · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv; omega
        rw [dite_eq_left hv, Function.update_of_ne hneT]
        by_cases hvsA : v = lagW2 sA
        · subst hvsA; rw [ite_eq_left rfl, eval_X]
          unfold pin5
          have hno : ¬ ∃ u ∈ F, embedV10On5 k₀ u = wEdge5 k₀ s_mp hkmp := by
            rintro ⟨u, _, hEq⟩
            have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
            rw [weight_embedV10On5, weight_wEdge5_eq] at hc; cases u <;> simp at hc
          rw [ite_eq_right hno]
          have hti : (wEdge5 k₀ s_mp hkmp).1 i = true := by simp [wEdge5, hik, himp]
          have hrem : Fin.removeNth i (wEdge5 k₀ s_mp hkmp).1 = lagW2 sB := by
            rw [← w2OfEdge5_eq_lagW2Idx hik himp hkmp, Fin.removeNth_insertNth]
          simp [a0, hti, hrem, ha4_eq]
        · rw [ite_eq_right hvsA, eval_X]; unfold pin5
          split_ifs with hex hw1
          · obtain ⟨u, hu, hEq⟩ := hex
            have hwt_v : Cube.weight v = 0 := by
              simp only [upperInit5, weight_insertNth_true_eq'] at hw1; omega
            rw [eq_bot4V_of_weight_zero v hwt_v]
          · obtain ⟨u, hu, hEq⟩ := hex
            have hl := hno_w2F u hu; cases u with
            | inl _ =>
              have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
              rw [weight_embedV10On5] at hc; exact absurd hc.symm hw1
            | inr _ => simp at hl
          · simp [a0, upperInit5]
      · by_cases hv3 : Cube.weight v = 3
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
          rw [dite_eq_right hv, ite_eq_left hv3, Function.update_of_ne hneT, eval_C]
          simp [z₀, lagW3_lagW3Idx hv3]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v = 4 := by omega
          have hT : v = top4V := (weight_eq_four_iff v).mp h4
          subst hT; simp [hv, hv3]
    dsimp only [W_link] at hev; rw [eval_aeval_eq, harg] at hev
    have hdeg0 : W.degreeOf top4V = 0 := degreeOf_solveWronskian_top4V' h.multiAffine (lagW3 (slotOfFace i k₀))
    rw [eval_update_top4V_zero hdeg0 a4] at hev; exact ha4_ne hev
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (subPin5_βA5_ne_zero P k₀ m F hβ h.multiAffine) hW_link_ne)
  set a := g ∘ Sum.inl; set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, eval_aeval_subPin5, eval_aeval_subPin5] at hg
  have hβ_ne := left_ne_zero_of_mul hg
  have hWl := right_ne_zero_of_mul hg
  have hU_i : ∃ (x₁ x₂ : K) (a₀ : Cube.InitialData 4 K) (z₀ : Fin 4 → K),
      eval (pin5 k₀ F x₁ x₂ a₀) (βA5 P k₀ m) ≠ 0 ∧
      eval (fun v ↦ if hv : Cube.weight v < 3 then aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a₀) (upperInit5 i v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0)
        (solveWronskian P (lagW3 (slotOfFace i k₀))) ≠ 0 := by
    refine ⟨x₁, x₂, a, z₀, hβ_ne, ?_⟩
    rw [haStar_eq_ymp x₁ x₂ a hβ_ne]
    dsimp only [W_link] at hWl; rw [eval_aeval_eq] at hWl
    convert hWl using 1; apply eval_congr_fun; intro v; split_ifs with hv hvsA hv3
    · subst hvsA
      have hew : upperInit5 i (lagW2 sA) hv = wEdge5 k₀ s₀ hks :=
        Subtype.ext (w2OfEdge5_eq_lagW2Idx hik his hks)
      rw [hew, Function.update_self, eval_X]
    · have hne : upperInit5 i v hv ≠ wEdge5 k₀ s₀ hks := fun hEq ↦ hvsA (by
        have h1 := congrArg (fun x : Cube.InitialVertex 4 ↦ Fin.removeNth i x.1) hEq
        simp only [upperInit5, Fin.removeNth_insertNth] at h1
        rw [h1, ← w2OfEdge5_eq_lagW2Idx hik his hks, Fin.removeNth_insertNth])
      rw [Function.update_of_ne hne, eval_X]
    · simp
    · simp
  exact pin_blow_master h F k₀ m hik hZ hβ
    (clearStar_lowerA4_s0_ne_zero h.multiAffine F k₀ m hβ hq_valid)
    (clearStar_upperW_k0_s0_ne_zero h F k₀ m hβ hno_d1)
    (clearStar_upperW_i_ne_zero h.multiAffine F k₀ m hik hβ hOm_i hU_i)

/-- Helper: a non-constant rational function `p_α / p_β` (`p_α(0)*p_β(1) ≠ p_α(1)*p_β(0)`) avoids the roots
of any nonzero polynomial `q : Polynomial K` over an infinite field `K`! -/
private lemma exists_eval_ne_zero_of_nonconst_rat [Infinite K]
    (pα pβ q : Polynomial K) (hq : q ≠ 0)
    (hnc : pα.eval 0 * pβ.eval 1 ≠ pα.eval 1 * pβ.eval 0) :
    ∃ lam : K, pβ.eval lam ≠ 0 ∧ q.eval (-pα.eval lam / pβ.eval lam) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  have hpβ_ne : pβ ≠ 0 := fun h0 ↦ hnc (by simp [h0])
  -- Every `lam` with `pβ.eval lam ≠ 0` has `-pα.eval lam / pβ.eval lam ∈ q.roots.toFinset`!
  have hprod0 : pβ * ∏ r ∈ q.roots.toFinset, (pα + Polynomial.C r * pβ) = 0 := by
    apply Polynomial.funext; intro lam
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_zero]
    by_cases hβ : pβ.eval lam = 0
    · rw [hβ, zero_mul]
    · have hrt : -pα.eval lam / pβ.eval lam ∈ q.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (hall lam hβ))
      rw [Finset.prod_eq_zero hrt]
      · ring
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        field_simp [hβ]; ring
  have hprod_rt0 : (∏ r ∈ q.roots.toFinset, (pα + Polynomial.C r * pβ)) = 0 :=
    (mul_eq_zero.mp hprod0).resolve_left hpβ_ne
  obtain ⟨r, _, hr0⟩ := Finset.prod_eq_zero_iff.mp hprod_rt0
  have h0 := congrArg (Polynomial.eval 0) hr0
  have h1 := congrArg (Polynomial.eval 1) hr0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at h0 h1
  apply hnc; linear_combination pβ.eval 1 * h0 - pβ.eval 0 * h1

set_option maxHeartbeats 800000 in
/-- **100%-Sound 3-Way `w2l_split` (`w2l_split_of_sub_dvd`)**:
For ANY `p : Fin 21` (`p.1 < 6`), `m mp : Fin 4` (`m ≠ mp`) with `TopAPartner P m mp`,
`∀ x₀ x₁ x₂ y, y m = y mp → eval y (topA P x₀ x₁ x₂) = 0`, and `q_valid` on all 4 slots:
`ZOf P p m → ExactYOf P p m mp ∨ (∀ k₀, clauseSat (ZOf P) (blowPClause p m k₀ q₁)) ∨ (∀ k₀, clauseSat (ZOf P) (blowPClause p m k₀ q₂))`! -/
theorem w2l_split_of_sub_dvd [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {p : Fin 21} {m mp : Fin 4} (hp6 : p.1 < 6)
    (hpart : TopAPartner P m mp)
    (hsub : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y m = y mp → eval y (topA P x₀ x₁ x₂) = 0)
    (hall_valid : ∀ q : Fin 4,
      (∃ mp' : Fin 4, TopAPartner P q mp') ∨
      ((∀ x₀ x₁ x₂ : K, pderiv q (topA P x₀ x₁ x₂) = 0) ∧ (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)))
    (hZ : ZOf P p m) :
    let (q1, q2) := otherTwo m mp
    ExactYOf P p m mp ∨
      (∀ k0 : Fin 5, clauseSat (ZOf P) (blowPClause p m k0 q1)) ∨
      (∀ k0 : Fin 5, clauseSat (ZOf P) (blowPClause p m k0 q2)) := by
  rcases hot : otherTwo m mp with ⟨q₁, q₂⟩
  dsimp only
  have hne_m : m ≠ mp := hpart.1
  have hq_props : q₁ ≠ m ∧ q₁ ≠ mp ∧ q₂ ≠ m ∧ q₂ ≠ mp ∧ q₁ ≠ q₂ := otherTwo_props m mp q₁ q₂ hne_m hot
  set F := pair21Set p
  have hβ := topAPartner_pderiv_ne_zero hpart
  set A := pderiv top4V P
  have hAMA := isMultiAffine_pderiv_top4V h.multiAffine
  have hBMA := isMultiAffine_topFreeB h.multiAffine
  -- Helper: coordinates of `Vertex 4` PRESENT in `upper_{k₀.succAbove q}` (as a function of `q : Fin 4`, independent of `k₀`!):
  let isPresent (q : Fin 4) (v : Vertex 4) : Bool :=
    decide (v = lagW1 q ∨
      (Cube.weight v = 2 ∧ v q = true) ∨
      (Cube.weight v = 3 ∧ v q = true))
  -- Specifically: for `q : Fin 4`, `v` is NOT present in `upper_{k₀.succAbove q}` iff `isPresent q v = false`!
  -- Check: for `v ≠ top4V`, `Fin.insertNth k₀ false v` has `true` at `k₀.succAbove q` iff `v q = true`!
  -- And `v` is unpinned in `F` if `v10OfVertex v` is NOT in `F`!
  let inS (q : Fin 4) (v : Vertex 4) : Bool :=
    decide (v ≠ top4V ∧ v ≠ lagW3 m ∧ isPresent q v = false ∧
      ∀ u ∈ F, v10Vertex u ≠ v)
  -- Helper: if `α_A, β_A` on `pin(F)` are NOT constant along `inS q`, then `∀ k₀, clauseSat (ZOf P) (blowPClause p m k₀ q)`!
  have hblow_of_nonconst (q : Fin 4) (hqm : q ≠ m) (hqmp : q ≠ mp)
      (hnc : ∃ (x₁ : K) (g₁ g₂ : Vertex 4 → K),
        (∀ v : Vertex 4, inS q v = false → g₁ v = g₂ v) ∧
        eval (Function.update (pinProfile F x₁ 0 g₁) (lagW3 m) 0) A *
          eval (pinProfile F x₁ 0 g₂) (pderiv (lagW3 m) A) ≠
        eval (Function.update (pinProfile F x₁ 0 g₂) (lagW3 m) 0) A *
          eval (pinProfile F x₁ 0 g₁) (pderiv (lagW3 m) A)) :
      ∀ k₀ : Fin 5, clauseSat (ZOf P) (blowPClause p m k₀ q) := by
    intro k₀
    by_contra hnot
    set s₀ := k₀.succAbove m
    set i := k₀.succAbove q
    have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
    have hik : i ≠ k₀ := Fin.succAbove_ne k₀ q
    have his : i ≠ s₀ := fun hEq ↦ hqm (k₀.succAbove_right_injective hEq)
    have hno_d1 : ∀ r : Fin 5, r ≠ k₀ → r ≠ s₀ → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r k₀) := by
      intro r hrk hrs
      by_cases ht : touchedByPair21 p k₀ r = true
      · have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
        intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
        have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
          have hv := pinValid_stripSingletons (faceF F k₀ r)
          have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
          have h1 := hv.1; have h2 := hv.2
          have hsum : (stripSingletons (faceF F k₀ r)).card =
              ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
              ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext u; cases u <;> simp
            · rw [Finset.disjoint_left]; intro u hu1 hu2
              have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
              cases u <;> simp at a b
          exact Finset.card_eq_zero.mp (by omega)
        rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
      · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
        intro hOm; apply hnot
        have hmem_d1 : (var84 (faceF21 p k₀ r) (slot5 r k₀), true) ∈ d1Lits p m k₀ := by
          unfold d1Lits; rw [List.mem_filterMap]
          refine ⟨r, by fin_cases r <;> simp, ?_⟩
          simp [hrk, hrs, htf, succ5, s₀]
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ hmem_d1), ?_⟩
        rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hrk]
        exact hOm
    have hno_d2_face : ∀ r : Fin 5, r ≠ k₀ → r ≠ i → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r i) := by
      intro r hrk hri
      by_cases ht : touchedByPair21 p k₀ r = true
      · have hcard : (faceF F k₀ r).card ≤ 1 := faceF_pair21_card_le_one p k₀ r ht
        intro hOm; have hst := omegaZeroOnPin_stripSingletons hOm
        have hempty : stripSingletons (faceF F k₀ r) = ∅ := by
          have hv := pinValid_stripSingletons (faceF F k₀ r)
          have hle := (Finset.card_le_card (stripSingletons_subset (faceF F k₀ r))).trans hcard
          have h1 := hv.1; have h2 := hv.2
          have hsum : (stripSingletons (faceF F k₀ r)).card =
              ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isLeft).card +
              ((stripSingletons (faceF F k₀ r)).filter fun u ↦ u.isRight).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext u; cases u <;> simp
            · rw [Finset.disjoint_left]; intro u hu1 hu2
              have a := (Finset.mem_filter.mp hu1).2; have b := (Finset.mem_filter.mp hu2).2
              cases u <;> simp at a b
          exact Finset.card_eq_zero.mp (by omega)
        rw [hempty] at hst; exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _ hst
      · have htf : touchedByPair21 p k₀ r = false := Bool.eq_false_iff.mpr ht
        intro hOm; apply hnot
        have hmem_d2 : (var84 (faceF21 p k₀ r) (slot5 r i), true) ∈ d2Lits p k₀ i := by
          unfold d2Lits
          have hb : (var84 (faceF21 p k₀ r) (slot5 r i), true) ∈
              ([0, 1, 2, 3, 4] : List (Fin 5)).filterMap fun r' ↦
                if r' != k₀ && r' != i && !touchedByPair21 p k₀ r' then
                  some (var84 (faceF21 p k₀ r') (slot5 r' i), true) else none := by
            rw [List.mem_filterMap]; refine ⟨r, by fin_cases r <;> simp, ?_⟩
            simp [hrk, hri, htf]
          cases upperF21 p k₀ i with
          | none => exact hb
          | some _ => exact List.mem_cons_of_mem _ hb
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hmem_d2), ?_⟩
        rw [litSat_var84]; simp only [↓reduceIte, ZOf, ← faceF_pair21_eq htf, slot5_eq_slotOfFace hri]
        exact hOm
    -- `hOm_i`: same 10 lines as `blowP` (using `clearStar_ne_zero_of_indep_partner` at `r = s₀`!):
    have hOm_i : ∀ r : Fin 5, r ≠ k₀ → r ≠ i → clearStar P k₀ m F (lowerOmega P i r) ≠ 0 := by
      intro r hrk hri
      by_cases hrs : r = s₀
      · subst hrs
        apply clearStar_ne_zero_of_indep_partner h.multiAffine F k₀ hpart (lowerOmega P i s₀)
        · intro b lam
          exact eval_lowerOmega_update_wEdge5_of_ne (Fin.succAbove_ne k₀ mp).symm hks.symm
            (fun hEq ↦ hne_m (k₀.succAbove_right_injective hEq)) b lam
        · intro h0; apply hno_d2_face s₀ hks.symm his.symm
          intro x₁ x₂ a4
          let a : Cube.InitialData 4 K := fun w ↦ if w.1 s₀ = false then a4 (Fin.removeNth s₀ w.1) else 0
          have hl : lower4 a s₀ = Function.update a4 top4V 0 := by
            funext v; by_cases hv : v = top4V
            · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
            · simp [lower4, ext0, weight_insertNth_false_lt s₀ v hv, a, hv]
          have hev := congrArg (eval (Sum.elim a ![x₁, x₂])) h0
          rw [map_zero, eval_aeval_subPin5, eval_lowerOmega, pin5_lower4, hl] at hev
          have hpp : pinProfile (faceF F k₀ s₀) x₁ x₂ (Function.update a4 top4V 0) =
              Function.update (pinProfile (faceF F k₀ s₀) x₁ x₂ a4) top4V 0 := by
            funext v; by_cases hv : v = top4V
            · subst hv; simp [pinProfile_top4V]
            · rw [Function.update_of_ne hv]; unfold pinProfile
              cases v10OfVertex v with
              | none => exact Function.update_of_ne hv _ _
              | some u => cases u <;> (dsimp only; split_ifs <;> simp [Function.update_of_ne hv])
          rw [hpp] at hev
          rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' h.multiAffine (lagW3 (slotOfFace s₀ i)))] at hev; exact hev
      · exact clearStar_lowerOmega_ne_zero_of_ne_s0 h.multiAffine F k₀ m hrk hrs hβ (hno_d2_face r hrk hri)
    -- `hU_i`: since `p.1 < 6`, `upperF F k₀ i = ∅`! So `W = solveWronskian P (lagW3 (slotOfFace i k₀))`
    -- is UNCONSTRAINED on `upper_i`!
    -- Build TWO points `a₁, a₂` agreeing outside `inS q` (hence on ALL weight `< 3` of `upper_i` except `e`!),
    -- where BOTH `P_nc ≠ 0` AND `W_upper_i(t)` is a nonzero polynomial in `t`!
    set W := solveWronskian P (lagW3 (slotOfFace i k₀))
    have hW_ne : W ≠ 0 := solveWronskian_ne_zero h.irreducible h.fullSupport h.multiAffine (lagW3_ne_top4V _)
    -- Parameterize `(a₁, a₂, x₁, z₀, t)` by `MvPolynomial (InitialVertex 4 ⊕ InitialVertex 4 ⊕ Fin 2 ⊕ Fin 4) K`:
    -- Even simpler: `a₁, a₂` share ALL coordinates except `w` with `w.1 k₀ = false ∧ inS q (removeNth k₀ w.1) = true`!
    let isS5 (w : Cube.InitialVertex 4) : Bool :=
      w.1 k₀ == false && inS q (Fin.removeNth k₀ w.1)
    have hS5_not_up (w : Cube.InitialVertex 4) (hw : isS5 w = true) : w.1 i = false := by
      simp only [isS5, Bool.and_eq_true, beq_iff_eq] at hw
      have h1 : inS q (Fin.removeNth k₀ w.1) = true := hw.2
      simp only [inS, decide_eq_true_eq] at h1
      have hnp : isPresent q (Fin.removeNth k₀ w.1) = false := h1.2.2.1
      by_contra htrue
      have hti : w.1 i = true := by revert htrue; cases w.1 i <;> decide
      have hvq : (Fin.removeNth k₀ w.1) q = true := by
        dsimp only [i] at hti; rw [Fin.removeNth_apply]; exact hti
      have hwt : Cube.weight (Fin.removeNth k₀ w.1) = Cube.weight w.1 := by
        have h1' : Fin.insertNth k₀ false (Fin.removeNth k₀ w.1) = w.1 := by
          ext j; by_cases hj : j = k₀
          · subst hj; simp [hw.1]
          · have h2 := Fin.insertNth_apply_succAbove k₀ false (Fin.removeNth k₀ w.1) (slotOfFace k₀ j)
            rw [succAbove_slotOfFace' hj] at h2; rw [h2, Fin.removeNth_apply, succAbove_slotOfFace' hj]
        conv_rhs => rw [← h1']
        exact (weight_insertNth_false_eq k₀ _).symm
      have hlt4 : Cube.weight (Fin.removeNth k₀ w.1) < 4 := by rw [hwt]; exact w.2
      have hpos : 0 < Cube.weight (Fin.removeNth k₀ w.1) := by
        have hne0 : Cube.weight (Fin.removeNth k₀ w.1) ≠ 0 := fun h0 ↦ by
          have := eq_bot4V_of_weight_zero _ h0
          have := congrFun this q; simp [hvq] at this
        omega
      have hpres : isPresent q (Fin.removeNth k₀ w.1) = true := by
        dsimp only [isPresent]; simp only [decide_eq_true_eq]
        have hcas : Cube.weight (Fin.removeNth k₀ w.1) = 1 ∨ Cube.weight (Fin.removeNth k₀ w.1) = 2 ∨
            Cube.weight (Fin.removeNth k₀ w.1) = 3 := by omega
        rcases hcas with h1w | h2w | h3w
        · left
          have hv1 : Fin.removeNth k₀ w.1 = lagW1 q := lagW1_of_weight_one_apply_true _ q h1w hvq
          exact hv1
        · exact Or.inr (Or.inl ⟨h2w, hvq⟩)
        · exact Or.inr (Or.inr ⟨h3w, hvq⟩)
      rw [hpres] at hnp; simp at hnp
    have hS5_not_pin (w : Cube.InitialVertex 4) (hw : isS5 w = true) :
        ¬ ∃ u ∈ F, embedV10On5 k₀ u = w := by
      simp only [isS5, Bool.and_eq_true, beq_iff_eq] at hw
      have h1 : inS q (Fin.removeNth k₀ w.1) = true := hw.2
      simp only [inS, decide_eq_true_eq] at h1
      rintro ⟨u, hu, hEq⟩
      apply h1.2.2.2 u hu
      have := congrArg (fun x : Cube.InitialVertex 4 ↦ Fin.removeNth k₀ x.1) hEq
      simpa [embedV10On5] using this
    -- Define `subA1, subA2 : InitialVertex 4 → MvPolynomial (InitialVertex 4 ⊕ InitialVertex 4 ⊕ Fin 1) K`:
    -- Variable `.inl w` = shared/g1 value, `.inr (.inl w)` = g2 value (used only on `isS5 w = true`), `.inr (.inr 0)` = `x₁`!
    let mkSub (useSecond : Bool) : Cube.InitialVertex 4 →
        MvPolynomial (Cube.InitialVertex 4 ⊕ Cube.InitialVertex 4 ⊕ Fin 1) K := fun w ↦
      if ∃ u ∈ F, embedV10On5 k₀ u = w then X (.inr (.inr 0))
      else if useSecond && isS5 w then X (.inr (.inl w))
      else X (.inl w)
    let ncPoly : MvPolynomial (Cube.InitialVertex 4 ⊕ Cube.InitialVertex 4 ⊕ Fin 1) K :=
      aeval (mkSub false) (αA5 P k₀ m) * aeval (mkSub true) (βA5 P k₀ m) -
      aeval (mkSub true) (αA5 P k₀ m) * aeval (mkSub false) (βA5 P k₀ m)
    have hno_w2F : ∀ u ∈ F, u.isLeft := pair21Set_isLeft_of_lt_six p hp6
    have hnc_ne : ncPoly ≠ 0 := by
      obtain ⟨x₁, g₁, g₂, hagree, hdiff⟩ := hnc
      let a₁ : Cube.InitialData 4 K := fun w ↦ if w.1 k₀ = false then g₁ (Fin.removeNth k₀ w.1) else 0
      let a₂ : Cube.InitialData 4 K := fun w ↦ if w.1 k₀ = false then g₂ (Fin.removeNth k₀ w.1) else 0
      let G := Sum.elim a₁ (Sum.elim a₂ (fun _ : Fin 1 ↦ x₁))
      have hev_mk (useSec : Bool) (Q : MvPolynomial (Vertex 4) K) (hdegT : Q.degreeOf top4V = 0) :
          eval G (aeval (mkSub useSec) (aeval (lowEmbed5 (K := K) k₀) Q)) =
            eval (pinProfile F x₁ 0 (if useSec then g₂ else g₁)) Q := by
        rw [eval_aeval_eq, eval_aeval_eq]
        have harg : (fun v ↦ eval (fun w ↦ eval G (mkSub useSec w)) (lowEmbed5 k₀ v)) =
            Function.update (pinProfile F x₁ 0 (if useSec then g₂ else g₁)) top4V 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp [lowEmbed5]
          · rw [Function.update_of_ne hv]
            have hlt := weight_insertNth_false_lt k₀ v hv
            simp only [lowEmbed5, hv, ↓reduceDIte, eval_X, mkSub]
            set w : Cube.InitialVertex 4 := ⟨Fin.insertNth k₀ false v, hlt⟩
            have hrem : Fin.removeNth k₀ w.1 = v := by
              dsimp only [w]; exact Fin.removeNth_insertNth (α := fun _ ↦ Bool) k₀ false v
            have hfk : w.1 k₀ = false := by
              dsimp only [w]; exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) k₀ false v
            by_cases hex : ∃ u ∈ F, embedV10On5 k₀ u = w
            · rw [ite_eq_left hex]; simp only [G, eval_X, Sum.elim_inr]
              obtain ⟨u, hu, hEq⟩ := hex
              have hvu : v = v10Vertex u := by
                have := congrArg (fun x : Cube.InitialVertex 4 ↦ Fin.removeNth k₀ x.1) hEq
                simpa [embedV10On5, hrem] using this.symm
              rw [hvu, pinProfile_v10, ite_eq_left hu]
              cases u with
              | inl _ => rfl
              | inr _ => exact absurd (hno_w2F _ hu) (by simp)
            · rw [ite_eq_right hex]
              have hnotF : ∀ u ∈ F, v10Vertex u ≠ v := fun u hu hvu ↦
                hex ⟨u, hu, Subtype.ext (by simp [embedV10On5, hvu, w])⟩
              have hpp : pinProfile F x₁ 0 (if useSec then g₂ else g₁) v = (if useSec then g₂ else g₁) v := by
                unfold pinProfile; cases hu' : v10OfVertex v with
                | none => rfl
                | some u' =>
                  have hvv := v10Vertex_of_v10OfVertex hu'
                  have hnu : u' ∉ F := fun hm ↦ hnotF u' hm hvv
                  cases u' <;> simp [hnu]
              rw [hpp]
              cases useSec
              · simp [G, a₁, hfk, hrem]
              · simp only [Bool.true_and, ↓reduceIte]
                by_cases hS : isS5 w = true
                · rw [ite_eq_left hS]; simp [G, a₂, hfk, hrem]
                · rw [ite_eq_right hS]; simp only [G, eval_X, Sum.elim_inl, a₁, hfk, hrem]
                  have hS_f : inS q v = false := by
                    have h1 : isS5 w = false := Bool.eq_false_iff.mpr hS
                    simpa [isS5, hfk, hrem] using h1
                  exact hagree v hS_f
        rw [harg]
        exact eval_update_top4V_zero hdegT _
      have hdegA : A.degreeOf top4V = 0 := by
        apply degreeOf_eq_zero_of_forall_support'; intro d hd
        have hm : d + Finsupp.single top4V 1 ∈ P.support := by
          rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
        have := (monomial_le_degreeOf top4V hm).trans (h.multiAffine top4V)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
      have hdegdA : (pderiv (lagW3 m) A).degreeOf top4V = 0 := by
        have := (degreeOf_pderiv_le' A (lagW3 m) top4V).trans hdegA.le; omega
      have hev_α (useSec : Bool) : eval G (aeval (mkSub useSec) (αA5 P k₀ m)) =
          eval (Function.update (pinProfile F x₁ 0 (if useSec then g₂ else g₁)) (lagW3 m) 0) A := by
        unfold αA5; rw [eval_aeval_eq, eval_aeval_eq]
        have harg : (fun v ↦ eval (fun w ↦ eval G (mkSub useSec w))
            (Function.update (lowEmbed5 (K := K) k₀) (lagW3 m) 0 v)) =
            Function.update (Function.update (pinProfile F x₁ 0 (if useSec then g₂ else g₁)) (lagW3 m) 0) top4V 0 := by
          funext v; by_cases hv : v = lagW3 m
          · subst hv
            rw [Function.update_self, map_zero, Function.update_of_ne (lagW3_ne_top4V m), Function.update_self]
          · rw [Function.update_of_ne hv]
            by_cases hvT : v = top4V
            · subst hvT; simp [lowEmbed5]
            · rw [Function.update_of_ne hvT, Function.update_of_ne hv]
              have hdegX : (X v : MvPolynomial (Vertex 4) K).degreeOf top4V = 0 := by
                rw [degreeOf_X, ite_eq_right (Ne.symm hvT)]
              have hX := hev_mk useSec (X v) hdegX
              rw [eval_aeval_eq, eval_aeval_eq, eval_X, eval_X] at hX
              exact hX
        rw [harg]; exact eval_update_top4V_zero hdegA _
      intro h0; have hev := congrArg (eval G) h0
      rw [map_zero] at hev; dsimp only [ncPoly, βA5] at hev
      rw [map_sub, map_mul, map_mul, hev_α false, hev_α true,
          hev_mk false _ hdegdA, hev_mk true _ hdegdA] at hev
      simp only [Bool.false_eq_true, ↓reduceIte] at hev
      exact hdiff (sub_eq_zero.mp hev)
    -- Also build `W_up_poly` on `(a₁, a₂, x₁)` at a fixed `(z₀, t)` where `W ≠ 0`!
    obtain ⟨u₀, hu₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW_ne
    set z₀ : Fin 4 → K := fun j ↦ u₀ (lagW3 j)
    let W_up : MvPolynomial (Cube.InitialVertex 4 ⊕ Cube.InitialVertex 4 ⊕ Fin 1) K :=
      aeval (fun v : Vertex 4 ↦
        if hv : Cube.weight v < 3 then mkSub false (upperInit5 i v hv)
        else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
        else 0) W
    have hW_up_ne : W_up ≠ 0 := by
      let a0 : Cube.InitialData 4 K := fun w ↦ if w.1 i = true then u₀ (Fin.removeNth i w.1) else 0
      let G := Sum.elim a0 (Sum.elim a0 (fun _ : Fin 1 ↦ u₀ (fun _ ↦ false)))
      intro h0; have hev := congrArg (eval G) h0
      rw [map_zero] at hev; dsimp only [W_up] at hev; rw [eval_aeval_eq] at hev
      have harg : (fun v ↦ eval G (if hv : Cube.weight v < 3 then mkSub false (upperInit5 i v hv)
          else if Cube.weight v = 3 then C (z₀ (lagW3Idx v)) else 0)) = Function.update u₀ top4V 0 := by
        funext v; by_cases hv : Cube.weight v < 3
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv; omega
          rw [dite_eq_left hv, Function.update_of_ne hneT]; dsimp only [mkSub]
          by_cases hex : ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 i v hv
          · rw [ite_eq_left hex]
            obtain ⟨u, hu, hEq⟩ := hex
            have hwt_v : Cube.weight v = 0 := by
              have hl := hno_w2F u hu; cases u with
              | inl _ =>
                have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
                rw [weight_embedV10On5, upperInit5, weight_insertNth_true_eq'] at hc
                dsimp only at hc; omega
              | inr _ => simp at hl
            simp [G, eq_bot4V_of_weight_zero v hwt_v]
          · rw [ite_eq_right hex]; simp [G, a0, upperInit5]
        · by_cases hv3 : Cube.weight v = 3
          · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
            rw [dite_eq_right hv, ite_eq_left hv3, Function.update_of_ne hneT, eval_C]
            simp [z₀, lagW3_lagW3Idx hv3]
          · have hle := Cube.CountingCompletion.weight_le v
            have h4 : Cube.weight v = 4 := by omega
            have hT : v = top4V := (weight_eq_four_iff v).mp h4
            subst hT; simp [hv, hv3]
      rw [harg] at hev
      rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' h.multiAffine _)] at hev; exact hu₀ hev
    -- Pick ONE `G` where BOTH `ncPoly ≠ 0` AND `W_up ≠ 0`!
    obtain ⟨G, hG⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hnc_ne hW_up_ne)
    rw [map_mul] at hG
    set a₁ : Cube.InitialData 4 K := fun w ↦ eval G (mkSub false w)
    set a₂ : Cube.InitialData 4 K := fun w ↦ eval G (mkSub true w)
    set x₁ := G (.inr (.inr 0))
    have ha1_pin : pin5 k₀ F x₁ 0 a₁ = a₁ := by
      funext w; unfold pin5; split_ifs with hex hw1
      · dsimp only [a₁, mkSub, x₁]; rw [ite_eq_left hex]; simp
      · obtain ⟨u, hu, hEq⟩ := hex
        have hl := hno_w2F u hu; cases u with
        | inl _ =>
          have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
          rw [weight_embedV10On5] at hc; exact absurd hc.symm hw1
        | inr _ => simp at hl
      · rfl
    -- Line `lineA(lam) := (1 - lam) * a₁ + lam * a₂` stays in `pin5 k₀ F` AND agrees with `a₁` on ALL `upper_i`!
    let lineL : Cube.InitialVertex 4 → Polynomial K := fun w ↦
      Polynomial.C (a₁ w) + Polynomial.C (a₂ w - a₁ w) * Polynomial.X
    let linePt (lam : K) : Cube.InitialData 4 K := fun w ↦ (lineL w).eval lam
    have hline_pin (lam : K) : pin5 k₀ F x₁ 0 (linePt lam) = linePt lam := by
      funext w; unfold pin5; split_ifs with hex hw1
      · have h1 : a₁ w = x₁ := by dsimp only [a₁, mkSub, x₁]; rw [ite_eq_left hex]; simp
        have h2 : a₂ w = x₁ := by dsimp only [a₂, mkSub, x₁]; rw [ite_eq_left hex]; simp
        simp [linePt, lineL, h1, h2]
      · obtain ⟨u, hu, hEq⟩ := hex
        have hl := hno_w2F u hu; cases u with
        | inl _ =>
          have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
          rw [weight_embedV10On5] at hc; exact absurd hc.symm hw1
        | inr _ => simp at hl
      · rfl
    have hline_up (lam : K) (v : Vertex 4) (hv : Cube.weight v < 3) :
        linePt lam (upperInit5 i v hv) = a₁ (upperInit5 i v hv) := by
      have hnotS : isS5 (upperInit5 i v hv) = false := by
        by_contra hT
        have h1 : isS5 (upperInit5 i v hv) = true := by revert hT; cases isS5 (upperInit5 i v hv) <;> decide
        have hf := hS5_not_up (upperInit5 i v hv) h1
        simp [upperInit5] at hf
      have heq : a₂ (upperInit5 i v hv) = a₁ (upperInit5 i v hv) := by
        simp [a₁, a₂, mkSub, hnotS]
      simp [linePt, lineL, heq]
    set pα : Polynomial K := aeval lineL (αA5 P k₀ m)
    set pβ : Polynomial K := aeval lineL (βA5 P k₀ m)
    have hpα_ev (lam : K) : pα.eval lam = eval (linePt lam) (αA5 P k₀ m) := by dsimp only [pα, linePt]; rw [eval_aeval_poly']
    have hpβ_ev (lam : K) : pβ.eval lam = eval (linePt lam) (βA5 P k₀ m) := by dsimp only [pβ, linePt]; rw [eval_aeval_poly']
    have hline0 : linePt 0 = a₁ := funext fun w ↦ by simp [linePt, lineL]
    have hline1 : linePt 1 = a₂ := funext fun w ↦ by simp [linePt, lineL]
    have hnc_p : pα.eval 0 * pβ.eval 1 ≠ pα.eval 1 * pβ.eval 0 := by
      rw [hpα_ev, hpα_ev, hpβ_ev, hpβ_ev, hline0, hline1]
      have h1 := left_ne_zero_of_mul hG
      dsimp only [ncPoly] at h1; rw [map_sub, map_mul, map_mul, eval_aeval_eq, eval_aeval_eq,
        eval_aeval_eq, eval_aeval_eq] at h1
      exact sub_ne_zero.mp h1
    set sA := w2OfEdge5 i k₀ s₀
    have hsA_wt : Cube.weight (lagW2 sA) < 3 := by rw [weight_lagW2]; decide
    have hsA_eq : upperInit5 i (lagW2 sA) hsA_wt = wEdge5 k₀ s₀ hks :=
      Subtype.ext (w2OfEdge5_eq_lagW2Idx hik his hks)
    let pW : Polynomial K := aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then
        if v = lagW2 sA then Polynomial.X else Polynomial.C (a₁ (upperInit5 i v hv))
      else if Cube.weight v = 3 then Polynomial.C (z₀ (lagW3Idx v))
      else 0) W
    have hpW_ev (t : K) : pW.eval t =
        eval (fun v ↦ if hv : Cube.weight v < 3 then
          Function.update a₁ (wEdge5 k₀ s₀ hks) t (upperInit5 i v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) W := by
      dsimp only [pW]; rw [eval_aeval_poly']; congr 2; funext v
      split_ifs with hv hvsA hv3
      · subst hvsA; rw [Polynomial.eval_X, hsA_eq, Function.update_self]
      · have hne : upperInit5 i v hv ≠ wEdge5 k₀ s₀ hks := fun hEq ↦ hvsA (by
          have h1 := congrArg (fun x : Cube.InitialVertex 4 ↦ Fin.removeNth i x.1) hEq
          simp only [upperInit5, Fin.removeNth_insertNth] at h1
          rw [h1, ← w2OfEdge5_eq_lagW2Idx hik his hks, Fin.removeNth_insertNth])
        rw [Polynomial.eval_C, Function.update_of_ne hne]
      · simp
      · simp
    have hpW_ne : pW ≠ 0 := by
      intro h0; have hev := congrArg (Polynomial.eval (a₁ (wEdge5 k₀ s₀ hks))) h0
      rw [Polynomial.eval_zero, hpW_ev, Function.update_eq_self] at hev
      have h2 := right_ne_zero_of_mul hG
      dsimp only [W_up] at h2; rw [eval_aeval_eq] at h2
      apply h2; convert hev using 1; apply eval_congr_fun; intro v; split_ifs <;> simp [a₁]
    obtain ⟨lam, hβ_lam, hpW_lam⟩ := exists_eval_ne_zero_of_nonconst_rat pα pβ pW hpW_ne hnc_p
    rw [hpβ_ev] at hβ_lam; rw [hpα_ev, hpβ_ev, hpW_ev] at hpW_lam
    have hU_i : ∃ (x₁ x₂ : K) (a₀ : Cube.InitialData 4 K) (z₀ : Fin 4 → K),
        eval (pin5 k₀ F x₁ x₂ a₀) (βA5 P k₀ m) ≠ 0 ∧
        eval (fun v ↦ if hv : Cube.weight v < 3 then aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a₀) (upperInit5 i v hv)
          else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) W ≠ 0 := by
      refine ⟨x₁, 0, linePt lam, z₀, ?_, ?_⟩
      · rwa [hline_pin]
      · rw [hline_pin]; unfold aStar5
        convert hpW_lam using 1; apply eval_congr_fun; intro v; split_ifs with hv hv3
        · by_cases heq : upperInit5 i v hv = wEdge5 k₀ s₀ hks
          · rw [heq, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne heq, Function.update_of_ne heq, hline_up lam v hv]
        · rfl
        · rfl
    exact pin_blow_master h F k₀ m hik hZ hβ
      (clearStar_lowerA4_s0_ne_zero h.multiAffine F k₀ m hβ (hall_valid _))
      (clearStar_upperW_k0_s0_ne_zero h F k₀ m hβ hno_d1)
      (clearStar_upperW_i_ne_zero h.multiAffine F k₀ m hik hβ hOm_i hU_i)
  -- Now split on whether `t₀` is non-constant along `inS q₁` or `inS q₂`!
  by_cases hnc1 : ∃ (x₁ : K) (g₁ g₂ : Vertex 4 → K),
      (∀ v : Vertex 4, inS q₁ v = false → g₁ v = g₂ v) ∧
      eval (Function.update (pinProfile F x₁ 0 g₁) (lagW3 m) 0) A *
        eval (pinProfile F x₁ 0 g₂) (pderiv (lagW3 m) A) ≠
      eval (Function.update (pinProfile F x₁ 0 g₂) (lagW3 m) 0) A *
        eval (pinProfile F x₁ 0 g₁) (pderiv (lagW3 m) A)
  · exact Or.inr (Or.inl (hblow_of_nonconst q₁ hq_props.1 hq_props.2.1 hnc1))
  · by_cases hnc2 : ∃ (x₁ : K) (g₁ g₂ : Vertex 4 → K),
        (∀ v : Vertex 4, inS q₂ v = false → g₁ v = g₂ v) ∧
        eval (Function.update (pinProfile F x₁ 0 g₁) (lagW3 m) 0) A *
          eval (pinProfile F x₁ 0 g₂) (pderiv (lagW3 m) A) ≠
        eval (Function.update (pinProfile F x₁ 0 g₂) (lagW3 m) 0) A *
          eval (pinProfile F x₁ 0 g₁) (pderiv (lagW3 m) A)
    · exact Or.inr (Or.inr (hblow_of_nonconst q₂ hq_props.2.2.1 hq_props.2.2.2.1 hnc2))
    · -- BOTH constant! Deduce `ExactYOf P p m mp`!
      left; push Not at hnc1 hnc2
      have hno_w2F : ∀ u ∈ F, u.isLeft := pair21Set_isLeft_of_lt_six p hp6
      -- Define `subPin4` parameterizing `pinProfile F x₁ 0 a`:
      let subPin4 : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Fin 1) K := fun v ↦
        if ∃ u ∈ F, v10Vertex u = v then X (.inr 0) else X (.inl v)
      have hsub4_ev (x₁ : K) (a : Vertex 4 → K) (Q : MvPolynomial (Vertex 4) K) :
          eval (Sum.elim a (fun _ : Fin 1 ↦ x₁)) (aeval subPin4 Q) = eval (pinProfile F x₁ 0 a) Q := by
        rw [eval_aeval_eq]; congr 2; funext v; unfold subPin4 pinProfile
        cases hu : v10OfVertex v with
        | none =>
          have hno : ¬ ∃ u ∈ F, v10Vertex u = v := fun ⟨u, _, hEq⟩ ↦ by
            rw [← hEq, v10OfVertex_v10Vertex] at hu; simp at hu
          simp [hno]
        | some u =>
          have hvv := v10Vertex_of_v10OfVertex hu
          have hiff : (∃ u' ∈ F, v10Vertex u' = v) ↔ u ∈ F :=
            ⟨fun ⟨u', hu', hEq⟩ ↦ by rwa [v10Vertex_injective (hEq.trans hvv.symm)] at hu', fun hu' ↦ ⟨u, hu', hvv⟩⟩
          cases u with
          | inl j => dsimp only; by_cases hm : (.inl j : V10) ∈ F <;> simp [hiff, hm]
          | inr s =>
            dsimp only
            have hnot : (.inr s : V10) ∉ F := fun hm ↦ by have := hno_w2F _ hm; simp at this
            simp [hiff, hnot]
      -- Define the two projections `projTop(x₁, a)` and `projMid'(x₁, a)`!
      set sRef := w2Idx q₁ q₂
      let projTop (x₁ : K) (a : Vertex 4 → K) : Vertex 4 → K :=
        topProfile (a (fun _ ↦ false)) x₁ (a (lagW2 sRef)) (fun r ↦ a (lagW3 r)) (a top4V)
      let projMid (x₁ : K) (a : Vertex 4 → K) : Vertex 4 → K := fun v ↦
        if inS q₁ v then projTop x₁ a v else pinProfile F x₁ 0 a v
      have hboth_pres : ∀ (u₁ u₂ : Fin 4) (v : Vertex 4), u₁ ≠ u₂ →
          isPresent u₁ v = true → isPresent u₂ v = true →
          v = lagW2 (w2Idx u₁ u₂) ∨ Cube.weight v = 3 := fun u₁ u₂ v hne h1 h2 ↦
        both_present_w2_or_w3 u₁ u₂ v hne (by simpa [isPresent] using h1) (by simpa [isPresent] using h2)
      have hmid_pin (x₁ : K) (a : Vertex 4 → K) : pinProfile F x₁ 0 (projMid x₁ a) = projMid x₁ a := by
        funext v; unfold pinProfile; cases hu : v10OfVertex v with
        | none => rfl
        | some u =>
          have hvv := v10Vertex_of_v10OfVertex hu
          cases u with
          | inl j =>
            dsimp only; by_cases hm : (.inl j : V10) ∈ F
            · rw [ite_eq_left hm]; dsimp only [projMid]
              have hnotS : inS q₁ v = false := by
                dsimp only [inS]; rw [decide_eq_false_iff_not]; intro h1; exact h1.2.2.2 (.inl j) hm hvv
              rw [hnotS]; simp only [Bool.false_eq_true, ↓reduceIte, ← hvv, pinProfile_v10, hm]
            · rw [ite_eq_right hm]
          | inr s =>
            dsimp only
            have hnot : (.inr s : V10) ∉ F := fun hm ↦ by have := hno_w2F _ hm; simp at this
            rw [ite_eq_right hnot]
      have htop_pin (x₁ : K) (a : Vertex 4 → K) : pinProfile F x₁ 0 (projTop x₁ a) = projTop x₁ a := by
        funext v; unfold pinProfile; cases hu : v10OfVertex v with
        | none => rfl
        | some u =>
          have hvv := (v10Vertex_of_v10OfVertex hu).symm; subst hvv
          cases u with
          | inl j => dsimp only; split_ifs <;> simp [projTop, v10Vertex, topProfile, weight_lagW1_eq j]
          | inr s =>
            dsimp only
            have hnot : (.inr s : V10) ∉ F := fun hm ↦ by have := hno_w2F _ hm; simp at this
            rw [ite_eq_right hnot]
      have hmid_agree1 (x₁ : K) (a : Vertex 4 → K) :
          ∀ v : Vertex 4, inS q₁ v = false → pinProfile F x₁ 0 a v = projMid x₁ a v := fun v hv ↦ by
        simp [projMid, hv]
      have hmid_agree2 (x₁ : K) (a : Vertex 4 → K) :
          ∀ v : Vertex 4, inS q₂ v = false → projMid x₁ a v = projTop x₁ a v := by
        intro v hv2
        dsimp only [projMid]
        by_cases hv1 : inS q₁ v = true
        · rw [ite_eq_left hv1]
        · rw [ite_eq_right (by simpa using hv1)]
          by_cases hpin : ∃ u ∈ F, v10Vertex u = v
          · obtain ⟨u, hu, rfl⟩ := hpin
            rw [pinProfile_v10, ite_eq_left hu]
            cases u with
            | inl j => simp [projTop, v10Vertex, topProfile, weight_lagW1_eq j]
            | inr s => exact absurd (hno_w2F _ hu) (by simp)
          · have hpp : pinProfile F x₁ 0 a v = a v := by
              unfold pinProfile; cases hu : v10OfVertex v with
              | none => rfl
              | some u =>
                have hvv := v10Vertex_of_v10OfVertex hu
                have hnu : u ∉ F := fun hm ↦ hpin ⟨u, hm, hvv⟩
                cases u <;> simp [hnu]
            rw [hpp]
            by_cases hT : v = top4V
            · subst hT; simp [projTop, topProfile, weight_top4V_eq]
            · by_cases hM : v = lagW3 m
              · subst hM; simp [projTop, topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
              · have hp1 : isPresent q₁ v = true := by
                  by_contra hF1; apply hv1
                  have hF1' : isPresent q₁ v = false := by revert hF1; cases isPresent q₁ v <;> decide
                  dsimp only [inS]; rw [decide_eq_true_eq]
                  exact ⟨hT, hM, hF1', fun u hu hEq ↦ hpin ⟨u, hu, hEq⟩⟩
                have hp2 : isPresent q₂ v = true := by
                  by_contra hF2
                  have hF2' : isPresent q₂ v = false := by revert hF2; cases isPresent q₂ v <;> decide
                  have hT2 : inS q₂ v = true := by
                    dsimp only [inS]; rw [decide_eq_true_eq]
                    exact ⟨hT, hM, hF2', fun u hu hEq ↦ hpin ⟨u, hu, hEq⟩⟩
                  rw [hT2] at hv2; simp at hv2
                rcases hboth_pres q₁ q₂ v hq_props.2.2.2.2 hp1 hp2 with rfl | hw3
                · simp [projTop, sRef, topProfile, weight_lagW2]
                · simp [projTop, topProfile, hw3, lagW3_lagW3Idx hw3]
      -- Polynomial versions of `projTop` and `projMid`:
      let subTop4 : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Fin 1) K := fun v ↦
        if Cube.weight v = 0 then X (.inl (fun _ ↦ false))
        else if Cube.weight v = 1 then X (.inr 0)
        else if Cube.weight v = 2 then X (.inl (lagW2 sRef))
        else if Cube.weight v = 3 then X (.inl (lagW3 (lagW3Idx v)))
        else X (.inl top4V)
      let subMid4 : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Fin 1) K := fun v ↦
        if inS q₁ v then subTop4 v else subPin4 v
      have hsubTop4_ev (x₁ : K) (a : Vertex 4 → K) (Q : MvPolynomial (Vertex 4) K) :
          eval (Sum.elim a (fun _ : Fin 1 ↦ x₁)) (aeval subTop4 Q) = eval (projTop x₁ a) Q := by
        rw [eval_aeval_eq]; congr 2; funext v; unfold subTop4 projTop topProfile
        split_ifs <;> simp
      have hsubMid4_ev (x₁ : K) (a : Vertex 4 → K) (Q : MvPolynomial (Vertex 4) K) :
          eval (Sum.elim a (fun _ : Fin 1 ↦ x₁)) (aeval subMid4 Q) = eval (projMid x₁ a) Q := by
        rw [eval_aeval_eq]; congr 2; funext v; dsimp only [subMid4, projMid]
        by_cases hv : inS q₁ v = true
        · rw [ite_eq_left hv, ite_eq_left hv]
          have := hsubTop4_ev x₁ a (X v); simpa using this
        · rw [ite_eq_right hv, ite_eq_right hv]
          have := hsub4_ev x₁ a (X v); simpa using this
      -- Both `aeval subTop4 (∂_m A)` and `aeval subMid4 (∂_m A)` are nonzero!
      have hβ_sub (sub : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Fin 1) K)
          (hev_top : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K),
            eval (Sum.elim (topProfile x₀ x₁ x₂ y 0) (fun _ : Fin 1 ↦ x₁)) (aeval sub (pderiv (lagW3 m) A)) =
              eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) A)) :
          aeval sub (pderiv (lagW3 m) A) ≠ 0 := by
        obtain ⟨x₀, x₁, x₂, hne⟩ := hβ
        obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
        intro h0; have hev := congrArg (eval (Sum.elim (topProfile x₀ x₁ x₂ y 0) (fun _ : Fin 1 ↦ x₁))) h0
        rw [map_zero, hev_top] at hev
        have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
            Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
          funext v; by_cases hv : v = lagW3 m
          · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
          · rw [Function.update_of_ne hv]; unfold topProfile
            split_ifs with h0' h1' h2' h3' <;> try rfl
            have hne' : lagW3Idx v ≠ m := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
            exact Function.update_of_ne hne' c y
        have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA h.multiAffine x₀ x₁ x₂ m) y 1
        have e2 := eval_pderiv_of_isMultiAffine hAMA (lagW3 m) (topProfile x₀ x₁ x₂ y 0)
        rw [← hup 1, ← hup 0, ← eval_topA, ← eval_topA] at e2
        exact hy (by linear_combination hev - e2 - e1)
      have htop_self (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
          projTop x₁ (topProfile x₀ x₁ x₂ y 0) = topProfile x₀ x₁ x₂ y 0 := by
        funext v; unfold projTop topProfile
        simp [weight_bot4V_eq, weight_lagW2, weight_lagW3_eq, lagW3Idx_lagW3, weight_top4V_eq]
      have hpin_top (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
          pinProfile F x₁ 0 (topProfile x₀ x₁ x₂ y 0) = topProfile x₀ x₁ x₂ y 0 := by
        rw [← htop_self x₀ x₁ x₂ y]; exact htop_pin x₁ (topProfile x₀ x₁ x₂ y 0)
      have hβ_top_ne : aeval subTop4 (pderiv (lagW3 m) A) ≠ 0 :=
        hβ_sub subTop4 fun x₀ x₁ x₂ y ↦ by rw [hsubTop4_ev, htop_self]
      have hβ_mid_ne : aeval subMid4 (pderiv (lagW3 m) A) ≠ 0 :=
        hβ_sub subMid4 fun x₀ x₁ x₂ y ↦ by
          rw [hsubMid4_ev]; apply eval_congr_fun; intro v; dsimp only [projMid]
          rw [htop_self, hpin_top]; split_ifs <;> rfl
      have hβ_pin_ne : aeval subPin4 (pderiv (lagW3 m) A) ≠ 0 :=
        hβ_sub subPin4 fun x₀ x₁ x₂ y ↦ by rw [hsub4_ev, hpin_top]
      -- `aeval subPin4 (aeval (update X (lagW3 m) (X (lagW3 mp))) A) = 0`!
      set A_eq := aeval (Function.update X (lagW3 m) (X (lagW3 mp) : MvPolynomial (Vertex 4) K)) A
      have hprodA0 : aeval subMid4 (pderiv (lagW3 m) A) * aeval subTop4 (pderiv (lagW3 m) A) *
          aeval subPin4 A_eq = 0 := by
        apply mv_eq_zero_of_eval_eq_zero; intro g
        set a := g ∘ Sum.inl; set x₁ := g (.inr 0)
        have hg_eq : g = Sum.elim a (fun _ : Fin 1 ↦ x₁) := by
          funext x; rcases x with v | i
          · rfl
          · fin_cases i; rfl
        rw [hg_eq, map_mul, map_mul, hsubMid4_ev, hsubTop4_ev, hsub4_ev]
        -- Compute `eval (pinProfile F x₁ 0 a) A_eq = α_A(a) + a (lagW3 mp) * β_A(a)`!
        have hAeq_ev (f : Vertex 4 → K) : eval f A_eq =
            eval (Function.update f (lagW3 m) 0) A + f (lagW3 mp) * eval f (pderiv (lagW3 m) A) := by
          dsimp only [A_eq]; rw [eval_aeval_eq]
          have harg : (fun v ↦ eval f (Function.update X (lagW3 m) (X (lagW3 mp)) v)) =
              Function.update f (lagW3 m) (f (lagW3 mp)) := by
            funext v; by_cases hv : v = lagW3 m <;> simp [hv]
          rw [harg]
          have h1 := eval_update_of_degreeOf_le_one (hAMA (lagW3 m)) f (f (lagW3 mp))
          linear_combination h1
        have h1 := hnc1 x₁ (pinProfile F x₁ 0 a) (projMid x₁ a) (hmid_agree1 x₁ a)
        have hpp_idem : pinProfile F x₁ 0 (pinProfile F x₁ 0 a) = pinProfile F x₁ 0 a := by
          funext v; unfold pinProfile; cases hu : v10OfVertex v with
          | none => rfl
          | some u => cases u <;> (dsimp only; split_ifs <;> simp)
        rw [hpp_idem, hmid_pin] at h1
        have h2 := hnc2 x₁ (projMid x₁ a) (projTop x₁ a) (hmid_agree2 x₁ a)
        rw [hmid_pin, htop_pin] at h2
        have htop_A0 : eval (Function.update (projTop x₁ a) (lagW3 m) 0) A +
            a (lagW3 mp) * eval (projTop x₁ a) (pderiv (lagW3 m) A) = 0 := by
          have harg : Function.update (projTop x₁ a) (lagW3 m) (a (lagW3 mp)) =
              topProfile (a (fun _ ↦ false)) x₁ (a (lagW2 sRef))
                (Function.update (fun r ↦ a (lagW3 r)) m (a (lagW3 mp))) (a top4V) := by
            funext v; by_cases hv : v = lagW3 m
            · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
            · rw [Function.update_of_ne hv]; unfold projTop topProfile
              split_ifs with h0' h1' h2' h3' <;> try rfl
              have hne' : lagW3Idx v ≠ m := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
              simp [hne']
          have h1' := eval_update_of_degreeOf_le_one (hAMA (lagW3 m)) (projTop x₁ a) (a (lagW3 mp))
          have h2' : eval (Function.update (projTop x₁ a) (lagW3 m) (a (lagW3 mp))) A = 0 := by
            rw [harg]
            have hdegT : A.degreeOf top4V = 0 := by
              apply degreeOf_eq_zero_of_forall_support'; intro d hd
              have hm : d + Finsupp.single top4V 1 ∈ P.support := by
                rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
              have := (monomial_le_degreeOf top4V hm).trans (h.multiAffine top4V)
              simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
            have hzero : Function.update (topProfile (a (fun _ ↦ false)) x₁ (a (lagW2 sRef))
                (Function.update (fun r ↦ a (lagW3 r)) m (a (lagW3 mp))) (a top4V)) top4V 0 =
                topProfile (a (fun _ ↦ false)) x₁ (a (lagW2 sRef))
                  (Function.update (fun r ↦ a (lagW3 r)) m (a (lagW3 mp))) 0 := by
              funext v; by_cases hv : v = top4V
              · subst hv; simp [topProfile, weight_top4V_eq]
              · rw [Function.update_of_ne hv]; unfold topProfile
                split_ifs with h0 h1 h2 h3 <;> try rfl
                exfalso; have := Cube.CountingCompletion.weight_le v
                exact hv ((weight_eq_four_iff v).mp (by omega))
            rw [← eval_update_top4V_zero hdegT, hzero, ← eval_topA]
            exact hsub _ _ _ _ (by simp [hne_m.symm])
          linear_combination h2' - h1'
        rw [hAeq_ev, pinProfile_lagW3]; dsimp only [A] at h1 h2 htop_A0 ⊢
        linear_combination eval (projTop x₁ a) (pderiv (lagW3 m) A) * h1 +
          eval (pinProfile F x₁ 0 a) (pderiv (lagW3 m) A) * h2 +
          eval (projMid x₁ a) (pderiv (lagW3 m) A) * eval (pinProfile F x₁ 0 a) (pderiv (lagW3 m) A) * htop_A0
      have hAeq0 : aeval subPin4 A_eq = 0 :=
        (mul_eq_zero.mp hprodA0).resolve_left (mul_ne_zero hβ_mid_ne hβ_top_ne)
      -- From `A_eq = 0` and `ZOf P p m` (`solveWronskian P (lagW3 m) = 0`), deduce `B_eq = 0` on `pin(F)`!
      set B := topFreeB P
      set B_eq := aeval (Function.update X (lagW3 m) (X (lagW3 mp) : MvPolynomial (Vertex 4) K)) B
      have hprodB0 : aeval subPin4 (pderiv (lagW3 m) A) * aeval subPin4 B_eq = 0 := by
        apply mv_eq_zero_of_eval_eq_zero; intro g
        set a := g ∘ Sum.inl; set x₁ := g (.inr 0)
        have hg_eq : g = Sum.elim a (fun _ : Fin 1 ↦ x₁) := by
          funext x; rcases x with v | i
          · rfl
          · fin_cases i; rfl
        rw [hg_eq, map_mul, hsub4_ev, hsub4_ev]
        set f := pinProfile F x₁ 0 a
        have hOm := hZ x₁ 0 (Function.update a (lagW3 m) (a (lagW3 mp)))
        rw [pinProfile_update_lagW3] at hOm
        have hAf : eval (Function.update f (lagW3 m) (f (lagW3 mp))) A = 0 := by
          have h0 := congrArg (eval g) hAeq0
          rw [map_zero, hg_eq, hsub4_ev] at h0
          dsimp only [A_eq] at h0; rw [eval_aeval_eq] at h0
          have harg : (fun v ↦ eval f (Function.update X (lagW3 m) (X (lagW3 mp)) v)) =
              Function.update f (lagW3 m) (f (lagW3 mp)) := by
            funext v; by_cases hv : v = lagW3 m <;> simp [hv]
          rwa [harg] at h0
        have hBf : eval f B_eq = eval (Function.update f (lagW3 m) (f (lagW3 mp))) B := by
          dsimp only [B_eq]; rw [eval_aeval_eq]
          congr 2; funext v; by_cases hv : v = lagW3 m <;> simp [hv]
        have hdA_eq : eval (Function.update f (lagW3 m) (f (lagW3 mp))) (pderiv (lagW3 m) A) =
            eval f (pderiv (lagW3 m) A) := by
          rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
        dsimp only [solveWronskian] at hOm; simp only [map_sub, map_mul] at hOm
        have hfmp : f (lagW3 mp) = a (lagW3 mp) := pinProfile_lagW3 F x₁ 0 a mp
        rw [← hfmp, hAf, hdA_eq, mul_zero, sub_zero] at hOm
        rw [hBf]; linear_combination hOm
      have hBeq0 : aeval subPin4 B_eq = 0 := (mul_eq_zero.mp hprodB0).resolve_left hβ_pin_ne
      -- Combine `A_eq = 0` and `B_eq = 0` into `ExactYOf P p m mp`!
      intro x₁ x₂ a hm_eq
      have hpin_eq : pinProfile F x₁ x₂ a = pinProfile F x₁ 0 a := by
        funext v; unfold pinProfile; cases hu : v10OfVertex v with
        | none => rfl
        | some u =>
          cases u with
          | inl _ => rfl
          | inr s =>
            dsimp only
            have hnot : (.inr s : V10) ∉ F := fun hm ↦ by have := hno_w2F _ hm; simp at this
            simp [hnot]
      rw [hpin_eq]
      set f := pinProfile F x₁ 0 a
      have hf_self : Function.update f (lagW3 m) (f (lagW3 mp)) = f := by
        have : f (lagW3 mp) = f (lagW3 m) := by simp [f, pinProfile_lagW3, hm_eq]
        rw [this]; exact Function.update_eq_self _ _
      have hAf : eval f A = 0 := by
        have h0 := congrArg (eval (Sum.elim a (fun _ : Fin 1 ↦ x₁))) hAeq0
        rw [map_zero, hsub4_ev] at h0; dsimp only [A_eq] at h0; rw [eval_aeval_eq] at h0
        have harg : (fun v ↦ eval f (Function.update X (lagW3 m) (X (lagW3 mp)) v)) = f := by
          conv_rhs => rw [← hf_self]
          funext v; by_cases hv : v = lagW3 m <;> simp [hv]
        rwa [harg] at h0
      have hBf : eval f B = 0 := by
        have h0 := congrArg (eval (Sum.elim a (fun _ : Fin 1 ↦ x₁))) hBeq0
        rw [map_zero, hsub4_ev] at h0; dsimp only [B_eq] at h0; rw [eval_aeval_eq] at h0
        have harg : (fun v ↦ eval f (Function.update X (lagW3 m) (X (lagW3 mp)) v)) = f := by
          conv_rhs => rw [← hf_self]
          funext v; by_cases hv : v = lagW3 m <;> simp [hv]
        rwa [harg] at h0
      have hexp := eval_update_of_degreeOf_le_one (h.multiAffine top4V) f (f top4V)
      rw [Function.update_eq_self, ← eval_topFreeB] at hexp
      dsimp only [A, B] at hAf hBf; rw [hAf, hBf] at hexp; linear_combination hexp

end BlowupClauses

section MasterPinExclusions

/-! ## Section 5: Universal `Z0_nonempty` (`|U4| = 4 → 3 → 2`) & All 11 Master Pin-Combinatorics Exclusions -/

variable {K : Type*} [Field K]

/-- Generalized `blowS0` exclusion for an ARBITRARY pin set `F : Finset V10`! -/
theorem blowS0_false_of_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (F : Finset V10) (m : Fin 4) (k₀ : Fin 5)
    (hZ : OmegaZeroOnPin P F m)
    (hβ : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
    (hq_valid : (∃ mp : Fin 4, TopAPartner P (slotOfFace (k₀.succAbove m) k₀) mp) ∨
      ((∀ x₀ x₁ x₂ : K, pderiv (slotOfFace (k₀.succAbove m) k₀) (topA P x₀ x₁ x₂) = 0) ∧
       (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)))
    (hno_d1 : ∀ r : Fin 5, r ≠ k₀ → r ≠ k₀.succAbove m → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r k₀))
    (hno_d2 : ∀ r : Fin 5, r ≠ k₀ → r ≠ k₀.succAbove m → ¬ OmegaZeroOnPin P (faceF F k₀ r) (slotOfFace r (k₀.succAbove m)))
    (hno_upper : ¬ OmegaZeroOnPin P (upperF F k₀ (k₀.succAbove m)) (slotOfFace (k₀.succAbove m) k₀)) : False := by
  set s₀ := k₀.succAbove m
  have hks : k₀ ≠ s₀ := (Fin.succAbove_ne k₀ m).symm
  have hex_u : ∃ (x₁' x₂' : K) (a4 : Vertex 4 → K),
      eval (pinProfile (upperF F k₀ s₀) x₁' x₂' a4) (solveWronskian P (lagW3 (slotOfFace s₀ k₀))) ≠ 0 := by
    by_contra hall; push Not at hall; exact hno_upper hall
  obtain ⟨x₁', x₂', a4, ha4⟩ := hex_u
  set z₀ : Fin 4 → K := fun j ↦ a4 (lagW3 j)
  let W := solveWronskian P (lagW3 (slotOfFace s₀ k₀))
  let W_mv : MvPolynomial (Cube.InitialVertex 4) K :=
    aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v < 3 then X (upperInit5 s₀ v hv)
      else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
      else 0) W
  have hW_ne : aeval (subPin5 (K := K) k₀ F) W_mv ≠ 0 := by
    let a0 : Cube.InitialData 4 K := fun w ↦ if w.1 s₀ = true then a4 (Fin.removeNth s₀ w.1) else 0
    intro h0; have hev := congrArg (eval (Sum.elim a0 ![a4 (fun _ ↦ false), x₁'])) h0
    rw [map_zero, eval_aeval_subPin5] at hev
    have harg : (fun v ↦ if hv : Cube.weight v < 3 then pin5 k₀ F (a4 (fun _ ↦ false)) x₁' a0 (upperInit5 s₀ v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) =
        Function.update (pinProfile (upperF F k₀ s₀) x₁' x₂' a4) top4V 0 := by
      funext v; by_cases hv : Cube.weight v < 3
      · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv; omega
        rw [dite_eq_left hv, Function.update_of_ne hneT]; unfold pin5 pinProfile
        cases hu' : v10OfVertex v with
        | none =>
          by_cases hex : ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 s₀ v hv
          · rw [ite_eq_left hex]
            obtain ⟨u, _, hEq⟩ := hex
            have hwt := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
            rw [weight_embedV10On5] at hwt
            have hwt2 : Cube.weight (upperInit5 s₀ v hv).1 = Cube.weight v + 1 := weight_insertNth_true_eq' s₀ v
            rw [hwt2] at hwt; cases u with
            | inl _ =>
              dsimp only at hwt
              have hw0 : Cube.weight v = 0 := by omega
              rw [ite_eq_left (by omega), eq_bot4V_of_weight_zero v hw0]
            | inr _ => dsimp only at hwt; simp [v10OfVertex, show Cube.weight v = 1 by omega] at hu'
          · rw [ite_eq_right hex]; simp [a0, upperInit5]
        | some u' =>
          have hvv := v10Vertex_of_v10OfVertex hu'
          cases u' with
          | inl j =>
            dsimp only
            have hiff : (∃ u ∈ F, embedV10On5 k₀ u = upperInit5 s₀ v hv) ↔ (.inl j : V10) ∈ upperF F k₀ s₀ := by
              simp only [upperF, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_inl, true_and]
              constructor
              · rintro ⟨u, hu, hEq⟩; exact ⟨u, hu, by rw [congrArg Subtype.val hEq, hvv]; rfl⟩
              · rintro ⟨u, hu, hEq⟩; exact ⟨u, hu, Subtype.ext (by rw [hEq, hvv]; rfl)⟩
            by_cases hm : (.inl j : V10) ∈ upperF F k₀ s₀
            · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
              have hwt2 : Cube.weight (upperInit5 s₀ v hv).1 = 2 := by
                rw [upperInit5, weight_insertNth_true_eq', ← hvv, weight_v10Vertex]
              simp [hwt2]
            · rw [ite_eq_right (fun h1 ↦ hm (hiff.mp h1)), ite_eq_right hm]; simp [a0, upperInit5]
          | inr s =>
            dsimp only
            have hno : ¬ ∃ u ∈ F, embedV10On5 k₀ u = upperInit5 s₀ v hv := by
              rintro ⟨u, _, hEq⟩
              have hwt := congrArg (fun x : Cube.InitialVertex 4 ↦ Cube.weight x.1) hEq
              rw [weight_embedV10On5] at hwt
              have hwt2 : Cube.weight (upperInit5 s₀ v hv).1 = 3 := by
                rw [upperInit5, weight_insertNth_true_eq', ← hvv, weight_v10Vertex]
              rw [hwt2] at hwt; cases u <;> simp at hwt
            have hnot_u : (.inr s : V10) ∉ upperF F k₀ s₀ := by simp [upperF]
            rw [ite_eq_right hno, ite_eq_right hnot_u]; simp [a0, upperInit5]
      · by_cases hv3 : Cube.weight v = 3
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
          rw [dite_eq_right hv, ite_eq_left hv3, Function.update_of_ne hneT]
          have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
          conv_rhs => rw [hv_eq]; rw [pinProfile_lagW3]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v = 4 := by omega
          have hT : v = top4V := (weight_eq_four_iff v).mp h4
          subst hT; simp [hv, hv3]
    dsimp only [W_mv] at hev; rw [eval_aeval_eq] at hev
    have hfun : (fun v ↦ eval (pin5 k₀ F (a4 (fun _ ↦ false)) x₁' a0) (if hv : Cube.weight v < 3 then X (upperInit5 s₀ v hv)
        else if Cube.weight v = 3 then C (z₀ (lagW3Idx v)) else 0)) =
        Function.update (pinProfile (upperF F k₀ s₀) x₁' x₂' a4) top4V 0 := by
      rw [← harg]; funext v; split_ifs <;> simp
    rw [hfun] at hev
    rw [eval_update_top4V_zero (degreeOf_solveWronskian_top4V' h.multiAffine (lagW3 (slotOfFace s₀ k₀)))] at hev; exact ha4 hev
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (subPin5_βA5_ne_zero P k₀ m F hβ h.multiAffine) hW_ne)
  set a := g ∘ Sum.inl; set x₁ := g (.inr 0); set x₂ := g (.inr 1)
  have hg_eq : g = Sum.elim a ![x₁, x₂] := by
    funext x; rcases x with w | j
    · rfl
    · fin_cases j <;> rfl
  rw [hg_eq, map_mul, eval_aeval_subPin5, eval_aeval_subPin5] at hg
  have hU_s0 : ∃ (x₁ x₂ : K) (a₀ : Cube.InitialData 4 K) (z₀ : Fin 4 → K),
      eval (pin5 k₀ F x₁ x₂ a₀) (βA5 P k₀ m) ≠ 0 ∧
      eval (fun v ↦ if hv : Cube.weight v < 3 then aStar5 P k₀ m (pin5 k₀ F x₁ x₂ a₀) (upperInit5 s₀ v hv)
        else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) W ≠ 0 := by
    refine ⟨x₁, x₂, a, z₀, left_ne_zero_of_mul hg, ?_⟩
    have hW_r := right_ne_zero_of_mul hg
    dsimp only [W_mv] at hW_r; rw [eval_aeval_eq] at hW_r
    convert hW_r using 1; apply eval_congr_fun; intro v; split_ifs with hv hv3
    · simp only [eval_X]; unfold aStar5
      have hne : upperInit5 s₀ v hv ≠ wEdge5 k₀ s₀ hks := fun hEq ↦ by
        have hc := congrArg (fun x : Cube.InitialVertex 4 ↦ x.1 s₀) hEq
        simp [upperInit5, wEdge5] at hc
      rw [Function.update_of_ne hne]
    · simp
    · simp
  exact pin_blow_master h F k₀ m hks.symm hZ hβ
    (clearStar_lowerA4_s0_ne_zero h.multiAffine F k₀ m hβ hq_valid)
    (clearStar_upperW_k0_s0_ne_zero h F k₀ m hβ hno_d1)
    (clearStar_upperW_i_ne_zero h.multiAffine F k₀ m hks.symm hβ
      (fun r hrk hrs ↦ clearStar_lowerOmega_ne_zero_of_ne_s0 h.multiAffine F k₀ m hrk hrs hβ (hno_d2 r hrk hrs))
      hU_s0)

private lemma card_U4_faceF_lt_of_mem_U5 {F : Finset V10} {k₀ r : Fin 5}
    (hr : r ∈ U5OfPin F k₀) : (U4OfPin (faceF F k₀ r)).card < (U4OfPin F).card := by
  obtain ⟨x, hx, hkx⟩ := Finset.mem_image.mp hr
  have hsub : U4OfPin (faceF F k₀ r) ⊆ ((U4OfPin F).erase x).image (fun y ↦ slotOfFace r (k₀.succAbove y)) := by
    intro j hj
    obtain ⟨u', hu', hju'⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨u, huF, hEq⟩ := (Finset.mem_filter.mp hu').2
    have htrue : (embedV10On5 k₀ u).1 (r.succAbove j) = true := by
      rw [← hEq]; cases u' with
      | inl j' =>
        have hjj : j = j' := by simpa [U4OfV10] using hju'
        subst hjj; exact embedV10On5_inl_apply_succAbove r j
      | inr s' => simpa [embedV10On5] using v10Vertex_inr_apply_of_mem_U4 s' j hju'
    have hmem : ∃ y ∈ U4OfV10 u, k₀.succAbove y = r.succAbove j := by
      cases u with
      | inl a => exact ⟨a, by simp [U4OfV10], succAbove_eq_of_embed_inl_true k₀ r a j htrue⟩
      | inr s => exact exists_mem_U4_of_embed_inr_true k₀ r s j htrue
    obtain ⟨y, hyu, hky⟩ := hmem
    have hyx : y ≠ x := fun hEqy ↦ by
      rw [hEqy, hkx] at hky; exact Fin.succAbove_ne r j hky.symm
    refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_biUnion.mpr ⟨u, huF, hyu⟩⟩, ?_⟩
    rw [hky]; exact slotOfFace_succAbove' r j
  calc (U4OfPin (faceF F k₀ r)).card
      ≤ (((U4OfPin F).erase x).image (fun y ↦ slotOfFace r (k₀.succAbove y))).card := Finset.card_le_card hsub
    _ ≤ ((U4OfPin F).erase x).card := Finset.card_image_le
    _ < (U4OfPin F).card := Finset.card_erase_lt_of_mem hx

private lemma card_U4_upperF_lt_of_mem_U4 {F : Finset V10} {k₀ : Fin 5} {m : Fin 4}
    (hm : m ∈ U4OfPin F) : (U4OfPin (upperF F k₀ (k₀.succAbove m))).card < (U4OfPin F).card := by
  set s₀ := k₀.succAbove m
  have hsub : U4OfPin (upperF F k₀ s₀) ⊆ ((U4OfPin F).erase m).image (fun y ↦ slotOfFace s₀ (k₀.succAbove y)) := by
    intro j hj
    obtain ⟨u', hu', hju'⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hl', u, huF, hEq⟩ := (Finset.mem_filter.mp hu').2
    rcases u' with j' | _
    · have hjj : j = j' := by simpa [U4OfV10] using hju'
      subst hjj
      have htrue : (embedV10On5 k₀ u).1 (s₀.succAbove j) = true := by
        rw [hEq]; exact insertNth_true_v10_inl_apply s₀ j
      have hmem : ∃ y ∈ U4OfV10 u, k₀.succAbove y = s₀.succAbove j := by
        cases u with
        | inl a => exact ⟨a, by simp [U4OfV10], succAbove_eq_of_embed_inl_true k₀ s₀ a j htrue⟩
        | inr s => exact exists_mem_U4_of_embed_inr_true k₀ s₀ s j htrue
      obtain ⟨y, hyu, hky⟩ := hmem
      have hym : y ≠ m := fun hEqy ↦ by
        rw [hEqy] at hky; exact Fin.succAbove_ne s₀ j hky.symm
      refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hym, Finset.mem_biUnion.mpr ⟨u, huF, hyu⟩⟩, ?_⟩
      rw [hky]; exact slotOfFace_succAbove' s₀ j
    · simp at hl'
  calc (U4OfPin (upperF F k₀ s₀)).card
      ≤ (((U4OfPin F).erase m).image (fun y ↦ slotOfFace s₀ (k₀.succAbove y))).card := Finset.card_le_card hsub
    _ ≤ ((U4OfPin F).erase m).card := Finset.card_image_le
    _ < (U4OfPin F).card := Finset.card_erase_lt_of_mem hm

private lemma upperF_eq_empty_of_not_mem_U4 {F : Finset V10} {k₀ : Fin 5} {m : Fin 4}
    (hm : m ∉ U4OfPin F) : upperF F k₀ (k₀.succAbove m) = ∅ := by
  ext u'; simp only [upperF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨_, u, huF, hEq⟩
  have htrue : (embedV10On5 k₀ u).1 (k₀.succAbove m) = true := by
    rw [hEq, Fin.insertNth_apply_same]
  have hmem : m ∈ U4OfV10 u := by
    cases u with
    | inl a =>
      have : a = m := eq_of_embedV10On5_inl_apply_succAbove k₀ a m htrue
      simp [U4OfV10, this]
    | inr s =>
      obtain ⟨x, hxu, hkx⟩ := exists_mem_U4_of_embed_inr_true k₀ k₀ s m (by
        have h1 : (embedV10On5 k₀ (.inr s)).1 (k₀.succAbove m) = true := htrue
        exact h1)
      have hxm : x = m := k₀.succAbove_right_injective hkx
      rwa [← hxm]
  exact hm (Finset.mem_biUnion.mpr ⟨u, huF, hmem⟩)

/-- **Universal `Z0_nonempty` (`exists_pair21_of_omegaZeroOnPin_univ`)**:
Drops `OmegaZeroOnPin P Finset.univ m₀` down from `|U4| = 4` → `3` → `2` to produce an explicit
`p : Fin 21` and active `m : Fin 4` with `ZOf P p m`! -/
theorem exists_pair21_of_omegaZeroOnPin_univ [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (active : Fin 4 → Bool) (partner : Fin 4 → Fin 4 → Bool)
    (hact_part : ∀ m : Fin 4, active m = true → ∃ mp : Fin 4, active mp = true ∧ partner m mp = true)
    (hpart_sound : ∀ m₁ m₂ : Fin 4, partner m₁ m₂ = true → TopAPartner P m₁ m₂)
    (hzero_sound : ∀ m : Fin 4, active m = false →
      (∀ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) = 0) ∧ (∀ F : Finset V10, ¬ OmegaZeroOnPin P F m))
    (hsub3 : ∀ (m mp d : Fin 4), active m = true → active mp = true → partner m mp = true →
      d ≠ m → partner m d = false →
      ∃ (k₀ : Fin 5) (m_use : Fin 4), (m_use = m ∨ m_use = mp) ∧
        (active (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = false ∨
         partner (slotOfFace (k₀.succAbove d) k₀) (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = true))
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hU : ∃ m₀ : Fin 4, active m₀ = true ∧ OmegaZeroOnPin P Finset.univ m₀) :
    ∃ (p : Fin 21) (m : Fin 4), active m = true ∧ ZOf P p m := by
  classical
  have hall_valid : ∀ q : Fin 4,
      (∃ mp : Fin 4, TopAPartner P q mp) ∨
      ((∀ x₀ x₁ x₂ : K, pderiv q (topA P x₀ x₁ x₂) = 0) ∧ (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)) := by
    intro q
    cases hq : active q
    · exact Or.inr ⟨(hzero_sound q hq).1, htopA_ne⟩
    · obtain ⟨mp, _, hpm⟩ := hact_part q hq; exact Or.inl ⟨mp, hpart_sound q mp hpm⟩
  have hβ_of_act (m : Fin 4) (hm : active m = true) : ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0 := by
    obtain ⟨mp, _, hpm⟩ := hact_part m hm; exact topAPartner_pderiv_ne_zero (hpart_sound m mp hpm)
  -- Take minimal `c` such that `∃ F m, PinValid F ∧ active m = true ∧ OmegaZeroOnPin P F m ∧ (U4OfPin F).card = c`:
  have hex_c : ∃ c : ℕ, ∃ (F : Finset V10) (m : Fin 4),
      PinValid F ∧ active m = true ∧ OmegaZeroOnPin P F m ∧ (U4OfPin F).card = c := by
    obtain ⟨m₀, hm₀, hZ₀⟩ := hU
    exact ⟨(U4OfPin Finset.univ).card, Finset.univ, m₀, pinValid_univ, hm₀, hZ₀, rfl⟩
  set c := Nat.find hex_c
  have hc_min : ∀ c' < c, ∀ (F : Finset V10) (m : Fin 4),
      PinValid F → active m = true → (U4OfPin F).card = c' → ¬ OmegaZeroOnPin P F m :=
    fun c' hlt F m hval hm hcard hOm ↦ Nat.find_min hex_c hlt ⟨F, m, hval, hm, hOm, hcard⟩
  have hno_lt (F' : Finset V10) (q : Fin 4) (hlt : (U4OfPin F').card < c) : ¬ OmegaZeroOnPin P F' q := by
    cases hq : active q
    · exact (hzero_sound q hq).2 F'
    · intro hOm
      have hst := omegaZeroOnPin_stripSingletons hOm
      have hsub : U4OfPin (stripSingletons F') ⊆ U4OfPin F' :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (stripSingletons_subset F')
      exact hc_min _ ((Finset.card_le_card hsub).trans_lt hlt) _ q (pinValid_stripSingletons F') hq rfl hst
  obtain ⟨F, m, hval, hm, hZ, hcard⟩ := Nat.find_spec hex_c
  change (U4OfPin F).card = c at hcard
  have hle4 : c ≤ 4 := by
    rw [← hcard]; exact (Finset.card_le_univ _).trans (by decide)
  -- `c = 0` or `c = 1` impossible; `c = 2` gives `pair21`; `c = 4` dies; `c = 3` dies!
  have hge2 : 2 ≤ c := by
    by_contra hlt
    have hF_empty : F = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      cases u with
      | inl a =>
        have hpos : 0 < (F.filter fun x ↦ x.isLeft).card := Finset.card_pos.mpr ⟨.inl a, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
        have h2 : 2 ≤ (F.filter fun x ↦ x.isLeft).card := by have := hval.1; omega
        obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.filter fun x ↦ x.isLeft).card)
        rcases u₁ with a₁ | _
        · rcases u₂ with a₂ | _
          · have hsub : ({a₁, a₂} : Finset (Fin 4)) ⊆ U4OfPin F := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hxa | hxa
              · rw [hxa]; exact Finset.mem_biUnion.mpr ⟨.inl a₁, (Finset.mem_filter.mp hu₁).1, by simp [U4OfV10]⟩
              · rw [hxa]; exact Finset.mem_biUnion.mpr ⟨.inl a₂, (Finset.mem_filter.mp hu₂).1, by simp [U4OfV10]⟩
            have hc2 : ({a₁, a₂} : Finset (Fin 4)).card = 2 :=
              Finset.card_pair (fun hEq ↦ h12 (by rw [hEq]))
            have := Finset.card_le_card hsub; omega
          · simp at hu₂
        · simp at hu₁
      | inr s =>
        have hsub : U4OfV10 (.inr s) ⊆ U4OfPin F := fun x hx ↦ Finset.mem_biUnion.mpr ⟨.inr s, hu, hx⟩
        have hc2 : (U4OfV10 (.inr s)).card = 2 := card_U4OfV10_inr s
        have := Finset.card_le_card hsub; omega
    rw [hF_empty] at hZ
    exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine m hZ
  by_cases hc2 : c = 2
  · have hne : F.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hcard
      simp [U4OfPin] at hcard; omega
    obtain ⟨p, hp⟩ := exists_pair21_of_subset_U4_card_two hval hne (by omega)
    exact ⟨p, m, hm, by unfold ZOf; rwa [hp]⟩
  · exfalso
    by_cases hc4 : c = 4
    · -- `c = 4`: `U4OfPin F = Finset.univ`! Apply `blowS0_false_of_F` at `k₀ = 0`!
      have huniv : U4OfPin F = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcard, hc4]; decide)
      refine blowS0_false_of_F h F m 0 hZ (hβ_of_act m hm) (hall_valid _) ?_ ?_ ?_
      · intro r hr0 hrs
        have hmem : r ∈ U5OfPin F 0 := by
          unfold U5OfPin; rw [huniv]; exact Finset.mem_image.mpr ⟨slotOfFace 0 r, Finset.mem_univ _, succAbove_slotOfFace' hr0⟩
        exact hno_lt _ _ ((card_U4_faceF_lt_of_mem_U5 hmem).trans_eq hcard)
      · intro r hr0 hrs
        have hmem : r ∈ U5OfPin F 0 := by
          unfold U5OfPin; rw [huniv]; exact Finset.mem_image.mpr ⟨slotOfFace 0 r, Finset.mem_univ _, succAbove_slotOfFace' hr0⟩
        exact hno_lt _ _ ((card_U4_faceF_lt_of_mem_U5 hmem).trans_eq hcard)
      · exact hno_lt _ _ ((card_U4_upperF_lt_of_mem_U4 (by rw [huniv]; exact Finset.mem_univ m)).trans_eq hcard)
    · -- `c = 3`!
      have hc3 : c = 3 := by omega
      -- Subcase 1: `m' ∉ U4OfPin F'` is ALWAYS impossible for `|U4OfPin F'| = 3`!
      have hno_miss : ∀ (F' : Finset V10) (m' : Fin 4), PinValid F' → active m' = true →
          (U4OfPin F').card = 3 → m' ∉ U4OfPin F' → ¬ OmegaZeroOnPin P F' m' := by
        intro F' m' hval' hm' hcard' hnotm' hZ'
        have hU4_eq : U4OfPin F' = Finset.univ.erase m' := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnotm' (hEq ▸ hx), Finset.mem_univ x⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ m'), hcard']; decide
        refine blowS0_false_of_F h F' m' 0 hZ' (hβ_of_act m' hm') (hall_valid _) ?_ ?_ ?_
        · intro r hr0 hrs
          have hmem : r ∈ U5OfPin F' 0 := by
            unfold U5OfPin; rw [hU4_eq]
            refine Finset.mem_image.mpr ⟨slotOfFace 0 r, Finset.mem_erase.mpr ⟨fun hEq ↦ hrs (by
              have := congrArg ((0 : Fin 5).succAbove) hEq; rwa [succAbove_slotOfFace' hr0] at this), Finset.mem_univ _⟩,
              succAbove_slotOfFace' hr0⟩
          exact hno_lt _ _ ((card_U4_faceF_lt_of_mem_U5 hmem).trans_eq (hcard'.trans hc3.symm))
        · intro r hr0 hrs
          have hmem : r ∈ U5OfPin F' 0 := by
            unfold U5OfPin; rw [hU4_eq]
            refine Finset.mem_image.mpr ⟨slotOfFace 0 r, Finset.mem_erase.mpr ⟨fun hEq ↦ hrs (by
              have := congrArg ((0 : Fin 5).succAbove) hEq; rwa [succAbove_slotOfFace' hr0] at this), Finset.mem_univ _⟩,
              succAbove_slotOfFace' hr0⟩
          exact hno_lt _ _ ((card_U4_faceF_lt_of_mem_U5 hmem).trans_eq (hcard'.trans hc3.symm))
        · rw [upperF_eq_empty_of_not_mem_U4 hnotm']
          exact not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine _
      -- Extract the unique missing vertex `d ∉ U4OfPin F`:
      have hex_d : ∃ d : Fin 4, d ∉ U4OfPin F := by
        by_contra hall; push Not at hall
        have : U4OfPin F = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this] at hcard; have : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        omega
      obtain ⟨d, hd_not⟩ := hex_d
      have hU4_F : U4OfPin F = Finset.univ.erase d := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact Finset.mem_erase.mpr ⟨fun hEq ↦ hd_not (hEq ▸ hx), Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ d), hcard, hc3]; decide
      by_cases hdm : d = m
      · exact hno_miss F m hval hm (hcard.trans hc3) (hdm ▸ hd_not) hZ
      · by_cases hpmd : partner m d = true
        · have hZd : OmegaZeroOnPin P F d := omegaZeroOnPin_partner_closure h.multiAffine (hpart_sound m d hpmd) hZ
          cases had : active d
          · exact (hzero_sound d had).2 F hZd
          · exact hno_miss F d hval had (hcard.trans hc3) hd_not hZd
        · -- Subcase 3: `d ≠ m ∧ partner m d = false`!
          have hpmd_f : partner m d = false := Bool.eq_false_iff.mpr hpmd
          obtain ⟨mp, hmp_act, hpm_mp⟩ := hact_part m hm
          obtain ⟨k₀, m_use, hm_or, hcond⟩ := hsub3 m mp d hm hmp_act hpm_mp hdm hpmd_f
          have hm_use_act : active m_use = true := by rcases hm_or with rfl | rfl <;> assumption
          have hZ_use : OmegaZeroOnPin P F m_use := by
            rcases hm_or with hme | hme
            · rw [hme]; exact hZ
            · rw [hme]; exact omegaZeroOnPin_partner_closure h.multiAffine (hpart_sound m mp hpm_mp) hZ
          have hmu_in : m_use ∈ U4OfPin F := by
            rw [hU4_F]; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            rcases hm_or with rfl | rfl
            · exact Ne.symm hdm
            · intro hEq; subst hEq; exact hpmd hpm_mp
          set r_d := k₀.succAbove d
          have hrd_notU5 : r_d ∉ U5OfPin F k₀ := by
            intro hmem; obtain ⟨x, hx, hkx⟩ := Finset.mem_image.mp hmem
            have hxd : x = d := k₀.succAbove_right_injective hkx
            exact hd_not (hxd ▸ hx)
          have hF'_val : PinValid (faceF F k₀ r_d) := pinValid_faceF_of_not_mem_U5 hval hrd_notU5
          have hF'_card : (U4OfPin (faceF F k₀ r_d)).card = 3 := by
            rw [card_U4OfPin_faceF_of_not_mem_U5 hrd_notU5, hcard, hc3]
          have hd_new_not : slotOfFace r_d k₀ ∉ U4OfPin (faceF F k₀ r_d) := by
            rw [U4OfPin_faceF_of_not_mem_U5 hrd_notU5]
            intro hmem; obtain ⟨v5, hv5, hEq⟩ := Finset.mem_image.mp hmem
            have hv_ne : v5 ≠ r_d := fun h0 ↦ hrd_notU5 (h0 ▸ hv5)
            have hk_ne : k₀ ≠ r_d := (Fin.succAbove_ne k₀ d).symm
            have hv_eq : v5 = k₀ := by
              have := congrArg (r_d.succAbove) hEq
              rwa [succAbove_slotOfFace' hv_ne, succAbove_slotOfFace' hk_ne] at this
            obtain ⟨x, _, hkx⟩ := Finset.mem_image.mp (hv_eq ▸ hv5)
            exact Fin.succAbove_ne k₀ x hkx
          refine blowS0_false_of_F h F m_use k₀ hZ_use (hβ_of_act m_use hm_use_act) (hall_valid _) ?_ ?_ ?_
          · intro r hrk hrs
            by_cases hrr : r = r_d
            · subst hrr
              cases ha_dn : active (slotOfFace r_d k₀)
              · exact (hzero_sound _ ha_dn).2 _
              · exact hno_miss (faceF F k₀ r_d) (slotOfFace r_d k₀) hF'_val ha_dn hF'_card hd_new_not
            · have hmem : r ∈ U5OfPin F k₀ := by
                unfold U5OfPin; rw [hU4_F]
                refine Finset.mem_image.mpr ⟨slotOfFace k₀ r, Finset.mem_erase.mpr ⟨fun hEq ↦ hrr (by
                  have := congrArg (k₀.succAbove) hEq; rwa [succAbove_slotOfFace' hrk] at this), Finset.mem_univ _⟩,
                  succAbove_slotOfFace' hrk⟩
              exact hno_lt _ _ ((card_U4_faceF_lt_of_mem_U5 hmem).trans_eq hcard)
          · intro r hrk hrs
            by_cases hrr : r = r_d
            · subst hrr
              rcases hcond with hzero_q | hpart_q
              · exact (hzero_sound _ hzero_q).2 _
              · intro hOm
                have hOm_dn : OmegaZeroOnPin P (faceF F k₀ r_d) (slotOfFace r_d k₀) :=
                  omegaZeroOnPin_partner_closure h.multiAffine (topAPartner_symm (hpart_sound _ _ hpart_q)) hOm
                cases ha_dn : active (slotOfFace r_d k₀)
                · exact (hzero_sound _ ha_dn).2 _ hOm_dn
                · exact hno_miss (faceF F k₀ r_d) (slotOfFace r_d k₀) hF'_val ha_dn hF'_card hd_new_not hOm_dn
            · have hmem : r ∈ U5OfPin F k₀ := by
                unfold U5OfPin; rw [hU4_F]
                refine Finset.mem_image.mpr ⟨slotOfFace k₀ r, Finset.mem_erase.mpr ⟨fun hEq ↦ hrr (by
                  have := congrArg (k₀.succAbove) hEq; rwa [succAbove_slotOfFace' hrk] at this), Finset.mem_univ _⟩,
                  succAbove_slotOfFace' hrk⟩
              exact hno_lt _ _ ((card_U4_faceF_lt_of_mem_U5 hmem).trans_eq hcard)
          · exact hno_lt _ _ ((card_U4_upperF_lt_of_mem_U4 hmu_in).trans_eq hcard)

/-- Generic builder of `AuditBHyp cfg (ZOf P) (ExactYOf P)` for ANY of our 11 `extSlot = none` configs! -/
lemma auditBHyp_of_config [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (cfg : Config)
    (hext : cfg.extSlot = none)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hne0 : ∃ p : Fin 21, ZOf P p cfg.nonemptySlot)
    (hzero : ∀ m : Fin 4, cfg.zeroSlot m = true →
      (∀ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) = 0) ∧ (∀ F : Finset V10, ¬ OmegaZeroOnPin P F m))
    (hpart : ∀ m₁ m₂ : Fin 4, cfg.partner m₁ m₂ = true → TopAPartner P m₁ m₂)
    (hact_part : ∀ m : Fin 4, cfg.activeSlot m = true → ∃ mp : Fin 4, cfg.partner m mp = true)
    (hact_or_zero : ∀ m : Fin 4, cfg.activeSlot m = true ∨ cfg.zeroSlot m = true)
    (hw2l : ∀ m mp : Fin 4, cfg.w2lPartner m = some mp →
      TopAPartner P m mp ∧ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y m = y mp → eval y (topA P x₀ x₁ x₂) = 0)
    (hex_part : ∀ (p : Fin 21) (m mp : Fin 4), ExactYOf P p m mp → TopAPartner P m mp) :
    AuditBHyp cfg (ZOf P) (ExactYOf P) := by
  have hall_valid : ∀ q : Fin 4,
      (∃ mp : Fin 4, TopAPartner P q mp) ∨
      ((∀ x₀ x₁ x₂ : K, pderiv q (topA P x₀ x₁ x₂) = 0) ∧ (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)) := by
    intro q
    rcases hact_or_zero q with ha | hz
    · obtain ⟨mp, hpm⟩ := hact_part q ha; exact Or.inl ⟨mp, hpart q mp hpm⟩
    · exact Or.inr ⟨(hzero q hz).1, htopA_ne⟩
  exact
    { nonempty0 := hne0
      zero_slot := fun p m hz ↦ (hzero m hz).2 (pair21Set p)
      partner_close := fun p m₁ m₂ hp h1 ↦ omegaZeroOnPin_partner_closure h.multiAffine (hpart m₁ m₂ hp) h1
      no3 := fun m a ↦ no3_of_allDegCandidate h m a
      blow_s0 := fun p m k₀ ha ↦ by
        obtain ⟨mp, hpm⟩ := hact_part m ha
        exact blowS0_clauseSat h p m k₀ (topAPartner_pderiv_ne_zero (hpart m mp hpm)) (hall_valid _)
      blow_s0_ext := fun _ _ _ he _ ↦ by rw [hext] at he; cases he
      blow_p := fun p m k₀ mp _ hp ↦ blowP_clauseSat h p m mp k₀ (hpart m mp hp) (hall_valid _)
      vand_rule := fun m d ↦ vandermonde_transfer_all h.irreducible h.fullSupport h.multiAffine (Or.inl htopA_ne) m d
      w2l_split := fun p m mp hp6 hwp hZ ↦
        w2l_split_of_sub_dvd h hp6 (hw2l m mp hwp).1 (hw2l m mp hwp).2 hall_valid hZ
      ex_blow_w2 := fun p m mp k₀ i hEx hp6 hik his himp ↦
        ex_blowW2_clauseSat h hEx hp6 (hex_part p m mp hEx) hik his himp (hall_valid _)
      ex_symm := fun _ _ _ hEx ↦ exactY_symm hEx
      ex_no_star := fun p₁ p₂ m₁ mp₁ m₂ mp₂ h1 h2 hm hsh ↦
        ex_no_star_of_allDegCandidate h (hex_part p₁ m₁ mp₁ h1).1 h1 h2 hm hsh }

/-- Helper: if `∀ x₀ x₁ x₂, pderiv m (topA P x₀ x₁ x₂) = 0`, wait: `ExactYOf` is ONLY used in `w2lSplit` where
`cfg.w2lPartner m = some mp`, so we can restrict `ExactY` to `fun p m mp ↦ cfg.w2lPartner m = some mp ∧ ExactYOf P p m mp`! -/
def ExactYW2L (cfg : Config) (P : MvPolynomial (Vertex 4) K) (p : Fin 21) (m mp : Fin 4) : Prop :=
  (cfg.w2lPartner m = some mp ∨ cfg.w2lPartner mp = some m) ∧ ExactYOf P p m mp

/-- Even cleaner builder: passes `ExactYW2L cfg P`, so ZERO extra `hex_part` hypothesis is needed! -/
lemma auditBHyp_of_config' [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (cfg : Config)
    (hext : cfg.extSlot = none)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hne0 : ∃ p : Fin 21, ZOf P p cfg.nonemptySlot)
    (hzero : ∀ m : Fin 4, cfg.zeroSlot m = true →
      (∀ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) = 0) ∧ (∀ F : Finset V10, ¬ OmegaZeroOnPin P F m))
    (hpart : ∀ m₁ m₂ : Fin 4, cfg.partner m₁ m₂ = true → TopAPartner P m₁ m₂)
    (hact_part : ∀ m : Fin 4, cfg.activeSlot m = true → ∃ mp : Fin 4, cfg.partner m mp = true)
    (hact_or_zero : ∀ m : Fin 4, cfg.activeSlot m = true ∨ cfg.zeroSlot m = true)
    (hw2l : ∀ m mp : Fin 4, cfg.w2lPartner m = some mp →
      TopAPartner P m mp ∧ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y m = y mp → eval y (topA P x₀ x₁ x₂) = 0) :
    AuditBHyp cfg (ZOf P) (ExactYW2L cfg P) := by
  have hall_valid : ∀ q : Fin 4,
      (∃ mp : Fin 4, TopAPartner P q mp) ∨
      ((∀ x₀ x₁ x₂ : K, pderiv q (topA P x₀ x₁ x₂) = 0) ∧ (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)) := by
    intro q
    rcases hact_or_zero q with ha | hz
    · obtain ⟨mp, hpm⟩ := hact_part q ha; exact Or.inl ⟨mp, hpart q mp hpm⟩
    · exact Or.inr ⟨(hzero q hz).1, htopA_ne⟩
  have hex_part : ∀ {m mp : Fin 4}, (cfg.w2lPartner m = some mp ∨ cfg.w2lPartner mp = some m) → TopAPartner P m mp := by
    intro m mp hor
    rcases hor with h1 | h2
    · exact (hw2l m mp h1).1
    · exact topAPartner_symm (hw2l mp m h2).1
  exact
    { nonempty0 := hne0
      zero_slot := fun p m hz ↦ (hzero m hz).2 (pair21Set p)
      partner_close := fun p m₁ m₂ hp h1 ↦ omegaZeroOnPin_partner_closure h.multiAffine (hpart m₁ m₂ hp) h1
      no3 := fun m a ↦ no3_of_allDegCandidate h m a
      blow_s0 := fun p m k₀ ha ↦ by
        obtain ⟨mp, hpm⟩ := hact_part m ha
        exact blowS0_clauseSat h p m k₀ (topAPartner_pderiv_ne_zero (hpart m mp hpm)) (hall_valid _)
      blow_s0_ext := fun _ _ _ he _ ↦ by rw [hext] at he; cases he
      blow_p := fun p m k₀ mp _ hp ↦ blowP_clauseSat h p m mp k₀ (hpart m mp hp) (hall_valid _)
      vand_rule := fun m d ↦ vandermonde_transfer_all h.irreducible h.fullSupport h.multiAffine (Or.inl htopA_ne) m d
      w2l_split := fun p m mp hp6 hwp hZ ↦ by
        rcases w2l_split_of_sub_dvd h hp6 (hw2l m mp hwp).1 (hw2l m mp hwp).2 hall_valid hZ with hEx | hq1 | hq2
        · exact Or.inl ⟨Or.inl hwp, hEx⟩
        · exact Or.inr (Or.inl hq1)
        · exact Or.inr (Or.inr hq2)
      ex_blow_w2 := fun p m mp k₀ i hEx hp6 hik his himp ↦
        ex_blowW2_clauseSat h hEx.2 hp6 (hex_part hEx.1) hik his himp (hall_valid _)
      ex_symm := fun _ _ _ hEx ↦ ⟨hEx.1.symm, exactY_symm hEx.2⟩
      ex_no_star := fun p₁ p₂ m₁ mp₁ m₂ mp₂ h1 h2 hm hsh ↦
        ex_no_star_of_allDegCandidate h (hex_part h1.1).1 h1.2 h2.2 hm hsh }

/-! ### Master Exclusion 1: `K4` -/

theorem not_pinComb_K4 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hK4 : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ → TopAPartner P m₁ m₂)
    (hU : OmegaZeroOnPin P Finset.univ 0) : False := by
  have hsub3 : ∀ (m mp d : Fin 4), cfg_K4.activeSlot m = true → cfg_K4.activeSlot mp = true →
      cfg_K4.partner m mp = true → d ≠ m → cfg_K4.partner m d = false →
      ∃ (k₀ : Fin 5) (m_use : Fin 4), (m_use = m ∨ m_use = mp) ∧
        (cfg_K4.activeSlot (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = false ∨
         cfg_K4.partner (slotOfFace (k₀.succAbove d) k₀) (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = true) := by
    decide
  obtain ⟨p, m, _, hZpm⟩ := exists_pair21_of_omegaZeroOnPin_univ h cfg_K4.activeSlot cfg_K4.partner
    (by decide) (fun m₁ m₂ hp ↦ hK4 m₁ m₂ (by revert m₁ m₂ hp; decide))
    (fun m hm ↦ by exfalso; revert m hm; decide) hsub3 htopA_ne ⟨0, by decide, hU⟩
  have hZp0 : ZOf P p 0 := by
    by_cases hm0 : m = 0
    · exact hm0 ▸ hZpm
    · exact omegaZeroOnPin_partner_closure h.multiAffine (hK4 m 0 hm0) hZpm
  exact auditB_K4 (auditBHyp_of_config' h cfg_K4 rfl htopA_ne ⟨p, hZp0⟩
    (fun m hm ↦ by exfalso; revert m hm; decide)
    (fun m₁ m₂ hp ↦ hK4 m₁ m₂ (by revert m₁ m₂ hp; decide))
    (by decide) (by decide) (fun m mp hw ↦ by exfalso; revert m mp hw; decide))

/-! ### Master Exclusions 2–5: All `K2K2` Pairings (`01_23`, `02_13`, `03_12` slot 0 & slot 1) -/

theorem not_pinComb_K2K2_01_23_of_slot0 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (h01 : TopAPartner P 0 1) (h23 : TopAPartner P 2 3)
    (hsub01 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 0 = y 1 → eval y (topA P x₀ x₁ x₂) = 0)
    (hsub23 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 2 = y 3 → eval y (topA P x₀ x₁ x₂) = 0)
    (hne0 : ∃ p : Fin 21, ZOf P p 0) : False := by
  refine auditB_K2K2_01_23 (auditBHyp_of_config' h cfg_K2K2_01_23 rfl htopA_ne hne0
    (fun m hm ↦ by exfalso; revert m hm; decide) ?_ (by decide) (by decide) ?_)
  · intro m₁ m₂ hp
    have hdisj : (m₁ = 0 ∧ m₂ = 1) ∨ (m₁ = 1 ∧ m₂ = 0) ∨ (m₁ = 2 ∧ m₂ = 3) ∨ (m₁ = 3 ∧ m₂ = 2) := by
      revert m₁ m₂ hp; decide
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01
    · exact topAPartner_symm h01
    · exact h23
    · exact topAPartner_symm h23
  · intro m mp hw
    have hdisj : (m = 0 ∧ mp = 1) ∨ (m = 1 ∧ mp = 0) ∨ (m = 2 ∧ mp = 3) ∨ (m = 3 ∧ mp = 2) := by
      revert m mp hw; decide
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h01, hsub01⟩
    · exact ⟨topAPartner_symm h01, fun x₀ x₁ x₂ y heq ↦ hsub01 x₀ x₁ x₂ y heq.symm⟩
    · exact ⟨h23, hsub23⟩
    · exact ⟨topAPartner_symm h23, fun x₀ x₁ x₂ y heq ↦ hsub23 x₀ x₁ x₂ y heq.symm⟩

theorem not_pinComb_K2K2_02_13_of_slot0 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (h02 : TopAPartner P 0 2) (h13 : TopAPartner P 1 3)
    (hsub02 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 0 = y 2 → eval y (topA P x₀ x₁ x₂) = 0)
    (hsub13 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 1 = y 3 → eval y (topA P x₀ x₁ x₂) = 0)
    (hne0 : ∃ p : Fin 21, ZOf P p 0) : False := by
  refine auditB_K2K2_02_13 (auditBHyp_of_config' h cfg_K2K2_02_13 rfl htopA_ne hne0
    (fun m hm ↦ by exfalso; revert m hm; decide) ?_ (by decide) (by decide) ?_)
  · intro m₁ m₂ hp
    have hdisj : (m₁ = 0 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 0) ∨ (m₁ = 1 ∧ m₂ = 3) ∨ (m₁ = 3 ∧ m₂ = 1) := by
      revert m₁ m₂ hp; decide
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h02
    · exact topAPartner_symm h02
    · exact h13
    · exact topAPartner_symm h13
  · intro m mp hw
    have hdisj : (m = 0 ∧ mp = 2) ∨ (m = 2 ∧ mp = 0) ∨ (m = 1 ∧ mp = 3) ∨ (m = 3 ∧ mp = 1) := by
      revert m mp hw; decide
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h02, hsub02⟩
    · exact ⟨topAPartner_symm h02, fun x₀ x₁ x₂ y heq ↦ hsub02 x₀ x₁ x₂ y heq.symm⟩
    · exact ⟨h13, hsub13⟩
    · exact ⟨topAPartner_symm h13, fun x₀ x₁ x₂ y heq ↦ hsub13 x₀ x₁ x₂ y heq.symm⟩

theorem not_pinComb_K2K2_03_12 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (h03 : TopAPartner P 0 3) (h12 : TopAPartner P 1 2)
    (hsub03 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 0 = y 3 → eval y (topA P x₀ x₁ x₂) = 0)
    (hsub12 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 1 = y 2 → eval y (topA P x₀ x₁ x₂) = 0)
    (hU : OmegaZeroOnPin P Finset.univ 0) : False := by
  have hsub3 : ∀ (m mp d : Fin 4), cfg_K2K2_03_12.activeSlot m = true → cfg_K2K2_03_12.activeSlot mp = true →
      cfg_K2K2_03_12.partner m mp = true → d ≠ m → cfg_K2K2_03_12.partner m d = false →
      ∃ (k₀ : Fin 5) (m_use : Fin 4), (m_use = m ∨ m_use = mp) ∧
        (cfg_K2K2_03_12.activeSlot (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = false ∨
         cfg_K2K2_03_12.partner (slotOfFace (k₀.succAbove d) k₀) (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = true) := by
    decide
  have hpart : ∀ m₁ m₂ : Fin 4, cfg_K2K2_03_12.partner m₁ m₂ = true → TopAPartner P m₁ m₂ := by
    intro m₁ m₂ hp
    have hdisj : (m₁ = 0 ∧ m₂ = 3) ∨ (m₁ = 3 ∧ m₂ = 0) ∨ (m₁ = 1 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 1) := by
      revert m₁ m₂ hp; decide
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h03
    · exact topAPartner_symm h03
    · exact h12
    · exact topAPartner_symm h12
  have hw2l : ∀ m mp : Fin 4, cfg_K2K2_03_12.w2lPartner m = some mp →
      TopAPartner P m mp ∧ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y m = y mp → eval y (topA P x₀ x₁ x₂) = 0 := by
    intro m mp hw
    have hdisj : (m = 0 ∧ mp = 3) ∨ (m = 3 ∧ mp = 0) ∨ (m = 1 ∧ mp = 2) ∨ (m = 2 ∧ mp = 1) := by
      revert m mp hw; decide
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h03, hsub03⟩
    · exact ⟨topAPartner_symm h03, fun x₀ x₁ x₂ y heq ↦ hsub03 x₀ x₁ x₂ y heq.symm⟩
    · exact ⟨h12, hsub12⟩
    · exact ⟨topAPartner_symm h12, fun x₀ x₁ x₂ y heq ↦ hsub12 x₀ x₁ x₂ y heq.symm⟩
  obtain ⟨p, m, _, hZpm⟩ := exists_pair21_of_omegaZeroOnPin_univ h cfg_K2K2_03_12.activeSlot cfg_K2K2_03_12.partner
    (by decide) hpart (fun m hm ↦ by exfalso; revert m hm; decide) hsub3 htopA_ne ⟨0, by decide, hU⟩
  fin_cases m
  · exact auditB_K2K2_03_12 (auditBHyp_of_config' h cfg_K2K2_03_12 rfl htopA_ne ⟨p, hZpm⟩
      (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)
  · exact auditB_K2K2_03_12_1 (auditBHyp_of_config' h cfg_K2K2_03_12_1 rfl htopA_ne ⟨p, hZpm⟩
      (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)
  · have hZ1 : ZOf P p 1 := omegaZeroOnPin_partner_closure h.multiAffine (topAPartner_symm h12) hZpm
    exact auditB_K2K2_03_12_1 (auditBHyp_of_config' h cfg_K2K2_03_12_1 rfl htopA_ne ⟨p, hZ1⟩
      (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)
  · have hZ0 : ZOf P p 0 := omegaZeroOnPin_partner_closure h.multiAffine (topAPartner_symm h03) hZpm
    exact auditB_K2K2_03_12 (auditBHyp_of_config' h cfg_K2K2_03_12 rfl htopA_ne ⟨p, hZ0⟩
      (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)

/-! ### Master Exclusions 6–11: All 6 `hC3` Configs (`K2(a, b)` with Two Zero-Slots) -/

private lemma not_omegaZeroOnPin_of_pderiv_zero_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {q : Fin 4}
    (h0 : ∃ x₀ x₁ x₂ : K,
      topB P x₀ x₁ x₂ * pderiv q (topA P x₀ x₁ x₂) ≠ pderiv q (topB P x₀ x₁ x₂) * topA P x₀ x₁ x₂)
    (F : Finset V10) : ¬ OmegaZeroOnPin P F q := by
  intro hOm
  obtain ⟨x₀, x₁, x₂, hne⟩ := h0
  apply hne; apply sub_eq_zero.mp; apply mv_eq_zero_of_eval_eq_zero; intro y
  rw [map_sub, map_mul, map_mul]
  have h1 := hOm x₁ x₂ (topProfile x₀ x₁ x₂ y 0)
  have htp : pinProfile F x₁ x₂ (topProfile x₀ x₁ x₂ y 0) = topProfile x₀ x₁ x₂ y 0 := by
    funext v; unfold pinProfile; cases hu : v10OfVertex v with
    | none => rfl
    | some u =>
      have hvv := (v10Vertex_of_v10OfVertex hu).symm; subst hvv
      cases u with
      | inl j => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW1_eq j]
      | inr s => dsimp only; split_ifs <;> simp [v10Vertex, topProfile, weight_lagW2 s]
  rw [htp] at h1
  have hpdA : eval y (pderiv q (topA P x₀ x₁ x₂)) = eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 q) (pderiv top4V P)) := by
    have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y q c) 0 =
        Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 q) c := by
      funext v; by_cases hv : v = lagW3 q
      · subst hv; simp [topProfile, weight_lagW3_eq q, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3' <;> try rfl
        have hne' : lagW3Idx v ≠ q := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
        exact Function.update_of_ne hne' c y
    have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ q) y 1
    rw [eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA) (lagW3 q), ← hup 1, ← hup 0, ← eval_topA, ← eval_topA]
    linear_combination -e1
  have hpdB : eval y (pderiv q (topB P x₀ x₁ x₂)) = eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 q) (topFreeB P)) := by
    have hup (c : K) : topProfile x₀ x₁ x₂ (Function.update y q c) 0 =
        Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 q) c := by
      funext v; by_cases hv : v = lagW3 q
      · subst hv; simp [topProfile, weight_lagW3_eq q, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3' <;> try rfl
        have hne' : lagW3Idx v ≠ q := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
        exact Function.update_of_ne hne' c y
    have hB_ev (u : Fin 4 → K) : eval (topProfile x₀ x₁ x₂ u 0) (topFreeB P) = eval u (topB P x₀ x₁ x₂) := by
      rw [eval_topFreeB]
      have h0' : Function.update (topProfile x₀ x₁ x₂ u 0) top4V 0 = topProfile x₀ x₁ x₂ u 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [topProfile, weight_top4V_eq]
        · simp [hv]
      rw [h0', eval_topB]
    have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA x₀ x₁ x₂ q) y 1
    rw [eval_pderiv_of_isMultiAffine (isMultiAffine_topFreeB hMA) (lagW3 q), ← hup 1, ← hup 0, hB_ev, hB_ev]
    linear_combination -e1
  have hB_ev : eval (topProfile x₀ x₁ x₂ y 0) (topFreeB P) = eval y (topB P x₀ x₁ x₂) := by
    rw [eval_topFreeB]
    have h0' : Function.update (topProfile x₀ x₁ x₂ y 0) top4V 0 = topProfile x₀ x₁ x₂ y 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, weight_top4V_eq]
      · simp [hv]
    rw [h0', eval_topB]
  dsimp only [solveWronskian] at h1; simp only [map_sub, map_mul] at h1
  rw [hB_ev, ← hpdA, ← hpdB, ← eval_topA] at h1; exact h1

/-- Unified `hC3` exclusion for ANY pair `(a, b)` with `a < b` (dispatching to all 6 `auditB_hC3_{ab}`)! -/
theorem not_pinComb_hC3 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {a b : Fin 4} (hab : a < b)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hpart_ab : TopAPartner P a b)
    (hsub_ab : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y a = y b → eval y (topA P x₀ x₁ x₂) = 0)
    (hzero : ∀ q : Fin 4, q ≠ a → q ≠ b →
      (∀ x₀ x₁ x₂ : K, pderiv q (topA P x₀ x₁ x₂) = 0) ∧
      (∀ F : Finset V10, ¬ OmegaZeroOnPin P F q))
    (hU : OmegaZeroOnPin P Finset.univ a) : False := by
  have hrun (cfg : Config)
      (hchk : ∀ {Z ExactY}, AuditBHyp cfg Z ExactY → False)
      (hext : cfg.extSlot = none)
      (hne_slot : cfg.nonemptySlot = a)
      (hact_iff : ∀ m, cfg.activeSlot m = true ↔ m = a ∨ m = b)
      (hzero_iff : ∀ m, cfg.zeroSlot m = true ↔ m ≠ a ∧ m ≠ b)
      (hpart_iff : ∀ m₁ m₂, cfg.partner m₁ m₂ = true ↔ (m₁ = a ∧ m₂ = b) ∨ (m₁ = b ∧ m₂ = a))
      (hw2l_iff : ∀ m mp, cfg.w2lPartner m = some mp ↔ (m = a ∧ mp = b) ∨ (m = b ∧ mp = a))
      (hsub3 : ∀ (m mp d : Fin 4), cfg.activeSlot m = true → cfg.activeSlot mp = true →
        cfg.partner m mp = true → d ≠ m → cfg.partner m d = false →
        ∃ (k₀ : Fin 5) (m_use : Fin 4), (m_use = m ∨ m_use = mp) ∧
          (cfg.activeSlot (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = false ∨
           cfg.partner (slotOfFace (k₀.succAbove d) k₀) (slotOfFace (k₀.succAbove d) (k₀.succAbove m_use)) = true)) :
      False := by
    have hpart_s : ∀ m₁ m₂, cfg.partner m₁ m₂ = true → TopAPartner P m₁ m₂ := fun m₁ m₂ hp ↦ by
      rcases (hpart_iff m₁ m₂).mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpart_ab
      · exact topAPartner_symm hpart_ab
    have hzero_s : ∀ m, cfg.activeSlot m = false →
        (∀ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) = 0) ∧ (∀ F : Finset V10, ¬ OmegaZeroOnPin P F m) := by
      intro m hm
      have hna : m ≠ a := fun h0 ↦ by have := (hact_iff m).mpr (Or.inl h0); rw [hm] at this; cases this
      have hnb : m ≠ b := fun h0 ↦ by have := (hact_iff m).mpr (Or.inr h0); rw [hm] at this; cases this
      exact hzero m hna hnb
    have hact_p : ∀ m, cfg.activeSlot m = true → ∃ mp, cfg.activeSlot mp = true ∧ cfg.partner m mp = true := by
      intro m hm; rcases (hact_iff m).mp hm with hma | hmb
      · rw [hma]; exact ⟨b, (hact_iff b).mpr (Or.inr rfl), (hpart_iff a b).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [hmb]; exact ⟨a, (hact_iff a).mpr (Or.inl rfl), (hpart_iff b a).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨p, m, hm_act, hZpm⟩ := exists_pair21_of_omegaZeroOnPin_univ h cfg.activeSlot cfg.partner
      hact_p hpart_s hzero_s hsub3 htopA_ne ⟨a, (hact_iff a).mpr (Or.inl rfl), hU⟩
    have hZpa : ZOf P p cfg.nonemptySlot := by
      rw [hne_slot]
      rcases (hact_iff m).mp hm_act with rfl | rfl
      · exact hZpm
      · exact omegaZeroOnPin_partner_closure h.multiAffine (topAPartner_symm hpart_ab) hZpm
    exact hchk (auditBHyp_of_config' h cfg hext htopA_ne ⟨p, hZpa⟩
      (fun m hm ↦ let ⟨hna, hnb⟩ := (hzero_iff m).mp hm; hzero m hna hnb)
      hpart_s
      (fun m hm ↦ let ⟨mp, _, hp⟩ := hact_p m hm; ⟨mp, hp⟩)
      (fun m ↦ by
        by_cases hma : m = a
        · exact Or.inl ((hact_iff m).mpr (Or.inl hma))
        · by_cases hmb : m = b
          · exact Or.inl ((hact_iff m).mpr (Or.inr hmb))
          · exact Or.inr ((hzero_iff m).mpr ⟨hma, hmb⟩))
      (fun m mp hw ↦ by
        rcases (hw2l_iff m mp).mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpart_ab, hsub_ab⟩
        · exact ⟨topAPartner_symm hpart_ab, fun x₀ x₁ x₂ y heq ↦ hsub_ab x₀ x₁ x₂ y heq.symm⟩))
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  · exact hrun cfg_hC3_01 auditB_hC3_01 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hrun cfg_hC3_02 auditB_hC3_02 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hrun cfg_hC3_03 auditB_hC3_03 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hrun cfg_hC3_12 auditB_hC3_12 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hrun cfg_hC3_13 auditB_hC3_13 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hrun cfg_hC3_23 auditB_hC3_23 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)

end MasterPinExclusions

end IntegrableSystems.BHCC.GlobalO1LevelProp
