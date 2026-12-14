module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZClosure
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBot

/-!
# World II, Subcase S2: Strictly Narrower Residuals via `World2S2ZClosure` (`World2S2ZReduction`)

Plugs the kernel-checked subset-of-faces kernel-image closure (`kerImgClosure`) and codimension-1
multiaffinity kill of `World2S2ZClosure` directly into the S2 layered configuration, producing
strictly narrower kernel-checked reductions of `HypWorldIIS2FifthSing`,
`HypWorldIIS2FifthFlatPropBot`, and `HypWorldIIS2`:

1. **`not_kerImgClosure_full_of_S2`**: at every layered point `(x₀, x₁, x₂, x₃)` of an S2
   candidate `Q` (with `α(x₁, x₂, x₃) ≠ 0` and `allDegA Q (x₀, x₁, x₂, x₃) ≠ 0`), for every face
   subset `S : Finset (Fin 5)` on which `tauUp` is surjective, `kerImgClosure S Q (layB ...)`
   cannot contain all of `{w | w top4V = 0}` (`dim E_∞(S) < 15`).
2. **`not_kerImgClosure_codim1_full_of_S2`**: at the same layered point and surjective face subset
   `S`, `kerImgClosure S Q (layB ...)` cannot contain any hyperplane `{w | ∑ v_r w_r = 0}` whose
   normal covector `v` is nonzero on all 15 non-top vertices (ruling out the entire rank-1 `(SUM)`
   hypersurface and all `c₂ ≠ 0` codim-1 patterns).
3. **`HypWorldIIS2FifthSingNarrow` / `HypWorldIIS2FifthFlatPropBotNarrow`**: strictly narrower
   residuals adding `S2ZClosureBlocked Q` to `HypWorldIIS2FifthSing` and
   `HypWorldIIS2FifthFlatPropBot`, together with `hypWorldIIS2FifthSing_of_narrow`,
   `hypWorldIIS2FifthFlatPropBot_of_narrow`, and `hypWorldIIS2_of_narrow`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-- Every layered point off the pole has `dim E_∞(S) < 15` and no full-support codimension-1
hyperplane inside `E_∞(S)`, for every surjective face subset `S : Finset (Fin 5)`. -/
def S2ZClosureBlocked (Q : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ x₀ x₁ x₂ x₃ : K,
    eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
    eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0 →
    ∀ S : Finset (Fin 5),
      (∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v) →
      (¬ ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) ∧
      (¬ ∃ v : Vertex 4 → K, v top4V = 0 ∧ (∀ u : Vertex 4, u ≠ top4V → v u ≠ 0) ∧
        ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
          w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃))

private theorem lower4_top_red (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem lower4_layB_red (x₀ x₁ x₂ x₃ : K) (m : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_red, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]
    simp

private theorem eval_layer_A_red {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
  rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1

private theorem eval_layer_B_red {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
  rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2

private theorem eval_allDegA_red (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_red (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem wt_ins_true_red (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem upLimB_layB_red (x₀ x₁ x₂ x₃ φ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ φ) i = topProfile x₁ x₂ x₃ (fun _ ↦ φ) 0 := by
  funext v
  have hw := wt_ins_true_red i v
  have hle := Cube.CountingCompletion.weight_le v
  unfold upLimB topProfile
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      Cube.weight v = 4 by omega) with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem s2_layered_setup {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [lower4_layB_red, eval_layer_A_red hMA]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m
    unfold lowVal
    rw [lower4_layB_red, eval_layer_A_red hMA, eval_layer_B_red hMA]
    have hN' := hN
    rw [eval_allDegA_red] at hN' ⊢
    rw [eval_allDegB_red]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]
    linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; rw [hlow, upLimB_layB_red]; rfl
  have hmid : midTriple x = ![x₁, x₂, x₃] := by
    funext i; fin_cases i <;> rfl
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero, hshift] at h
    unfold layU
    rw [eval_layer_A_red hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero, hshift] at h
    unfold layU
    rw [eval_layer_B_red hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact ⟨hreg, hU, hAU, hBU⟩

/-- **S2Z-Closure obstruction for every S2 candidate.** -/
theorem s2ZClosureBlocked_of_S2 [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0) :
    S2ZClosureBlocked Q := by
  intro x₀ x₁ x₂ x₃ hα hN S hSURJ
  obtain ⟨hreg, hU, hAU, hBU⟩ := s2_layered_setup hC hΔ hA1 hB1 hα hN
  refine ⟨fun hFull ↦ ?_, fun ⟨v, hv_top, hv_ne, hCodim1⟩ ↦ ?_⟩
  · exact false_of_kerImgClosure_full hC (layB x₀ x₁ x₂ x₃) hreg (layU Q x₀ x₁ x₂ x₃) hU hAU hBU
      hSURJ hFull
  · exact false_of_kerImgClosure_codim1_full hC (layB x₀ x₁ x₂ x₃) hreg (layU Q x₀ x₁ x₂ x₃) hU
      hAU hBU hSURJ v hv_top hv_ne hCodim1

/-- **Strictly narrower S2 residual (G):** `HypWorldIIS2FifthSing` with the extra hypothesis
`S2ZClosureBlocked Q` (ruling out all `E_∞(S) = 15` and all full-support codimension-1 `E_∞(S) = 14`
layered points for every surjective face subset `S`). -/
def HypWorldIIS2FifthSingNarrow (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) →
    S2ZClosureBlocked Q →
    False

/-- **Strictly narrower S2 residual (A), proportional-bottom stratum:** `HypWorldIIS2FifthFlatPropBot`
with the extra hypothesis `S2ZClosureBlocked Q`. -/
def HypWorldIIS2FifthFlatPropBotNarrow (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)) →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) →
    S2ZClosureBlocked Q →
    False

theorem hypWorldIIS2FifthSing_of_narrow [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthSingNarrow K) : HypWorldIIS2FifthSing K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hSing
  exact h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hSing
    (s2ZClosureBlocked_of_S2 (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hA1 hB1)

theorem hypWorldIIS2FifthFlatPropBot_of_narrow [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthFlatPropBotNarrow K) : HypWorldIIS2FifthFlatPropBot K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hbot
  exact h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hbot
    (s2ZClosureBlocked_of_S2 (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hA1 hB1)

/-- **`HypWorldIIS2` reduced to the strictly narrower S2Z-Closure-blocked residuals `(G)` and `(A)`
plus the pole-line residual of `(T)`.** -/
theorem hypWorldIIS2_of_narrow [IsAlgClosed K] [CharZero K]
    (hG : HypWorldIIS2FifthSingNarrow K)
    (hPL : HypWorldIIS2FifthTopPoleLine K)
    (hR : HypWorldIIS2FifthFlatPropBotNarrow K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_sing_poleLine_flatPropBot
    (hypWorldIIS2FifthSing_of_narrow hG) hPL (hypWorldIIS2FifthFlatPropBot_of_narrow hR)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
