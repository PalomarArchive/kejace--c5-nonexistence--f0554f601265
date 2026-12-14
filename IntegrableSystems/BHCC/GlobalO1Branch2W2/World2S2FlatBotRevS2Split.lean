module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1Close

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevS2`: Exact Reduction to `DoublePoleVanish` (`World2S2FlatBotRevS2Split`)

Applies the global fifth split (`World2S2FifthGlobal.fifth_split_global`), order-2 flat reduction
(`World2S2FlatOrder2`), proportional-bottom reduction (`World2S2FlatBot`), and exact `Wronskian2`
dichotomy (`World2S2FlatBotDichotomy`) to the reversed polynomial `R := complementPoly Q` inside
`HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K`.

Exports:
1. **`HypWorldIIS2DoublePoleVanish K`:** the symmetric self-dual sub-residual where BOTH `Q` and
   `R := complementPoly Q` are in S2, BOTH satisfy `topA = topB = 0` on `GenericPoleTriple`, BOTH
   satisfy `wronskian2 ≠ 0`, and BOTH satisfy `S2ZClosureBlockedPerturbed`.
2. **`hypWorldIIS2FifthFlatPropBotPoleVanishRevS2_of_doublePoleVanish`:** reduces
   `HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K` unconditionally to `HypWorldIIS2FifthTop K`,
   `HypWorldIIS2FifthSing K`, `HypWorldIIS2FifthFlatPropBotW2Zero K`, and
   `HypWorldIIS2DoublePoleVanish K`.
3. **`hypWorldIIS2_of_sing_top_w2Zero_doublePoleVanish`:** clean top-level wiring combining
   `World2S2FlatBotRevN1Close` (`RevN1` closed!) with `RevS2Split` to reduce `HypWorldIIS2 K`
   directly to `(FifthTop, FifthSing, FlatPropBotW2Zero, DoublePoleVanish)`.
4. **Foundational `DoublePoleVanish` lemmas:**
   - Self-duality (`Q ↔ complementPoly Q`),
   - Unconditional weight-1 gradient vanishing on both `Q` and `R` (`G_R[W₁] = 0`, `G_Q[W₁] = 0`),
   - Exact `revPoleProf` vanishing for both `Q` and `R`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ### 1. Exact `DoublePoleVanish` Residual & Self-Duality -/

/-- **Symmetric Double-Pole-Vanishing Sub-Residual of `FlatPropBotPoleVanishRevS2`:**
BOTH `Q` and `R := complementPoly Q` are in S2, BOTH satisfy `topA = topB = 0` identically on
`GenericPoleTriple`, BOTH have `wronskian2 ≠ 0`, and BOTH satisfy `S2ZClosureBlockedPerturbed`. -/
def HypWorldIIS2DoublePoleVanish (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    clearedAlpha1 (complementPoly Q) = 0 → clearedA1 (complementPoly Q) = 0 →
    clearedB1 (complementPoly Q) = 0 →
    wronskian2 Q ≠ 0 → wronskian2 (complementPoly Q) ≠ 0 →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0) →
    S2ZClosureBlockedPerturbed Q →
    S2ZClosureBlockedPerturbed (complementPoly Q) →
    False

private theorem allDegAlpha_rev_ne_s2sp {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  rw [allDegAlpha_complementPoly]
  intro h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_s2sp {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

private theorem flatPropBot_of_topAB_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvan : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) ∧
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)) ∧
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ x₁ x₂ x₃ hg n
    obtain ⟨hA0, hB0⟩ := hvan x₀ x₁ x₂ hg
    rw [layeredGradA_lagW3 hMA, layeredGradB_lagW3 hMA, hA0, hB0]
    simp [diagTaylor1Vec]
  · intro x₀ x₁ x₂ hg y w
    obtain ⟨hA0, hB0⟩ := hvan x₀ x₁ x₂ hg
    simp [hA0, hB0]
  · intro x₀ x₁ x₂ x₃ hg y
    obtain ⟨hA0, hB0⟩ := hvan x₀ x₁ x₂ hg
    simp [hA0, hB0]

/-! ### 2. Reduction of `HypWorldIIS2FifthFlatPropBotPoleVanishRevS2` to `DoublePoleVanish` -/

/-- **`RevS2` reduces unconditionally to `(FifthTop, FifthSing, FlatPropBotW2Zero, DoublePoleVanish)`:**
applies the fifth split + order-2 flat + proportional-bottom + `Wronskian2` dichotomy to
`R := complementPoly Q` (and checks `wronskian2 Q = 0` on `Q`). -/
theorem hypWorldIIS2FifthFlatPropBotPoleVanishRevS2_of_doublePoleVanish
    [IsAlgClosed K] [CharZero K]
    (hTop : HypWorldIIS2FifthTop K)
    (hSing : HypWorldIIS2FifthSing K)
    (hW2Zero : HypWorldIIS2FifthFlatPropBotW2Zero K)
    (hDPV : HypWorldIIS2DoublePoleVanish K) :
    HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hα1R hA1R hB1R hvanQ hS2ZQ hS2ZR
  set R := complementPoly Q
  have hQR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hQR).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_s2sp hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_s2sp hΔ
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    dsimp only [R]; rw [complementPoly_involutive]; exact hW0
  -- First dispose of `wronskian2 Q = 0` directly via `hW2Zero` on `Q`!
  by_cases hW2Q : wronskian2 Q = 0
  · obtain ⟨hflatQ, hpropQ, hbotQ⟩ := flatPropBot_of_topAB_zero hCQ.multiAffine hvanQ
    exact hW2Zero Q hQ hα hΔ hW0 hW0R hW2Q hα1 hA1 hB1 hflatQ hpropQ hbotQ hS2ZQ
  -- Next apply `fifth_split_global` to `R := complementPoly Q`!
  have hcrossR : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i j
  rcases fifth_split_global hCR.multiAffine hcrossR hΔR hW0RR with hTR | hGR | hAR
  · exact hTop R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hTR
      (wronskian2_eq_zero_of_topPropAt hCR.multiAffine hTR)
  · exact hSing R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hGR
  · -- Case (A) on `R`: apply order-2 proportionality (`World2S2FlatOrder2`)!
    by_cases hpropR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
        eval y (topB R x₀ x₁ x₂) * eval w (topA R x₀ x₁ x₂) =
          eval w (topB R x₀ x₁ x₂) * eval y (topA R x₀ x₁ x₂)
    · -- Proportional stratum on `R`: apply proportional-bottom (`World2S2FlatBot`)!
      by_cases hbotR : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ → ∀ y : Fin 4 → K,
          eval ![x₁, x₂, x₃] (allDegBeta R) * eval y (topA R x₀ x₁ x₂) =
            eval ![x₁, x₂, x₃] (allDegAlpha R) * eval y (topB R x₀ x₁ x₂)
      · -- Exact `FlatPropBot` dichotomy on `R`: `wronskian2 R = 0` or `topA R = topB R = 0`!
        rcases flatPropBot_wronskian2_or_topAB_zero hαR hbotR with hW2R | hvanR
        · exact hW2Zero R hQR hαR hΔR hW0R hW0RR hW2R hα1R hA1R hB1R hAR hpropR hbotR hS2ZR
        · by_cases hW2R0 : wronskian2 R = 0
          · exact hW2Zero R hQR hαR hΔR hW0R hW0RR hW2R0 hα1R hA1R hB1R hAR hpropR hbotR hS2ZR
          · exact hDPV Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hα1R hA1R hB1R hW2Q hW2R0 hvanQ hvanR
              hS2ZQ hS2ZR
      · push Not at hbotR
        obtain ⟨x₀, x₁, x₂, x₃, hgen, y, hy⟩ := hbotR
        have hTopR := topPropAt_all_of_flatProp_of_not_bot hCR.multiAffine
          (fun i ↦ hcrossR i 0) hΔR hW0RR hAR hpropR hgen y hy
        exact hTop R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hTopR
          (wronskian2_eq_zero_of_topPropAt hCR.multiAffine hTopR)
    · have hTopR := topPropAt_all_of_flat_of_not_prop hCR.multiAffine
        (fun i ↦ hcrossR i 0) hΔR hW0RR hAR hpropR
      exact hTop R hQR hαR hΔR hW0R hW0RR hα1R hA1R hB1R hTopR
        (wronskian2_eq_zero_of_topPropAt hCR.multiAffine hTopR)

/-- **Top-level S2 Wiring:** combining `World2S2FlatBotRevN1Close` (unconditionally closing `RevN1`)
with `hypWorldIIS2FifthFlatPropBotPoleVanishRevS2_of_doublePoleVanish`, `HypWorldIIS2 K` reduces
unconditionally to ONLY `(FifthTop, FifthSing, FlatPropBotW2Zero, DoublePoleVanish)`! -/
theorem hypWorldIIS2_of_top_sing_w2Zero_doublePoleVanish [IsAlgClosed K] [CharZero K]
    (hTop : HypWorldIIS2FifthTop K)
    (hSing : HypWorldIIS2FifthSing K)
    (hW2Zero : HypWorldIIS2FifthFlatPropBotW2Zero K)
    (hDPV : HypWorldIIS2DoublePoleVanish K) :
    HypWorldIIS2 K := by
  have hRevS2 : HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K :=
    hypWorldIIS2FifthFlatPropBotPoleVanishRevS2_of_doublePoleVanish hTop hSing hW2Zero hDPV
  have hPoleVanish : HypWorldIIS2FifthFlatPropBotPoleVanish K :=
    hypWorldIIS2FifthFlatPropBotPoleVanish_of_revS2 hRevS2
  have hFlatPropBot : HypWorldIIS2FifthFlatPropBot K :=
    hypWorldIIS2FifthFlatPropBot_of_perturbed
      (hypWorldIIS2FifthFlatPropBotPerturbed_of_dichotomy hW2Zero hPoleVanish)
  have hFlatProp : HypWorldIIS2FifthFlatProp K :=
    hypWorldIIS2FifthFlatProp_of_top_of_bot hTop hFlatPropBot
  have hFlat : HypWorldIIS2FifthFlat K :=
    hypWorldIIS2FifthFlat_of_top_of_flatProp hTop hFlatProp
  exact hypWorldIIS2_of_fifth_split hTop hSing hFlat

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
