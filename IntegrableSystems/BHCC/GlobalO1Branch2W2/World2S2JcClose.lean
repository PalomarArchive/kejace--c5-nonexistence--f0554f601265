/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcBridge
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part4b
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcCloseKillW3Ne0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover

/-!
# World II, Subcase S2, `G ≡ 0` (Lane `J_c`): Unconditional Closure (`World2S2JcClose`)

Assembles all three pure-kernel links of Lane `J_c` (`G ≡ 0`) into the final unconditional closure
theorem discharging `hZeroGrad` in `World2S2ZCertDispatch.hypWorldIIS2FifthSing_of_certified_survivors`:

1. **Link 0 (`World2S2JcBridge.exists_s2GZeroNorm_of_G_zero`, `[CharZero K]`):**
   translates any World II Subcase S2 `AllDegCandidate Q` with `∀ v ≠ top4V, clearedGradX Q v = 0`
   into a normalized quadric `Q' = commonTranslatePoly c Q` satisfying `S2GZeroNorm Q'`.
2. **Link 1 (`World2S2JcTopB0Part4b.false_of_topB_eq_zero`, `[Infinite K]`):**
   rules out `S2GZeroNorm Q'` with `topB(Q') = 0` identically on `K⁷`.
3. **Link 2 (`World2S2JcCloseKillW3Ne0.false_of_topB_ne_zero`, `[CharZero K]`):**
   rules out `S2GZeroNorm Q'` with `topB(Q') ≠ 0` at some point of `K⁷`.

Together these yield:
- `false_of_s2GZeroNorm` (`[CharZero K]`): `S2GZeroNorm Q → False`.
- `false_of_G_zero` (`[CharZero K]`): unconditional elimination of `AllDegCandidate Q` in World II
  Subcase S2 with `∀ v ≠ top4V, clearedGradX Q v = 0`.
- `false_of_singData_zeroGrad` (`[IsAlgClosed K] [CharZero K]`): exact plug-in witness for
  `hZeroGrad` in `World2S2ZCertDispatch.hypWorldIIS2FifthSing_of_certified_survivors`.

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO imports of `BranchIIb`/`LevelInfStratum5c`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-- Close both top-profile branches with the restricted normalization bundle. -/
theorem false_of_s2GZeroNorm23 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm23 Q) : False := by
  by_cases htopB0 : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0
  · exact false_of_topB_eq_zero23 hN htopB0
  · push Not at htopB0
    exact false_of_topB_ne_zero23 hN htopB0

/-- **Unconditional Closure of Normalized Lane `J_c` (`S2GZeroNorm Q → False`, `[CharZero K]`):**
splits on whether `topB(Q)` vanishes identically on `K⁷`, dispatching `topB = 0` to Link 1
(`World2S2JcTopB0Part4b.false_of_topB_eq_zero`) and `topB ≠ 0` to Link 2
(`World2S2JcCloseKillW3Ne0.false_of_topB_ne_zero`). -/
theorem false_of_s2GZeroNorm [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q) : False :=
  false_of_s2GZeroNorm23 hN.to23

/-- **Unconditional Closure of Lane `J_c` (`AllDegCandidate Q` + `G ≡ 0 → False`, `[CharZero K]`):**
combines Link 0 (`exists_s2GZeroNorm_of_G_zero`) with `false_of_s2GZeroNorm`. -/
theorem false_of_G_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0)
    (hG0 : ∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0) : False :=
  let ⟨_, hN⟩ := exists_s2GZeroNorm_of_G_zero hC hα hΔ hW0 hW0R hα1 hA1 hG0
  false_of_s2GZeroNorm hN

/-- Vanishing gradients on weights 2 and 3 contradict `SingData`, with no weight-1 hypothesis. -/
theorem false_of_singData_w2w3Zero [IsAlgClosed K] [CharZero K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q)
    (hW2 : ∀ r : Fin 6, clearedGradX Q (w2V r) = 0)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) : False := by
  have hG : ∀ v : Vertex 4, Cube.weight v = 2 ∨ Cube.weight v = 3 →
      clearedGradX Q v = 0 := by
    intro v hv
    rcases hv with hv | hv
    · obtain ⟨r, hr⟩ := (show ∀ v : Vertex 4, Cube.weight v = 2 →
        ∃ r : Fin 6, v = w2V r by decide) v hv
      rw [hr]
      exact hW2 r
    · obtain ⟨q, hq⟩ := (show ∀ v : Vertex 4, Cube.weight v = 3 →
        ∃ q : Fin 4, v = lagW3 q by decide) v hv
      rw [hq]
      exact hW3 q
  obtain ⟨c, hN⟩ := exists_s2GZeroNorm23_of_G23_zero
    (allDegCandidate_of_isBHCCPoly h.hQ).1 h.hα h.hΔ h.hW0 h.hA1 hG
  exact false_of_s2GZeroNorm23 hN

/-- **Exact `hZeroGrad` Discharge for `World2S2ZCertDispatch` (`[IsAlgClosed K] [CharZero K]`):**
plugs directly into the `hZeroGrad` argument of
`World2S2ZCertDispatch.hypWorldIIS2FifthSing_of_certified_survivors` with zero wrapper `Prop`s. -/
theorem false_of_singData_zeroGrad [IsAlgClosed K] [CharZero K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q)
    (hG0 : ∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0) : False :=
  false_of_G_zero (allDegCandidate_of_isBHCCPoly h.hQ).1 h.hα h.hΔ h.hW0 h.hW0R h.hα1 h.hA1 hG0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
