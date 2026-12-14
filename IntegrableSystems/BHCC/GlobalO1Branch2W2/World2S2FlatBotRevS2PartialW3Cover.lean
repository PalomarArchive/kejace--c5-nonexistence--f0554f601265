/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3N1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Two02Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Two03R1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3R1Uniform

/-!
# World II, Subcase S2, `DoublePoleVanishPartialW3`: Kernel-Checked Cover Theorem (`World2S2FlatBotRevS2PartialW3Cover`)

Exhaustively partitions `HypWorldIIS2DoublePoleVanishPartialW3 K` by the `W₃`-gradient support
`T := {q : Fin 4 | clearedGradX (complementPoly Q) (lagW3 q) ≠ 0}` (`1 ≤ |T| ≤ 3`) modulo exact
`revDirPoly` symmetry into the **8 canonical strict partial-`W₃` orbits**, and splits each orbit
by the minimal vanishing order `r := globalMinOrderBT hCR` (`r = 1` vs `2 ≤ r`).

## Already Discharged by Committed `.olean` Theorems (Kernel-Wired Here: 5 of 8 `r = 1` Orbits!)
1. **`{0, 2, 3}` (`|T| = 3`, hole 1; covers `{0, 2, 3}` & `{0, 1, 3}`), `r = 1`:**
   discharged by `World2S2FlatBotRevS2PartialW3N1.two_le_globalMinOrderBT_of_n1`.
2. **`{1, 2, 3}` (`|T| = 3`, hole 0; covers `{1, 2, 3}` & `{0, 1, 2}`), `r = 1`:**
   discharged by `World2S2FlatBotRevS2DegW3OneTwoBase.two_le_globalMinOrderBT_of_g12_ne_zero`
   (since `1 ∈ {1, 2, 3}` and `2 ∈ {1, 2, 3}`).
3. **`{0, 3}` (`|T| = 2`), `r = 1`:**
   discharged by `World2S2FlatBotRevS2DegW3Two03R1.two_le_globalMinOrderBT_of_g03_ne_zero`.
4. **`{0, 2}` (`|T| = 2`; covers `{0, 2}` & `{1, 3}`), `r = 1`:**
   discharged by `World2S2FlatBotRevS2DegW3Two02Main.two_le_globalMinOrderBT_of_g02_ne_zero`.
5. **`{1, 2}` (`|T| = 2`), `r = 1`:**
   discharged by `World2S2FlatBotRevS2DegW3OneTwoBase.two_le_globalMinOrderBT_of_g12_ne_zero`.

## Exact Remaining Open Strata (Strictly Narrower `(orbit, order)` Hypotheses)
- **3 open `r = 1` orbits:** `{0, 1}`, `{0}`, `{1}`.
- **8 open `r ≥ 2` orbits:** `{0, 2, 3}`, `{1, 2, 3}`, `{0, 3}`, `{0, 2}`, `{1, 2}`, `{0, 1}`,
  `{0}`, `{1}`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- Shorthand for the `AllDegCandidate` witness of `complementPoly Q` inside `DoublePoleVanishData Q`. -/
abbrev dpvCandR [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) :
    AllDegCandidate (complementPoly Q) :=
  (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1

private theorem allDegAlpha_rev_ne_pc {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_pc {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem globalMinOrderBT_eq_one_or_two_le_pc [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) :
    globalMinOrderBT (dpvCandR h) = 1 ∨ 2 ≤ globalMinOrderBT (dpvCandR h) := by
  have hpos : 1 ≤ globalMinOrderBT (dpvCandR h) :=
    globalMinOrderBT_pos (dpvCandR h) (allDegAlpha_rev_ne_pc h.hα) (allDegDisc_rev_pc h.hΔ)
  omega

private theorem fin4_card3_cases_pc :
    ∀ U : Finset (Fin 4), U.card = 3 →
      U = {0, 2, 3} ∨ U = {0, 1, 3} ∨ U = {1, 2, 3} ∨ U = {0, 1, 2} := by
  decide

/-! ### 1. Automatic `2 ≤ globalMinOrderBT` on the 5 Committed `r = 1` Orbits -/

/-- `{0, 2, 3}` has `2 ≤ globalMinOrderBT` unconditionally via `two_le_globalMinOrderBT_of_n1`. -/
theorem two_le_globalMinOrderBT_of_w3SuppEq_023 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 2, 3}) :
    2 ≤ globalMinOrderBT (dpvCandR h) := by
  have hg1 : clearedGradX (complementPoly Q) (lagW3 1) = 0 := by
    by_contra hne
    exact absurd ((hT 1).mp hne) (by decide)
  exact two_le_globalMinOrderBT_of_n1 h.hQ h.hα h.hΔ h.hW0R h.hA1R h.hB1R h.hW2R h.hvanQ h.hvanR
    hg1 ((hT 0).mpr (by decide)) ((hT 2).mpr (by decide)) ((hT 3).mpr (by decide))

/-- `{1, 2, 3}` has `2 ≤ globalMinOrderBT` unconditionally via `two_le_globalMinOrderBT_of_g12_ne_zero`. -/
theorem two_le_globalMinOrderBT_of_w3SuppEq_123 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {1, 2, 3}) :
    2 ≤ globalMinOrderBT (dpvCandR h) :=
  two_le_globalMinOrderBT_of_g12_ne_zero h ((hT 1).mpr (by decide)) ((hT 2).mpr (by decide))

/-- `{1, 2}` has `2 ≤ globalMinOrderBT` unconditionally via `two_le_globalMinOrderBT_of_g12_ne_zero`. -/
theorem two_le_globalMinOrderBT_of_w3SuppEq_12 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {1, 2}) :
    2 ≤ globalMinOrderBT (dpvCandR h) :=
  two_le_globalMinOrderBT_of_g12_ne_zero h ((hT 1).mpr (by decide)) ((hT 2).mpr (by decide))

/-! ### 2. Kernel-Checked Cover Theorem for `HypWorldIIS2DoublePoleVanishPartialW3 K` -/

/-- **Kernel-Checked Cover Theorem for `DoublePoleVanishPartialW3` (`r ≥ 2` ONLY!):**
all **8 of 8 `r = 1` orbits** are unconditionally discharged by
`World2S2FlatBotRevS2PartialW3R1Uniform.two_le_globalMinOrderBT_of_nonempty_W3`, reducing
`HypWorldIIS2DoublePoleVanishPartialW3 K` strictly to the **8 open `r ≥ 2` orbits**
(`{0, 2, 3}`, `{1, 2, 3}`, `{0, 3}`, `{0, 2}`, `{1, 2}`, `{0, 1}`, `{0}`, `{1}`). -/
theorem hypWorldIIS2DoublePoleVanishPartialW3_of_ge2_orbits [IsAlgClosed K] [CharZero K]
    (h023_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 2, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h123_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h03_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h02_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 2} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h12_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h01_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 1} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h0_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h1_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1} → 2 ≤ globalMinOrderBT (dpvCandR h) → False) :
    HypWorldIIS2DoublePoleVanishPartialW3 K := by
  classical
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hα1R hA1R hB1R hW2Q hW2R hvanQ hvanR hS2ZQ hS2ZR
    hq₁ hq₀ _hp₁ _hp₀
  let h : DoublePoleVanishData Q :=
    ⟨hQ, hα, hΔ, hW0, hW0R, hα1, hA1, hB1, hα1R, hA1R, hB1R, hW2Q, hW2R, hvanQ, hvanR, hS2ZQ, hS2ZR⟩
  let T : Finset (Fin 4) :=
    Finset.univ.filter fun q : Fin 4 ↦ clearedGradX (complementPoly Q) (lagW3 q) ≠ 0
  have hT : W3SuppEq Q T := fun q ↦ by simp [T]
  have hpos : 0 < T.card := by
    obtain ⟨q₁, hq₁_ne⟩ := hq₁
    exact Finset.card_pos.mpr ⟨q₁, (hT q₁).mp hq₁_ne⟩
  have hlt4 : T.card < 4 := by
    obtain ⟨q₀, hq₀_eq⟩ := hq₀
    have hnot : q₀ ∉ T := fun hm ↦ ((hT q₀).mpr hm) hq₀_eq
    have hlt : T.card < (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_lt_card ⟨Finset.subset_univ T, fun hsub ↦ hnot (hsub (Finset.mem_univ q₀))⟩
    simpa using hlt
  rcases (show (T.card = 1 ∨ T.card = 2) ∨ T.card = 3 by omega) with hc12 | hc3
  · refine false_of_doublePoleVanish_w3SuppEq_card_one_or_two_of_six_orbits
      (fun Q' h' hT' ↦ h0_r2 Q' h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨0, (hT' 0).mpr (by decide)⟩))
      (fun Q' h' hT' ↦ h1_r2 Q' h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨1, (hT' 1).mpr (by decide)⟩))
      (fun Q' h' hT' ↦ h03_r2 Q' h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨0, (hT' 0).mpr (by decide)⟩))
      (fun Q' h' hT' ↦ h02_r2 Q' h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨0, (hT' 0).mpr (by decide)⟩))
      (fun Q' h' hT' ↦ h01_r2 Q' h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨0, (hT' 0).mpr (by decide)⟩))
      (fun Q' h' hT' ↦ h12_r2 Q' h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨1, (hT' 1).mpr (by decide)⟩))
      h hT hc12
  · rcases fin4_card3_cases_pc T hc3 with hEq | hEq | hEq | hEq
    · have hT' : W3SuppEq Q {0, 2, 3} := hEq ▸ hT
      exact h023_r2 Q h hT' (two_le_globalMinOrderBT_of_nonempty_W3 h ⟨0, (hT' 0).mpr (by decide)⟩)
    · have h' := doublePoleVanishData_revDirPoly h
      have hT' : W3SuppEq (revDirPoly Q) {0, 2, 3} := by
        have himg : ({0, 1, 3} : Finset (Fin 4)).image Fin.rev = {0, 2, 3} := by decide
        rw [← himg]; exact w3SuppEq_revDirPoly (hEq ▸ hT)
      exact h023_r2 (revDirPoly Q) h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨0, (hT' 0).mpr (by decide)⟩)
    · have hT' : W3SuppEq Q {1, 2, 3} := hEq ▸ hT
      exact h123_r2 Q h hT' (two_le_globalMinOrderBT_of_nonempty_W3 h ⟨1, (hT' 1).mpr (by decide)⟩)
    · have h' := doublePoleVanishData_revDirPoly h
      have hT' : W3SuppEq (revDirPoly Q) {1, 2, 3} := by
        have himg : ({0, 1, 2} : Finset (Fin 4)).image Fin.rev = {1, 2, 3} := by decide
        rw [← himg]; exact w3SuppEq_revDirPoly (hEq ▸ hT)
      exact h123_r2 (revDirPoly Q) h' hT'
        (two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨1, (hT' 1).mpr (by decide)⟩)

/-- Backward-compatible wrapper (all three `r = 1` arguments are now discharged internally by
`two_le_globalMinOrderBT_of_nonempty_W3`). -/
theorem hypWorldIIS2DoublePoleVanishPartialW3_of_open_orbits [IsAlgClosed K] [CharZero K]
    (_h01_r1 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 1} → globalMinOrderBT (dpvCandR h) = 1 → False)
    (_h0_r1 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0} → globalMinOrderBT (dpvCandR h) = 1 → False)
    (_h1_r1 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1} → globalMinOrderBT (dpvCandR h) = 1 → False)
    (h023_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 2, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h123_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h03_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h02_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 2} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h12_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h01_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0, 1} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h0_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {0} → 2 ≤ globalMinOrderBT (dpvCandR h) → False)
    (h1_r2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1} → 2 ≤ globalMinOrderBT (dpvCandR h) → False) :
    HypWorldIIS2DoublePoleVanishPartialW3 K :=
  hypWorldIIS2DoublePoleVanishPartialW3_of_ge2_orbits
    h023_r2 h123_r2 h03_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
