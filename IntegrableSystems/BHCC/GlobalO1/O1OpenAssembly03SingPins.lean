/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03SingRes
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03E56Pt

/-!
# O1 Sing cell `{0,3}`: the leaves `E5`, `E6` at `ρ = ±1` (`O1OpenAssembly03SingPins`)

The four residual statements `O1Sing03E5Plus`, `O1Sing03E5Minus`, `O1Sing03E6Plus`,
`O1Sing03E6Minus` are theorems. On each leaf `c = 0` and `a = (0, a1, 0, ∓a1, a1, 0)`:

* if `a1 ≡ 0` (the polynomial `s03H Q (w2V 1)` vanishes), the point is in the core `c = a = 0`,
  impossible by `o1Sing03E1Core`;
* otherwise a generic point (`s03_generic_pt`) has `a1 ≠ 0`, `Dr ≠ 0` and some `π_v ≠ 0`, and the
  leaf theorems `s03_E5p_pt`, `s03_E5m_pt`, `s03_E6p_pt`, `s03_E6m_pt`
  (`World2S2ZSing03E56Pt`; closure of `{0, 4}` of codimension two or three, the structure step
  `cls_of_dualSpanN`) give a contradiction.

`not_isBHCCPoly_of_open_cells12_sing03_pins`: the O1 master reduction whose only Sing `{0,3}`
hypotheses are the pins `O1Sing03E1PinAny`, `O1Sing03E3Plus`, `O1Sing03E3Minus`. The other twelve
open cells stay as hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The leaves `E5`, `E6` with `a1 = 0` are in the core `c = a = 0`. -/
private theorem s03_core_of_a1 {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hc0 : normC Q x 0 = 0) (hc1 : normC Q x 1 = 0) (hc2 : normC Q x 2 = 0)
    (hc3 : normC Q x 3 = 0) (ha0 : normA Q x 0 = 0) (ha1 : normA Q x 1 = 0)
    (ha2 : normA Q x 2 = 0) (ha3 : normA Q x 3 = 0) (ha4 : normA Q x 4 = 0)
    (ha5 : normA Q x 5 = 0) : (∀ p, normC Q x p = 0) ∧ (∀ k, normA Q x k = 0) := by
  refine ⟨fun p ↦ ?_, fun k ↦ ?_⟩
  · fin_cases p
    exacts [hc0, hc1, hc2, hc3]
  · fin_cases k
    exacts [ha0, ha1, ha2, ha3, ha4, ha5]

/-- **Residual type `E5` at `g0 = g3` is impossible.** -/
theorem o1Sing03E5Plus : O1Sing03E5Plus K := by
  intro Q h hT t5
  by_cases ha : s03H Q (w2V 1) = 0
  · refine o1Sing03E1Core Q h hT fun x hx ↦ ?_
    obtain ⟨⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩, -⟩ := t5 x hx
    have ha1 : normA Q x 1 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 1)).mp (by rw [ha, map_zero])
    exact s03_core_of_a1 hc0 hc1 hc2 hc3 ha0 ha1 ha2 (by linear_combination ha31 - ha1)
      (by linear_combination ha41 + ha1) ha5
  obtain ⟨x, hnd, hE, hDr, hπ⟩ := s03_generic_pt h hT ha
  obtain ⟨t, hg⟩ := t5 x hnd
  exact s03_E5p_pt h hT hnd t hg ((s03_H_eq_zero_iff hnd.1 hnd.2.1 (w2V 1)).not.mp hE) hπ hDr

/-- **Residual type `E5` at `g0 = -g3` is impossible.** -/
theorem o1Sing03E5Minus : O1Sing03E5Minus K := by
  intro Q h hT t5
  by_cases ha : s03H Q (w2V 1) = 0
  · refine o1Sing03E1Core Q h hT fun x hx ↦ ?_
    obtain ⟨⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩, -⟩ := t5 x hx
    have ha1 : normA Q x 1 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 1)).mp (by rw [ha, map_zero])
    exact s03_core_of_a1 hc0 hc1 hc2 hc3 ha0 ha1 ha2 (by linear_combination ha31 - ha1)
      (by linear_combination ha41 + ha1) ha5
  obtain ⟨x, hnd, hE, hDr, -⟩ := s03_generic_pt h hT ha
  obtain ⟨t, hg⟩ := t5 x hnd
  exact s03_E5m_pt h hT hnd t hg ((s03_H_eq_zero_iff hnd.1 hnd.2.1 (w2V 1)).not.mp hE) hDr

/-- **Residual type `E6` at `g0 = g3` is impossible.** -/
theorem o1Sing03E6Plus : O1Sing03E6Plus K := by
  intro Q h hT t6
  by_cases ha : s03H Q (w2V 1) = 0
  · refine o1Sing03E1Core Q h hT fun x hx ↦ ?_
    obtain ⟨⟨hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩, -⟩ := t6 x hx
    have ha1 : normA Q x 1 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 1)).mp (by rw [ha, map_zero])
    exact s03_core_of_a1 hc0 hc1 hc2 hc3 ha0 ha1 ha2 ha3 (by linear_combination ha41 + ha1) ha5
  obtain ⟨x, hnd, hE, hDr, -⟩ := s03_generic_pt h hT ha
  obtain ⟨t, hg⟩ := t6 x hnd
  exact s03_E6p_pt h hT hnd t hg ((s03_H_eq_zero_iff hnd.1 hnd.2.1 (w2V 1)).not.mp hE) hDr

/-- **Residual type `E6` at `g0 = -g3` is impossible.** -/
theorem o1Sing03E6Minus : O1Sing03E6Minus K := by
  intro Q h hT t6
  by_cases ha : s03H Q (w2V 1) = 0
  · refine o1Sing03E1Core Q h hT fun x hx ↦ ?_
    obtain ⟨⟨hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩, -⟩ := t6 x hx
    have ha1 : normA Q x 1 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 1)).mp (by rw [ha, map_zero])
    exact s03_core_of_a1 hc0 hc1 hc2 hc3 ha0 ha1 ha2 ha3 (by linear_combination ha41 + ha1) ha5
  obtain ⟨x, hnd, hE, hDr, -⟩ := s03_generic_pt h hT ha
  obtain ⟨t, hg⟩ := t6 x hnd
  exact s03_E6m_pt h hT hnd t hg ((s03_H_eq_zero_iff hnd.1 hnd.2.1 (w2V 1)).not.mp hE) hDr

/-- **O1 master reduction, Sing cell `{0,3}` with the leaves `E5`, `E6` closed.** Its only Sing
`{0,3}` hypotheses are the pins `O1Sing03E1PinAny`, `O1Sing03E3Plus`, `O1Sing03E3Minus`. The other
twelve open cells stay as hypotheses. -/
theorem not_isBHCCPoly_of_open_cells12_sing03_pins
    (hPinAny : O1Sing03E1PinAny K) (hE3p : O1Sing03E3Plus K) (hE3m : O1Sing03E3Minus K)
    (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells12_sing03_residual_res hPinAny o1Sing03E5Plus hE3p hE3m
    o1Sing03E5Minus o1Sing03E6Plus o1Sing03E6Minus h02 h01 h12 h0 h1 hW3ZeroNonzero h123_r2
    h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
