/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03SingE1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotE47

/-!
# O1 Sing cell `{0,3}`: the residual types `E4` and `E7` from the `E1` core

The residual statements `O1Sing03E4` (`g0 = g3`, `c = 0`, `a = (0, a1, 0, 0, -a1, 0)` at every
nondegenerate point) and `O1Sing03E7` (the same with `g0 = -g3`) are reduced to the `E1` core
`O1Sing03E1Core` (`c = a = 0` at every nondegenerate point), which stays open:

* if the cleared gradient polynomial `s03H Q (w2V 1)` vanishes, then `a1 = 0` at every nondegenerate
  point, so `c = a = 0` there and `O1Sing03E1Core` applies;
* otherwise, at a point `x` off the zero set of `s03NPoly Q * s03H Q (w2V 1) * Dp` (`Dp` the
  nonvanishing polynomial of the leading form `Dr`), `a1 ≠ 0` and `Dr ≠ 0`, and the Sing (R-tot)
  of the closure `lam⊥` of the faces `{0, 4}` forces `Dr = 0` (`s03_E4_pt`, `s03_E7_pt`).

* `o1Sing03E4_of_core`, `o1Sing03E7_of_core`.
* `not_isBHCCPoly_of_open_cells12_sing03_residual_rtot`: the O1 master reduction with the eleven
  remaining residual statements of the Sing cell `{0,3}` (`E4` and `E7` discharged).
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

/-- A generic point of the Sing cell `{0, 3}` with `a1 ≠ 0` and `Dr ≠ 0`, or the core. -/
private theorem s03_generic_a1 {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) (ha : s03H Q (w2V 1) ≠ 0) :
    ∃ x : Fin 4 → K, NondegOnW3 Q {0, 3} x ∧ normA Q x 1 ≠ 0 ∧
      homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0 := by
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ :=
    exists_nonzero_poly_homogPartBT_globalMinOrder (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hDp4_ne : rename Fin.succ Dp ≠ 0 := fun h0 ↦
    hDp_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
      (h0.trans (map_zero _).symm))
  set F : MvPolynomial (Fin 4) K := s03NPoly Q * s03H Q (w2V 1) * rename Fin.succ Dp with hF
  have hF_ne : F ≠ 0 := mul_ne_zero (mul_ne_zero (s03NPoly_ne_zero h hT) ha) hDp4_ne
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, eval x F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF_ne (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  rw [hF, map_mul, map_mul] at hx
  simp only [mul_ne_zero_iff] at hx
  obtain ⟨⟨hN, hHx⟩, hRx⟩ := hx
  have hnd := s03_nondeg_of_eval hN
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  rw [eval_rename, hmid] at hRx
  exact ⟨x, hnd, (s03_H_eq_zero_iff hnd.1 hnd.2.1 (w2V 1)).not.mp hHx, hDp_spec _ hRx⟩

/-- **Residual type `E4` from the `E1` core.** -/
theorem o1Sing03E4_of_core (hCore : O1Sing03E1Core K) : O1Sing03E4 K := by
  intro Q h hT t4
  by_cases ha : s03H Q (w2V 1) = 0
  · refine hCore Q h hT fun x hx ↦ ?_
    obtain ⟨-, hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := t4 x hx
    have ha1 : normA Q x 1 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 1)).mp (by rw [ha, map_zero])
    have ha4 : normA Q x 4 = 0 := by linear_combination ha41 - ha1
    refine ⟨fun p ↦ ?_, fun k ↦ ?_⟩
    · fin_cases p
      exacts [hc0, hc1, hc2, hc3]
    · fin_cases k
      exacts [ha0, ha1, ha2, ha3, ha4, ha5]
  obtain ⟨x, hnd, ha1, hDr⟩ := s03_generic_a1 h hT ha
  exact s03_E4_pt h hT hnd (t4 x hnd) ha1 hDr

/-- **Residual type `E7` from the `E1` core.** -/
theorem o1Sing03E7_of_core (hCore : O1Sing03E1Core K) : O1Sing03E7 K := by
  intro Q h hT t7
  by_cases ha : s03H Q (w2V 1) = 0
  · refine hCore Q h hT fun x hx ↦ ?_
    obtain ⟨-, hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := t7 x hx
    have ha1 : normA Q x 1 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 1)).mp (by rw [ha, map_zero])
    have ha4 : normA Q x 4 = 0 := by linear_combination ha41 - ha1
    refine ⟨fun p ↦ ?_, fun k ↦ ?_⟩
    · fin_cases p
      exacts [hc0, hc1, hc2, hc3]
    · fin_cases k
      exacts [ha0, ha1, ha2, ha3, ha4, ha5]
  obtain ⟨x, hnd, ha1, hDr⟩ := s03_generic_a1 h hT ha
  exact s03_E7_pt h hT hnd (t7 x hnd) ha1 hDr

/-- **O1 master reduction with the Sing cell `{0,3}` replaced by eleven residual statements**:
`not_isBHCCPoly_of_open_cells12_sing03_residual_pin` with `E4` and `E7` discharged
(`o1Sing03E4_of_core`, `o1Sing03E7_of_core`). The other twelve open cells stay as hypotheses. -/
theorem not_isBHCCPoly_of_open_cells12_sing03_residual_rtot
    (hCore : O1Sing03E1Core K) (hPlus : O1Sing03E1Plus K) (hMinus : O1Sing03E1Minus K)
    (hCyc3 : O1Sing03E1Cyc3 K) (hPin : O1Sing03E1Pin K)
    (hE2 : O1Sing03E2 K) (hE3p : O1Sing03E3Plus K) (hE3m : O1Sing03E3Minus K)
    (hE5m : O1Sing03E5Minus K) (hE6p : O1Sing03E6Plus K) (hE6m : O1Sing03E6Minus K)
    (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells12_sing03_residual_pin hCore hPlus hMinus hCyc3 hPin hE2 hE3p hE3m
    (o1Sing03E4_of_core hCore) hE5m hE6p hE6m (o1Sing03E7_of_core hCore)
    h02 h01 h12 h0 h1 hW3ZeroNonzero h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
