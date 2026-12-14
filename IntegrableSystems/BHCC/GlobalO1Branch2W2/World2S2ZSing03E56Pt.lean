/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03E56Loc
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03E56Comb
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResE12

/-!
# Sing cell `{0,3}`: the leaves `E5`, `E6` at `ρ = ±1` at a generic point (`World2S2ZSing03E56Pt`)

At a nondegenerate point of the Sing cell `{0, 3}` with `a1 ≠ 0`, `Dr ≠ 0` (and some nonzero pole
coefficient for `E5` at `ρ = 1`) each leaf is impossible:

* `s03_E5p_pt` (`E5`, `g0 = g3`): the classification `s03E5p_cls` (closure of codimension three,
  eigenvalue-one form `s03E2Lam g0`) and the class step `sing_pole_classes` give the classes;
  `c1 = 0` kills the shape, as in `s03_E2_pt`.
* `s03_E5m_pt`, `s03_E6m_pt` (`g0 = -g3`): the classification `s03E5m_cls`, `s03E6m_cls` (closure of
  codimension two, form `s03MnLam`) and `sing04_rtot_of_cls` give
  `Dr(z 1) - 2 Dr(z 2) + Dr(z 3) = 0`; with `[X_{s0}^r] Dr = 0` (`c0 = 0`) `rtm_eq_zero` gives
  `Dr = 0`.
* `s03_E6p_pt` (`E6`, `g0 = g3`): the classification `s03E6p_cls` (codimension three, form
  `s03P6Lam`) gives `2 Dr(z 0) - Dr(z 1) + Dr(z 3) - 2 Dr(z 4) = 0`, and `rt6_eq_zero` gives
  `Dr = 0`.
-/

@[expose] public section

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-! ### The classifications -/

theorem s03E5m_cls {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {a1 g0 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ s03Nu 0 0 0 0 0 a1 0 (-a1) a1 0 g0 (-g0)) i *ᵥ restrictV5 η)
    (h0 : S03Onto (s03Nu 0 0 0 0 0 a1 0 (-a1) a1 0 g0 (-g0)) 0)
    (h4 : S03Onto (s03Nu 0 0 0 0 0 a1 0 (-a1) a1 0 g0 (-g0)) 4) (ha1 : a1 ≠ 0) (hg0 : g0 ≠ 0) :
    S03ClsProp Q x (embedV4 (s03MnLam a1 g0)) :=
  cls_of_dualSpanN hG h0 h4 (s03MnMuV a1 g0) ![6, 12] (s03MnM g0) (s03Mn_piv a1 g0)
    (fun W hW U hU r ↦ by rw [Fin.sum_univ_two]; exact s03E5m_dualSpan a1 g0 ha1 hg0 W hW U hU r)
    (fun i col ↦ by
      fin_cases i
      · rw [Fin.sum_univ_two]; exact s03E5m_muPencil0 a1 g0 hg0 col
      · rw [Fin.sum_univ_two]; exact s03E5m_muPencil1 a1 g0 hg0 col)
    (s03MnLam a1 g0) (s03Mn_zero a1 g0 hg0) (s03Mn_eig1 a1 g0 hg0) (s03Mn_eigS g0 hg0)

theorem s03E6m_cls {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {a1 g0 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ s03Nu 0 0 0 0 0 a1 0 0 a1 0 g0 (-g0)) i *ᵥ restrictV5 η)
    (h0 : S03Onto (s03Nu 0 0 0 0 0 a1 0 0 a1 0 g0 (-g0)) 0)
    (h4 : S03Onto (s03Nu 0 0 0 0 0 a1 0 0 a1 0 g0 (-g0)) 4) (ha1 : a1 ≠ 0) (hg0 : g0 ≠ 0) :
    S03ClsProp Q x (embedV4 (s03MnLam a1 g0)) :=
  cls_of_dualSpanN hG h0 h4 (s03MnMuV a1 g0) ![6, 12] (s03MnM g0) (s03Mn_piv a1 g0)
    (fun W hW U hU r ↦ by rw [Fin.sum_univ_two]; exact s03E6m_dualSpan a1 g0 ha1 hg0 W hW U hU r)
    (fun i col ↦ by
      fin_cases i
      · rw [Fin.sum_univ_two]; exact s03E6m_muPencil0 a1 g0 hg0 col
      · rw [Fin.sum_univ_two]; exact s03E6m_muPencil1 a1 g0 hg0 col)
    (s03MnLam a1 g0) (s03Mn_zero a1 g0 hg0) (s03Mn_eig1 a1 g0 hg0) (s03Mn_eigS g0 hg0)

theorem s03E5p_cls {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {a1 g0 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ s03Nu 0 0 0 0 0 a1 0 (-a1) a1 0 g0 g0) i *ᵥ restrictV5 η)
    (h0 : S03Onto (s03Nu 0 0 0 0 0 a1 0 (-a1) a1 0 g0 g0) 0)
    (h4 : S03Onto (s03Nu 0 0 0 0 0 a1 0 (-a1) a1 0 g0 g0) 4) (ha1 : a1 ≠ 0) (hg0 : g0 ≠ 0) :
    S03ClsProp Q x (embedV4 (s03E2Lam g0)) :=
  cls_of_dualSpanN hG h0 h4 (s03P5MuV a1 g0) ![8, 11, 12] (s03P5M g0) (s03P5_piv a1 g0)
    (fun W hW U hU r ↦ by rw [Fin.sum_univ_three]; exact s03E5p_dualSpan a1 g0 ha1 hg0 W hW U hU r)
    (fun i col ↦ by
      fin_cases i
      · rw [Fin.sum_univ_three]; exact s03E5p_muPencil0 a1 g0 hg0 col
      · rw [Fin.sum_univ_three]; exact s03E5p_muPencil1 a1 g0 hg0 col
      · rw [Fin.sum_univ_three]; exact s03E5p_muPencil2 a1 g0 hg0 col)
    (s03E2Lam g0) (s03P5_zero a1 g0 hg0) (s03P5_eig1 a1 g0 hg0) (s03P5_eigS g0 hg0)

theorem s03E6p_cls {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {a1 g0 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ s03Nu 0 0 0 0 0 a1 0 0 a1 0 g0 g0) i *ᵥ restrictV5 η)
    (h0 : S03Onto (s03Nu 0 0 0 0 0 a1 0 0 a1 0 g0 g0) 0)
    (h4 : S03Onto (s03Nu 0 0 0 0 0 a1 0 0 a1 0 g0 g0) 4) (ha1 : a1 ≠ 0) (hg0 : g0 ≠ 0) :
    S03ClsProp Q x (embedV4 (s03P6Lam a1 g0)) :=
  cls_of_dualSpanN hG h0 h4 (s03P6MuV a1 g0) ![7, 12, 13] (s03P6M g0) (s03P6_piv a1 g0)
    (fun W hW U hU r ↦ by rw [Fin.sum_univ_three]; exact s03E6p_dualSpan a1 g0 ha1 hg0 W hW U hU r)
    (fun i col ↦ by
      fin_cases i
      · rw [Fin.sum_univ_three]; exact s03E6p_muPencil0 a1 g0 hg0 col
      · rw [Fin.sum_univ_three]; exact s03E6p_muPencil1 a1 g0 hg0 col
      · rw [Fin.sum_univ_three]; exact s03E6p_muPencil2 a1 g0 hg0 col)
    (s03P6Lam a1 g0) (s03P6_zero a1 g0 hg0) (s03P6_eig1 a1 g0 hg0) (s03P6_eigS g0 hg0)

/-! ### The leaves at a generic point -/

private theorem succAbove4_E56 :
    (4 : Fin 5).succAbove 0 = 0 ∧ (4 : Fin 5).succAbove 1 = 1 ∧ (4 : Fin 5).succAbove 2 = 2 ∧
      (4 : Fin 5).succAbove 3 = 3 := by decide

private theorem succAbove0_E56 :
    (0 : Fin 5).succAbove 0 = 1 ∧ (0 : Fin 5).succAbove 1 = 2 ∧ (0 : Fin 5).succAbove 2 = 3 ∧
      (0 : Fin 5).succAbove 3 = 4 := by decide

set_option maxHeartbeats 800000 in
/-- **`E5` at `g0 = g3` with `a1 ≠ 0` at a generic point is impossible.** -/
theorem s03_E5p_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (hg : normG Q x 0 - normG Q x 3 = 0) (ha1 : normA Q x 1 ≠ 0)
    (hπ : ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ s03Pi Q x v ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  classical
  obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_hG h hT hx
  have ha4 : normA Q x 4 = normA Q x 1 := by linear_combination ha41
  have ha3 : normA Q x 3 = -normA Q x 1 := by linear_combination ha31
  have hg3 : normG Q x 3 = normG Q x 0 := by linear_combination -hg
  rw [hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha4, ha3, hg3] at hG
  set g0 := normG Q x 0
  set a1 := normA Q x 1
  obtain ⟨l0, l1, l2, l3⟩ := embedV4_lagW3 (s03E2Lam g0)
  have h0 := s03Onto_face0 0 0 0 0 0 a1 0 (-a1) a1 0 g0 g0 hg0
  have h4 := s03Onto_face4 0 0 0 0 0 a1 0 (-a1) a1 0 g0 g0 hg0
  rcases sing_pole_classes h hx.1 hx.2.1 hG h0 h4 (embedV4 (s03E2Lam g0)) (embedV4_top _)
      (s03_tau_pencil hG (s03E2_pencil a1 0 g0))
      (by rw [l0]; exact one_ne_zero) (by rw [l1]; rfl) (by rw [l2]; rfl)
      (by rw [l3]; exact one_ne_zero) (s03E5p_cls hG h0 h4 ha1 hg0) hπ with hD | ⟨-, -, h01, h34⟩
  · exact hDr_ne hD
  · exact hDr_ne (s03_dr_eq_zero_of_classes h hx.1 hx.2.1
      (s03_pderiv_eq_zero_of_normC hx.2.1 hc1) h01 h34)

set_option maxHeartbeats 800000 in
/-- **`E5` at `g0 = -g3` with `a1 ≠ 0` at a point with `Dr ≠ 0` is impossible.** -/
theorem s03_E5m_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (hg : normG Q x 0 + normG Q x 3 = 0) (ha1 : normA Q x 1 ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  classical
  obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_hG h hT hx
  have ha4 : normA Q x 4 = normA Q x 1 := by linear_combination ha41
  have ha3 : normA Q x 3 = -normA Q x 1 := by linear_combination ha31
  have hg3 : normG Q x 3 = -normG Q x 0 := by linear_combination hg
  rw [hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha4, ha3, hg3] at hG
  set g0 := normG Q x 0
  set a1 := normA Q x 1
  have h0 := s03Onto_face0 0 0 0 0 0 a1 0 (-a1) a1 0 g0 (-g0) hg0
  have h4 := s03Onto_face4 0 0 0 0 0 a1 0 (-a1) a1 0 g0 (-g0) (neg_ne_zero.mpr hg0)
  have hrt := sing04_rtot_of_cls h hx.1 hx.2.1 hG h0 h4 (embedV4 (s03MnLam a1 g0))
    (s03_tau_pencil hG (s03E5m_lamPencil a1 g0)) (s03E5m_cls hG h0 h4 ha1 hg0)
  have hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 :=
    two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hcoeff := coeff_single_singV_eq_zero_of_singT_RT h hx.1 hx.2.1 0
    (s03_pderiv_eq_zero_of_normC hx.2.1 hc0)
  obtain ⟨l0, l1, l2, l3⟩ := embedV4_lagW3 (s03MnLam a1 g0)
  obtain ⟨u0, u1, u2, u3⟩ := succAbove4_E56
  obtain ⟨v0, v1, v2, v3⟩ := succAbove0_E56
  have hDhom := homogPartBT_isHomogeneous (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  refine hDr_ne (rtm_eq_zero hDhom (by omega) (dr_deg_bot_top_RT h x).1 (dr_deg_bot_top_RT h x).2
    (fun δ w ↦ dr_trans_RT h x δ w) (fun t w ↦ eval_smul_of_isHomogeneous_pub_RT hDhom t w)
    (fun η ↦ ?_) hcoeff)
  have e := hrt η
  simp only [Fin.sum_univ_four, l0, l1, l2, l3, u0, u1, u2, u3, v0, v1, v2, v3] at e
  simp [s03MnLam] at e
  linear_combination e

set_option maxHeartbeats 800000 in
/-- **`E6` at `g0 = -g3` with `a1 ≠ 0` at a point with `Dr ≠ 0` is impossible.** -/
theorem s03_E6m_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (hg : normG Q x 0 + normG Q x 3 = 0) (ha1 : normA Q x 1 ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  classical
  obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_hG h hT hx
  have ha4 : normA Q x 4 = normA Q x 1 := by linear_combination ha41
  have hg3 : normG Q x 3 = -normG Q x 0 := by linear_combination hg
  rw [hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha4, hg3] at hG
  set g0 := normG Q x 0
  set a1 := normA Q x 1
  have h0 := s03Onto_face0 0 0 0 0 0 a1 0 0 a1 0 g0 (-g0) hg0
  have h4 := s03Onto_face4 0 0 0 0 0 a1 0 0 a1 0 g0 (-g0) (neg_ne_zero.mpr hg0)
  have hrt := sing04_rtot_of_cls h hx.1 hx.2.1 hG h0 h4 (embedV4 (s03MnLam a1 g0))
    (s03_tau_pencil hG (s03E6m_lamPencil a1 g0)) (s03E6m_cls hG h0 h4 ha1 hg0)
  have hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 :=
    two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hcoeff := coeff_single_singV_eq_zero_of_singT_RT h hx.1 hx.2.1 0
    (s03_pderiv_eq_zero_of_normC hx.2.1 hc0)
  obtain ⟨l0, l1, l2, l3⟩ := embedV4_lagW3 (s03MnLam a1 g0)
  obtain ⟨u0, u1, u2, u3⟩ := succAbove4_E56
  obtain ⟨v0, v1, v2, v3⟩ := succAbove0_E56
  have hDhom := homogPartBT_isHomogeneous (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  refine hDr_ne (rtm_eq_zero hDhom (by omega) (dr_deg_bot_top_RT h x).1 (dr_deg_bot_top_RT h x).2
    (fun δ w ↦ dr_trans_RT h x δ w) (fun t w ↦ eval_smul_of_isHomogeneous_pub_RT hDhom t w)
    (fun η ↦ ?_) hcoeff)
  have e := hrt η
  simp only [Fin.sum_univ_four, l0, l1, l2, l3, u0, u1, u2, u3, v0, v1, v2, v3] at e
  simp [s03MnLam] at e
  linear_combination e

set_option maxHeartbeats 800000 in
/-- **`E6` at `g0 = g3` with `a1 ≠ 0` at a point with `Dr ≠ 0` is impossible.** -/
theorem s03_E6p_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (hg : normG Q x 0 - normG Q x 3 = 0) (ha1 : normA Q x 1 ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  classical
  obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_hG h hT hx
  have ha4 : normA Q x 4 = normA Q x 1 := by linear_combination ha41
  have hg3 : normG Q x 3 = normG Q x 0 := by linear_combination -hg
  rw [hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha4, hg3] at hG
  set g0 := normG Q x 0
  set a1 := normA Q x 1
  have h0 := s03Onto_face0 0 0 0 0 0 a1 0 0 a1 0 g0 g0 hg0
  have h4 := s03Onto_face4 0 0 0 0 0 a1 0 0 a1 0 g0 g0 hg0
  have hrt := sing04_rtot_of_cls h hx.1 hx.2.1 hG h0 h4 (embedV4 (s03P6Lam a1 g0))
    (s03_tau_pencil hG (s03E6p_lamPencil a1 g0)) (s03E6p_cls hG h0 h4 ha1 hg0)
  have hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 :=
    two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  obtain ⟨l0, l1, l2, l3⟩ := embedV4_lagW3 (s03P6Lam a1 g0)
  obtain ⟨u0, u1, u2, u3⟩ := succAbove4_E56
  obtain ⟨v0, v1, v2, v3⟩ := succAbove0_E56
  have hDhom := homogPartBT_isHomogeneous (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  refine hDr_ne (rt6_eq_zero hDhom (by omega) (dr_deg_bot_top_RT h x).1 (dr_deg_bot_top_RT h x).2
    (fun η ↦ ?_))
  have e := hrt η
  simp only [Fin.sum_univ_four, l0, l1, l2, l3, u0, u1, u2, u3, v0, v1, v2, v3] at e
  simp [s03P6Lam] at e
  simp only [RT6Rel]
  linear_combination e

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
