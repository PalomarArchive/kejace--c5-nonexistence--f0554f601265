/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotCert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotE4Comb
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Type

/-!
# Sing cell `{0,3}`: the residual types `E4` and `E7` at a point with `a1 ≠ 0` (`World2S2ZSing03RTotE47`)

At a nondegenerate point `x` of the Sing cell `{0, 3}` of type `E4` (`g0 = g3`, `c = 0`,
`a = (0, a1, 0, 0, -a1, 0)`) or `E7` (the same with `g0 = -g3`) with `a1 ≠ 0`, the leading form `Dr`
of the discriminant vanishes. This contradicts the choice of `x` off the zero set of a nonzero
polynomial (`exists_nonzero_poly_homogPartBT_globalMinOrder`).

* `s03_E47_hG`: the first-order maps at `x` are `tauMat (fun _ ↦ s03Nu 0 0 0 0 0 a1 0 0 (-a1) 0 g0 g3)`,
  with `g0, g3 ≠ 0`.
* `s03_E4_pt`: type `E4`. The Sing (R-tot) `sing04_rtot_of_dualSpan` with the form `s03E4Lam`
  (closure of `{0, 4}` is `lam⊥`, `World2S2ZSing03RTotCert`) gives `Dr(z 1) = Dr(z 3)`; with the
  `midProf` invariance `dr_trans_RT` and `[X (singV 0) ^ r] Dr = 0` (`c0 = 0`,
  `coeff_single_singV_eq_zero_of_singT_RT`), `rt4_eq_zero` gives `Dr = 0`.
* `s03_E7_pt`: type `E7`. The (R-tot) with `s03E7Lam` is
  `2 Dr(z 0) - 3 Dr(z 1) + 2 Dr(z 2) - 3 Dr(z 3) + 2 Dr(z 4) = 0`, and `rt7_eq_zero` gives `Dr = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

private theorem lagW3_v4Low_E47 :
    lagW3 0 = v4Low 11 ∧ lagW3 1 = v4Low 12 ∧ lagW3 2 = v4Low 13 ∧ lagW3 3 = v4Low 14 := by
  decide

private theorem succAbove4_E47 :
    (4 : Fin 5).succAbove 0 = 0 ∧ (4 : Fin 5).succAbove 1 = 1 ∧ (4 : Fin 5).succAbove 2 = 2 ∧
      (4 : Fin 5).succAbove 3 = 3 := by decide

private theorem succAbove0_E47 :
    (0 : Fin 5).succAbove 0 = 1 ∧ (0 : Fin 5).succAbove 1 = 2 ∧ (0 : Fin 5).succAbove 2 = 3 ∧
      (0 : Fin 5).succAbove 3 = 4 := by decide

/-- The first-order maps at a point with `c = 0`, `a = (0, a1, 0, 0, -a1, 0)`. -/
theorem s03_E47_hG {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hc : ∀ p, normC Q x p = 0) (ha0 : normA Q x 0 = 0) (ha2 : normA Q x 2 = 0)
    (ha3 : normA Q x 3 = 0) (ha5 : normA Q x 5 = 0) (ha4 : normA Q x 4 = -normA Q x 1) :
    (∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ s03Nu 0 0 0 0 0 (normA Q x 1) 0 0 (-normA Q x 1) 0 (normG Q x 0)
        (normG Q x 3)) i *ᵥ restrictV5 η) ∧ normG Q x 0 ≠ 0 ∧ normG Q x 3 ≠ 0 := by
  obtain ⟨hαx, hAx, hgx⟩ := hx
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  have hg1 : normG Q x 1 = 0 := s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly
  have hg2 : normG Q x 2 = 0 := s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly
  have hν : cagVec (normC Q x) (normA Q x) (normG Q x) =
      s03Nu 0 0 0 0 0 (normA Q x 1) 0 0 (-normA Q x 1) 0 (normG Q x 0) (normG Q x 3) := by
    rw [cagVec_eq_s03Nu _ _ _ hg1 hg2, hc 0, hc 1, hc 2, hc 3, ha0, ha2, ha3, ha4, ha5]
  refine ⟨fun η i ↦ ?_, s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)),
    s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 3 (by decide))⟩
  rw [← hν]
  exact tauUp_eq_tauMat_of_hW123 (c := normC Q x) (a := normA Q x) (g := normG Q x)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx) η i

/-- The Sing conditions of type `E4`/`E7`, unpacked. -/
private theorem s03_E47_unpack {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hc0 : normC Q x 0 = 0) (hc1 : normC Q x 1 = 0) (hc2 : normC Q x 2 = 0)
    (hc3 : normC Q x 3 = 0) : ∀ p, normC Q x p = 0 := fun p ↦ by
  fin_cases p
  exacts [hc0, hc1, hc2, hc3]

/-- **Type `E4` with `a1 ≠ 0` at a point where `Dr ≠ 0` is impossible.** -/
theorem s03_E4_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
      (normG Q x 3))
    (ha1 : normA Q x 1 ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  obtain ⟨hg, hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_E47_hG h hT hx (s03_E47_unpack hc0 hc1 hc2 hc3) ha0 ha2 ha3 ha5
    (by linear_combination ha41)
  have hg30 : normG Q x 3 = normG Q x 0 := by linear_combination -hg
  rw [hg30] at hG
  have hrt := sing04_rtot_of_dualSpan h hx.1 hx.2.1 hG
    (s03Onto_face0 _ _ _ _ _ _ _ _ _ _ _ _ hg0) (s03Onto_face4 _ _ _ _ _ _ _ _ _ _ _ _ hg0)
    (s03E4Lam (normA Q x 1) (normG Q x 0)) 12 (by simp [s03E4Lam])
    (s03E4_pencil _ _) (s03E4_dualSpan _ _ ha1 hg0)
  have hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 :=
    two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hcp : eval (splitProfX Q x) (pderiv (singV 0) Q) = 0 := by
    have e := hc0
    simp only [normC, div_eq_zero_iff, neg_eq_zero] at e
    exact e.resolve_right hx.2.1
  have hcoeff := coeff_single_singV_eq_zero_of_singT_RT h hx.1 hx.2.1 0 hcp
  obtain ⟨l0, l1, l2, l3⟩ := lagW3_v4Low_E47
  obtain ⟨u0, u1, u2, u3⟩ := succAbove4_E47
  obtain ⟨v0, v1, v2, v3⟩ := succAbove0_E47
  have hDhom := homogPartBT_isHomogeneous (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  refine hDr_ne (rt4_eq_zero hDhom (by omega) (dr_deg_bot_top_RT h x).1 (dr_deg_bot_top_RT h x).2
    (fun δ w ↦ dr_trans_RT h x δ w) (fun t w ↦ eval_smul_of_isHomogeneous_pub_RT hDhom t w)
    (fun η ↦ ?_) hcoeff)
  have e := hrt η
  simp only [Fin.sum_univ_four, l0, l1, l2, l3, u0, u1, u2, u3, v0, v1, v2, v3,
    embedV4_v4Low] at e
  simp [s03E4Lam] at e
  linear_combination e

/-- **Type `E7` with `a1 ≠ 0` at a point where `Dr ≠ 0` is impossible.** -/
theorem s03_E7_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
      (normG Q x 3))
    (ha1 : normA Q x 1 ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  obtain ⟨hg, hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_E47_hG h hT hx (s03_E47_unpack hc0 hc1 hc2 hc3) ha0 ha2 ha3 ha5
    (by linear_combination ha41)
  have hg30 : normG Q x 3 = -normG Q x 0 := by linear_combination hg
  rw [hg30] at hG
  have hrt := sing04_rtot_of_dualSpan h hx.1 hx.2.1 hG
    (s03Onto_face0 _ _ _ _ _ _ _ _ _ _ _ _ hg0)
    (s03Onto_face4 _ _ _ _ _ _ _ _ _ _ _ _ (neg_ne_zero.mpr hg0))
    (s03E7Lam (normA Q x 1) (normG Q x 0)) 12 (by simp [s03E7Lam])
    (s03E7_pencil _ _) (s03E7_dualSpan _ _ ha1 hg0)
  have hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 :=
    two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  obtain ⟨l0, l1, l2, l3⟩ := lagW3_v4Low_E47
  obtain ⟨u0, u1, u2, u3⟩ := succAbove4_E47
  obtain ⟨v0, v1, v2, v3⟩ := succAbove0_E47
  have hDhom := homogPartBT_isHomogeneous (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  refine hDr_ne (rt7_eq_zero hDhom (by omega) (dr_deg_bot_top_RT h x).1 (dr_deg_bot_top_RT h x).2
    (fun η ↦ ?_))
  have e := hrt η
  simp only [Fin.sum_univ_four, l0, l1, l2, l3, u0, u1, u2, u3, v0, v1, v2, v3,
    embedV4_v4Low] at e
  simp [s03E7Lam] at e
  show 2 * _ - 3 * _ + 2 * _ - 3 * _ + 2 * _ = 0
  linear_combination (-1 : K) * e

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
