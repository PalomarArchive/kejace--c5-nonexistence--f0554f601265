/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResCertE1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResCertE2

/-!
# Sing cell `{0,3}`: the residual types `E1` and `E2` at a generic point (`World2S2ZSing03ResE12`)

Section 12.3 of `docs/conjectures/o1-sing03-close.md`, first item, in Lean.

* `s03_E1_pt`: at a nondegenerate point of type `E1` off the core (`c1 ≠ 0 ∨ a2 ≠ 0`), with
  `Dr ≠ 0` and some nonzero pole coefficient, for **every** `ρ = g3 / g0` (no condition on
  `g0 - g3`, `g0 + g3`, `g0² + g0 g3 + g3²`): `c1 ≠ 0`, `r = 2`, `Dr = α (X_{s1} - X_{s2})²` with
  `α ≠ 0`, and the pole forms satisfy `β₀ = β₁`, `β₃ = β₄` (the pin data). The closure of `{0, 4}`
  is `λ₁⊥` on every stratum (`s03E1_dualSpan`), so `cls_of_dualSpan` gives the classification and
  the class step `sing_pole_classes` gives the classes.
* `s03_E2_pt`: at a nondegenerate point of type `E2` with `a2 ≠ 0`, `Dr ≠ 0` and some nonzero pole
  coefficient there is a contradiction (`ν_{s1} = c1 = 0` kills the shape `κ (X_{s1} - X_{s2})^r`).
-/

@[expose] public section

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

variable {K : Type*} [Field K]

private theorem v4Low_lag_e12 :
    v4Low 11 = lagW3 0 ∧ v4Low 12 = lagW3 1 ∧ v4Low 13 = lagW3 2 ∧ v4Low 14 = lagW3 3 := by
  decide

/-- The `W₃` entries of an embedded covector. -/
theorem embedV4_lagW3 (lam : Fin 15 → K) :
    embedV4 lam (lagW3 0) = lam 11 ∧ embedV4 lam (lagW3 1) = lam 12 ∧
      embedV4 lam (lagW3 2) = lam 13 ∧ embedV4 lam (lagW3 3) = lam 14 := by
  obtain ⟨e0, e1, e2, e3⟩ := v4Low_lag_e12
  rw [← e0, ← e1, ← e2, ← e3]
  exact ⟨embedV4_v4Low _ _, embedV4_v4Low _ _, embedV4_v4Low _ _, embedV4_v4Low _ _⟩

variable [IsAlgClosed K] [CharZero K]

/-- The first-order maps at a nondegenerate point of the cell `{0, 3}`, with `g0, g3 ≠ 0`. -/
theorem s03_hG {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x) :
    (∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ s03Nu (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
        (normG Q x 0) (normG Q x 3)) i *ᵥ restrictV5 η) ∧ normG Q x 0 ≠ 0 ∧ normG Q x 3 ≠ 0 := by
  obtain ⟨hαx, hAx, hgx⟩ := hx
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  have hg1 : normG Q x 1 = 0 := s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly
  have hg2 : normG Q x 2 = 0 := s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly
  refine ⟨fun η i ↦ ?_, s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)),
    s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 3 (by decide))⟩
  rw [← cagVec_eq_s03Nu _ _ _ hg1 hg2]
  exact tauUp_eq_tauMat_of_hW123 (c := normC Q x) (a := normA Q x) (g := normG Q x)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx) η i

/-- `normC Q x p = 0` in terms of the gradient of `Q`. -/
theorem s03_pderiv_eq_zero_of_normC {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hAx : eval x (allDegA Q) ≠ 0) {p : Fin 4} (hc : normC Q x p = 0) :
    eval (splitProfX Q x) (pderiv (singV p) Q) = 0 := by
  have e := hc
  simp only [normC, div_eq_zero_iff, neg_eq_zero] at e
  exact e.resolve_right hAx

set_option maxHeartbeats 800000 in
/-- **Type `E1` off the core at a generic point: the pin data**, for every `ρ ≠ 0`. -/
theorem s03_E1_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (hnz : normC Q x 1 ≠ 0 ∨ normA Q x 2 ≠ 0)
    (hπ : ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ s03Pi Q x v ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) :
    normC Q x 1 ≠ 0 ∧ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 = 2 ∧
      (∃ α : K, α ≠ 0 ∧ homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) =
          C α * (X (singV 1) - X (singV 2)) ^ 2) ∧
      (∀ η : Vertex 5 → K, poleCSing Q x 0 η = poleCSing Q x 1 η ∧
        poleCSing Q x 3 η = poleCSing Q x 4 η) := by
  classical
  obtain ⟨hc0, hc3, hc12, ha0, ha1, ha3, ha4, ha5⟩ := hE
  obtain ⟨hG, hg0, hg3⟩ := s03_hG h hT hx
  have hc2 : normC Q x 2 = -normC Q x 1 := by linear_combination hc12
  rw [hc0, hc2, hc3, ha0, ha1, ha3, ha4, ha5] at hG
  set g0 := normG Q x 0
  set g3 := normG Q x 3
  set c1 := normC Q x 1
  set a2 := normA Q x 2
  obtain ⟨l0, l1, l2, l3⟩ := embedV4_lagW3 (s03E1Lam g0 g3)
  have h0 := s03Onto_face0 0 c1 (-c1) 0 0 0 a2 0 0 0 g0 g3 hg0
  have h4 := s03Onto_face4 0 c1 (-c1) 0 0 0 a2 0 0 0 g0 g3 hg3
  have hcls := cls_of_dualSpan hG h0 h4 (s03E1Lam g0 g3) 11 (s03E1Lam_ne hg0)
    (s03E1_dualSpan c1 a2 g0 g3 hg0 hg3 hnz)
  rcases sing_pole_classes h hx.1 hx.2.1 hG h0 h4 (embedV4 (s03E1Lam g0 g3)) (embedV4_top _)
      (s03_tau_pencil hG (s03E1_pencil c1 a2 g0 g3))
      (by rw [l0]; exact hg0) (by rw [l1]; rfl) (by rw [l2]; rfl) (by rw [l3]; exact hg3)
      hcls hπ with hD | ⟨hb01, hb34, h01, h34⟩
  · exact absurd hD hDr_ne
  obtain ⟨hsh, hr⟩ := s03_dr_shape_of_classes h x h01 h34
  try dsimp only at hsh hr
  set κ := (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).coeff
    (Finsupp.single (singV 1) (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)) with hκ
  have hκ0 : κ ≠ 0 := fun h0 ↦ hDr_ne (by rw [hsh, h0, C_0, zero_mul])
  have hr2 := hr hκ0
  refine ⟨fun hc1 ↦ hκ0 ?_, hr2, ⟨κ, hκ0, by rw [hsh, hr2]⟩, fun η ↦ ⟨hb01 η, hb34 η⟩⟩
  exact coeff_single_singV_eq_zero_of_singT_RT h hx.1 hx.2.1 1
    (s03_pderiv_eq_zero_of_normC hx.2.1 hc1)

set_option maxHeartbeats 800000 in
/-- **Type `E2` with `a2 ≠ 0` at a generic point is impossible.** -/
theorem s03_E2_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3))
    (ha2 : normA Q x 2 ≠ 0)
    (hπ : ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ s03Pi Q x v ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0) : False := by
  classical
  obtain ⟨hg, hc0, hc1, hc2, hc3, ha0, ha5, ha41, ha31⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_hG h hT hx
  have ha4 : normA Q x 4 = normA Q x 1 := by linear_combination ha41
  have ha3 : normA Q x 3 = -normA Q x 1 := by linear_combination ha31
  have hg3 : normG Q x 3 = normG Q x 0 := by linear_combination -hg
  rw [hc0, hc1, hc2, hc3, ha0, ha5, ha4, ha3, hg3] at hG
  set g0 := normG Q x 0
  set a1 := normA Q x 1
  set a2 := normA Q x 2
  obtain ⟨l0, l1, l2, l3⟩ := embedV4_lagW3 (s03E2Lam g0)
  have h0 := s03Onto_face0 0 0 0 0 0 a1 a2 (-a1) a1 0 g0 g0 hg0
  have h4 := s03Onto_face4 0 0 0 0 0 a1 a2 (-a1) a1 0 g0 g0 hg0
  have hcls := cls_of_dualSpan hG h0 h4 (s03E2Lam g0) 11 (s03E2Lam_ne hg0)
    (s03E2_dualSpan a1 a2 g0 ha2 hg0)
  rcases sing_pole_classes h hx.1 hx.2.1 hG h0 h4 (embedV4 (s03E2Lam g0)) (embedV4_top _)
      (s03_tau_pencil hG (s03E2_pencil a1 a2 g0))
      (by rw [l0]; exact one_ne_zero) (by rw [l1]; rfl) (by rw [l2]; rfl)
      (by rw [l3]; exact one_ne_zero) hcls hπ with hD | ⟨-, -, h01, h34⟩
  · exact hDr_ne hD
  · exact hDr_ne (s03_dr_eq_zero_of_classes h hx.1 hx.2.1
      (s03_pderiv_eq_zero_of_normC hx.2.1 hc1) h01 h34)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
