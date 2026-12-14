/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03Sing

/-!
# O1 Sing cell `{0,3}`, residual type `E1`: reduction to five smaller statements

The residual statement `O1Sing03E1` (type `E1` holds at every nondegenerate point of the Sing cell
`{0, 3}`) is **not closed** here. It is reduced, with kernel-checked proofs, to five smaller open
statements. Write `H v = s03H Q v` for the cleared gradient polynomials and
`H0 = H (lagW3 0)`, `H3 = H (lagW3 3)`. A case split on polynomial identities gives:

* `H0 - H3 = 0`: `g0 = g3` at every nondegenerate point (`O1Sing03E1Plus`);
* `H0 + H3 = 0`: `g0 = -g3` at every nondegenerate point (`O1Sing03E1Minus`);
* `H0 ^ 2 + H0 H3 + H3 ^ 2 = 0`: `g0 ^ 2 + g0 g3 + g3 ^ 2 = 0` everywhere (`O1Sing03E1Cyc3`);
* `H (singV 1) = H (w2V 2) = 0`: the core `c = a = 0` everywhere (`O1Sing03E1Core`);
* otherwise the committed Branch 1 theorem `two03_branch1_r2_pin_and_poleC` applies on the
  nonvanishing locus of a nonzero polynomial `F`. It gives `r = 2`, the pin form
  `Dr = α (X1 - X2) ^ 2` and the pole equalities there (`O1Sing03E1Pin`).

* `o1Sing03E1_of_pin`: the five statements imply `O1Sing03E1`.
* `o1SingCell03_of_residual_pin`: `o1SingCell03_of_residual` with `O1Sing03E1` replaced by the
  five statements.
* `not_isBHCCPoly_of_open_cells12_sing03_residual_pin`: the O1 master reduction with `h03`
  replaced by the thirteen residual statements.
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

variable (K : Type*) [Field K]

/-- **`E1` core**: `c = 0` and `a = 0` at every nondegenerate point. -/
def O1Sing03E1Core : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      (∀ p, normC Q x p = 0) ∧ (∀ k, normA Q x k = 0)) → False

/-- **`E1` with `g0 = g3`** at every nondegenerate point. -/
def O1Sing03E1Plus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5) ∧ normG Q x 0 - normG Q x 3 = 0) → False

/-- **`E1` with `g0 = -g3`** at every nondegenerate point. -/
def O1Sing03E1Minus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5) ∧ normG Q x 0 + normG Q x 3 = 0) → False

/-- **`E1` with `g0 ^ 2 + g0 g3 + g3 ^ 2 = 0`** at every nondegenerate point. -/
def O1Sing03E1Cyc3 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5) ∧
      normG Q x 0 ^ 2 + normG Q x 0 * normG Q x 3 + normG Q x 3 ^ 2 = 0) → False

/-- **`E1`, the pin case**: type `E1` at every nondegenerate point, minimal order `r = 2`, and
on the nonvanishing locus of a nonzero polynomial `F`: nondegeneracy, `c1 ≠ 0`, the three
inequalities in `g`, the pin form `Dr = α (X (singV 1) - X (singV 2)) ^ 2` with `α ≠ 0`, and
the pole equalities `poleC 0 = poleC 1`, `poleC 3 = poleC 4`. -/
def O1Sing03E1Pin [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, (h : SingData Q) → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5)) →
    globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 = 2 →
    (∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      NondegOnW3 Q {0, 3} x ∧ normC Q x 1 ≠ 0 ∧ normG Q x 0 ≠ normG Q x 3 ∧
      normG Q x 0 + normG Q x 3 ≠ 0 ∧
      normG Q x 0 ^ 2 + normG Q x 0 * normG Q x 3 + normG Q x 3 ^ 2 ≠ 0 ∧
      (∃ α : K, α ≠ 0 ∧ homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) =
        C α * (X (singV 1) - X (singV 2)) ^ 2) ∧
      (∀ η : Vertex 5 → K, poleCSing Q x 0 η = poleCSing Q x 1 η ∧
        poleCSing Q x 3 η = poleCSing Q x 4 η)) → False

variable {K}

/-- The cyclotomic combination of the cleared `W₃` gradients evaluates to `κ ^ 2` times the same
combination of the normalized ones. -/
theorem s03_eval_cyc3 {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) :
    eval x (s03H Q (lagW3 0) ^ 2 + s03H Q (lagW3 0) * s03H Q (lagW3 3) + s03H Q (lagW3 3) ^ 2) =
      (-(eval (midTriple x) (allDegAlpha Q) ^ s03D Q * eval x (allDegA Q))) ^ 2 *
        (normG Q x 0 ^ 2 + normG Q x 0 * normG Q x 3 + normG Q x 3 ^ 2) := by
  have e0 : normG Q x 0 = s03N Q x (lagW3 0) := rfl
  have e3 : normG Q x 3 = s03N Q x (lagW3 3) := rfl
  rw [map_add, map_add, map_mul, map_pow, map_pow, s03_eval_H hα hA, s03_eval_H hα hA, e0, e3]
  ring

theorem s03_cyc3_iff {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) :
    eval x (s03H Q (lagW3 0) ^ 2 + s03H Q (lagW3 0) * s03H Q (lagW3 3) +
      s03H Q (lagW3 3) ^ 2) = 0 ↔
      normG Q x 0 ^ 2 + normG Q x 0 * normG Q x 3 + normG Q x 3 ^ 2 = 0 := by
  rw [s03_eval_cyc3 hα hA, mul_eq_zero, or_iff_right (pow_ne_zero _ (s03_kappa_ne hα hA))]

variable [IsAlgClosed K] [CharZero K]

/-- Pointwise application of the Branch 1 theorem `two03_branch1_r2_pin_and_poleC` at a
nondegenerate point of type `E1` of the cell `{0, 3}`. -/
theorem o1Sing03E1_pin_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (hg_ne : normG Q x 0 ≠ normG Q x 3) (hg_sum : normG Q x 0 + normG Q x 3 ≠ 0)
    (hg_cyc3 : normG Q x 0 ^ 2 + normG Q x 0 * normG Q x 3 + normG Q x 3 ^ 2 ≠ 0)
    (hnz : normC Q x 1 ≠ 0 ∨ normA Q x 2 ≠ 0) :
    normC Q x 1 ≠ 0 ∧ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 = 2 ∧
      (∃ α : K, α ≠ 0 ∧ homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) =
          C α * (X (singV 1) - X (singV 2)) ^ 2) ∧
      (∀ η : Vertex 5 → K, poleCSing Q x 0 η = poleCSing Q x 1 η ∧
        poleCSing Q x 3 η = poleCSing Q x 4 η) := by
  obtain ⟨hαx, hAx, hgx⟩ := hx
  obtain ⟨hc0, hc3, hc12, ha0, ha1, ha3, ha4, ha5⟩ := hE
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  exact two03_branch1_r2_pin_and_poleC (c := normC Q x) (a := normA Q x) (g := normG Q x)
    h hαx hAx hDr_ne (fun _ ↦ rfl)
    (tauUp_eq_tauMat_of_hW123 (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx))
    hc0 hc3 hc12 ha0 ha1 ha3 ha4 ha5
    (s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)))
    (s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly)
    (s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly)
    (s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 3 (by decide)))
    hg_ne hg_sum hg_cyc3 hnz

/-- **Residual type `E1` from five smaller statements**: the core `c = a = 0`, `g0 = ± g3`,
`g0 ^ 2 + g0 g3 + g3 ^ 2 = 0`, and the pin case `r = 2`. -/
theorem o1Sing03E1_of_pin (hCore : O1Sing03E1Core K) (hPlus : O1Sing03E1Plus K)
    (hMinus : O1Sing03E1Minus K) (hCyc3 : O1Sing03E1Cyc3 K) (hPin : O1Sing03E1Pin K) :
    O1Sing03E1 K := by
  intro Q h hT t1
  set H0 := s03H Q (lagW3 0) with hH0
  set H3 := s03H Q (lagW3 3) with hH3
  -- `g0 = g3`
  by_cases hd : H0 - H3 = 0
  · exact hPlus Q h hT fun x hx ↦ ⟨t1 x hx,
      (s03_H_sub_eq_zero_iff hx.1 hx.2.1 (lagW3 0) (lagW3 3)).mp (by rw [hd, map_zero])⟩
  -- `g0 = -g3`
  by_cases hs : H0 + H3 = 0
  · exact hMinus Q h hT fun x hx ↦ ⟨t1 x hx,
      (s03_H_add_eq_zero_iff hx.1 hx.2.1 (lagW3 0) (lagW3 3)).mp (by rw [hs, map_zero])⟩
  -- `g0 ^ 2 + g0 g3 + g3 ^ 2 = 0`
  by_cases hc : H0 ^ 2 + H0 * H3 + H3 ^ 2 = 0
  · exact hCyc3 Q h hT fun x hx ↦ ⟨t1 x hx,
      (s03_cyc3_iff hx.1 hx.2.1).mp (by rw [hc, map_zero])⟩
  -- the core `c = a = 0`
  by_cases hcore : s03H Q (singV 1) = 0 ∧ s03H Q (w2V 2) = 0
  · refine hCore Q h hT fun x hx ↦ ?_
    obtain ⟨hc0, hc3, hc12, ha0, ha1, ha3, ha4, ha5⟩ := t1 x hx
    have hc1 : normC Q x 1 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (singV 1)).mp (by rw [hcore.1, map_zero])
    have ha2 : normA Q x 2 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 2)).mp (by rw [hcore.2, map_zero])
    have hc2 : normC Q x 2 = 0 := by linear_combination hc12 - hc1
    refine ⟨fun p ↦ ?_, fun k ↦ ?_⟩
    · fin_cases p
      exacts [hc0, hc1, hc2, hc3]
    · fin_cases k
      exacts [ha0, ha1, ha2, ha3, ha4, ha5]
  -- the pin case
  obtain ⟨Hnz, hHnz, hHnz_spec⟩ : ∃ Hnz : MvPolynomial (Fin 4) K, Hnz ≠ 0 ∧
      ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x → eval x Hnz ≠ 0 →
        normC Q x 1 ≠ 0 ∨ normA Q x 2 ≠ 0 := by
    by_cases hs1 : s03H Q (singV 1) = 0
    · exact ⟨s03H Q (w2V 2), fun h2 ↦ hcore ⟨hs1, h2⟩, fun x hx he ↦
        Or.inr ((s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 2)).not.mp he)⟩
    · exact ⟨s03H Q (singV 1), hs1, fun x hx he ↦
        Or.inl ((s03_H_eq_zero_iff hx.1 hx.2.1 (singV 1)).not.mp he)⟩
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ :=
    exists_nonzero_poly_homogPartBT_globalMinOrder (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hDp4_ne : rename Fin.succ Dp ≠ 0 := fun h0 ↦
    hDp_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
      (h0.trans (map_zero _).symm))
  set F : MvPolynomial (Fin 4) K :=
    s03NPoly Q * (H0 - H3) * (H0 + H3) * (H0 ^ 2 + H0 * H3 + H3 ^ 2) * Hnz *
      rename Fin.succ Dp with hF
  have hF_ne : F ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (s03NPoly_ne_zero h hT) hd) hs) hc) hHnz) hDp4_ne
  have hpt : ∀ x : Fin 4 → K, eval x F ≠ 0 →
      NondegOnW3 Q {0, 3} x ∧ normG Q x 0 ≠ normG Q x 3 ∧ normG Q x 0 + normG Q x 3 ≠ 0 ∧
      normG Q x 0 ^ 2 + normG Q x 0 * normG Q x 3 + normG Q x 3 ^ 2 ≠ 0 ∧
      (normC Q x 1 ≠ 0 ∧ globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 = 2 ∧
        (∃ α : K, α ≠ 0 ∧ homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) =
            C α * (X (singV 1) - X (singV 2)) ^ 2) ∧
        (∀ η : Vertex 5 → K, poleCSing Q x 0 η = poleCSing Q x 1 η ∧
          poleCSing Q x 3 η = poleCSing Q x 4 η)) := by
    intro x hx
    rw [hF, map_mul, map_mul, map_mul, map_mul, map_mul] at hx
    simp only [mul_ne_zero_iff] at hx
    obtain ⟨⟨⟨⟨⟨hN, hDx⟩, hSx⟩, hCx⟩, hHx⟩, hRx⟩ := hx
    have hnd := s03_nondeg_of_eval hN
    have hg_ne : normG Q x 0 ≠ normG Q x 3 := fun e ↦
      hDx ((s03_H_sub_eq_zero_iff hnd.1 hnd.2.1 (lagW3 0) (lagW3 3)).mpr (sub_eq_zero.mpr e))
    have hg_sum : normG Q x 0 + normG Q x 3 ≠ 0 := fun e ↦
      hSx ((s03_H_add_eq_zero_iff hnd.1 hnd.2.1 (lagW3 0) (lagW3 3)).mpr e)
    have hg_cyc3 : normG Q x 0 ^ 2 + normG Q x 0 * normG Q x 3 + normG Q x 3 ^ 2 ≠ 0 := fun e ↦
      hCx ((s03_cyc3_iff hnd.1 hnd.2.1).mpr e)
    have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    rw [eval_rename, hmid] at hRx
    exact ⟨hnd, hg_ne, hg_sum, hg_cyc3, o1Sing03E1_pin_pt h hT hnd (t1 x hnd) (hDp_spec _ hRx)
      hg_ne hg_sum hg_cyc3 (hHnz_spec x hnd hHx)⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin 4 → K, eval x F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF_ne (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  have hr2 : globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 = 2 :=
    (hpt x₀ hx₀).2.2.2.2.2.1
  refine hPin Q h hT t1 hr2 ⟨F, hF_ne, fun x hx ↦ ?_⟩
  obtain ⟨hnd, hg_ne, hg_sum, hg_cyc3, hc1, -, hDr, hpole⟩ := hpt x hx
  rw [hr2] at hDr
  exact ⟨hnd, hc1, hg_ne, hg_sum, hg_cyc3, hDr, hpole⟩

/-- **The Sing cell `{0,3}` from its residual types, with `E1` split into five statements.** -/
theorem o1SingCell03_of_residual_pin
    (hCore : O1Sing03E1Core K) (hPlus : O1Sing03E1Plus K) (hMinus : O1Sing03E1Minus K)
    (hCyc3 : O1Sing03E1Cyc3 K) (hPin : O1Sing03E1Pin K)
    (hE2 : O1Sing03E2 K) (hE3p : O1Sing03E3Plus K) (hE3m : O1Sing03E3Minus K)
    (hE4 : O1Sing03E4 K) (hE5m : O1Sing03E5Minus K) (hE6p : O1Sing03E6Plus K)
    (hE6m : O1Sing03E6Minus K) (hE7 : O1Sing03E7 K) : O1SingCell03 K :=
  o1SingCell03_of_residual (o1Sing03E1_of_pin hCore hPlus hMinus hCyc3 hPin) hE2 hE3p hE3m hE4
    hE5m hE6p hE6m hE7

/-- **O1 master reduction with the Sing cell `{0,3}` replaced by thirteen residual statements**
(the five `E1` statements and the eight other residual types). The other twelve open cells (six
Sing, six DPV `r ≥ 2`) stay as hypotheses. -/
theorem not_isBHCCPoly_of_open_cells12_sing03_residual_pin
    (hCore : O1Sing03E1Core K) (hPlus : O1Sing03E1Plus K) (hMinus : O1Sing03E1Minus K)
    (hCyc3 : O1Sing03E1Cyc3 K) (hPin : O1Sing03E1Pin K)
    (hE2 : O1Sing03E2 K) (hE3p : O1Sing03E3Plus K) (hE3m : O1Sing03E3Minus K)
    (hE4 : O1Sing03E4 K) (hE5m : O1Sing03E5Minus K) (hE6p : O1Sing03E6Plus K)
    (hE6m : O1Sing03E6Minus K) (hE7 : O1Sing03E7 K)
    (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells13
    (o1SingCell03_of_residual_pin hCore hPlus hMinus hCyc3 hPin hE2 hE3p hE3m hE4 hE5m hE6p hE6m
      hE7)
    h02 h01 h12 h0 h1 hW3ZeroNonzero h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
