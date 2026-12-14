/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03SingRTot
public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03SingE1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResE12
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResExc

/-!
# O1 Sing cell `{0,3}`: the residual statements after the class step (`O1OpenAssembly03SingRes`)

Section 12 of `docs/conjectures/o1-sing03-close.md` in Lean, as far as it is formalized here.

* `s03_generic_pt`: a nondegenerate point off the zero set of a given nonzero polynomial, with
  `Dr ≠ 0` and some nonzero pole coefficient `π_v` (the dichotomy "generic point in a stratum or
  not" is decided by whether the defining polynomial vanishes identically).
* `o1Sing03E1Core`: the core `c = a = 0` is impossible (objective 12.6 (1)), from
  `excFin10_of_ne_zero` (every `ρ ≠ 0`, including `ρ = -1`).
* `O1Sing03E1PinAny`: `O1Sing03E1Pin` without the three conditions `g0 ≠ g3`, `g0 + g3 ≠ 0`,
  `g0² + g0 g3 + g3² ≠ 0` on the generic points. `o1Sing03E1_of_pinAny`: it implies `O1Sing03E1`
  (with the core); so `O1Sing03E1Plus`, `Minus`, `Cyc3` and `Pin` are replaced by one statement
  (objective 12.6 (4)).
* `O1Sing03E5Plus`: type `E5` with `g0 = g3` (the stratum `a2 ≡ 0` of `E2`).
  `o1Sing03E2_of_e5Plus`: `O1Sing03E2` from it (objective 12.6 (2); the stratum `a2 ≢ 0` closes
  by the class step).
* `not_isBHCCPoly_of_open_cells12_sing03_residual_res`: the O1 master reduction whose Sing `{0,3}`
  hypotheses are `O1Sing03E1PinAny`, `O1Sing03E5Plus`, `E3Plus`, `E3Minus`, `E5Minus`, `E6Plus`,
  `E6Minus`.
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

/-- **`E1` off the core, with only the pin data at generic points** (no condition on `ρ`). -/
def O1Sing03E1PinAny [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, (h : SingData Q) → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5)) →
    globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1 = 2 →
    (∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      NondegOnW3 Q {0, 3} x ∧ normC Q x 1 ≠ 0 ∧
      (∃ α : K, α ≠ 0 ∧ homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) =
        C α * (X (singV 1) - X (singV 2)) ^ 2) ∧
      (∀ η : Vertex 5 → K, poleCSing Q x 0 η = poleCSing Q x 1 η ∧
        poleCSing Q x 3 η = poleCSing Q x 4 η)) → False

/-- **Residual type `E5` at `g 0 = g 3`** (`c = 0`, `a = (0, a1, 0, -a1, a1, 0)`, `g0 = g3`). -/
def O1Sing03E5Plus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) ∧
        normG Q x 0 - normG Q x 3 = 0) → False

variable {K} [IsAlgClosed K] [CharZero K]

/-- **Generic points as a polynomial condition**: off the zero set of a nonzero polynomial `F`
every point is nondegenerate, off the zero set of `E`, with `Dr ≠ 0` and some `π_v ≠ 0`. -/
theorem s03_generic_poly {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {E : MvPolynomial (Fin 4) K} (hE : E ≠ 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      NondegOnW3 Q {0, 3} x ∧ eval x E ≠ 0 ∧
      homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0 ∧
      ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ s03Pi Q x v ≠ 0 := by
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ :=
    exists_nonzero_poly_homogPartBT_globalMinOrder (allDegCandidate_of_isBHCCPoly h.hQ).1
  obtain ⟨v0, hv0b, hv0t, hθ⟩ := s03_exists_poleTheta_ne h
  have hren (P : MvPolynomial (Fin 3) K) (hP : P ≠ 0) : rename Fin.succ P ≠ 0 := fun h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
      (h0.trans (map_zero _).symm))
  refine ⟨s03NPoly Q * E * rename Fin.succ Dp * rename Fin.succ (poleThetaPoly Q v0),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (s03NPoly_ne_zero h hT) hE) (hren _ hDp_ne))
      (hren _ hθ), fun x hx ↦ ?_⟩
  rw [map_mul, map_mul, map_mul] at hx
  simp only [mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hN, hEx⟩, hRx⟩, hθx⟩ := hx
  have hnd := s03_nondeg_of_eval hN
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  rw [eval_rename, hmid] at hRx hθx
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  exact ⟨hnd, hEx, hDp_spec _ hRx, v0, hv0b, hv0t, s03Pi_ne_of_poleTheta hMA hnd.1 hθx⟩

/-- **A generic point**: off the zero set of a nonzero polynomial `E`, nondegenerate, with
`Dr ≠ 0` and some nonzero pole coefficient. -/
theorem s03_generic_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {E : MvPolynomial (Fin 4) K} (hE : E ≠ 0) :
    ∃ x : Fin 4 → K, NondegOnW3 Q {0, 3} x ∧ eval x E ≠ 0 ∧
      homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0 ∧
      ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ s03Pi Q x v ≠ 0 := by
  obtain ⟨F, hF, hspec⟩ := s03_generic_poly h hT hE
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, eval x F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  exact ⟨x, hspec x hx⟩

/-- **The core `c = a = 0` from the ten-slot structure statement at `ρ = -1`.** -/
theorem o1Sing03E1Core_of_excFin10 (hm1 : Cell03Exc.ExcFin10 (-1 : K)) : O1Sing03E1Core K := by
  intro Q h hT hcore
  obtain ⟨x, hx, -, hDr, hπ⟩ := s03_generic_pt h hT (E := 1) one_ne_zero
  obtain ⟨hc, ha⟩ := hcore x hx
  have hg0 : normG Q x 0 ≠ 0 :=
    s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hx.1 hx.2.1 (hx.2.2 0 (by decide))
  have hg3 : normG Q x 3 ≠ 0 :=
    s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hx.1 hx.2.1 (hx.2.2 3 (by decide))
  have hexc : Cell03Exc.ExcFin10 (normG Q x 3 / normG Q x 0) := by
    by_cases hρ : normG Q x 3 / normG Q x 0 = -1
    · rw [hρ]; exact hm1
    · exact Cell03Exc.excFin10 (div_ne_zero hg3 hg0) hρ
  exact s03_core_pt h hT hx hc ha hexc hπ hDr

/-- **The `E1` core `c = a = 0` is impossible** (for every `ρ = g3 / g0 ≠ 0`, with
`excFin10_of_ne_zero`, which covers `ρ = -1` through `noHighSemiInv_neg_one`). -/
theorem o1Sing03E1Core : O1Sing03E1Core K :=
  o1Sing03E1Core_of_excFin10 (Cell03Exc.excFin10_of_ne_zero (neg_ne_zero.mpr one_ne_zero))

/-- **`E1` from `O1Sing03E1PinAny`** (the core is `o1Sing03E1Core`; the closure of `{0, 4}` is
`λ₁⊥` off the core for every `ρ ≠ 0`, so no case split on `ρ` is needed). -/
theorem o1Sing03E1_of_pinAny (hPin : O1Sing03E1PinAny K) : O1Sing03E1 K := by
  intro Q h hT t1
  by_cases hcore : s03H Q (singV 1) = 0 ∧ s03H Q (w2V 2) = 0
  · refine o1Sing03E1Core Q h hT fun x hx ↦ ?_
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
  obtain ⟨Hnz, hHnz, hHnz_spec⟩ : ∃ Hnz : MvPolynomial (Fin 4) K, Hnz ≠ 0 ∧
      ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x → eval x Hnz ≠ 0 →
        normC Q x 1 ≠ 0 ∨ normA Q x 2 ≠ 0 := by
    by_cases hs1 : s03H Q (singV 1) = 0
    · exact ⟨s03H Q (w2V 2), fun h2 ↦ hcore ⟨hs1, h2⟩, fun x hx he ↦
        Or.inr ((s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 2)).not.mp he)⟩
    · exact ⟨s03H Q (singV 1), hs1, fun x hx he ↦
        Or.inl ((s03_H_eq_zero_iff hx.1 hx.2.1 (singV 1)).not.mp he)⟩
  obtain ⟨F, hF, hspec⟩ := s03_generic_poly h hT hHnz
  have hpt (x : Fin 4 → K) (hx : eval x F ≠ 0) := by
    obtain ⟨hnd, hEx, hDr, hπ⟩ := hspec x hx
    exact And.intro hnd (s03_E1_pt h hT hnd (t1 x hnd) (hHnz_spec x hnd hEx) hπ hDr)
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin 4 → K, eval x F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  have hr2 := (hpt x₀ hx₀).2.2.1
  refine hPin Q h hT t1 hr2 ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨hnd, hc1, -, hDr, hpole⟩ := hpt x hx
  rw [hr2] at hDr
  exact ⟨hnd, hc1, hDr, hpole⟩

/-- **Residual type `E2` from `E5` at `g0 = g3`**: on the stratum `a2 ≢ 0` the class step closes
`E2` (`s03_E2_pt`); on `a2 ≡ 0` the type is `E5` with `g0 = g3`. -/
theorem o1Sing03E2_of_e5Plus (hE5p : O1Sing03E5Plus K) : O1Sing03E2 K := by
  intro Q h hT t2
  by_cases ha : s03H Q (w2V 2) = 0
  · refine hE5p Q h hT fun x hx ↦ ?_
    obtain ⟨hg, hc0, hc1, hc2, hc3, ha0, ha5, ha41, ha31⟩ := t2 x hx
    have ha2 : normA Q x 2 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 2)).mp (by rw [ha, map_zero])
    exact ⟨⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩, hg⟩
  obtain ⟨x, hnd, hE, hDr, hπ⟩ := s03_generic_pt h hT ha
  exact s03_E2_pt h hT hnd (t2 x hnd) ((s03_H_eq_zero_iff hnd.1 hnd.2.1 (w2V 2)).not.mp hE) hπ hDr

/-- **O1 master reduction, Sing cell `{0,3}` after the class step.** Its Sing `{0,3}` hypotheses
are `O1Sing03E1PinAny`, `O1Sing03E5Plus`, `E3Plus`, `E3Minus`, `E5Minus`, `E6Plus`, `E6Minus`
(the core, `E4`, `E7` and the `E2` stratum `a2 ≢ 0` are proved). The other twelve open cells stay
as hypotheses. -/
theorem not_isBHCCPoly_of_open_cells12_sing03_residual_res
    (hPinAny : O1Sing03E1PinAny K) (hE5p : O1Sing03E5Plus K)
    (hE3p : O1Sing03E3Plus K) (hE3m : O1Sing03E3Minus K)
    (hE5m : O1Sing03E5Minus K) (hE6p : O1Sing03E6Plus K) (hE6m : O1Sing03E6Minus K)
    (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells12_sing03_residual
    (o1Sing03E1_of_pinAny hPinAny) (o1Sing03E2_of_e5Plus hE5p) hE3p hE3m
    (o1Sing03E4_of_core o1Sing03E1Core) hE5m hE6p hE6m (o1Sing03E7_of_core o1Sing03E1Core)
    h02 h01 h12 h0 h1 hW3ZeroNonzero h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1

