/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03SingPins
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegE3

/-!
# O1 Sing cell `{0,3}`: the pins by the regularity cascade (`O1OpenAssembly03SingReg`)

Section 14 of `docs/conjectures/o1-sing03-close.md` in Lean.

* `o1Sing03E1PinAny`: the statement `O1Sing03E1PinAny` (type `E1` off the core), by Theorem R
  (`sing_false_of_dualSpan_line`): at a generic point the faces `0`, `4` are onto and the closure
  of `{0, 4}` is the hyperplane `λ₁⊥` (`s03E1_dualSpan`). The pin data of the statement are not
  used; only `c1 ≠ 0` at one nondegenerate point is.
* `o1Sing03E1`: type `E1` is impossible (with the core `o1Sing03E1Core`).
* `o1Sing03E3Plus`, `o1Sing03E3Minus`: type `E3` at `g0 = g3` and at `g0 = -g3` is impossible, by
  Theorem M (`s03_E3p_false`, `s03_E3m_false`) at a nondegenerate point with `(c0, a3) ≠ (0, 0)`;
  if `c0` and `a3` vanish at every nondegenerate point the type is the core.
* `o1SingCell03`: the Sing cell `{0,3}` is closed, with `o1Sing03E5Plus`, `o1Sing03E5Minus`,
  `o1Sing03E6Plus`, `o1Sing03E6Minus` of `O1OpenAssembly03SingPins`.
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

/-- **Type `E1` off the core is impossible** (Theorem R on the faces `{0, 4}`). -/
theorem o1Sing03E1PinAny : O1Sing03E1PinAny K := by
  rintro Q h hT t1 - ⟨F, hF, hspec⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, eval x F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  obtain ⟨hnd, hc1, -, -⟩ := hspec x hx
  obtain ⟨hc0, hc3, hc12, ha0, ha1, ha3, ha4, ha5⟩ := t1 x hnd
  obtain ⟨hG, hg0, hg3⟩ := s03_hG h hT hnd
  have hc2 : normC Q x 2 = -normC Q x 1 := by linear_combination hc12
  rw [hc0, hc2, hc3, ha0, ha1, ha3, ha4, ha5] at hG
  exact sing_false_of_dualSpan_line h hnd.1 hnd.2.1 hG
    (s03Onto_face0 _ _ _ _ _ _ _ _ _ _ _ _ hg0) (s03Onto_face4 _ _ _ _ _ _ _ _ _ _ _ _ hg3)
    (s03E1Lam (normG Q x 0) (normG Q x 3))
    (s03E1_dualSpan _ _ _ _ hg0 hg3 (Or.inl hc1))

/-- **Residual type `E1` is impossible.** -/
theorem o1Sing03E1 : O1Sing03E1 K := o1Sing03E1_of_pinAny o1Sing03E1PinAny

/-- **A nondegenerate point of type `E3` off the core**, or the type is the core. -/
theorem s03_E3_good_point {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3})
    (t3 : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 4) (normA Q x 5)) :
    ∃ x : Fin 4 → K, NondegOnW3 Q {0, 3} x ∧ (normC Q x 0 ≠ 0 ∨ normA Q x 3 ≠ 0) := by
  by_cases hcore : s03H Q (singV 0) = 0 ∧ s03H Q (w2V 3) = 0
  · refine (o1Sing03E1Core Q h hT fun x hx ↦ ?_).elim
    obtain ⟨hc1, hc2, hc03, ha0, ha1, ha2, ha4, ha5⟩ := t3 x hx
    have hc0 : normC Q x 0 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (singV 0)).mp (by rw [hcore.1, map_zero])
    have ha3 : normA Q x 3 = 0 :=
      (s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 3)).mp (by rw [hcore.2, map_zero])
    have hc3 : normC Q x 3 = 0 := by linear_combination hc03 - hc0
    refine ⟨fun p ↦ ?_, fun k ↦ ?_⟩
    · fin_cases p
      exacts [hc0, hc1, hc2, hc3]
    · fin_cases k
      exacts [ha0, ha1, ha2, ha3, ha4, ha5]
  obtain ⟨Hnz, hHnz, hHnz_spec⟩ : ∃ Hnz : MvPolynomial (Fin 4) K, Hnz ≠ 0 ∧
      ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x → eval x Hnz ≠ 0 →
        normC Q x 0 ≠ 0 ∨ normA Q x 3 ≠ 0 := by
    by_cases hs0 : s03H Q (singV 0) = 0
    · exact ⟨s03H Q (w2V 3), fun h2 ↦ hcore ⟨hs0, h2⟩, fun x hx he ↦
        Or.inr ((s03_H_eq_zero_iff hx.1 hx.2.1 (w2V 3)).not.mp he)⟩
    · exact ⟨s03H Q (singV 0), hs0, fun x hx he ↦
        Or.inl ((s03_H_eq_zero_iff hx.1 hx.2.1 (singV 0)).not.mp he)⟩
  obtain ⟨F, hF, hspec⟩ := s03_generic_poly h hT hHnz
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, eval x F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  obtain ⟨hnd, hEx, -, -⟩ := hspec x hx
  exact ⟨x, hnd, hHnz_spec x hnd hEx⟩

/-- **Residual type `E3` at `g0 = g3` is impossible** (Theorem M). -/
theorem o1Sing03E3Plus : O1Sing03E3Plus K := by
  intro Q h hT t3
  obtain ⟨x, hnd, hnz⟩ := s03_E3_good_point h hT fun x hx ↦ (t3 x hx).1
  exact s03_E3p_false h hT hnd (t3 x hnd).1 (t3 x hnd).2 hnz

/-- **Residual type `E3` at `g0 = -g3` is impossible** (Theorem M). -/
theorem o1Sing03E3Minus : O1Sing03E3Minus K := by
  intro Q h hT t3
  obtain ⟨x, hnd, hnz⟩ := s03_E3_good_point h hT fun x hx ↦ (t3 x hx).1
  exact s03_E3m_false h hT hnd (t3 x hnd).1 (t3 x hnd).2 hnz

/-- **The Sing cell `{0,3}` is closed.** -/
theorem o1SingCell03 : O1SingCell03 K :=
  o1SingCell03_of_residual o1Sing03E1 (o1Sing03E2_of_e5Plus o1Sing03E5Plus) o1Sing03E3Plus
    o1Sing03E3Minus (o1Sing03E4_of_core o1Sing03E1Core) o1Sing03E5Minus o1Sing03E6Plus
    o1Sing03E6Minus (o1Sing03E7_of_core o1Sing03E1Core)

end IntegrableSystems.BHCC.GlobalO1
