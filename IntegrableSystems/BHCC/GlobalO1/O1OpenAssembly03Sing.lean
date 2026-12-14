/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly13
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Type

/-!
# O1 Sing cell `{0,3}`: reduction to nine residual types (`O1OpenAssembly03Sing`)

The open cell `O1SingCell03` is **not closed** here. It is reduced, with kernel-checked proofs, to
nine smaller open statements, one per residual type of the normalized gradient
`(c, a, g) = (normC Q x, normA Q x, normG Q x)`:

1. `S2Z.singData_two03_exc` (`World2S2ZSing03Main`): at every nondegenerate `x` the gradient lies
   in the exceptional locus `E1 ∪ … ∪ E7` (`S2Z.S03ExcP`). Off this locus a set of onto faces has a
   full invariance closure (100 dual closure certificates on eight polynomial charts of
   `CertTwo03Locus`), which contradicts `SingData.hS2Z`. So the Lean case tree proves that
   `E1 … E7` exhaust the exceptional locus.
2. `S2Z.s03_singData_two03_single_type` (`World2S2ZSing03Type`): one of the seven types holds at
   every nondegenerate `x` (the types are linear conditions on the gradient, and a product of
   nonzero polynomials is nonzero).
3. `S2Z.s03_singData_two03_branch2_rho`: on `E3`, `E5`, `E6` the committed theorem
   `false_of_two03_branch2_ne_zero` leaves only `c = a = 0` (inside `E1`), `g 0 ≡ g 3` or
   `g 0 ≡ -g 3`.

The nine residual statements are `O1Sing03E1`, `O1Sing03E2`, `O1Sing03E3Plus`, `O1Sing03E3Minus`,
`O1Sing03E4`, `O1Sing03E5Minus`, `O1Sing03E6Plus`, `O1Sing03E6Minus`, `O1Sing03E7`. Each follows
from `O1SingCell03` (`o1Sing03Residuals_of_cell`), so the reduction loses nothing. Their informal
status is recorded in `docs/conjectures/o1-sing03-close.md`.

* `o1SingCell03_of_residual`: the nine residual statements imply `O1SingCell03`.
* `not_isBHCCPoly_of_open_cells12_sing03_residual`: `not_isBHCCPoly_of_open_cells13` with `h03`
  replaced by the nine residual statements.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable (K : Type*) [Field K]

/-- **Residual type `E1`**: `c = (0, c1, -c1, 0)`, `a = a2 e_{w12}` at every nondegenerate `x`
(this contains the core `c = a = 0`). -/
def O1Sing03E1 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5)) → False

/-- **Residual type `E2`**: `g 0 = g 3`, `c = 0`, `a = (0, a1, a2, -a1, a1, 0)` at every
nondegenerate `x`. -/
def O1Sing03E2 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3)) → False

/-- **Residual type `E3` at `g 0 = g 3`**: `c = (c0, 0, 0, -c0)`, `a = a3 e_{w03}`, `g 0 = g 3`
at every nondegenerate `x`. -/
def O1Sing03E3Plus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 4) (normA Q x 5) ∧ normG Q x 0 - normG Q x 3 = 0) → False

/-- **Residual type `E3` at `g 0 = -g 3`**. -/
def O1Sing03E3Minus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 4) (normA Q x 5) ∧ normG Q x 0 + normG Q x 3 = 0) → False

/-- **Residual type `E4`**: `g 0 = g 3`, `c = 0`, `a = (0, a1, 0, 0, -a1, 0)` at every
nondegenerate `x`. -/
def O1Sing03E4 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3)) →
    False

/-- **Residual type `E5` at `g 0 = -g 3`**: `c = 0`, `a = (0, a1, 0, -a1, a1, 0)`, `g 0 = -g 3`
at every nondegenerate `x`. (`E5` at `g 0 = g 3` is inside `E2`.) -/
def O1Sing03E5Minus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) ∧
        normG Q x 0 + normG Q x 3 = 0) → False

/-- **Residual type `E6` at `g 0 = g 3`**: `c = 0`, `a = (0, a1, 0, 0, a1, 0)`, `g 0 = g 3` at
every nondegenerate `x`. -/
def O1Sing03E6Plus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) ∧
        normG Q x 0 - normG Q x 3 = 0) → False

/-- **Residual type `E6` at `g 0 = -g 3`**. -/
def O1Sing03E6Minus : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) ∧
        normG Q x 0 + normG Q x 3 = 0) → False

/-- **Residual type `E7`**: `g 0 = -g 3`, `c = 0`, `a = (0, a1, 0, 0, -a1, 0)` at every
nondegenerate `x`. -/
def O1Sing03E7 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03E7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3)) →
    False

variable {K}
variable [IsAlgClosed K] [CharZero K]

/-- **The Sing cell `{0,3}` from its nine residual types.** -/
theorem o1SingCell03_of_residual
    (hE1 : O1Sing03E1 K) (hE2 : O1Sing03E2 K) (hE3p : O1Sing03E3Plus K)
    (hE3m : O1Sing03E3Minus K) (hE4 : O1Sing03E4 K) (hE5m : O1Sing03E5Minus K)
    (hE6p : O1Sing03E6Plus K) (hE6m : O1Sing03E6Minus K) (hE7 : O1Sing03E7 K) :
    O1SingCell03 K := by
  intro Q h hT _
  rcases s03_singData_two03_single_type h hT (fun x hx ↦ singData_two03_exc h hT x hx) with
    t1 | t2 | t3 | t4 | t5 | t6 | t7
  · exact hE1 Q h hT t1
  · exact hE2 Q h hT t2
  · -- `E3`
    have hB2 : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
        normC Q x 1 = 0 ∧ normC Q x 2 = 0 ∧ normC Q x 0 + normC Q x 3 = 0 ∧ normA Q x 0 = 0 ∧
        normA Q x 2 = 0 ∧ normA Q x 5 = 0 ∧ normA Q x 1 = normA Q x 4 := fun x hx ↦ by
      obtain ⟨hc1, hc2, hc03, ha0, ha1, ha2, ha4, ha5⟩ := t3 x hx
      exact ⟨hc1, hc2, hc03, ha0, ha2, ha5, by rw [ha1, ha4]⟩
    rcases s03_singData_two03_branch2_rho h hT hB2 with z | p | m
    · refine hE1 Q h hT fun x hx ↦ ?_
      obtain ⟨hc1, hc2, hc03, ha0, ha1, ha2, ha4, ha5⟩ := t3 x hx
      obtain ⟨hc0, -, ha3⟩ := z x hx
      exact ⟨hc0, by linear_combination hc03 - hc0, by linear_combination hc1 + hc2, ha0, ha1,
        ha3, ha4, ha5⟩
    · exact hE3p Q h hT fun x hx ↦ ⟨t3 x hx, p x hx⟩
    · exact hE3m Q h hT fun x hx ↦ ⟨t3 x hx, m x hx⟩
  · exact hE4 Q h hT t4
  · -- `E5`
    have hB2 : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
        normC Q x 1 = 0 ∧ normC Q x 2 = 0 ∧ normC Q x 0 + normC Q x 3 = 0 ∧ normA Q x 0 = 0 ∧
        normA Q x 2 = 0 ∧ normA Q x 5 = 0 ∧ normA Q x 1 = normA Q x 4 := fun x hx ↦ by
      obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩ := t5 x hx
      exact ⟨hc1, hc2, by rw [hc0, hc3, add_zero], ha0, ha2, ha5, by linear_combination -ha41⟩
    rcases s03_singData_two03_branch2_rho h hT hB2 with z | p | m
    · refine hE1 Q h hT fun x hx ↦ ?_
      obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩ := t5 x hx
      obtain ⟨-, ha1, ha3⟩ := z x hx
      exact ⟨hc0, hc3, by rw [hc1, hc2, add_zero], ha0, ha1, ha3,
        by linear_combination ha41 + ha1, ha5⟩
    · refine hE2 Q h hT fun x hx ↦ ?_
      obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha5, ha41, ha31⟩ := t5 x hx
      exact ⟨p x hx, hc0, hc1, hc2, hc3, ha0, ha5, ha41, ha31⟩
    · exact hE5m Q h hT fun x hx ↦ ⟨t5 x hx, m x hx⟩
  · -- `E6`
    have hB2 : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
        normC Q x 1 = 0 ∧ normC Q x 2 = 0 ∧ normC Q x 0 + normC Q x 3 = 0 ∧ normA Q x 0 = 0 ∧
        normA Q x 2 = 0 ∧ normA Q x 5 = 0 ∧ normA Q x 1 = normA Q x 4 := fun x hx ↦ by
      obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := t6 x hx
      exact ⟨hc1, hc2, by rw [hc0, hc3, add_zero], ha0, ha2, ha5, by linear_combination -ha41⟩
    rcases s03_singData_two03_branch2_rho h hT hB2 with z | p | m
    · refine hE1 Q h hT fun x hx ↦ ?_
      obtain ⟨hc0, hc1, hc2, hc3, ha0, ha2, ha3, ha5, ha41⟩ := t6 x hx
      obtain ⟨-, ha1, -⟩ := z x hx
      exact ⟨hc0, hc3, by rw [hc1, hc2, add_zero], ha0, ha1, ha3,
        by linear_combination ha41 + ha1, ha5⟩
    · exact hE6p Q h hT fun x hx ↦ ⟨t6 x hx, p x hx⟩
    · exact hE6m Q h hT fun x hx ↦ ⟨t6 x hx, m x hx⟩
  · exact hE7 Q h hT t7

omit [IsAlgClosed K] [CharZero K] in
/-- **The reduction loses nothing**: each residual statement follows from `O1SingCell03` and the
committed certificate `singData_two03_cert`. -/
theorem o1Sing03Residuals_of_cell [IsAlgClosed K] [CharZero K] (h03 : O1SingCell03 K) :
    O1Sing03E1 K ∧ O1Sing03E2 K ∧ O1Sing03E3Plus K ∧ O1Sing03E3Minus K ∧ O1Sing03E4 K ∧
      O1Sing03E5Minus K ∧ O1Sing03E6Plus K ∧ O1Sing03E6Minus K ∧ O1Sing03E7 K :=
  ⟨fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT),
    fun Q h hT _ ↦ h03 Q h hT (singData_two03_cert h hT)⟩

/-- **O1 master reduction with the Sing cell `{0,3}` replaced by its nine residual types.**
`not_isBHCCPoly_of_open_cells13` with `h03` discharged by `o1SingCell03_of_residual`. The other
twelve open cells (six Sing, six DPV `r ≥ 2`) stay as hypotheses. -/
theorem not_isBHCCPoly_of_open_cells12_sing03_residual
    (hE1 : O1Sing03E1 K) (hE2 : O1Sing03E2 K) (hE3p : O1Sing03E3Plus K)
    (hE3m : O1Sing03E3Minus K) (hE4 : O1Sing03E4 K) (hE5m : O1Sing03E5Minus K)
    (hE6p : O1Sing03E6Plus K) (hE6m : O1Sing03E6Minus K) (hE7 : O1Sing03E7 K)
    (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells13
    (o1SingCell03_of_residual hE1 hE2 hE3p hE3m hE4 hE5m hE6p hE6m hE7)
    h02 h01 h12 h0 h1 hW3ZeroNonzero h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
