/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly12
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Type

/-!
# O1 Sing cell `{0,2}`: reduction to the exceptional locus `F1 ∪ … ∪ F7` (`O1OpenAssembly02Sing`)

The open cell `O1SingCell02` is **not closed** here. It is reduced, with kernel-checked proofs, to
seven smaller open statements, one per component of the exceptional locus `E02` of the
normalized gradient `(c, a, g) = (normC Q x, normA Q x, normG Q x)`, and to one open chart of the
certificate cover:

1. `S2Z.singData_two02_exc` (`World2S2ZSing02Main`): at every nondegenerate `x` the gradient lies
   in `F1 ∪ … ∪ F7` (`S2Z.S02ExcP`). Off this locus a set of onto faces has a kill of
   `SingData.hS2Z`: a full closure (K1) or a closure containing every vector that vanishes on the
   same-lift slots `U_same(S)` (K3, `S2Z.false_of_sing_sameLift_dual`). The case tree has 365
   dual closure certificates on eighteen charts of `CertTwo02Locus`: the twelve rational charts of
   `scripts/cas/o1-singcells/cover02.py`, the two algebraic pieces (`t ^ 2 - t + 1 = 0`,
   `i ^ 2 = -1`) and four charts of the zero set of the nonlinear factor of chart `B4b1`
   (`B4b1c1s`, `B4b1cc`, the scaled chart `B4b1nl` and its nonlinear node `B4b1nlg`).
2. `S2Z.s02_singData_two02_single_type` (`World2S2ZSing02Type`): one of the seven types holds at
   every nondegenerate `x`.

The seven residual statements `O1Sing02F1 … O1Sing02F7` each follow from `O1SingCell02`
(`o1Sing02Residuals_of_cell`), so the reduction is an equivalence. The
informal status of the seven types (F3 … F7 and most of F2 closed by Theorems SU / RL, F1 and the
one-face stratum open) is in `docs/conjectures/o1-sing02-close.md`, sections 10-13.

* `o1SingCell02_of_residual`: the seven residual statements imply
  `O1SingCell02`.
* `not_isBHCCPoly_of_open_cells12_sing02_residual`: `not_isBHCCPoly_of_open_cells12` with `h02`
  replaced by these seven statements.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable (K : Type*) [Field K]

/-- **Residual type `F1`** (`ZB2.1`): `c = 0`, `a = a0 e_{w23} + a1 e_{w13}` at every
nondegenerate `x`. -/
def O1Sing02F1 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 2) (normA Q x 3)
        (normA Q x 4) (normA Q x 5)) → False

/-- **Residual type `F2`** (`ZB1.1.1`): `c = c1 (e_{s1} - e_{s3})`, `a = a1 e_{w13}` at every
nondegenerate `x`. -/
def O1Sing02F2 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 2)
        (normA Q x 3) (normA Q x 4) (normA Q x 5)) → False

/-- **Residual type `F3`** (`ZB5c.1.2`): `g 2 = -g 0`, `c = 0`, `a = a1 (e_{w13} - e_{w03})`. -/
def O1Sing02F3 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) →
    False

/-- **Residual type `F4`** (`ZB5a.1.2.1`): `g 2 = -g 0`, `c = c2 (e_{s2} - e_{s3})`,
`a = a1 (e_{w13} - e_{w12})`. -/
def O1Sing02F4 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) →
    False

/-- **Residual type `F5`** (`ZB5a.2.2.1`): `g 2 = -g 0`, `c = c0 (e_{s0} - e_{s1})`, `a = 0`. -/
def O1Sing02F5 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) →
    False

/-- **Residual type `F6`** (`ZB4a.1.3.2.2`): `g 2 = g 0`, `c = c2 (e_{s2} - e_{s3})`, `a = 0`. -/
def O1Sing02F6 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) →
    False

/-- **Residual type `F7`** (`ZB5a.1.3.2.1`): `g 2 = -g 0`, `c = c0 (e_{s0} + e_{s1} - 2 e_{s2})`,
`a = 0`. -/
def O1Sing02F7 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) →
    False

variable {K}
variable [IsAlgClosed K] [CharZero K]

/-- **The Sing cell `{0,2}` from its seven residual types**. -/
theorem o1SingCell02_of_residual
    (hF1 : O1Sing02F1 K) (hF2 : O1Sing02F2 K) (hF3 : O1Sing02F3 K) (hF4 : O1Sing02F4 K)
    (hF5 : O1Sing02F5 K) (hF6 : O1Sing02F6 K) (hF7 : O1Sing02F7 K) :
    O1SingCell02 K := by
  intro Q h hT _
  rcases s02_singData_two02_single_type h hT (fun x hx ↦ singData_two02_exc h hT x hx) with
    t1 | t2 | t3 | t4 | t5 | t6 | t7
  · exact hF1 Q h hT t1
  · exact hF2 Q h hT t2
  · exact hF3 Q h hT t3
  · exact hF4 Q h hT t4
  · exact hF5 Q h hT t5
  · exact hF6 Q h hT t6
  · exact hF7 Q h hT t7

omit [IsAlgClosed K] [CharZero K] in
/-- **The reduction loses nothing**: each residual statement follows from `O1SingCell02` and the
committed certificate `singData_two02_cert`. -/
theorem o1Sing02Residuals_of_cell [IsAlgClosed K] [CharZero K] (h02 : O1SingCell02 K) :
    O1Sing02F1 K ∧ O1Sing02F2 K ∧ O1Sing02F3 K ∧ O1Sing02F4 K ∧ O1Sing02F5 K ∧
      O1Sing02F6 K ∧ O1Sing02F7 K :=
  ⟨fun Q h hT _ ↦ h02 Q h hT (singData_two02_cert h hT),
    fun Q h hT _ ↦ h02 Q h hT (singData_two02_cert h hT),
    fun Q h hT _ ↦ h02 Q h hT (singData_two02_cert h hT),
    fun Q h hT _ ↦ h02 Q h hT (singData_two02_cert h hT),
    fun Q h hT _ ↦ h02 Q h hT (singData_two02_cert h hT),
    fun Q h hT _ ↦ h02 Q h hT (singData_two02_cert h hT),
    fun Q h hT _ ↦ h02 Q h hT (singData_two02_cert h hT)⟩

/-- **O1 master reduction with the Sing cell `{0,2}` replaced by its residual types.**
`not_isBHCCPoly_of_open_cells12` with `h02` discharged by `o1SingCell02_of_residual`. The other
eleven open cells (five Sing, six DPV `r ≥ 2`) stay as hypotheses. -/
theorem not_isBHCCPoly_of_open_cells12_sing02_residual
    (hF1 : O1Sing02F1 K) (hF2 : O1Sing02F2 K) (hF3 : O1Sing02F3 K) (hF4 : O1Sing02F4 K)
    (hF5 : O1Sing02F5 K) (hF6 : O1Sing02F6 K) (hF7 : O1Sing02F7 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells12
    (o1SingCell02_of_residual hF1 hF2 hF3 hF4 hF5 hF6 hF7)
    h01 h12 h0 h1 hW3ZeroNonzero h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
