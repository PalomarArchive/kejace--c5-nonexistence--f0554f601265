/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Theorem LO-04 for the DPV cell `{0,3}`, `a = 0`: the linear map `M` on the ten slots

Definitions for the algebraic core of `docs/conjectures/o1-dpv-cell03-inf04.md`, section 3.

The ten slots `W₂ ∪ W₃` of an upper face are indexed by `Fin 10` in the order
`(w01, w02, w03, w12, w13, w23, l0, l1, l2, l3)` (`w_jk` the weight-two vertex `{j,k}`,
`l_q` the weight-three vertex `[4] \ {q}`), with the `W₃` slots scaled by `1 / g0`, so that the
first-order maps of the faces `0` and `4` at infinity depend only on `ρ = g3 / g0`.

`mSub ρ` is the substitution `u ↦ M u`, `M = P₄ P₀⁻¹`:
`M (w01, …, l3) = (w03, w13, w23, l2 - ρ w01, l1 - ρ w02, l0 - ρ w12,
  l0 - ρ w12 + ρ l3 - ρ² w01, l0, l1, l2)`.
Its characteristic polynomial is `(λ - 1)(λ² + ρ)(λ⁷ - ρ³)` and `det M = ρ⁴`.
`lam1 ρ = l0 + ρ l3 - ρ w12` is the invariant linear form (`λ₁ / g0²` in the note).

No theorem is proved here; the modules `…Cell03LO04Cubic`, `…Cell03LO04Main` and
`…Cell03LO04Bridge` use these definitions and prove the targets `NoHighSemiInv` and `LO04Fin10`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

open MvPolynomial

variable {K : Type*} [Field K]

/-- The substitution `u ↦ M u` on the ten slots `(w01, w02, w03, w12, w13, w23, l0, l1, l2, l3)`:
entry `i` is the linear form `(M u)_i`. -/
def mSub (ρ : K) : Fin 10 → MvPolynomial (Fin 10) K :=
  ![X 2, X 4, X 5, X 8 - C ρ * X 0, X 7 - C ρ * X 1, X 6 - C ρ * X 3,
    X 6 - C ρ * X 3 + C ρ * X 9 - C (ρ ^ 2) * X 0, X 6, X 7, X 8]

/-- The inverse substitution `u ↦ M⁻¹ u` (for `ρ ≠ 0`). -/
def mInvSub (ρ : K) : Fin 10 → MvPolynomial (Fin 10) K :=
  ![C ρ⁻¹ * (X 9 - X 3), C ρ⁻¹ * (X 8 - X 4), X 0, C ρ⁻¹ * (X 7 - X 5), X 1, X 2,
    X 7, X 8, X 9, X 9 - X 3 + C ρ⁻¹ * (X 6 - X 5)]

/-- The invariant linear form `λ₁ = l0 + ρ l3 - ρ w12` of `M`. -/
def lam1 (ρ : K) : MvPolynomial (Fin 10) K := X 6 + C ρ * X 9 - C ρ * X 3

/-- Multiaffine: degree at most one in every variable. -/
def IsMA (P : MvPolynomial (Fin 10) K) : Prop := ∀ i : Fin 10, P.degreeOf i ≤ 1

/-- `P` is a semi-invariant of `M` with character `κ`: `P(M u) = κ P(u)`. -/
def SemiInv (ρ κ : K) (P : MvPolynomial (Fin 10) K) : Prop :=
  aeval (mSub ρ) P = C κ * P

/-- **Target of `…Cell03LO04Cubic`.** No nonzero multiaffine semi-invariant of degree `≥ 3`
(the spaces `W_d`, `d ≥ 3`, of the note are zero). -/
def NoHighSemiInv (ρ : K) : Prop :=
  ∀ (κ : K) (P : MvPolynomial (Fin 10) K) (d : ℕ), 3 ≤ d → P.IsHomogeneous d → IsMA P →
    SemiInv ρ κ P → P = 0

/-- **Theorem LO-04 on the ten slots, for a coprime pair** (target of `…Cell03LO04Main`): two
nonzero coprime multiaffine forms `H`, `L` with `H(M u) L(u) = H(u) L(M u)` are `(c, 1)`,
`(c λ₁, 1)` or `(1, c λ₁)` up to a common scalar. -/
def LO04Fin10 (ρ : K) : Prop :=
  ∀ (H L : MvPolynomial (Fin 10) K) (k a : ℕ), H.IsHomogeneous k → L.IsHomogeneous a →
    H ≠ 0 → L ≠ 0 → IsMA H → IsMA L → IsRelPrime H L →
    aeval (mSub ρ) H * L = H * aeval (mSub ρ) L →
    (∃ c : K, H = C c * L) ∨ (∃ c : K, H = C c * lam1 ρ * L) ∨ (∃ c : K, C c * L = lam1 ρ * H)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04
