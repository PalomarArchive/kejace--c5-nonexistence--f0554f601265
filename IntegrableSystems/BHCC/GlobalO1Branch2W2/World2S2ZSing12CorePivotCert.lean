/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreMat

/-!
# Finite linear certificates for the multiaffine eigen spaces

`LinKernel` is the literal coefficient system. The matrices below are exact
transcriptions of Astra's saved eigen certificates. The statements in this
module concern these coefficient systems; their connection to the polynomial
pullbacks is a separate obligation. All pivot identities are explicit polynomial
linear combinations, with no determinant evaluation in Lean.

-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]

/-- A rectangular coefficient system, with its row equations left explicit. -/
def LinKernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (a : Fin n → K) : Prop :=
  ∀ i, ∑ j, A i j * a j = 0

/-- Astra's all-roots right-cubic residual contradiction. -/
theorem cubic_residual [CharZero K] {rho lam : K} (hl : lam ≠ 0)
    (h1 : -lam * (rho - 1) = 0) (h2 : (lam - rho)^2 = 0)
    (h3 : 2 * lam + rho^2 - rho = 0) : False := by
  have hr : rho = 1 := by
    have hh := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hl)
    linear_combination hh
  have he : lam - rho = 0 := eq_zero_of_pow_eq_zero h2
  have hl1 : lam = 1 := by linear_combination he + hr
  rw [hr, hl1] at h3
  norm_num at h3


#print axioms cubic_residual
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
