/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CorePivot0

/-!
# Actual pullback equations on the saved squarefree kernel basis, degree 1

The form is the exact difference-of-squarefree-monomials basis in the verified
certificate. Coefficient equations are extracted from the actual pullback identity
by finite polarization of a homogeneous form. The factorial multipliers are
nonzero in characteristic zero. Relating this displayed basis to arbitrary
members of `MA_r(W) ∩ I(T Sigma12)` is not asserted by this module.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]

def eigenForm0_1 (a : Fin 2 → K) (y : Fin 15 → K) : K :=
  a 0 * (1 * ((y 5)) + (-1) * ((y 6))) + a 1 * (1 * ((y 13)) + (-1) * ((y 12)))

theorem eigenForm0_1_zero [CharZero K]
    {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0) (a : Fin 2 → K)
    (hp0 : ∀ x, eigenForm0_1 a (J rho 0 *ᵥ x) = lam * eigenForm0_1 a (J rho 2 *ᵥ x))
    (hp1 : ∀ x, eigenForm0_1 a (J rho 1 *ᵥ x) = lam * eigenForm0_1 a (J rho 2 *ᵥ x)) : a = 0 := by
  have h1 : (-1) * a 0 = 0 := by
    have v0 := hp0 (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    rw [act_0, act_2] at v0
    change a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (0 : K)))) + a 1 * (1 * ((rho * (0 : K) + 1 * (0 : K))) + (-1) * ((rho * (0 : K) + 1 * (0 : K)))) = lam * (a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (0 : K)))) + a 1 * (1 * ((rho * (0 : K) + 1 * (0 : K))) + (-1) * ((rho * (0 : K) + 1 * (0 : K))))) at v0
    have v1 := hp0 (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0])
    rw [act_0, act_2] at v1
    change a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (1 : K)))) + a 1 * (1 * ((rho * (0 : K) + 1 * (0 : K))) + (-1) * ((rho * (0 : K) + 1 * (0 : K)))) = lam * (a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (0 : K)))) + a 1 * (1 * ((rho * (0 : K) + 1 * (0 : K))) + (-1) * ((rho * (0 : K) + 1 * (0 : K))))) at v1
    have hh : (1 : K) * ((-1) * a 0) = 0 := by
      linear_combination (-1) * v0 + 1 * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h2 : ((-1) * lam * rho) * a 1 = 0 := by
    have v0 := hp0 (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    rw [act_0, act_2] at v0
    change a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (0 : K)))) + a 1 * (1 * ((rho * (0 : K) + 1 * (0 : K))) + (-1) * ((rho * (0 : K) + 1 * (0 : K)))) = lam * (a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (0 : K)))) + a 1 * (1 * ((rho * (0 : K) + 1 * (0 : K))) + (-1) * ((rho * (0 : K) + 1 * (0 : K))))) at v0
    have v1 := hp0 (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])
    rw [act_0, act_2] at v1
    change a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (0 : K)))) + a 1 * (1 * ((rho * (1 : K) + 1 * (0 : K))) + (-1) * ((rho * (1 : K) + 1 * (0 : K)))) = lam * (a 0 * (1 * ((1 * (0 : K))) + (-1) * ((1 * (0 : K)))) + a 1 * (1 * ((rho * (1 : K) + 1 * (0 : K))) + (-1) * ((rho * (0 : K) + 1 * (0 : K))))) at v1
    have hh : (1 : K) * (((-1) * lam * rho) * a 1) = 0 := by
      linear_combination (-1) * v0 + 1 * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have p0 : 1 * a 0 = 0 := by
    linear_combination (-1) * h1
  have z0 : a 0 = 0 := (mul_eq_zero.mp p0).resolve_left (by simp [hr, hl])
  have p1 : (lam * rho) * a 1 = 0 := by
    linear_combination (-1) * h2
  have z1 : a 1 = 0 := (mul_eq_zero.mp p1).resolve_left (by simp [hr, hl])
  funext j
  fin_cases j <;> assumption


#print axioms eigenForm0_1_zero
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
