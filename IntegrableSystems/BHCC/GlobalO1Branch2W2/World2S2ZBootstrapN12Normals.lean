/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinks

/-!
# N12: private Jacobian and the algebraic normal obstruction

These are algebraic parts of Astra's N12 blueprint. This module does not prove
VAN implies the existence of the common height-one lower-image prime. That requires
the rational chart, component-preservation, and lower-projection arguments.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial Matrix
variable {K : Type*} [Field K]

/-- The alternative private coordinates, in canonical initial-column order:
`y2, y034, y024, y023`. -/
def n12PrivateColumn : Fin 4 → Fin 26 := ![3, 21, 20, 19]

/-- The four lag rows of face one against the alternative private columns. -/
def n12PrivateJacobian (ν : Fin 15 → K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ tauMat (fun _ ↦ ν) 1 ⟨11 + i.val, by omega⟩ (n12PrivateColumn j)

/-- Exact ordered-face enumeration. The two off-diagonal `s2` entries are retained. -/
theorem n12_private_chart_jacobian (ν : Fin 15 → K) :
    n12PrivateJacobian ν =
      !![ν 2, 0, 0, 0; 0, ν 12, 0, 0; ν 3, 0, ν 12, 0; ν 3, 0, 0, ν 12] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The private determinant at a layered point is exactly `c1*g1^3`. -/
theorem n12_private_det (ν : Fin 15 → K) :
    (n12PrivateJacobian ν).det = ν 2 * (ν 12) ^ 3 := by
  rw [n12_private_chart_jacobian, det_fin_four_ce]
  simp [pow_succ, mul_assoc]

/-- The private minor is nonzero on the N12 support. -/
theorem n12_private_det_ne_zero (ν : Fin 15 → K) (hc : ν 2 ≠ 0) (hg : ν 12 ≠ 0) :
    (n12PrivateJacobian ν).det ≠ 0 := by
  rw [n12_private_det]
  exact mul_ne_zero hc (pow_ne_zero 3 hg)

/-- First lower hypersurface normal from the N12 slot readings. -/
def n12NormalA (c1 a12 a13 g0 : K) : Fin 15 → K :=
  ![0, -c1, c1, 0, 0, 0, a13, a12, -a13, -a12, 0, g0, -g0, 0, 0]

/-- Second lower hypersurface normal, with Astra's verified signs. -/
def n12NormalB (c0 a02 a03 g1 : K) : Fin 15 → K :=
  ![0, c0, -c0, 0, 0, 0, -a03, -a02, a03, a02, 0, -g1, g1, 0, 0]

/-- A nonzero singleton/lag normal minor excludes parallelism. -/
theorem n12_normals_not_parallel (c0 c1 a02 a03 a12 a13 g0 g1 : K)
    (hminor : c1 * g1 - c0 * g0 ≠ 0) :
    ¬ ∃ t : K, n12NormalB c0 a02 a03 g1 = t • n12NormalA c1 a12 a13 g0 := by
  rintro ⟨t, he⟩
  have hs := congrFun he 2
  have hl := congrFun he 11
  simp [n12NormalA, n12NormalB, Pi.smul_apply, smul_eq_mul] at hs hl
  apply hminor
  linear_combination g0 * hs - c1 * hl

/-- The target support has the nonzero normal minor `c*g`, including when `c0=-c1`. -/
theorem n12_support_normals_not_parallel (c g : K) (hc : c ≠ 0) (hg : g ≠ 0) :
    ¬ ∃ t : K, n12NormalB (-c) 0 0 g = t • n12NormalA c 0 0 0 := by
  apply n12_normals_not_parallel
  simpa using mul_ne_zero hc hg

/-- The local algebra contradiction after the lower-image prime and the two exact
normal formulas have been established. No existence of that prime is assumed implicitly. -/
theorem n12_no_common_height_one_prime (p : Ideal (MvPolynomial (Fin 15) K)) [p.IsPrime]
    (hp : p.height = 1) (x : Fin 15 → K) (hx : ∀ f ∈ p, eval x f = 0)
    (N₁ D₁ N₂ D₂ : MvPolynomial (Fin 15) K) (hN₁ : N₁ ∈ p) (hN₂ : N₂ ∈ p)
    (hD₁ : eval x D₁ ≠ 0) (hD₂ : eval x D₂ ≠ 0)
    (c0 c1 a02 a03 a12 a13 g0 g1 : K) (hc1 : c1 ≠ 0)
    (hu : rationalNormal N₁ D₁ x = n12NormalA c1 a12 a13 g0)
    (hv : rationalNormal N₂ D₂ x = n12NormalB c0 a02 a03 g1)
    (hnonparallel : ¬ ∃ t : K,
      n12NormalB c0 a02 a03 g1 = t • n12NormalA c1 a12 a13 g0) : False := by
  have hdf : rationalNormal N₁ D₁ x ≠ 0 := by
    intro hz
    have he := congrFun (hu.symm.trans hz) 2
    exact hc1 he
  obtain ⟨t, ht⟩ := normal_parallel_of_common_height_one_prime p hp x hx
    N₁ D₁ N₂ D₂ hN₁ hN₂ hD₁ hD₂ hdf
  exact hnonparallel ⟨t, by simpa only [hu, hv] using ht⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap.n12_private_det
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap.n12_no_common_height_one_prime
