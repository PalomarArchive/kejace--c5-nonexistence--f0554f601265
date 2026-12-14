/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagSing12CoreResidual

/-!
# The constant-phi fourth-order kill

The 36 coefficients are the squarefree quadratic monomials in
`b,s0,s1,s2,s3,w03,w12,l1,l2`. The restriction maps are the actual quotient
graph tangents at `rho=-1`, followed by `T Sigma12`. The selected equations
come from `rank36_minor.json` (determinant -1). Lean uses only the explicit
integer inverse rows: no determinant computation, and no characteristic assumption.

-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]

/-- The quotient tangent maps. They remain defined when `rho=-1`. -/
def sub01 (rho : K) (y : Fin 9 → K) : Fin 9 → K :=
  ![y 0, y 2, y 2, y 3, y 4, y 5, y 6, y 7, (1+rho)*y 5]
def sub23 (rho : K) (y : Fin 9 → K) : Fin 9 → K :=
  ![y 0, y 1, y 2, y 3, y 3, y 5, y 6, (1+rho)*y 5, y 8]
def sub12 (y : Fin 9 → K) : Fin 9 → K :=
  ![y 0, y 1, y 2, y 2, y 4, y 5, y 6, y 7, y 7]

/-- The affine-linear quotient form. -/
def linear9 (a y : Fin 9 → K) : K := ∑ i, a i * y i

/-- The degree-one quotient kill is uniform in all `rho`, even zero. -/
theorem linear9_kill (rho : K) (a : Fin 9 → K)
    (h01 : ∀ y, linear9 a (sub01 rho y) = 0)
    (h23 : ∀ y, linear9 a (sub23 rho y) = 0) : a = 0 := by
  have h1_0 := h01 (Pi.single 0 1)
  simp [linear9, sub01, Fin.sum_univ_succ, Pi.single_apply] at h1_0
  have h1_2 := h01 (Pi.single 2 1)
  simp [linear9, sub01, Fin.sum_univ_succ, Pi.single_apply] at h1_2
  have h1_3 := h01 (Pi.single 3 1)
  simp [linear9, sub01, Fin.sum_univ_succ, Pi.single_apply] at h1_3
  have h1_4 := h01 (Pi.single 4 1)
  simp [linear9, sub01, Fin.sum_univ_succ, Pi.single_apply] at h1_4
  have h1_6 := h01 (Pi.single 6 1)
  simp [linear9, sub01, Fin.sum_univ_succ, Pi.single_apply] at h1_6
  have h1_7 := h01 (Pi.single 7 1)
  simp [linear9, sub01, Fin.sum_univ_succ, Pi.single_apply] at h1_7
  have h3_1 := h23 (Pi.single 1 1)
  simp [linear9, sub23, Fin.sum_univ_succ, Pi.single_apply] at h3_1
  have h3_2 := h23 (Pi.single 2 1)
  simp [linear9, sub23, Fin.sum_univ_succ, Pi.single_apply] at h3_2
  have h3_5 := h23 (Pi.single 5 1)
  simp [linear9, sub23, Fin.sum_univ_succ, Pi.single_apply] at h3_5
  have h3_8 := h23 (Pi.single 8 1)
  simp [linear9, sub23, Fin.sum_univ_succ, Pi.single_apply] at h3_8
  have ha5 : a 5 = 0 := by linear_combination h3_5 - (1+rho)*h1_7
  funext i
  fin_cases i <;> assumption

/-- The constant quotient kill. -/
theorem constant_kill (a : K) (h : ∀ y : Fin 9 → K, a = 0) : a = 0 := h 0

/-- The 36 squarefree quadratic monomials in lexicographic order. -/
def quadraticPairs : Fin 36 → Fin 9 × Fin 9 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

/-- The actual squarefree quadratic form, evaluated on a vector. -/
def quadratic9 (a : Fin 36 → K) (y : Fin 9 → K) : K :=
  ∑ k, a k * y (quadraticPairs k).1 * y (quadraticPairs k).2

/-- The saved determinant-minus-one certificate, checked by explicit inverse rows. -/
theorem quadratic9_kill (a : Fin 36 → K)
    (h01 : ∀ y, quadratic9 a (sub01 (-1) y) = 0)
    (h23 : ∀ y, quadratic9 a (sub23 (-1) y) = 0)
    (h12 : ∀ y, quadratic9 a (sub12 y) = 0) : a = 0 := by
  have r0 : 1 * a 33 = 0 := by
    have v0 := h01 (Pi.single 6 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r1 : 1 * a 31 = 0 := by
    have v0 := h01 (Pi.single 5 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r2 : 1 * a 30 = 0 := by
    have v0 := h01 (Pi.single 5 (1 : K) + Pi.single 6 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r4 : 1 * a 28 = 0 := by
    have v0 := h01 (Pi.single 4 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r5 : 1 * a 27 = 0 := by
    have v0 := h01 (Pi.single 4 (1 : K) + Pi.single 6 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r6 : 1 * a 26 = 0 := by
    have v0 := h01 (Pi.single 4 (1 : K) + Pi.single 5 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r7 : 1 * a 24 = 0 := by
    have v0 := h01 (Pi.single 3 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r8 : 1 * a 23 = 0 := by
    have v0 := h01 (Pi.single 3 (1 : K) + Pi.single 6 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r9 : 1 * a 22 = 0 := by
    have v0 := h01 (Pi.single 3 (1 : K) + Pi.single 5 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r10 : 1 * a 21 = 0 := by
    have v0 := h01 (Pi.single 3 (1 : K) + Pi.single 4 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r11 : 1 * a 13 + 1 * a 19 = 0 := by
    have v0 := h01 (Pi.single 2 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r12 : 1 * a 12 + 1 * a 18 = 0 := by
    have v0 := h01 (Pi.single 2 (1 : K) + Pi.single 6 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r13 : 1 * a 11 + 1 * a 17 = 0 := by
    have v0 := h01 (Pi.single 2 (1 : K) + Pi.single 5 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r14 : 1 * a 10 + 1 * a 16 = 0 := by
    have v0 := h01 (Pi.single 2 (1 : K) + Pi.single 4 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r15 : 1 * a 9 + 1 * a 15 = 0 := by
    have v0 := h01 (Pi.single 2 (1 : K) + Pi.single 3 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r16 : 1 * a 8 = 0 := by
    have v0 := h01 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    linear_combination v0
  have r17 : 1 * a 6 = 0 := by
    have v0 := h01 (Pi.single 0 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r18 : 1 * a 5 = 0 := by
    have v0 := h01 (Pi.single 0 (1 : K) + Pi.single 6 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r19 : 1 * a 4 = 0 := by
    have v0 := h01 (Pi.single 0 (1 : K) + Pi.single 5 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r20 : 1 * a 3 = 0 := by
    have v0 := h01 (Pi.single 0 (1 : K) + Pi.single 4 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r21 : 1 * a 2 = 0 := by
    have v0 := h01 (Pi.single 0 (1 : K) + Pi.single 3 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r22 : 1 * a 0 + 1 * a 1 = 0 := by
    have v0 := h01 (Pi.single 0 (1 : K) + Pi.single 2 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h01 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h01 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r23 : 1 * a 34 = 0 := by
    have v0 := h23 (Pi.single 6 (1 : K) + Pi.single 8 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 8 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r24 : 1 * a 32 = 0 := by
    have v0 := h23 (Pi.single 5 (1 : K) + Pi.single 8 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 8 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r27 : 1 * a 25 + 1 * a 29 = 0 := by
    have v0 := h23 (Pi.single 3 (1 : K) + Pi.single 8 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 8 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r31 : 1 * a 20 = 0 := by
    have v0 := h23 (Pi.single 2 (1 : K) + Pi.single 8 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 8 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r32 : 1 * a 18 = 0 := by
    have v0 := h23 (Pi.single 2 (1 : K) + Pi.single 6 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 6 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r33 : 1 * a 17 = 0 := by
    have v0 := h23 (Pi.single 2 (1 : K) + Pi.single 5 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 5 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r34 : 1 * a 15 + 1 * a 16 = 0 := by
    have v0 := h23 (Pi.single 2 (1 : K) + Pi.single 3 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 3 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r35 : 1 * a 14 = 0 := by
    have v0 := h23 (Pi.single 1 (1 : K) + Pi.single 8 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 1 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 8 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r40 : 1 * a 7 = 0 := by
    have v0 := h23 (Pi.single 0 (1 : K) + Pi.single 8 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 8 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r44 : 1 * a 1 = 0 := by
    have v0 := h23 (Pi.single 0 (1 : K) + Pi.single 2 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h23 (Pi.single 0 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h23 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r46 : 1 * a 35 = 0 := by
    have v0 := h12 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    linear_combination v0
  have r50 : 1 * a 28 + 1 * a 29 = 0 := by
    have v0 := h12 (Pi.single 4 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h12 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h12 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r53 : 1 * a 19 + 1 * a 20 + 1 * a 24 + 1 * a 25 = 0 := by
    have v0 := h12 (Pi.single 2 (1 : K) + Pi.single 7 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h12 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h12 (Pi.single 7 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have r56 : 1 * a 16 + 1 * a 21 = 0 := by
    have v0 := h12 (Pi.single 2 (1 : K) + Pi.single 4 1)
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v0
    have v1 := h12 (Pi.single 2 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v1
    have v2 := h12 (Pi.single 4 (1 : K))
    simp [quadratic9, quadraticPairs, sub01, sub23, sub12, Fin.sum_univ_succ, Pi.single_apply] at v2
    linear_combination v0 - v1 - v2
  have z0 : a 0 = 0 := by
    linear_combination 1 * r22 + (-1) * r44
  have z1 : a 1 = 0 := by
    linear_combination 1 * r44
  have z2 : a 2 = 0 := by
    linear_combination 1 * r21
  have z3 : a 3 = 0 := by
    linear_combination 1 * r20
  have z4 : a 4 = 0 := by
    linear_combination 1 * r19
  have z5 : a 5 = 0 := by
    linear_combination 1 * r18
  have z6 : a 6 = 0 := by
    linear_combination 1 * r17
  have z7 : a 7 = 0 := by
    linear_combination 1 * r40
  have z8 : a 8 = 0 := by
    linear_combination 1 * r16
  have z9 : a 9 = 0 := by
    linear_combination (-1) * r10 + 1 * r15 + (-1) * r34 + 1 * r56
  have z10 : a 10 = 0 := by
    linear_combination 1 * r10 + 1 * r14 + (-1) * r56
  have z11 : a 11 = 0 := by
    linear_combination 1 * r13 + (-1) * r33
  have z12 : a 12 = 0 := by
    linear_combination 1 * r12 + (-1) * r32
  have z13 : a 13 = 0 := by
    linear_combination 1 * r4 + 1 * r7 + 1 * r11 + 1 * r27 + 1 * r31 + (-1) * r50 + (-1) * r53
  have z14 : a 14 = 0 := by
    linear_combination 1 * r35
  have z15 : a 15 = 0 := by
    linear_combination 1 * r10 + 1 * r34 + (-1) * r56
  have z16 : a 16 = 0 := by
    linear_combination (-1) * r10 + 1 * r56
  have z17 : a 17 = 0 := by
    linear_combination 1 * r33
  have z18 : a 18 = 0 := by
    linear_combination 1 * r32
  have z19 : a 19 = 0 := by
    linear_combination (-1) * r4 + (-1) * r7 + (-1) * r27 + (-1) * r31 + 1 * r50 + 1 * r53
  have z20 : a 20 = 0 := by
    linear_combination 1 * r31
  have z21 : a 21 = 0 := by
    linear_combination 1 * r10
  have z22 : a 22 = 0 := by
    linear_combination 1 * r9
  have z23 : a 23 = 0 := by
    linear_combination 1 * r8
  have z24 : a 24 = 0 := by
    linear_combination 1 * r7
  have z25 : a 25 = 0 := by
    linear_combination 1 * r4 + 1 * r27 + (-1) * r50
  have z26 : a 26 = 0 := by
    linear_combination 1 * r6
  have z27 : a 27 = 0 := by
    linear_combination 1 * r5
  have z28 : a 28 = 0 := by
    linear_combination 1 * r4
  have z29 : a 29 = 0 := by
    linear_combination (-1) * r4 + 1 * r50
  have z30 : a 30 = 0 := by
    linear_combination 1 * r2
  have z31 : a 31 = 0 := by
    linear_combination 1 * r1
  have z32 : a 32 = 0 := by
    linear_combination 1 * r24
  have z33 : a 33 = 0 := by
    linear_combination 1 * r0
  have z34 : a 34 = 0 := by
    linear_combination 1 * r23
  have z35 : a 35 = 0 := by
    linear_combination 1 * r46
  funext i
  fin_cases i <;> assumption

#print axioms constant_kill
#print axioms linear9_kill
#print axioms quadratic9_kill
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
