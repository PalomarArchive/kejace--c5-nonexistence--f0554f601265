/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12Tab
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The normalized `{1,2}` core: exact Jacobians

Output order: `b,s0,s1,s2,s3,w01,w02,w03,w12,w13,w23,l0,l1,l2,l3`.
Input order: nonempty subsets of `[5]`, first by size, then lexicographically.
The omitted initial-bottom column is zero. `legacyRow` records the pair-order
permutation needed for the existing `tauMat` API. The matrices are transcribed
from Astra's independently constructed `J0.json` through `J4.json`; all certificates
below are checked by Lean over an arbitrary field, with the sole pivot `rho ≠ 0`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
open IntegrableSystems.BHCC.GlobalO1Branch2W2
variable {K : Type*} [Field K]

/-- The existing gradient convention, with `g1=1` and `g2=rho`. -/
def nu (rho : K) : Fin 15 → K := s12Nu 0 0 0 0 0 0 0 0 0 0 1 rho

/-- Lexicographic pairs to the repository's complementary-pair order. -/
def legacyRow : Fin 15 → Fin 15 := ![0,1,2,3,4,10,9,8,7,6,5,11,12,13,14]

/-- Atomic entry encoding: `0`, `1`, or `rho`. -/
def entryClass : Option (Option (Fin 15)) → Fin 3
  | none => 0
  | some none => 1
  | some (some k) => if k = 12 then 1 else if k = 13 then 2 else 0

def decode (rho : K) (k : Fin 3) : K := if k = 0 then 0 else if k = 1 then 1 else rho

def codes : Fin 5 → Matrix (Fin 15) (Fin 25) (Fin 3)
  | 0 => ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0]]
  | 1 => ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0]]
  | 2 => ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0]]
  | 3 => ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0]]
  | 4 => ![![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0]]

set_option maxRecDepth 10000 in
/-- A closed finite wiring check; this uses the kernel's ordinary decision procedure. -/
theorem codes_correct : ∀ (d : Fin 5) (r : Fin 15) (c : Fin 25),
    codes d r c = entryClass (s03EntryCode d (legacyRow r) c.succ) := by
  intro d r c
  fin_cases d <;> fin_cases r <;> fin_cases c <;> rfl

/-- The five exact `15 × 25` core Jacobians. -/
def J (rho : K) (d : Fin 5) : Matrix (Fin 15) (Fin 25) K :=
  fun r c ↦ decode rho (codes d r c)

/-- These matrices use exactly the existing ordered-face wiring. -/
theorem J_eq_tauMat (rho : K) (d : Fin 5) (r : Fin 15) (c : Fin 25) :
    J rho d r c = tauMat (fun _ ↦ nu rho) d (legacyRow r) c.succ := by
  rw [tauMat_const_eq_s03EntryCode]
  simp only [J, codes_correct]
  cases s03EntryCode d (legacyRow r) c.succ with
  | none => rfl
  | some k =>
    cases k with
    | none => rfl
    | some k => fin_cases k <;> simp [entryClass, decode, nu, s12Nu]

/-- Evaluation of the first image hyperplane. -/
def ell1 (rho : K) (y : Fin 15 → K) : K := y 11 - rho * y 9 - y 10
/-- Evaluation of the second image hyperplane. -/
def ell3 (rho : K) (y : Fin 15 → K) : K := y 14 - rho * y 5 - y 6

/-- The two polynomial equations of the image hyperplanes. -/
def L1 (rho : K) : MvPolynomial (Fin 15) K := X 11 - C rho * X 9 - X 10
def L3 (rho : K) : MvPolynomial (Fin 15) K := X 14 - C rho * X 5 - X 6

theorem act_0 (rho : K) (x : Fin 25 → K) :
    J rho 0 *ᵥ x = ![1 * x 0,
      1 * x 5,
      1 * x 6,
      1 * x 7,
      1 * x 8,
      1 * x 15,
      1 * x 16,
      1 * x 17,
      1 * x 18,
      1 * x 19,
      1 * x 20,
      rho * x 19 + 1 * x 20,
      rho * x 17 + 1 * x 20,
      rho * x 17 + 1 * x 19,
      rho * x 16 + 1 * x 18] := by
  funext r
  fin_cases r <;> simp [J, codes, decode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem act_1 (rho : K) (x : Fin 25 → K) :
    J rho 1 *ᵥ x = ![1 * x 1,
      1 * x 5,
      1 * x 9,
      1 * x 10,
      1 * x 11,
      1 * x 15,
      1 * x 16,
      1 * x 17,
      1 * x 21,
      1 * x 22,
      1 * x 23,
      rho * x 22 + 1 * x 23,
      rho * x 17 + 1 * x 20,
      rho * x 17 + 1 * x 19,
      rho * x 16 + 1 * x 18] := by
  funext r
  fin_cases r <;> simp [J, codes, decode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem act_2 (rho : K) (x : Fin 25 → K) :
    J rho 2 *ᵥ x = ![1 * x 2,
      1 * x 6,
      1 * x 9,
      1 * x 12,
      1 * x 13,
      1 * x 15,
      1 * x 18,
      1 * x 19,
      1 * x 21,
      1 * x 22,
      1 * x 24,
      rho * x 22 + 1 * x 23,
      rho * x 19 + 1 * x 20,
      rho * x 17 + 1 * x 19,
      rho * x 16 + 1 * x 18] := by
  funext r
  fin_cases r <;> simp [J, codes, decode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem act_3 (rho : K) (x : Fin 25 → K) :
    J rho 3 *ᵥ x = ![1 * x 3,
      1 * x 7,
      1 * x 10,
      1 * x 12,
      1 * x 14,
      1 * x 16,
      1 * x 18,
      1 * x 20,
      1 * x 21,
      1 * x 23,
      1 * x 24,
      rho * x 22 + 1 * x 23,
      rho * x 19 + 1 * x 20,
      rho * x 17 + 1 * x 20,
      rho * x 16 + 1 * x 18] := by
  funext r
  fin_cases r <;> simp [J, codes, decode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem act_4 (rho : K) (x : Fin 25 → K) :
    J rho 4 *ᵥ x = ![1 * x 4,
      1 * x 8,
      1 * x 11,
      1 * x 13,
      1 * x 14,
      1 * x 17,
      1 * x 19,
      1 * x 20,
      1 * x 22,
      1 * x 23,
      1 * x 24,
      rho * x 22 + 1 * x 23,
      rho * x 19 + 1 * x 20,
      rho * x 17 + 1 * x 20,
      rho * x 17 + 1 * x 19] := by
  funext r
  fin_cases r <;> simp [J, codes, decode, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Sparse inverse on face 1; all denominators are powers of `rho`. -/
def pre1 (rho : K) (y : Fin 15 → K) : Fin 25 → K :=
  ![0, y 0, 0, 0, 0, y 1, 0, 0, 0, y 2, y 3, y 4, 0, 0, 0, y 5, y 6, y 7, (y 14 + ((-1) * rho * y 6)), (y 13 + ((-1) * rho * y 7)), (y 12 + ((-1) * rho * y 7)), y 8, y 9, y 10, 0]

theorem right_inverse_1 {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K)
    (hy : ell1 rho y = 0) : J rho 1 *ᵥ pre1 rho y = y := by
  rw [act_1]
  dsimp [ell1] at hy
  funext r
  fin_cases r <;> simp [pre1] <;> field_simp [hr] <;> try ring
  all_goals linear_combination -hy

/-- Sparse inverse on face 2; all denominators are powers of `rho`. -/
def pre2 (rho : K) (y : Fin 15 → K) : Fin 25 → K :=
  ![0, 0, y 0, 0, 0, 0, y 1, 0, 0, y 2, 0, 0, y 3, y 4, 0, y 5, ((-1) * (rho ^ 1)⁻¹ * (y 6 + ((-1) * y 14))), ((-1) * (rho ^ 1)⁻¹ * (y 7 + ((-1) * y 13))), y 6, y 7, (y 12 + ((-1) * rho * y 7)), y 8, y 9, (y 11 + ((-1) * rho * y 9)), y 10]

theorem right_inverse_2 {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    J rho 2 *ᵥ pre2 rho y = y := by
  rw [act_2]
  funext r
  fin_cases r <;> simp [pre2] <;> field_simp [hr] <;> ring

/-- Sparse inverse on face 3; all denominators are powers of `rho`. -/
def pre3 (rho : K) (y : Fin 15 → K) : Fin 25 → K :=
  ![0, 0, 0, y 0, 0, 0, 0, y 1, 0, 0, y 2, 0, y 3, 0, y 4, 0, y 5, ((-1) * (rho ^ 1)⁻¹ * (y 7 + ((-1) * y 13))), y 6, ((-1) * (rho ^ 1)⁻¹ * (y 7 + ((-1) * y 12))), y 7, y 8, ((-1) * (rho ^ 1)⁻¹ * (y 9 + ((-1) * y 11))), y 9, y 10]

theorem right_inverse_3 {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K)
    (hy : ell3 rho y = 0) : J rho 3 *ᵥ pre3 rho y = y := by
  rw [act_3]
  dsimp [ell3] at hy
  funext r
  fin_cases r <;> simp [pre3] <;> field_simp [hr] <;> try ring
  all_goals linear_combination -hy

theorem ell1_act_0 (rho : K) (x : Fin 25 → K) :
    ell1 rho (J rho 0 *ᵥ x) = 0 := by
  rw [act_0]
  simp [ell1] <;> ring

theorem ell1_act_1 (rho : K) (x : Fin 25 → K) :
    ell1 rho (J rho 1 *ᵥ x) = 0 := by
  rw [act_1]
  simp [ell1] <;> ring

theorem ell3_act_3 (rho : K) (x : Fin 25 → K) :
    ell3 rho (J rho 3 *ᵥ x) = 0 := by
  rw [act_3]
  simp [ell3] <;> ring

theorem ell3_act_4 (rho : K) (x : Fin 25 → K) :
    ell3 rho (J rho 4 *ᵥ x) = 0 := by
  rw [act_4]
  simp [ell3] <;> ring

/-- The middle face is onto for every nonzero ratio, including `rho=±1`. -/
theorem onto_2 {rho : K} (hr : rho ≠ 0) :
    Function.Surjective (Matrix.mulVecLin (J rho 2)) :=
  fun y ↦ ⟨pre2 rho y, right_inverse_2 hr y⟩

theorem rank_2 {rho : K} (hr : rho ≠ 0) : (J rho 2).rank = 15 := by
  rw [Matrix.rank, LinearMap.range_eq_top.mpr (onto_2 hr)]
  simp

/-- Exact image, stronger than the rank-14 assertion. -/
theorem mem_range_1 {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    y ∈ LinearMap.range (Matrix.mulVecLin (J rho 1)) ↔ ell1 rho y = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ell1_act_1 rho x
  · intro hy
    exact ⟨pre1 rho y, right_inverse_1 hr y hy⟩

theorem mem_range_3 {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    y ∈ LinearMap.range (Matrix.mulVecLin (J rho 3)) ↔ ell3 rho y = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ell3_act_3 rho x
  · intro hy
    exact ⟨pre3 rho y, right_inverse_3 hr y hy⟩

#print axioms J_eq_tauMat
#print axioms right_inverse_1
#print axioms right_inverse_2
#print axioms right_inverse_3
#print axioms rank_2
#print axioms mem_range_1
#print axioms mem_range_3
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
