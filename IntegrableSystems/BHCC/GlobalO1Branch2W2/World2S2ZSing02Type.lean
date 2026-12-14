/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Type

/-!
# Sing cell `{0,2}`: a single exceptional type on the whole nondegenerate locus

As `World2S2ZSing03Type` for the cell `{0,3}`: each linear equation of `F1 … F7` in the normalized
gradient of `Q` at `x` is the vanishing of one polynomial in `x` (`s03H`), the nondegenerate locus of
`{0, 2}` contains the nonvanishing locus of the nonzero polynomial `s02NPoly Q`, and `K` is
infinite, so a pointwise disjunction of the seven systems gives one system everywhere.

* `s02_singData_two02_single_type`: if every nondegenerate point is exceptional (`S02ExcP`), one
  of the seven types `S02F1 … S02F7` holds at every nondegenerate point.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

theorem s02_H_two_add_eq_zero_iff {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (v w : Vertex 4) :
    eval x (2 * s03H Q v + s03H Q w) = 0 ↔ 2 * s03N Q x v + s03N Q x w = 0 := by
  rw [map_add, map_mul, map_ofNat, s03_eval_H hα hA, s03_eval_H hα hA]
  have hk := s03_kappa_ne hα hA
  constructor
  · intro h
    exact (mul_eq_zero.mp (show -(eval (midTriple x) (allDegAlpha Q) ^ s03D Q * eval x (allDegA Q)) *
      (2 * s03N Q x v + s03N Q x w) = 0 by linear_combination h)).resolve_left hk
  · intro h
    linear_combination (-(eval (midTriple x) (allDegAlpha Q) ^ s03D Q * eval x (allDegA Q))) * h

/-! ### The genericity polynomial of the cell `{0, 2}` -/

/-- `α A g0 g2`: off its zero set a point is nondegenerate for `{0, 2}`. -/
def s02NPoly (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  singGenPoly Q * clearedGradX Q (lagW3 0) * clearedGradX Q (lagW3 2)

theorem s02NPoly_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 2}) : s02NPoly Q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (singGenPoly_ne_zero h) ((hT 0).mpr (by decide)))
    ((hT 2).mpr (by decide))

theorem s02_nondeg_of_eval {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hx : eval x (s02NPoly Q) ≠ 0) : NondegOnW3 Q {0, 2} x := by
  rw [s02NPoly, map_mul, map_mul] at hx
  have h2 : eval x (clearedGradX Q (lagW3 2)) ≠ 0 := right_ne_zero_of_mul hx
  have h0 : eval x (clearedGradX Q (lagW3 0)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  obtain ⟨hα, hA⟩ := eval_singGenPoly_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  refine ⟨hα, hA, fun q hq ↦ ?_⟩
  rcases Finset.mem_insert.mp hq with hq | hq
  · rw [hq]; exact h0
  · rw [Finset.mem_singleton.mp hq]; exact h2

/-! ### The seven exceptional types as lists of polynomials -/

section Lists

variable (Q : MvPolynomial (Vertex 4) K)

def s02L1 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (singV 0), s03H Q (singV 1), s03H Q (singV 2), s03H Q (singV 3), s03H Q (w2V 2),
    s03H Q (w2V 3), s03H Q (w2V 4), s03H Q (w2V 5)]

def s02L2 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (singV 0), s03H Q (singV 2), s03H Q (singV 1) + s03H Q (singV 3), s03H Q (w2V 0),
    s03H Q (w2V 2), s03H Q (w2V 3), s03H Q (w2V 4), s03H Q (w2V 5)]

def s02L3 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) + s03H Q (lagW3 2), s03H Q (singV 0), s03H Q (singV 1), s03H Q (singV 2),
    s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 2), s03H Q (w2V 4), s03H Q (w2V 5),
    s03H Q (w2V 1) + s03H Q (w2V 3)]

def s02L4 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) + s03H Q (lagW3 2), s03H Q (singV 0), s03H Q (singV 1),
    s03H Q (singV 2) + s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 3), s03H Q (w2V 4),
    s03H Q (w2V 5), s03H Q (w2V 1) + s03H Q (w2V 2)]

def s02L5 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) + s03H Q (lagW3 2), s03H Q (singV 0) + s03H Q (singV 1), s03H Q (singV 2),
    s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 1), s03H Q (w2V 2), s03H Q (w2V 3),
    s03H Q (w2V 4), s03H Q (w2V 5)]

def s02L6 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) - s03H Q (lagW3 2), s03H Q (singV 0), s03H Q (singV 1),
    s03H Q (singV 2) + s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 1), s03H Q (w2V 2),
    s03H Q (w2V 3), s03H Q (w2V 4), s03H Q (w2V 5)]

def s02L7 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) + s03H Q (lagW3 2), 2 * s03H Q (singV 0) + s03H Q (singV 2),
    2 * s03H Q (singV 1) + s03H Q (singV 2), s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 1),
    s03H Q (w2V 2), s03H Q (w2V 3), s03H Q (w2V 4), s03H Q (w2V 5)]

/-- The seven lists. -/
def s02ExcList : Fin 7 → List (MvPolynomial (Fin 4) K) :=
  ![s02L1 Q, s02L2 Q, s02L3 Q, s02L4 Q, s02L5 Q, s02L6 Q, s02L7 Q]

end Lists

section Iffs

variable {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
  (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
include hα hA

theorem s02F1_iff :
    S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 2) (normA Q x 3)
      (normA Q x 4) (normA Q x 5) ↔ ∀ f ∈ s02L1 Q, eval x f = 0 := by
  simp only [s02L1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s02F2_iff :
    S02F2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 2)
      (normA Q x 3) (normA Q x 4) (normA Q x 5) ↔ ∀ f ∈ s02L2 Q, eval x f = 0 := by
  simp only [s02L2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s02F3_iff :
    S02F3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2) ↔
      ∀ f ∈ s02L3 Q, eval x f = 0 := by
  simp only [s02L3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s02F4_iff :
    S02F4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2) ↔
      ∀ f ∈ s02L4 Q, eval x f = 0 := by
  simp only [s02L4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s02F5_iff :
    S02F5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2) ↔
      ∀ f ∈ s02L5 Q, eval x f = 0 := by
  simp only [s02L5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s02F6_iff :
    S02F6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2) ↔
      ∀ f ∈ s02L6 Q, eval x f = 0 := by
  simp only [s02L6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA, s03_H_sub_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s02F7_iff :
    S02F7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2) ↔
      ∀ f ∈ s02L7 Q, eval x f = 0 := by
  simp only [s02L7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA,
    s02_H_two_add_eq_zero_iff hα hA]
  exact Iff.rfl

end Iffs

/-! ### Theorem: a single exceptional type -/

variable [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}

/-- If every nondegenerate point of the cell `{0, 2}` is exceptional, one of the seven
exceptional types holds at every nondegenerate point. -/
theorem s02_singData_two02_single_type (h : SingData Q) (hT : SingW3SuppEq Q {0, 2})
    (hexc : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
        (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
        (normG Q x 2)) :
    (∀ x, NondegOnW3 Q {0, 2} x →
      S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 2) (normA Q x 3)
        (normA Q x 4) (normA Q x 5)) ∨
    (∀ x, NondegOnW3 Q {0, 2} x →
      S02F2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 2)
        (normA Q x 3) (normA Q x 4) (normA Q x 5)) ∨
    (∀ x, NondegOnW3 Q {0, 2} x →
      S02F3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) ∨
    (∀ x, NondegOnW3 Q {0, 2} x →
      S02F4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) ∨
    (∀ x, NondegOnW3 Q {0, 2} x →
      S02F5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) ∨
    (∀ x, NondegOnW3 Q {0, 2} x →
      S02F6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) ∨
    (∀ x, NondegOnW3 Q {0, 2} x →
      S02F7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 2)) := by
  obtain ⟨j, hj⟩ := s03_exists_forall_of_forall_exists (s02NPoly_ne_zero h hT) (s02ExcList Q)
    fun x hx ↦ by
      have hnd := s02_nondeg_of_eval hx
      rcases hexc x hnd with e | e | e | e | e | e | e
      · exact ⟨0, (s02F1_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨1, (s02F2_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨2, (s02F3_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨3, (s02F4_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨4, (s02F5_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨5, (s02F6_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨6, (s02F7_iff hnd.1 hnd.2.1).mp e⟩
  have hz := fun x ↦ s03_eval_eq_zero_of_eq_zero hj x
  fin_cases j
  · exact Or.inl fun x hx ↦ (s02F1_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inl fun x hx ↦ (s02F2_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inl fun x hx ↦ (s02F3_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl fun x hx ↦ (s02F4_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl fun x hx ↦
      (s02F5_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl fun x hx ↦
      (s02F6_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr fun x hx ↦
      (s02F7_iff hx.1 hx.2.1).mpr (hz x)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
