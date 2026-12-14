/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingTwo03Close
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingR2Bridge

/-!
# Sing cell `{0,3}`: a single exceptional type on the whole nondegenerate locus

Each linear equation in the normalized gradient `(c, a, g)` of `Q` at `x` is, at a point where
`α(x) A(x) ≠ 0`, the vanishing of one polynomial in `x` (`s03H`, `s03_H_eq_zero_iff` and its
two-term variants). Since the nondegenerate locus of `{0, 3}` contains the nonvanishing locus of a
nonzero polynomial and `K` is infinite, a pointwise finite disjunction of such systems implies
that one of the systems holds on the whole locus (`s03_exists_forall_of_forall_exists`).

* `s03_singData_two03_single_type`: if every nondegenerate point is exceptional (`S03ExcP`), then
  one of the seven types `S03E1 … S03E7` holds at every nondegenerate point.
* `s03_singData_two03_branch2_rho`: on survivor branch 2 of `{0, 3}`, either `c0 = a1 = a3 = 0`
  everywhere, or `g0 = g3` everywhere, or `g0 = -g3` everywhere (`false_of_two03_branch2_ne_zero`
  pointwise, then the same argument).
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

/-! ### A generic irreducibility lemma -/

/-- If at every point off the zero set of a nonzero `N` some list `L j` vanishes, then some list
`L j` consists of zero polynomials. -/
theorem s03_exists_forall_of_forall_exists [Infinite K] {σ ι : Type*} [Fintype ι]
    {N : MvPolynomial σ K} (hN : N ≠ 0) (L : ι → List (MvPolynomial σ K))
    (h : ∀ x : σ → K, eval x N ≠ 0 → ∃ j, ∀ f ∈ L j, eval x f = 0) :
    ∃ j, ∀ f ∈ L j, f = 0 := by
  classical
  by_contra hc
  push Not at hc
  choose f hfm hf0 using hc
  have hP : N * ∏ j, f j ≠ 0 := mul_ne_zero hN (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf0 j)
  obtain ⟨x, hx⟩ : ∃ x : σ → K, eval x (N * ∏ j, f j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  rw [map_mul, map_prod] at hx
  obtain ⟨j, hj⟩ := h x (left_ne_zero_of_mul hx)
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) j (Finset.mem_univ j)
    (hj (f j) (hfm j))

/-! ### Linear equations in the normalized gradient as polynomials -/

/-- The normalized gradient entry at vertex `v`. -/
def s03N (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (v : Vertex 4) : K :=
  -eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)

/-- A common bound for the clearing exponents. -/
def s03D (Q : MvPolynomial (Vertex 4) K) : ℕ :=
  ∑ v : Vertex 4, (allDegLayerGrad Q v).totalDegree

/-- The cleared gradient entry at `v`, brought to the common exponent `s03D Q`. -/
def s03H (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha Q) ^ (s03D Q - (allDegLayerGrad Q v).totalDegree) *
    clearedGradX Q v

theorem s03_eval_H {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (v : Vertex 4) :
    eval x (s03H Q v) =
      -(eval (midTriple x) (allDegAlpha Q) ^ s03D Q * eval x (allDegA Q)) * s03N Q x v := by
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  have hle : (allDegLayerGrad Q v).totalDegree ≤ s03D Q :=
    Finset.single_le_sum (f := fun v ↦ (allDegLayerGrad Q v).totalDegree)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  rw [s03H, map_mul, map_pow, eval_rename, hmx, eval_clearedGradX Q v x hα, s03N,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  field_simp

theorem s03_kappa_ne {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) :
    -(eval (midTriple x) (allDegAlpha Q) ^ s03D Q * eval x (allDegA Q)) ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hα) hA)

theorem s03_H_eq_zero_iff {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (v : Vertex 4) : eval x (s03H Q v) = 0 ↔ s03N Q x v = 0 := by
  rw [s03_eval_H hα hA, mul_eq_zero, or_iff_right (s03_kappa_ne hα hA)]

theorem s03_H_sub_eq_zero_iff {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (v w : Vertex 4) :
    eval x (s03H Q v - s03H Q w) = 0 ↔ s03N Q x v - s03N Q x w = 0 := by
  rw [map_sub, s03_eval_H hα hA, s03_eval_H hα hA, ← mul_sub, mul_eq_zero,
    or_iff_right (s03_kappa_ne hα hA)]

theorem s03_H_add_eq_zero_iff {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (v w : Vertex 4) :
    eval x (s03H Q v + s03H Q w) = 0 ↔ s03N Q x v + s03N Q x w = 0 := by
  rw [map_add, s03_eval_H hα hA, s03_eval_H hα hA, ← mul_add, mul_eq_zero,
    or_iff_right (s03_kappa_ne hα hA)]

/-! ### The genericity polynomial of the cell `{0, 3}` -/

/-- `α A g0 g3`: off its zero set a point is nondegenerate for `{0, 3}`. -/
def s03NPoly (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  singGenPoly Q * clearedGradX Q (lagW3 0) * clearedGradX Q (lagW3 3)

theorem s03NPoly_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) : s03NPoly Q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (singGenPoly_ne_zero h) ((hT 0).mpr (by decide)))
    ((hT 3).mpr (by decide))

theorem s03_nondeg_of_eval {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hx : eval x (s03NPoly Q) ≠ 0) : NondegOnW3 Q {0, 3} x := by
  rw [s03NPoly, map_mul, map_mul] at hx
  have h3 : eval x (clearedGradX Q (lagW3 3)) ≠ 0 := right_ne_zero_of_mul hx
  have h0 : eval x (clearedGradX Q (lagW3 0)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  obtain ⟨hα, hA⟩ := eval_singGenPoly_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  refine ⟨hα, hA, fun q hq ↦ ?_⟩
  rcases Finset.mem_insert.mp hq with hq | hq
  · rw [hq]; exact h0
  · rw [Finset.mem_singleton.mp hq]; exact h3

theorem s03_eval_eq_zero_of_eq_zero {l : List (MvPolynomial (Fin 4) K)} (hl : ∀ f ∈ l, f = 0)
    (x : Fin 4 → K) : ∀ f ∈ l, eval x f = 0 := fun f hf ↦ by rw [hl f hf, map_zero]

/-! ### The seven exceptional types as lists of polynomials -/

section Lists

variable (Q : MvPolynomial (Vertex 4) K)

def s03L1 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (singV 0), s03H Q (singV 3), s03H Q (singV 1) + s03H Q (singV 2), s03H Q (w2V 0),
    s03H Q (w2V 1), s03H Q (w2V 3), s03H Q (w2V 4), s03H Q (w2V 5)]

def s03L2 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) - s03H Q (lagW3 3), s03H Q (singV 0), s03H Q (singV 1), s03H Q (singV 2),
    s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 5), s03H Q (w2V 4) - s03H Q (w2V 1),
    s03H Q (w2V 3) + s03H Q (w2V 1)]

def s03L3 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (singV 1), s03H Q (singV 2), s03H Q (singV 0) + s03H Q (singV 3), s03H Q (w2V 0),
    s03H Q (w2V 1), s03H Q (w2V 2), s03H Q (w2V 4), s03H Q (w2V 5)]

def s03L4 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) - s03H Q (lagW3 3), s03H Q (singV 0), s03H Q (singV 1), s03H Q (singV 2),
    s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 2), s03H Q (w2V 3), s03H Q (w2V 5),
    s03H Q (w2V 4) + s03H Q (w2V 1)]

def s03L5 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (singV 0), s03H Q (singV 1), s03H Q (singV 2), s03H Q (singV 3), s03H Q (w2V 0),
    s03H Q (w2V 2), s03H Q (w2V 5), s03H Q (w2V 4) - s03H Q (w2V 1),
    s03H Q (w2V 3) + s03H Q (w2V 1)]

def s03L6 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (singV 0), s03H Q (singV 1), s03H Q (singV 2), s03H Q (singV 3), s03H Q (w2V 0),
    s03H Q (w2V 2), s03H Q (w2V 3), s03H Q (w2V 5), s03H Q (w2V 4) - s03H Q (w2V 1)]

def s03L7 : List (MvPolynomial (Fin 4) K) :=
  [s03H Q (lagW3 0) + s03H Q (lagW3 3), s03H Q (singV 0), s03H Q (singV 1), s03H Q (singV 2),
    s03H Q (singV 3), s03H Q (w2V 0), s03H Q (w2V 2), s03H Q (w2V 3), s03H Q (w2V 5),
    s03H Q (w2V 4) + s03H Q (w2V 1)]

/-- The seven lists. -/
def s03ExcList : Fin 7 → List (MvPolynomial (Fin 4) K) :=
  ![s03L1 Q, s03L2 Q, s03L3 Q, s03L4 Q, s03L5 Q, s03L6 Q, s03L7 Q]

/-- The three lists of the branch-2 alternative. -/
def s03RhoList : Fin 3 → List (MvPolynomial (Fin 4) K) :=
  ![[s03H Q (singV 0), s03H Q (w2V 1), s03H Q (w2V 3)],
    [s03H Q (lagW3 0) - s03H Q (lagW3 3)], [s03H Q (lagW3 0) + s03H Q (lagW3 3)]]

end Lists

section Iffs

variable {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
  (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
include hα hA

theorem s03E1_iff :
    S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 3) (normA Q x 4) (normA Q x 5) ↔ ∀ f ∈ s03L1 Q, eval x f = 0 := by
  simp only [s03L1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03E2_iff :
    S03E2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3) ↔
      ∀ f ∈ s03L2 Q, eval x f = 0 := by
  simp only [s03L2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_sub_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03E3_iff :
    S03E3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 4) (normA Q x 5) ↔ ∀ f ∈ s03L3 Q, eval x f = 0 := by
  simp only [s03L3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03E4_iff :
    S03E4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3) ↔
      ∀ f ∈ s03L4 Q, eval x f = 0 := by
  simp only [s03L4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_sub_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03E5_iff :
    S03E5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) ↔
      ∀ f ∈ s03L5 Q, eval x f = 0 := by
  simp only [s03L5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_sub_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03E6_iff :
    S03E6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) ↔
      ∀ f ∈ s03L6 Q, eval x f = 0 := by
  simp only [s03L6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_sub_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03E7_iff :
    S03E7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3) ↔
      ∀ f ∈ s03L7 Q, eval x f = 0 := by
  simp only [s03L7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_eq_zero_iff hα hA, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03Rho0_iff :
    (normC Q x 0 = 0 ∧ normA Q x 1 = 0 ∧ normA Q x 3 = 0) ↔
      ∀ f ∈ s03RhoList Q 0, eval x f = 0 := by
  simp only [s03RhoList, Matrix.cons_val_zero, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, s03_H_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03Rho1_iff :
    normG Q x 0 - normG Q x 3 = 0 ↔ ∀ f ∈ s03RhoList Q 1, eval x f = 0 := by
  simp only [s03RhoList, Matrix.cons_val_one, Matrix.cons_val_zero, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, s03_H_sub_eq_zero_iff hα hA]
  exact Iff.rfl

theorem s03Rho2_iff :
    normG Q x 0 + normG Q x 3 = 0 ↔ ∀ f ∈ s03RhoList Q 2, eval x f = 0 := by
  have h2 : s03RhoList Q 2 = [s03H Q (lagW3 0) + s03H Q (lagW3 3)] := rfl
  simp only [h2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, s03_H_add_eq_zero_iff hα hA]
  exact Iff.rfl

end Iffs

/-! ### Theorem: a single exceptional type -/

variable [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}

omit [CharZero K] in
/-- If every nondegenerate point of the cell `{0, 3}` is exceptional, one of the seven
exceptional types holds at every nondegenerate point. -/
theorem s03_singData_two03_single_type (h : SingData Q) (hT : SingW3SuppEq Q {0, 3})
    (hexc : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      S03ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
        (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
        (normG Q x 3)) :
    (∀ x, NondegOnW3 Q {0, 3} x →
      S03E1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5)) ∨
    (∀ x, NondegOnW3 Q {0, 3} x →
      S03E2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3)) ∨
    (∀ x, NondegOnW3 Q {0, 3} x →
      S03E3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 4) (normA Q x 5)) ∨
    (∀ x, NondegOnW3 Q {0, 3} x →
      S03E4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3)) ∨
    (∀ x, NondegOnW3 Q {0, 3} x →
      S03E5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)) ∨
    (∀ x, NondegOnW3 Q {0, 3} x →
      S03E6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)) ∨
    (∀ x, NondegOnW3 Q {0, 3} x →
      S03E7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3)) := by
  obtain ⟨j, hj⟩ := s03_exists_forall_of_forall_exists (s03NPoly_ne_zero h hT) (s03ExcList Q)
    fun x hx ↦ by
      have hnd := s03_nondeg_of_eval hx
      rcases hexc x hnd with e | e | e | e | e | e | e
      · exact ⟨0, (s03E1_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨1, (s03E2_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨2, (s03E3_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨3, (s03E4_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨4, (s03E5_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨5, (s03E6_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨6, (s03E7_iff hnd.1 hnd.2.1).mp e⟩
  have hz := fun x ↦ s03_eval_eq_zero_of_eq_zero hj x
  fin_cases j
  · exact Or.inl fun x hx ↦ (s03E1_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inl fun x hx ↦ (s03E2_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inl fun x hx ↦ (s03E3_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl fun x hx ↦ (s03E4_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl fun x hx ↦
      (s03E5_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl fun x hx ↦
      (s03E6_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr fun x hx ↦
      (s03E7_iff hx.1 hx.2.1).mpr (hz x)

/-! ### Theorem: branch 2 off `rho = ±1` -/

omit [IsAlgClosed K] [CharZero K] in
theorem s03_normG_eq_zero_of_clearedGradX_eq_zero {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    {q : Fin 4} (hq0 : clearedGradX Q (lagW3 q) = 0) :
    normG Q x q = 0 := by
  have hev := eval_clearedGradX Q (lagW3 q) x hαx
  rw [hq0, map_zero] at hev
  have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hαx)
  simp [normG, hp0]

omit [IsAlgClosed K] [CharZero K] in
theorem s03_normG_ne_zero_of_eval_clearedGradX_ne_zero {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {q : Fin 4} (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) :
    normG Q x q ≠ 0 := by
  rw [eval_clearedGradX Q (lagW3 q) x hαx] at hq
  exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hAx

/-- Pointwise form: on survivor branch 2 at a nondegenerate point, `c0 = a1 = a3 = 0` or
`g0 = ± g3`. -/
theorem s03_branch2_rho_pt (h : SingData Q) (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K}
    (hx : NondegOnW3 Q {0, 3} x)
    (hB : normC Q x 1 = 0 ∧ normC Q x 2 = 0 ∧ normC Q x 0 + normC Q x 3 = 0 ∧
      normA Q x 0 = 0 ∧ normA Q x 2 = 0 ∧ normA Q x 5 = 0 ∧ normA Q x 1 = normA Q x 4) :
    (normC Q x 0 = 0 ∧ normA Q x 1 = 0 ∧ normA Q x 3 = 0) ∨
      normG Q x 0 - normG Q x 3 = 0 ∨ normG Q x 0 + normG Q x 3 = 0 := by
  obtain ⟨hαx, hAx, hgx⟩ := hx
  obtain ⟨hc1, hc2, hc03, ha0, ha2, ha5, ha14⟩ := hB
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  by_cases hz : normC Q x 0 = 0 ∧ normA Q x 1 = 0 ∧ normA Q x 3 = 0
  · exact Or.inl hz
  by_cases hd : normG Q x 0 - normG Q x 3 = 0
  · exact Or.inr (Or.inl hd)
  by_cases hs : normG Q x 0 + normG Q x 3 = 0
  · exact Or.inr (Or.inr hs)
  exfalso
  have hnz : normC Q x 0 ≠ 0 ∨ normA Q x 1 ≠ 0 ∨ normA Q x 3 ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hz hh
  exact false_of_two03_branch2_ne_zero (c := normC Q x) (a := normA Q x) (g := normG Q x)
    h hαx hAx
    (tauUp_eq_tauMat_of_hW123 (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx))
    hc1 hc2 hc03 ha0 ha2 ha5 ha14
    (s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)))
    (s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly)
    (s03_normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly)
    (s03_normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 3 (by decide)))
    (fun e ↦ hd (sub_eq_zero.mpr e)) hs hnz

/-- On survivor branch 2 of the cell `{0, 3}`, one of `c0 = a1 = a3 = 0`, `g0 = g3`, `g0 = -g3`
holds at every nondegenerate point. -/
theorem s03_singData_two03_branch2_rho (h : SingData Q) (hT : SingW3SuppEq Q {0, 3})
    (hB2 : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      normC Q x 1 = 0 ∧ normC Q x 2 = 0 ∧ normC Q x 0 + normC Q x 3 = 0 ∧ normA Q x 0 = 0 ∧
      normA Q x 2 = 0 ∧ normA Q x 5 = 0 ∧ normA Q x 1 = normA Q x 4) :
    (∀ x, NondegOnW3 Q {0, 3} x → normC Q x 0 = 0 ∧ normA Q x 1 = 0 ∧ normA Q x 3 = 0) ∨
    (∀ x, NondegOnW3 Q {0, 3} x → normG Q x 0 - normG Q x 3 = 0) ∨
    (∀ x, NondegOnW3 Q {0, 3} x → normG Q x 0 + normG Q x 3 = 0) := by
  obtain ⟨j, hj⟩ := s03_exists_forall_of_forall_exists (s03NPoly_ne_zero h hT) (s03RhoList Q)
    fun x hx ↦ by
      have hnd := s03_nondeg_of_eval hx
      rcases s03_branch2_rho_pt h hT hnd (hB2 x hnd) with e | e | e
      · exact ⟨0, (s03Rho0_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨1, (s03Rho1_iff hnd.1 hnd.2.1).mp e⟩
      · exact ⟨2, (s03Rho2_iff hnd.1 hnd.2.1).mp e⟩
  have hz := fun x ↦ s03_eval_eq_zero_of_eq_zero hj x
  fin_cases j
  · exact Or.inl fun x hx ↦ (s03Rho0_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inl fun x hx ↦ (s03Rho1_iff hx.1 hx.2.1).mpr (hz x)
  · exact Or.inr <| Or.inr fun x hx ↦ (s03Rho2_iff hx.1 hx.2.1).mpr (hz x)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
