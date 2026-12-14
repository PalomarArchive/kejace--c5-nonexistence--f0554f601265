module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreSixBasis
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreClosureDimension
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreEigen0Degree1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreEigen3Degree1

/-! Squarefree difference-basis identification on the actual symmetric tangent. -/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

private def rawForm1 (a : Fin 6 → K) (y : Fin 6 → K) : K :=
  a 0 * (y 0) + a 1 * (y 1) + a 2 * (y 2) + a 3 * (y 3) + a 4 * (y 4) + a 5 * (y 5)

private theorem eval_rawForm1 (a : Fin 6 → K) (y : Fin 6 → K) :
    eval y (rawPolynomial1 a) = rawForm1 a y := by
  simp [rawPolynomial1, rawExponent1, rawBits1, rawForm1, eval_monomial,
    Finsupp.prod_fintype, Fin.sum_univ_succ, Fin.prod_univ_succ, Finsupp.single_apply]
  <;> ring

def fold0_1 : Fin 6 → Fin 4 := ![0, 1, 1, 2, 2, 3]

/-- Every multiaffine degree-1 form on the six slots which vanishes on the symmetric
 tangent belongs to the saved difference basis. -/
theorem difference_basis0_1 [CharZero K] {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 1) (hma : ∀ i, P.degreeOf i ≤ 1)
    (hz : ∀ z : Fin 4 → K, eval (fun i ↦ z (fold0_1 i)) P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K,
      eval (fun i ↦ y (closureSlots012 i)) P =
        eigenForm0_1 a y := by
  let c : Fin 6 → K := fun k ↦ P.coeff (rawExponent1 k)
  have hexp : P = rawPolynomial1 c := rawPolynomial1_expansion hP hma
  have heval (v : Fin 6 → K) : eval v P = rawForm1 c v := by
    calc
      _ = eval v (rawPolynomial1 c) := congrArg (eval v) hexp
      _ = _ := eval_rawForm1 c v
  have hs (z : Fin 4 → K) : rawForm1 c (fun i ↦ z (fold0_1 i)) = 0 :=
    (heval _).symm.trans (hz z)
  have h0 : c 0 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 0) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h1 : c 1 + c 2 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((1 : K)) + c 2 * ((1 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 1 + c 2) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h2 : c 3 + c 4 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((1 : K)) + c 4 * ((1 : K)) + c 5 * ((0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 3 + c 4) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h3 : c 5 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 5) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨![c 2, c 4], ?_⟩
  intro y
  rw [heval]
  change c 0 * (y 7) + c 1 * (y 6) + c 2 * (y 5) + c 3 * (y 12) + c 4 * (y 13) + c 5 * (y 14) = c 2 * ((1 : K) * (y 5) + (-1 : K) * (y 6)) + c 4 * ((1 : K) * (y 13) + (-1 : K) * (y 12))
  linear_combination (y 7) * h0 + (y 6) * h1 + (y 12) * h2 + (y 14) * h3

#print axioms difference_basis0_1

def fold3_1 : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 3]

/-- Every multiaffine degree-1 form on the six slots which vanishes on the symmetric
 tangent belongs to the saved difference basis. -/
theorem difference_basis3_1 [CharZero K] {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 1) (hma : ∀ i, P.degreeOf i ≤ 1)
    (hz : ∀ z : Fin 4 → K, eval (fun i ↦ z (fold3_1 i)) P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K,
      eval (fun i ↦ y (closureSlots234 i)) P =
        eigenForm3_1 a y := by
  let c : Fin 6 → K := fun k ↦ P.coeff (rawExponent1 k)
  have hexp : P = rawPolynomial1 c := rawPolynomial1_expansion hP hma
  have heval (v : Fin 6 → K) : eval v P = rawForm1 c v := by
    calc
      _ = eval v (rawPolynomial1 c) := congrArg (eval v) hexp
      _ = _ := eval_rawForm1 c v
  have hs (z : Fin 4 → K) : rawForm1 c (fun i ↦ z (fold3_1 i)) = 0 :=
    (heval _).symm.trans (hz z)
  have h0 : c 0 + c 1 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K)) + c 1 * ((1 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 0 + c 1) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h1 : c 2 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((1 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 2) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h2 : c 3 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((1 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 3) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h3 : c 4 + c 5 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((0 : K)) + c 5 * ((0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K)) + c 1 * ((0 : K)) + c 2 * ((0 : K)) + c 3 * ((0 : K)) + c 4 * ((1 : K)) + c 5 * ((1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have hh : (1 : K) * (c 4 + c 5) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨![c 1, c 5], ?_⟩
  intro y
  rw [heval]
  change c 0 * (y 10) + c 1 * (y 9) + c 2 * (y 7) + c 3 * (y 11) + c 4 * (y 12) + c 5 * (y 13) = c 1 * ((1 : K) * (y 9) + (-1 : K) * (y 10)) + c 5 * ((1 : K) * (y 13) + (-1 : K) * (y 12))
  linear_combination (y 10) * h0 + (y 7) * h1 + (y 11) * h2 + (y 12) * h3

#print axioms difference_basis3_1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
