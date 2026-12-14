module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreSixBasis
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreClosureDimension
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreEigen0Degree2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreEigen3Degree2

/-! Squarefree difference-basis identification on the actual symmetric tangent. -/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

private def rawForm2 (a : Fin 15 → K) (y : Fin 6 → K) : K :=
  a 0 * (y 0 * y 1) + a 1 * (y 0 * y 2) + a 2 * (y 0 * y 3) + a 3 * (y 0 * y 4) + a 4 * (y 0 * y 5) + a 5 * (y 1 * y 2) + a 6 * (y 1 * y 3) + a 7 * (y 1 * y 4) + a 8 * (y 1 * y 5) + a 9 * (y 2 * y 3) + a 10 * (y 2 * y 4) + a 11 * (y 2 * y 5) + a 12 * (y 3 * y 4) + a 13 * (y 3 * y 5) + a 14 * (y 4 * y 5)

private theorem eval_rawForm2 (a : Fin 15 → K) (y : Fin 6 → K) :
    eval y (rawPolynomial2 a) = rawForm2 a y := by
  simp [rawPolynomial2, rawExponent2, rawBits2, rawForm2, eval_monomial,
    Finsupp.prod_fintype, Fin.sum_univ_succ, Fin.prod_univ_succ, Finsupp.single_apply]
  <;> ring

def fold0_2 : Fin 6 → Fin 4 := ![0, 1, 1, 2, 2, 3]

/-- Every multiaffine degree-2 form on the six slots which vanishes on the symmetric
 tangent belongs to the saved difference basis. -/
theorem difference_basis0_2 [CharZero K] {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1)
    (hz : ∀ z : Fin 4 → K, eval (fun i ↦ z (fold0_2 i)) P = 0) :
    ∃ a : Fin 7 → K, ∀ y : Fin 15 → K,
      eval (fun i ↦ y (closureSlots012 i)) P =
        eigenForm0_2 a y := by
  let c : Fin 15 → K := fun k ↦ P.coeff (rawExponent2 k)
  have hexp : P = rawPolynomial2 c := rawPolynomial2_expansion hP hma
  have heval (v : Fin 6 → K) : eval v P = rawForm2 c v := by
    calc
      _ = eval v (rawPolynomial2 c) := congrArg (eval v) hexp
      _ = _ := eval_rawForm2 c v
  have hs (z : Fin 4 → K) : rawForm2 c (fun i ↦ z (fold0_2 i)) = 0 :=
    (heval _).symm.trans (hz z)
  have h0 : c 0 + c 1 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 0 + c 1) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h1 : c 2 + c 3 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((1 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((1 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 2 + c 3) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h2 : c 4 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((0 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((0 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 4) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h3 : c 5 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 2, 0, 0])
    change c 0 * ((0 : K) * (2 : K)) + c 1 * ((0 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K)) + c 6 * ((2 : K) * (0 : K)) + c 7 * ((2 : K) * (0 : K)) + c 8 * ((2 : K) * (0 : K)) + c 9 * ((2 : K) * (0 : K)) + c 10 * ((2 : K) * (0 : K)) + c 11 * ((2 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have hh : (2 : K) * (c 5) = 0 := by
      linear_combination (1 : K) * v0 + (-2 : K) * v1 + (1 : K) * v2
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h4 : c 6 + c 7 + c 9 + c 10 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((1 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (1 : K)) + c 7 * ((1 : K) * (1 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((1 : K) * (1 : K)) + c 10 * ((1 : K) * (1 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((1 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 6 + c 7 + c 9 + c 10) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h5 : c 8 + c 11 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((0 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (1 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (1 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((0 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 8 + c 11) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h6 : c 12 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((1 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 2, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K)) + c 3 * ((0 : K) * (2 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (2 : K)) + c 7 * ((0 : K) * (2 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (2 : K)) + c 10 * ((0 : K) * (2 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((2 : K) * (2 : K)) + c 13 * ((2 : K) * (0 : K)) + c 14 * ((2 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have hh : (2 : K) * (c 12) = 0 := by
      linear_combination (1 : K) * v0 + (-2 : K) * v1 + (1 : K) * v2
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h7 : c 13 + c 14 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((0 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((1 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 13 + c 14) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨![c 1, c 3, c 7, c 9, c 10, c 11, c 14], ?_⟩
  intro y
  rw [heval]
  change c 0 * (y 7 * y 6) + c 1 * (y 7 * y 5) + c 2 * (y 7 * y 12) + c 3 * (y 7 * y 13) + c 4 * (y 7 * y 14) + c 5 * (y 6 * y 5) + c 6 * (y 6 * y 12) + c 7 * (y 6 * y 13) + c 8 * (y 6 * y 14) + c 9 * (y 5 * y 12) + c 10 * (y 5 * y 13) + c 11 * (y 5 * y 14) + c 12 * (y 12 * y 13) + c 13 * (y 12 * y 14) + c 14 * (y 13 * y 14) = c 1 * ((1 : K) * (y 7 * y 5) + (-1 : K) * (y 7 * y 6)) + c 3 * ((1 : K) * (y 7 * y 13) + (-1 : K) * (y 7 * y 12)) + c 7 * ((1 : K) * (y 6 * y 13) + (-1 : K) * (y 6 * y 12)) + c 9 * ((1 : K) * (y 5 * y 12) + (-1 : K) * (y 6 * y 12)) + c 10 * ((1 : K) * (y 5 * y 13) + (-1 : K) * (y 6 * y 12)) + c 11 * ((1 : K) * (y 5 * y 14) + (-1 : K) * (y 6 * y 14)) + c 14 * ((1 : K) * (y 13 * y 14) + (-1 : K) * (y 12 * y 14))
  linear_combination (y 7 * y 6) * h0 + (y 7 * y 12) * h1 + (y 7 * y 14) * h2 + (y 6 * y 5) * h3 + (y 6 * y 12) * h4 + (y 6 * y 14) * h5 + (y 12 * y 13) * h6 + (y 12 * y 14) * h7

#print axioms difference_basis0_2

def fold3_2 : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 3]

/-- Every multiaffine degree-2 form on the six slots which vanishes on the symmetric
 tangent belongs to the saved difference basis. -/
theorem difference_basis3_2 [CharZero K] {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1)
    (hz : ∀ z : Fin 4 → K, eval (fun i ↦ z (fold3_2 i)) P = 0) :
    ∃ a : Fin 7 → K, ∀ y : Fin 15 → K,
      eval (fun i ↦ y (closureSlots234 i)) P =
        eigenForm3_2 a y := by
  let c : Fin 15 → K := fun k ↦ P.coeff (rawExponent2 k)
  have hexp : P = rawPolynomial2 c := rawPolynomial2_expansion hP hma
  have heval (v : Fin 6 → K) : eval v P = rawForm2 c v := by
    calc
      _ = eval v (rawPolynomial2 c) := congrArg (eval v) hexp
      _ = _ := eval_rawForm2 c v
  have hs (z : Fin 4 → K) : rawForm2 c (fun i ↦ z (fold3_2 i)) = 0 :=
    (heval _).symm.trans (hz z)
  have h0 : c 0 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![2, 0, 0, 0])
    change c 0 * ((2 : K) * (2 : K)) + c 1 * ((2 : K) * (0 : K)) + c 2 * ((2 : K) * (0 : K)) + c 3 * ((2 : K) * (0 : K)) + c 4 * ((2 : K) * (0 : K)) + c 5 * ((2 : K) * (0 : K)) + c 6 * ((2 : K) * (0 : K)) + c 7 * ((2 : K) * (0 : K)) + c 8 * ((2 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have hh : (2 : K) * (c 0) = 0 := by
      linear_combination (1 : K) * v0 + (-2 : K) * v1 + (1 : K) * v2
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h1 : c 1 + c 5 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 1 + c 5) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h2 : c 2 + c 6 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (0 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K)) + c 6 * ((1 : K) * (1 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (0 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 2 + c 6) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h3 : c 3 + c 4 + c 7 + c 8 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (1 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (0 : K)) + c 8 * ((1 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K)) + c 6 * ((1 : K) * (0 : K)) + c 7 * ((1 : K) * (1 : K)) + c 8 * ((1 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (1 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 3 + c 4 + c 7 + c 8) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h4 : c 9 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (0 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((1 : K) * (1 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((1 : K) * (0 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 9) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h5 : c 10 + c 11 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (1 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (0 : K)) + c 11 * ((1 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (1 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((1 : K) * (0 : K)) + c 10 * ((1 : K) * (1 : K)) + c 11 * ((1 : K) * (1 : K)) + c 12 * ((0 : K) * (1 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 10 + c 11) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h6 : c 12 + c 13 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (1 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((1 : K) * (0 : K)) + c 13 * ((1 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (1 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (1 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((1 : K) * (1 : K)) + c 13 * ((1 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have hh : (1 : K) * (c 12 + c 13) = 0 := by
      linear_combination (1 : K) * v0 + (-1 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h7 : c 14 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (0 : K)) + c 8 * ((0 : K) * (0 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (0 : K)) + c 11 * ((0 : K) * (0 : K)) + c 12 * ((0 : K) * (0 : K)) + c 13 * ((0 : K) * (0 : K)) + c 14 * ((0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (1 : K)) + c 8 * ((0 : K) * (1 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (1 : K)) + c 11 * ((0 : K) * (1 : K)) + c 12 * ((0 : K) * (1 : K)) + c 13 * ((0 : K) * (1 : K)) + c 14 * ((1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 0, 2])
    change c 0 * ((0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K)) + c 4 * ((0 : K) * (2 : K)) + c 5 * ((0 : K) * (0 : K)) + c 6 * ((0 : K) * (0 : K)) + c 7 * ((0 : K) * (2 : K)) + c 8 * ((0 : K) * (2 : K)) + c 9 * ((0 : K) * (0 : K)) + c 10 * ((0 : K) * (2 : K)) + c 11 * ((0 : K) * (2 : K)) + c 12 * ((0 : K) * (2 : K)) + c 13 * ((0 : K) * (2 : K)) + c 14 * ((2 : K) * (2 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have hh : (2 : K) * (c 14) = 0 := by
      linear_combination (1 : K) * v0 + (-2 : K) * v1 + (1 : K) * v2
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨![c 5, c 6, c 4, c 7, c 8, c 11, c 13], ?_⟩
  intro y
  rw [heval]
  change c 0 * (y 10 * y 9) + c 1 * (y 10 * y 7) + c 2 * (y 10 * y 11) + c 3 * (y 10 * y 12) + c 4 * (y 10 * y 13) + c 5 * (y 9 * y 7) + c 6 * (y 9 * y 11) + c 7 * (y 9 * y 12) + c 8 * (y 9 * y 13) + c 9 * (y 7 * y 11) + c 10 * (y 7 * y 12) + c 11 * (y 7 * y 13) + c 12 * (y 11 * y 12) + c 13 * (y 11 * y 13) + c 14 * (y 12 * y 13) = c 5 * ((1 : K) * (y 9 * y 7) + (-1 : K) * (y 10 * y 7)) + c 6 * ((1 : K) * (y 9 * y 11) + (-1 : K) * (y 10 * y 11)) + c 4 * ((1 : K) * (y 10 * y 13) + (-1 : K) * (y 10 * y 12)) + c 7 * ((1 : K) * (y 9 * y 12) + (-1 : K) * (y 10 * y 12)) + c 8 * ((1 : K) * (y 9 * y 13) + (-1 : K) * (y 10 * y 12)) + c 11 * ((1 : K) * (y 7 * y 13) + (-1 : K) * (y 7 * y 12)) + c 13 * ((1 : K) * (y 11 * y 13) + (-1 : K) * (y 11 * y 12))
  linear_combination (y 10 * y 9) * h0 + (y 10 * y 7) * h1 + (y 10 * y 11) * h2 + (y 10 * y 12) * h3 + (y 7 * y 11) * h4 + (y 7 * y 12) * h5 + (y 11 * y 12) * h6 + (y 12 * y 13) * h7

#print axioms difference_basis3_2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
