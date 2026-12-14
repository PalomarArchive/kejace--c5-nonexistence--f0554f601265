module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreSixBasis
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreClosureDimension
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreEigen0Degree5
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreEigen3Degree5

/-! Squarefree difference-basis identification on the actual symmetric tangent. -/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

private def rawForm5 (a : Fin 6 → K) (y : Fin 6 → K) : K :=
  a 0 * (y 0 * y 1 * y 2 * y 3 * y 4) + a 1 * (y 0 * y 1 * y 2 * y 3 * y 5) + a 2 * (y 0 * y 1 * y 2 * y 4 * y 5) + a 3 * (y 0 * y 1 * y 3 * y 4 * y 5) + a 4 * (y 0 * y 2 * y 3 * y 4 * y 5) + a 5 * (y 1 * y 2 * y 3 * y 4 * y 5)

private theorem eval_rawForm5 (a : Fin 6 → K) (y : Fin 6 → K) :
    eval y (rawPolynomial5 a) = rawForm5 a y := by
  simp [rawPolynomial5, rawExponent5, rawBits5, rawForm5, eval_monomial,
    Finsupp.prod_fintype, Fin.sum_univ_succ, Fin.prod_univ_succ, Finsupp.single_apply]
  <;> ring

def fold0_5 : Fin 6 → Fin 4 := ![0, 1, 1, 2, 2, 3]

/-- Every multiaffine degree-5 form on the six slots which vanishes on the symmetric
 tangent belongs to the saved difference basis. -/
theorem difference_basis0_5 [CharZero K] {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 5) (hma : ∀ i, P.degreeOf i ≤ 1)
    (hz : ∀ z : Fin 4 → K, eval (fun i ↦ z (fold0_5 i)) P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K,
      eval (fun i ↦ y (closureSlots012 i)) P =
        eigenForm0_5 a y := by
  let c : Fin 6 → K := fun k ↦ P.coeff (rawExponent5 k)
  have hexp : P = rawPolynomial5 c := rawPolynomial5_expansion hP hma
  have heval (v : Fin 6 → K) : eval v P = rawForm5 c v := by
    calc
      _ = eval v (rawPolynomial5 c) := congrArg (eval v) hexp
      _ = _ := eval_rawForm5 c v
  have hs (z : Fin 4 → K) : rawForm5 c (fun i ↦ z (fold0_5 i)) = 0 :=
    (heval _).symm.trans (hz z)
  have h0 : c 0 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 2, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 1, 2, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![0, 2, 0, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![0, 2, 1, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![0, 2, 2, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![1, 0, 2, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![1, 1, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![1, 1, 2, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![1, 2, 0, 0])
    change c 0 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![1, 2, 1, 0])
    change c 0 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![1, 2, 2, 0])
    change c 0 * ((1 : K) * (2 : K) * (2 : K) * (2 : K) * (2 : K)) + c 1 * ((1 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 2 * ((1 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 3 * ((1 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((1 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have hh : (4 : K) * (c 0) = 0 := by
      linear_combination (-1 : K) * v0 + (2 : K) * v1 + (-1 : K) * v2 + (2 : K) * v3 + (-4 : K) * v4 + (2 : K) * v5 + (-1 : K) * v6 + (2 : K) * v7 + (-1 : K) * v8 + (1 : K) * v9 + (-2 : K) * v10 + (1 : K) * v11 + (-2 : K) * v12 + (4 : K) * v13 + (-2 : K) * v14 + (1 : K) * v15 + (-2 : K) * v16 + (1 : K) * v17
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h1 : c 1 + c 2 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![0, 1, 1, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![0, 2, 0, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![0, 2, 0, 1])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![0, 2, 1, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![0, 2, 1, 1])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 3 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![1, 0, 1, 1])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![1, 1, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have v18 := hs (![1, 1, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v18
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v18
    have v19 := hs (![1, 1, 1, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v19
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v19
    have v20 := hs (![1, 2, 0, 0])
    change c 0 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v20
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v20
    have v21 := hs (![1, 2, 0, 1])
    change c 0 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (2 : K) * (2 : K) * (0 : K) * (1 : K)) + c 3 * ((1 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((1 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v21
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v21
    have v22 := hs (![1, 2, 1, 0])
    change c 0 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v22
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v22
    have v23 := hs (![1, 2, 1, 1])
    change c 0 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v23
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v23
    have hh : (2 : K) * (c 1 + c 2) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1 + (1 : K) * v2 + (-1 : K) * v3 + (2 : K) * v4 + (-2 : K) * v5 + (-2 : K) * v6 + (2 : K) * v7 + (-1 : K) * v8 + (1 : K) * v9 + (1 : K) * v10 + (-1 : K) * v11 + (1 : K) * v12 + (-1 : K) * v13 + (-1 : K) * v14 + (1 : K) * v15 + (-2 : K) * v16 + (2 : K) * v17 + (2 : K) * v18 + (-2 : K) * v19 + (1 : K) * v20 + (-1 : K) * v21 + (-1 : K) * v22 + (1 : K) * v23
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h2 : c 3 + c 4 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 0, 2, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 0, 2, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![0, 1, 1, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![0, 1, 2, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![0, 1, 2, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 3 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![1, 0, 1, 1])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![1, 0, 2, 0])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 3 * ((1 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![1, 0, 2, 1])
    change c 0 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (1 : K)) + c 2 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (1 : K)) + c 3 * ((1 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have v18 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v18
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v18
    have v19 := hs (![1, 1, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v19
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v19
    have v20 := hs (![1, 1, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v20
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v20
    have v21 := hs (![1, 1, 1, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v21
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v21
    have v22 := hs (![1, 1, 2, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v22
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v22
    have v23 := hs (![1, 1, 2, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) = 0 at v23
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v23
    have hh : (2 : K) * (c 3 + c 4) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1 + (2 : K) * v2 + (-2 : K) * v3 + (-1 : K) * v4 + (1 : K) * v5 + (1 : K) * v6 + (-1 : K) * v7 + (-2 : K) * v8 + (2 : K) * v9 + (1 : K) * v10 + (-1 : K) * v11 + (1 : K) * v12 + (-1 : K) * v13 + (-2 : K) * v14 + (2 : K) * v15 + (1 : K) * v16 + (-1 : K) * v17 + (-1 : K) * v18 + (1 : K) * v19 + (2 : K) * v20 + (-2 : K) * v21 + (-1 : K) * v22 + (1 : K) * v23
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h3 : c 5 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 0, 2, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 0, 2, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (2 : K) * (2 : K) * (1 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![0, 1, 1, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![0, 1, 2, 0])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![0, 1, 2, 1])
    change c 0 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (1 : K)) + c 2 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (1 : K)) + c 3 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (2 : K) * (2 : K) * (1 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![0, 2, 0, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![0, 2, 0, 1])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (0 : K) * (1 : K)) + c 3 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 4 * ((0 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 5 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![0, 2, 1, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![0, 2, 1, 1])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![0, 2, 2, 0])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 3 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 4 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) + c 5 * ((2 : K) * (2 : K) * (2 : K) * (2 : K) * (0 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![0, 2, 2, 1])
    change c 0 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (2 : K)) + c 1 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (1 : K)) + c 2 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (1 : K)) + c 3 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (1 : K)) + c 4 * ((0 : K) * (2 : K) * (2 : K) * (2 : K) * (1 : K)) + c 5 * ((2 : K) * (2 : K) * (2 : K) * (2 : K) * (1 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have hh : (4 : K) * (c 5) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1 + (2 : K) * v2 + (-2 : K) * v3 + (-1 : K) * v4 + (1 : K) * v5 + (2 : K) * v6 + (-2 : K) * v7 + (-4 : K) * v8 + (4 : K) * v9 + (2 : K) * v10 + (-2 : K) * v11 + (-1 : K) * v12 + (1 : K) * v13 + (2 : K) * v14 + (-2 : K) * v15 + (-1 : K) * v16 + (1 : K) * v17
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨![c 2, c 4], ?_⟩
  intro y
  rw [heval]
  change c 0 * (y 7 * y 6 * y 5 * y 12 * y 13) + c 1 * (y 7 * y 6 * y 5 * y 12 * y 14) + c 2 * (y 7 * y 6 * y 5 * y 13 * y 14) + c 3 * (y 7 * y 6 * y 12 * y 13 * y 14) + c 4 * (y 7 * y 5 * y 12 * y 13 * y 14) + c 5 * (y 6 * y 5 * y 12 * y 13 * y 14) = c 2 * ((1 : K) * (y 7 * y 6 * y 5 * y 13 * y 14) + (-1 : K) * (y 7 * y 6 * y 5 * y 12 * y 14)) + c 4 * ((1 : K) * (y 7 * y 5 * y 12 * y 13 * y 14) + (-1 : K) * (y 7 * y 6 * y 12 * y 13 * y 14))
  linear_combination (y 7 * y 6 * y 5 * y 12 * y 13) * h0 + (y 7 * y 6 * y 5 * y 12 * y 14) * h1 + (y 7 * y 6 * y 12 * y 13 * y 14) * h2 + (y 6 * y 5 * y 12 * y 13 * y 14) * h3

#print axioms difference_basis0_5

def fold3_5 : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 3]

/-- Every multiaffine degree-5 form on the six slots which vanishes on the symmetric
 tangent belongs to the saved difference basis. -/
theorem difference_basis3_5 [CharZero K] {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 5) (hma : ∀ i, P.degreeOf i ≤ 1)
    (hz : ∀ z : Fin 4 → K, eval (fun i ↦ z (fold3_5 i)) P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K,
      eval (fun i ↦ y (closureSlots234 i)) P =
        eigenForm3_5 a y := by
  let c : Fin 6 → K := fun k ↦ P.coeff (rawExponent5 k)
  have hexp : P = rawPolynomial5 c := rawPolynomial5_expansion hP hma
  have heval (v : Fin 6 → K) : eval v P = rawForm5 c v := by
    calc
      _ = eval v (rawPolynomial5 c) := congrArg (eval v) hexp
      _ = _ := eval_rawForm5 c v
  have hs (z : Fin 4 → K) : rawForm5 c (fun i ↦ z (fold3_5 i)) = 0 :=
    (heval _).symm.trans (hz z)
  have h0 : c 0 + c 1 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![0, 1, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![1, 0, 1, 1])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![1, 1, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![1, 1, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![1, 1, 1, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![2, 0, 0, 0])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![2, 0, 0, 1])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have v18 := hs (![2, 0, 1, 0])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v18
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v18
    have v19 := hs (![2, 0, 1, 1])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v19
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v19
    have v20 := hs (![2, 1, 0, 0])
    change c 0 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v20
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v20
    have v21 := hs (![2, 1, 0, 1])
    change c 0 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v21
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v21
    have v22 := hs (![2, 1, 1, 0])
    change c 0 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v22
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v22
    have v23 := hs (![2, 1, 1, 1])
    change c 0 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v23
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v23
    have hh : (2 : K) * (c 0 + c 1) = 0 := by
      linear_combination (-1 : K) * v0 + (1 : K) * v1 + (1 : K) * v2 + (-1 : K) * v3 + (1 : K) * v4 + (-1 : K) * v5 + (-1 : K) * v6 + (1 : K) * v7 + (2 : K) * v8 + (-2 : K) * v9 + (-2 : K) * v10 + (2 : K) * v11 + (-2 : K) * v12 + (2 : K) * v13 + (2 : K) * v14 + (-2 : K) * v15 + (-1 : K) * v16 + (1 : K) * v17 + (1 : K) * v18 + (-1 : K) * v19 + (1 : K) * v20 + (-1 : K) * v21 + (-1 : K) * v22 + (1 : K) * v23
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h1 : c 2 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 0, 2])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 1, 0, 2])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![1, 0, 0, 2])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![1, 1, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![1, 1, 0, 2])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![2, 0, 0, 0])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![2, 0, 0, 1])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![2, 0, 0, 2])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![2, 1, 0, 0])
    change c 0 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![2, 1, 0, 1])
    change c 0 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![2, 1, 0, 2])
    change c 0 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (2 : K)) + c 1 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (2 : K)) + c 2 * ((2 : K) * (2 : K) * (1 : K) * (2 : K) * (2 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((2 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((2 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have hh : (4 : K) * (c 2) = 0 := by
      linear_combination (-1 : K) * v0 + (2 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3 + (-2 : K) * v4 + (1 : K) * v5 + (2 : K) * v6 + (-4 : K) * v7 + (2 : K) * v8 + (-2 : K) * v9 + (4 : K) * v10 + (-2 : K) * v11 + (-1 : K) * v12 + (2 : K) * v13 + (-1 : K) * v14 + (1 : K) * v15 + (-2 : K) * v16 + (1 : K) * v17
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h2 : c 3 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 0, 2])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 0, 1, 2])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![1, 0, 0, 2])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![1, 0, 1, 1])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![1, 0, 1, 2])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![2, 0, 0, 0])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![2, 0, 0, 1])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![2, 0, 0, 2])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((2 : K) * (2 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((2 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((2 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![2, 0, 1, 0])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((2 : K) * (2 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((2 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((2 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![2, 0, 1, 1])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((2 : K) * (2 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((2 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((2 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![2, 0, 1, 2])
    change c 0 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (2 : K)) + c 1 * ((2 : K) * (2 : K) * (0 : K) * (1 : K) * (2 : K)) + c 2 * ((2 : K) * (2 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((2 : K) * (2 : K) * (1 : K) * (2 : K) * (2 : K)) + c 4 * ((2 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 5 * ((2 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have hh : (4 : K) * (c 3) = 0 := by
      linear_combination (-1 : K) * v0 + (2 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3 + (-2 : K) * v4 + (1 : K) * v5 + (2 : K) * v6 + (-4 : K) * v7 + (2 : K) * v8 + (-2 : K) * v9 + (4 : K) * v10 + (-2 : K) * v11 + (-1 : K) * v12 + (2 : K) * v13 + (-1 : K) * v14 + (1 : K) * v15 + (-2 : K) * v16 + (1 : K) * v17
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h3 : c 4 + c 5 = 0 := by
    have v0 := hs (![0, 0, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v0
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v0
    have v1 := hs (![0, 0, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v1
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v1
    have v2 := hs (![0, 0, 0, 2])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v2
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v2
    have v3 := hs (![0, 0, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v3
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v3
    have v4 := hs (![0, 0, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v4
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v4
    have v5 := hs (![0, 0, 1, 2])
    change c 0 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) = 0 at v5
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v5
    have v6 := hs (![0, 1, 0, 0])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v6
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v6
    have v7 := hs (![0, 1, 0, 1])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v7
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v7
    have v8 := hs (![0, 1, 0, 2])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v8
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v8
    have v9 := hs (![0, 1, 1, 0])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((0 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v9
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v9
    have v10 := hs (![0, 1, 1, 1])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((0 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v10
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v10
    have v11 := hs (![0, 1, 1, 2])
    change c 0 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (2 : K)) + c 1 * ((0 : K) * (0 : K) * (1 : K) * (1 : K) * (2 : K)) + c 2 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 3 * ((0 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 4 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 5 * ((0 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) = 0 at v11
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v11
    have v12 := hs (![1, 0, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v12
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v12
    have v13 := hs (![1, 0, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v13
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v13
    have v14 := hs (![1, 0, 0, 2])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (0 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v14
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v14
    have v15 := hs (![1, 0, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v15
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v15
    have v16 := hs (![1, 0, 1, 1])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v16
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v16
    have v17 := hs (![1, 0, 1, 2])
    change c 0 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (0 : K) * (1 : K) * (2 : K) * (2 : K)) = 0 at v17
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v17
    have v18 := hs (![1, 1, 0, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (0 : K) * (0 : K)) = 0 at v18
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v18
    have v19 := hs (![1, 1, 0, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (1 : K) * (1 : K)) = 0 at v19
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v19
    have v20 := hs (![1, 1, 0, 2])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (1 : K) * (0 : K) * (2 : K) * (2 : K)) = 0 at v20
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v20
    have v21 := hs (![1, 1, 1, 0])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (0 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (0 : K) * (0 : K)) = 0 at v21
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v21
    have v22 := hs (![1, 1, 1, 1])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (1 : K)) = 0 at v22
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v22
    have v23 := hs (![1, 1, 1, 2])
    change c 0 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (2 : K)) + c 1 * ((1 : K) * (1 : K) * (1 : K) * (1 : K) * (2 : K)) + c 2 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 3 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 4 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) + c 5 * ((1 : K) * (1 : K) * (1 : K) * (2 : K) * (2 : K)) = 0 at v23
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one] at v23
    have hh : (2 : K) * (c 4 + c 5) = 0 := by
      linear_combination (-1 : K) * v0 + (2 : K) * v1 + (-1 : K) * v2 + (1 : K) * v3 + (-2 : K) * v4 + (1 : K) * v5 + (1 : K) * v6 + (-2 : K) * v7 + (1 : K) * v8 + (-1 : K) * v9 + (2 : K) * v10 + (-1 : K) * v11 + (1 : K) * v12 + (-2 : K) * v13 + (1 : K) * v14 + (-1 : K) * v15 + (2 : K) * v16 + (-1 : K) * v17 + (-1 : K) * v18 + (2 : K) * v19 + (-1 : K) * v20 + (1 : K) * v21 + (-2 : K) * v22 + (1 : K) * v23
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨![c 1, c 5], ?_⟩
  intro y
  rw [heval]
  change c 0 * (y 10 * y 9 * y 7 * y 11 * y 12) + c 1 * (y 10 * y 9 * y 7 * y 11 * y 13) + c 2 * (y 10 * y 9 * y 7 * y 12 * y 13) + c 3 * (y 10 * y 9 * y 11 * y 12 * y 13) + c 4 * (y 10 * y 7 * y 11 * y 12 * y 13) + c 5 * (y 9 * y 7 * y 11 * y 12 * y 13) = c 1 * ((1 : K) * (y 10 * y 9 * y 7 * y 11 * y 13) + (-1 : K) * (y 10 * y 9 * y 7 * y 11 * y 12)) + c 5 * ((1 : K) * (y 9 * y 7 * y 11 * y 12 * y 13) + (-1 : K) * (y 10 * y 7 * y 11 * y 12 * y 13))
  linear_combination (y 10 * y 9 * y 7 * y 11 * y 12) * h0 + (y 10 * y 9 * y 7 * y 12 * y 13) * h1 + (y 10 * y 9 * y 11 * y 12 * y 13) * h2 + (y 10 * y 7 * y 11 * y 12 * y 13) * h3

#print axioms difference_basis3_5

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
