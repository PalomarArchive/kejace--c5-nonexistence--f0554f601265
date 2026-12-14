module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaDischarge

/-!
# The 4-of-5 Multiaffine Nullspace Theorem (`Nullspace4of5`)

This module proves unconditionally over **ANY infinite field `K`** (arbitrary characteristic!):

- **`multiaffine4_eq_zero_of_four_of_five_upper_vanish`:**
  Suppose `a, b : Fin 4 → K` satisfy `∑ m, a m = 0`, `∑ m, b m = 0`, and `rank([a; b]) = 2`
  (`∃ m₁ m₂, a m₁ * b m₂ ≠ b m₁ * a m₂`). For `u : Fin 5 → K` with `A1_k(u) ≠ 0`, let
  `Z_k(u) = -(∑ m, b m * u (k.succAbove m)) / (∑ m, a m * u (k.succAbove m))`.
  If a multiaffine polynomial `F : MvPolynomial (Fin 4) K` vanishes at
  `(Z_{j.succAbove 0}(u), ..., Z_{j.succAbove 3}(u))` for all `j ≠ skip` (4 of the 5 upper faces),
  then **`F = 0`**!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open MvPolynomial Function

noncomputable section

section Nullspace4of5

set_option linter.unusedSimpArgs false

variable {K : Type*} [Field K]

private def mon3 (e0 e1 e2 : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2

private def lin3 (a0 a1 a2 k : K) : MvPolynomial (Fin 3) K :=
  C a0 * X 0 + C a1 * X 1 + C a2 * X 2 + C k

private theorem neg_lin3 (a0 a1 a2 k : K) :
    -lin3 a0 a1 a2 k = lin3 (-a0) (-a1) (-a2) (-k) := by
  simp only [lin3, map_neg]; ring

private theorem m3_coeff_zero (m : Fin 3 →₀ ℕ) :
    (0 : MvPolynomial (Fin 3) K).coeff m = 0 := by simp

private theorem coeff_X_mul_mon3 (i : Fin 3) (P : MvPolynomial (Fin 3) K) (e0 e1 e2 : ℕ) :
    (X i * P).coeff (mon3 e0 e1 e2) =
      match i with
      | 0 => if 0 < e0 then P.coeff (mon3 (e0 - 1) e1 e2) else 0
      | 1 => if 0 < e1 then P.coeff (mon3 e0 (e1 - 1) e2) else 0
      | 2 => if 0 < e2 then P.coeff (mon3 e0 e1 (e2 - 1)) else 0 := by
  rw [mul_comm, MvPolynomial.coeff_mul_X']
  fin_cases i
  · dsimp
    split_ifs with h1 h2 h2
    · congr 1; ext r; fin_cases r <;> simp [mon3]
    · simp [mon3] at h1; omega
    · simp [mon3] at h1; omega
    · rfl
  · dsimp
    split_ifs with h1 h2 h2
    · congr 1; ext r; fin_cases r <;> simp [mon3]
    · simp [mon3] at h1; omega
    · simp [mon3] at h1; omega
    · rfl
  · dsimp
    split_ifs with h1 h2 h2
    · congr 1; ext r; fin_cases r <;> simp [mon3]
    · simp [mon3] at h1; omega
    · simp [mon3] at h1; omega
    · rfl

private theorem coeff_lin3_mul (a0 a1 a2 k : K) (P : MvPolynomial (Fin 3) K) (e0 e1 e2 : ℕ) :
    (lin3 a0 a1 a2 k * P).coeff (mon3 e0 e1 e2) =
      (if 0 < e0 then a0 * P.coeff (mon3 (e0 - 1) e1 e2) else 0) +
      (if 0 < e1 then a1 * P.coeff (mon3 e0 (e1 - 1) e2) else 0) +
      (if 0 < e2 then a2 * P.coeff (mon3 e0 e1 (e2 - 1)) else 0) +
      k * P.coeff (mon3 e0 e1 e2) := by
  have hdist : lin3 a0 a1 a2 k * P =
      C a0 * (X 0 * P) + C a1 * (X 1 * P) + C a2 * (X 2 * P) + C k * P := by
    dsimp only [lin3]; ring
  rw [hdist]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X_mul_mon3, mul_ite, mul_zero]

private theorem coeff_lin3_mon3 (a0 a1 a2 k : K) (e0 e1 e2 : ℕ) :
    (lin3 a0 a1 a2 k).coeff (mon3 e0 e1 e2) =
      (if e0 = 1 ∧ e1 = 0 ∧ e2 = 0 then a0 else 0) +
      (if e0 = 0 ∧ e1 = 1 ∧ e2 = 0 then a1 else 0) +
      (if e0 = 0 ∧ e1 = 0 ∧ e2 = 1 then a2 else 0) +
      (if e0 = 0 ∧ e1 = 0 ∧ e2 = 0 then k else 0) := by
  have h1 := coeff_lin3_mul a0 a1 a2 k 1 e0 e1 e2
  rw [mul_one] at h1
  rw [h1]
  have hone (b0 b1 b2 : ℕ) : (1 : MvPolynomial (Fin 3) K).coeff (mon3 b0 b1 b2) =
      if b0 = 0 ∧ b1 = 0 ∧ b2 = 0 then 1 else 0 := by
    rw [← C_1, coeff_C]
    have hiff : (0 = mon3 b0 b1 b2) ↔ (b0 = 0 ∧ b1 = 0 ∧ b2 = 0) := by
      constructor
      · intro h
        have h0 := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h
        have h1 := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 1) h
        have h2 := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) h
        simp [mon3] at h0 h1 h2
        exact ⟨h0.symm, h1.symm, h2.symm⟩
      · rintro ⟨rfl, rfl, rfl⟩; simp [mon3]
    simp [hiff]
  rw [hone, hone, hone, hone]
  have c0 : (if 0 < e0 then a0 * (if e0 - 1 = 0 ∧ e1 = 0 ∧ e2 = 0 then 1 else 0) else 0) =
      if e0 = 1 ∧ e1 = 0 ∧ e2 = 0 then a0 else 0 := by
    by_cases h : e0 = 1 ∧ e1 = 0 ∧ e2 = 0
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · rw [ite_eq_right h]; split_ifs <;> first | omega | simp
  have c1 : (if 0 < e1 then a1 * (if e0 = 0 ∧ e1 - 1 = 0 ∧ e2 = 0 then 1 else 0) else 0) =
      if e0 = 0 ∧ e1 = 1 ∧ e2 = 0 then a1 else 0 := by
    by_cases h : e0 = 0 ∧ e1 = 1 ∧ e2 = 0
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · rw [ite_eq_right h]; split_ifs <;> first | omega | simp
  have c2 : (if 0 < e2 then a2 * (if e0 = 0 ∧ e1 = 0 ∧ e2 - 1 = 0 then 1 else 0) else 0) =
      if e0 = 0 ∧ e1 = 0 ∧ e2 = 1 then a2 else 0 := by
    by_cases h : e0 = 0 ∧ e1 = 0 ∧ e2 = 1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · rw [ite_eq_right h]; split_ifs <;> first | omega | simp
  rw [c0, c1, c2]; split_ifs <;> simp

private def maskMon4 (mask : Fin 16) : Fin 4 →₀ ℕ :=
  ∑ i : Fin 4, if (mask.1 >>> i.1) % 2 = 1 then Finsupp.single i 1 else 0

private def clearedPoly3 (f : Fin 16 → K) (A B : Fin 5 → MvPolynomial (Fin 3) K) (j : Fin 5) :
    MvPolynomial (Fin 3) K :=
  ∑ mask : Fin 16, C (f mask) *
    ∏ i : Fin 4, if (mask.1 >>> i.1) % 2 = 1 then -B (j.succAbove i) else A (j.succAbove i)

private theorem coeff_clearedPoly3 (f : Fin 16 → K) (A B : Fin 5 → MvPolynomial (Fin 3) K) (j : Fin 5)
    (m : Fin 3 →₀ ℕ) :
    (clearedPoly3 f A B j).coeff m =
      f 0 * (A (j.succAbove 0) * (A (j.succAbove 1) * (A (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 1 * (-B (j.succAbove 0) * (A (j.succAbove 1) * (A (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 2 * (A (j.succAbove 0) * (-B (j.succAbove 1) * (A (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 3 * (-B (j.succAbove 0) * (-B (j.succAbove 1) * (A (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 4 * (A (j.succAbove 0) * (A (j.succAbove 1) * (-B (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 5 * (-B (j.succAbove 0) * (A (j.succAbove 1) * (-B (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 6 * (A (j.succAbove 0) * (-B (j.succAbove 1) * (-B (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 7 * (-B (j.succAbove 0) * (-B (j.succAbove 1) * (-B (j.succAbove 2) * A (j.succAbove 3)))).coeff m +
      f 8 * (A (j.succAbove 0) * (A (j.succAbove 1) * (A (j.succAbove 2) * -B (j.succAbove 3)))).coeff m +
      f 9 * (-B (j.succAbove 0) * (A (j.succAbove 1) * (A (j.succAbove 2) * -B (j.succAbove 3)))).coeff m +
      f 10 * (A (j.succAbove 0) * (-B (j.succAbove 1) * (A (j.succAbove 2) * -B (j.succAbove 3)))).coeff m +
      f 11 * (-B (j.succAbove 0) * (-B (j.succAbove 1) * (A (j.succAbove 2) * -B (j.succAbove 3)))).coeff m +
      f 12 * (A (j.succAbove 0) * (A (j.succAbove 1) * (-B (j.succAbove 2) * -B (j.succAbove 3)))).coeff m +
      f 13 * (-B (j.succAbove 0) * (A (j.succAbove 1) * (-B (j.succAbove 2) * -B (j.succAbove 3)))).coeff m +
      f 14 * (A (j.succAbove 0) * (-B (j.succAbove 1) * (-B (j.succAbove 2) * -B (j.succAbove 3)))).coeff m +
      f 15 * (-B (j.succAbove 0) * (-B (j.succAbove 1) * (-B (j.succAbove 2) * -B (j.succAbove 3)))).coeff m := by
  unfold clearedPoly3
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, Fin.prod_univ_four, Fin.reduceSucc,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
    show (4 : Fin 16).1 = 4 by rfl, show (5 : Fin 16).1 = 5 by rfl, show (6 : Fin 16).1 = 6 by rfl,
    show (7 : Fin 16).1 = 7 by rfl, show (8 : Fin 16).1 = 8 by rfl, show (9 : Fin 16).1 = 9 by rfl,
    show (10 : Fin 16).1 = 10 by rfl, show (11 : Fin 16).1 = 11 by rfl, show (12 : Fin 16).1 = 12 by rfl,
    show (13 : Fin 16).1 = 13 by rfl, show (14 : Fin 16).1 = 14 by rfl, show (15 : Fin 16).1 = 15 by rfl,
    show (3 : Fin 16).1 = 3 by rfl,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]
  simp only [mul_assoc]
  ring

private def f1A (c : K) : Fin 5 → MvPolynomial (Fin 3) K :=
  ![lin3 0 1 0 c, lin3 1 0 0 c, lin3 1 0 0 c, lin3 1 0 c 0, lin3 1 0 c (-(1 + c))]

private def f1B (d : K) : Fin 5 → MvPolynomial (Fin 3) K :=
  ![lin3 0 0 1 d, lin3 0 0 1 d, lin3 0 1 0 d, lin3 0 1 d 0, lin3 0 1 d (-(1 + d))]

private def f23A (al : K) : Fin 5 → MvPolynomial (Fin 3) K :=
  ![lin3 0 al 1 0, lin3 al 0 1 0, lin3 al 1 0 0, lin3 al 1 0 0, lin3 al 1 0 (-(1 + al))]

private def f23B : Fin 5 → MvPolynomial (Fin 3) K :=
  ![lin3 0 0 0 1, lin3 0 0 0 1, lin3 0 0 0 1, lin3 0 0 1 0, lin3 0 0 1 (-1)]

private theorem f1_c_0_021 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : c^2*f 10 + c^2*f 6 - c*d*f 11 - 2*c*d*f 14 - c*d*f 7 - c*f 13 + c*f 7 + 2*d^2*f 15 - f 15 + f 7 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_022 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : -c*f 11 - c*f 7 + 2*d*f 15 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_031 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : f 15 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 3 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_111 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : -c^2*f 2 - 2*c^2*f 4 - 2*c^2*f 8 + c*d*f 10 + 4*c*d*f 12 + 2*c*d*f 3 + c*d*f 5 + c*d*f 6 + c*d*f 9 - c*f 10 + c*f 2 - c*f 3 + c*f 9 - d^2*f 11 - 2*d^2*f 13 - d^2*f 14 - d^2*f 7 + d*f 13 + d*f 14 - d*f 6 - d*f 7 + f 11 + f 13 - f 3 - f 5 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 1 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_120 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : c*f 10 + 2*c*f 12 - d*f 11 - d*f 13 - d*f 7 + f 14 - f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_121 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : c*f 10 + c*f 6 - 2*d*f 14 - f 11 - f 13 - f 7 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_130 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : -f 14 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_200 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : -c^2*f 0 + 2*c*d*f 8 - 2*c*f 0 + 2*c*f 8 - d^2*f 10 + d^2*f 3 - d^2*f 9 + d*f 1 - d*f 10 + d*f 2 - d*f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_201 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : 3*c^2*f 0 - 2*c*d*f 1 - 2*c*d*f 2 - c*d*f 4 - c*d*f 8 - c*f 0 + c*f 8 + d^2*f 10 - d^2*f 12 + d^2*f 5 + d^2*f 6 + d^2*f 9 - d*f 12 + d*f 3 + d*f 4 - d*f 9 + f 1 - f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_210 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : -c*f 4 - 2*c*f 8 - d*f 12 + d*f 3 + d*f 5 + d*f 6 + d*f 9 - f 10 - f 12 + f 2 + f 4 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 1 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_211 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : -2*c*f 2 - c*f 4 - c*f 8 + d*f 10 + 2*d*f 12 + d*f 6 + f 3 + f 5 + f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 1 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_220 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : f 10 + f 12 + f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_300 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : c*f 0 - d*f 1 - d*f 2 + d*f 8 - f 0 + f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 3 0 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_301 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : 2*c*f 0 - d*f 4 - d*f 8 - f 1 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 3 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_310 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : -f 2 - f 4 - f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 3 1 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_0_400 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 0 = 0) : f 0 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 4 0 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_1_030 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 1 = 0) : c*f 12 - c*f 14 - c*f 6 + d*f 15 + f 14 - f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_1_102 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 1 = 0) : c^3*f 0 - c^2*d*f 1 - c^2*d*f 4 - c^2*d*f 8 - c^2*f 1 + c*d^2*f 12 + c*d^2*f 5 + c*d^2*f 9 + 2*c*d*f 3 + c*f 1 - c*f 9 - d^3*f 13 - d^2*f 11 + d^2*f 13 - d^2*f 7 + d*f 13 - d*f 5 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_1_201 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 1 = 0) : 2*c^2*f 0 - 2*c*d*f 1 - c*d*f 4 - c*d*f 8 + d^2*f 5 + d^2*f 9 + d*f 3 - d*f 9 + f 1 - f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_1_202 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 1 = 0) : -2*c*f 1 + d*f 5 + d*f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_1_301 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 1 = 0) : -f 1 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 3 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_2_102 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 2 = 0) : c^3*f 0 - c^2*d*f 1 - c^2*d*f 4 - c^2*d*f 8 - c^2*f 1 - 2*c^2*f 2 + c*d^2*f 12 + c*d^2*f 5 + c*d^2*f 9 + c*d*f 10 + 4*c*d*f 3 + c*d*f 6 + c*f 1 - c*f 3 - c*f 9 - d^3*f 13 - 2*d^2*f 11 + d^2*f 13 - 2*d^2*f 7 + d*f 11 + d*f 13 - d*f 5 + f 11 - f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_2_121 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 2 = 0) : -c*f 4 - c*f 8 + 2*d*f 12 + f 10 - f 13 + f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_2_130 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 2 = 0) : f 12 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_2_201 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 2 = 0) : 2*c^2*f 0 - 2*c*d*f 1 - c*d*f 4 - c*d*f 8 - c*f 2 + d^2*f 5 + d^2*f 9 + 2*d*f 3 - d*f 9 + f 1 - f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_2_202 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 2 = 0) : -2*c*f 1 + d*f 5 + d*f 9 + f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_2_220 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 2 = 0) : -f 4 - f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_2_301 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 2 = 0) : -f 1 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 3 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_013 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : -c*f 7 + d*f 15 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_021 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : -c^2*f 4 + c*d*f 12 + c*d*f 6 + c*f 10 - c*f 13 - c*f 14 - c*f 6 - d^2*f 14 + 2*d*f 15 + f 14 - f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_022 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : c*f 6 - d*f 14 + f 15 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_102 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : -2*c^2*f 1 - c^2*f 2 + c*d*f 10 + 2*c*d*f 3 + c*d*f 5 + 2*c*d*f 9 - 2*d^2*f 11 - d^2*f 13 + d*f 11 - d*f 7 + f 11 - f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_103 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : c*f 3 - d*f 11 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 0 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_111 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : 2*c^2*f 0 - c^2*f 4 + c*d*f 12 - c*d*f 2 - c*d*f 4 + c*d*f 5 - 2*c*d*f 8 + c*f 10 + c*f 6 + 2*c*f 9 + d^2*f 10 + d^2*f 12 - d^2*f 13 - d*f 10 - 2*d*f 11 + d*f 6 - 2*d*f 7 - f 10 + f 13 + f 2 - f 5 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 1 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_112 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : -c*f 2 + c*f 5 + d*f 10 - d*f 13 - f 11 - f 7 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 1 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_120 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : c*f 12 - 2*c*f 8 + d*f 10 - d*f 13 + d*f 6 - f 12 + f 4 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_121 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : -c*f 4 + d*f 12 + f 10 - f 13 + f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_130 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : f 12 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_202 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : -c*f 1 + d*f 9 + f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_211 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : c*f 0 - d*f 8 - f 2 + f 5 + f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 1 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_3_220 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : -f 4 - f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_013 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : -c*f 7 + d*f 15 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_022 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : c*f 6 - d*f 14 + f 15 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_103 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : c*f 3 - d*f 11 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 0 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_112 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : -c*f 2 + c*f 5 + d*f 10 - d*f 13 - f 11 - f 7 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 1 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_121 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : -c*f 4 + d*f 12 + f 10 - f 13 + f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_130 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : f 12 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 1 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_202 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : -c*f 1 + d*f 9 + f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_211 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : c*f 0 - d*f 8 - f 2 + f 5 + f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 1 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_c_4_220 (c d : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : -f 4 - f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 2 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f1A, f1B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f1_kill_013_nznz (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_1_301 c d h1
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_3_130 c d h3
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_3_013 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 7 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_3_022 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (c) * f 6 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hc)
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_0_022 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 11 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_0_121 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_3_103 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (c) * f 3 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hc)
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_3_202 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (d) * f 9 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hd)
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_1_202 c d h1
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (d) * f 5 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hd)
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_3_121 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 4 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_3_220 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, hf4, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_013_znz (c d : K) (hc : c = 0) (hd : d ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hc
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hc
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_1_301 c d h1
    subst hc
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_3_130 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_1_030 c d h1
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_0_021 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_3_121 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_3_112 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_3_120 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_3_220 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf4, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_3_102 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf4, hf8, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_3_111 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf4, hf8, hf2, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_3_211 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf4, hf8, hf2, hf3, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_013_nzz (c d : K) (hc : c ≠ 0) (hd : d = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hd
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hd
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_1_301 c d h1
    subst hd
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_3_130 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_3_202 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_0_300 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_3_220 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_1_201 c d h1
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_3_211 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_3_102 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_3_112 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_210 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, hf7, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_3_121 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, hf7, hf10, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_013_zz (c d : K) (hc : c = 0) (hd : d = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hc; subst hd
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_3_202 c d h3
    subst hc; subst hd
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_0_301 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_3_130 c d h3
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_0_201 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_0_300 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_0_120 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_3_220 c d h3
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_3_102 c d h3
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_0_021 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_0_211 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, hf5, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_3_121 c d h3
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, hf5, hf2, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_013 (c d : K) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0) (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0) (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : ∀ m : Fin 16, f m = 0 := by
  by_cases hc : c = 0
  · by_cases hd : d = 0
    · exact f1_kill_013_zz c d hc hd h0 h1 h3
    · exact f1_kill_013_znz c d hc hd h0 h1 h3
  · by_cases hd : d = 0
    · exact f1_kill_013_nzz c d hc hd h0 h1 h3
    · exact f1_kill_013_nznz c d hc hd h0 h1 h3

private theorem f1_kill_014_nznz (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h4 : clearedPoly3 f (f1A c) (f1B d) 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_1_301 c d h1
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_4_130 c d h4
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_4_013 c d h4
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 7 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_4_022 c d h4
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (c) * f 6 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hc)
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_0_022 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 11 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_0_121 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_4_103 c d h4
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (c) * f 3 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hc)
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_4_202 c d h4
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (d) * f 9 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hd)
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_1_202 c d h1
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (d) * f 5 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hd)
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_4_121 c d h4
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 4 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_4_220 c d h4
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, hf4, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_014_znz (c d : K) (hc : c = 0) (hd : d ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h4 : clearedPoly3 f (f1A c) (f1B d) 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hc
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hc
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_1_301 c d h1
    subst hc
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_4_130 c d h4
    subst hc
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_1_030 c d h1
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_0_021 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_4_121 c d h4
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_4_112 c d h4
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_1_102 c d h1
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-d) * f 5 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hd)
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_0_111 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_0_211 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf5, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_200 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf5, hf3, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (d) * f 2 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hd)
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_0_210 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf5, hf3, hf9, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_4_220 c d h4
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf6, hf10, hf7, hf13, hf11, hf5, hf3, hf9, hf2, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_014_nzz (c d : K) (hc : c ≠ 0) (hd : d = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h4 : clearedPoly3 f (f1A c) (f1B d) 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hd
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hd
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_1_301 c d h1
    subst hd
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_4_130 c d h4
    subst hd
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_4_202 c d h4
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_0_300 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_4_220 c d h4
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_1_201 c d h1
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_4_211 c d h4
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_210 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_4_121 c d h4
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf10, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_0_111 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf10, hf6, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_4_112 c d h4
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf10, hf6, hf13, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_014_zz (c d : K) (hc : c = 0) (hd : d = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0)
    (h4 : clearedPoly3 f (f1A c) (f1B d) 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hc; subst hd
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_4_202 c d h4
    subst hc; subst hd
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_0_301 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_4_130 c d h4
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_0_201 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_0_300 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_0_120 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_4_220 c d h4
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_0_021 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_4_112 c d h4
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_0_211 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf7, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf7, hf11, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf7, hf11, hf5, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_4_121 c d h4
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf7, hf11, hf5, hf2, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_014 (c d : K) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0) (h1 : clearedPoly3 f (f1A c) (f1B d) 1 = 0) (h4 : clearedPoly3 f (f1A c) (f1B d) 4 = 0) : ∀ m : Fin 16, f m = 0 := by
  by_cases hc : c = 0
  · by_cases hd : d = 0
    · exact f1_kill_014_zz c d hc hd h0 h1 h4
    · exact f1_kill_014_znz c d hc hd h0 h1 h4
  · by_cases hd : d = 0
    · exact f1_kill_014_nzz c d hc hd h0 h1 h4
    · exact f1_kill_014_nznz c d hc hd h0 h1 h4

private theorem f1_kill_023_nznz (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h2 : clearedPoly3 f (f1A c) (f1B d) 2 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_2_301 c d h2
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_2_130 c d h2
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_3_013 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 7 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_3_022 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (c) * f 6 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hc)
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_0_022 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 11 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_0_121 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_3_103 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (c) * f 3 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hc)
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_3_202 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (d) * f 9 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hd)
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_2_202 c d h2
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (d) * f 5 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hd)
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_3_121 c d h3
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-c) * f 4 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc)
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_2_220 c d h2
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf11, hf13, hf3, hf9, hf5, hf4, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_023_znz (c d : K) (hc : c = 0) (hd : d ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h2 : clearedPoly3 f (f1A c) (f1B d) 2 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hc
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hc
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_2_301 c d h2
    subst hc
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_2_130 c d h2
    subst hc
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_0_021 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_3_021 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_3_121 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_3_112 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_3_120 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf13, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_2_220 c d h2
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf13, hf11, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf13, hf11, hf4, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_3_102 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf13, hf11, hf4, hf8, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_3_111 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf13, hf11, hf4, hf8, hf2, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_3_211 c d h3
    subst hc
    try simp only [hf0, hf15, hf1, hf12, hf14, hf7, hf6, hf10, hf13, hf11, hf4, hf8, hf2, hf3, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_023_nzz (c d : K) (hc : c ≠ 0) (hd : d = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h2 : clearedPoly3 f (f1A c) (f1B d) 2 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hd
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hd
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_2_301 c d h2
    subst hd
    try simp only [hf0, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_2_130 c d h2
    subst hd
    try simp only [hf0, hf15, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_3_202 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_0_300 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_2_220 c d h2
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_2_201 c d h2
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_3_211 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_3_102 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_3_112 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_210 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, hf7, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_3_121 c d h3
    subst hd
    try simp only [hf0, hf15, hf1, hf12, hf14, hf3, hf8, hf4, hf2, hf9, hf5, hf11, hf7, hf10, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_023_zz (c d : K) (hc : c = 0) (hd : d = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0)
    (h2 : clearedPoly3 f (f1A c) (f1B d) 2 = 0)
    (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f1_c_0_400 c d h0
    subst hc; subst hd
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f1_c_2_202 c d h2
    subst hc; subst hd
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f1_c_0_301 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f1_c_0_031 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f1_c_2_130 c d h2
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f1_c_0_130 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f1_c_0_201 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f1_c_0_300 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f1_c_0_120 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f1_c_2_220 c d h2
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f1_c_2_102 c d h2
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f1_c_0_021 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f1_c_0_211 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f1_c_0_310 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f1_c_0_220 c d h0
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, hf5, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f1_c_2_121 c d h2
    subst hc; subst hd
    try simp only [hf0, hf3, hf1, hf15, hf12, hf14, hf9, hf8, hf6, hf4, hf11, hf7, hf5, hf2, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f1_kill_023 (c d : K) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f1A c) (f1B d) 0 = 0) (h2 : clearedPoly3 f (f1A c) (f1B d) 2 = 0) (h3 : clearedPoly3 f (f1A c) (f1B d) 3 = 0) : ∀ m : Fin 16, f m = 0 := by
  by_cases hc : c = 0
  · by_cases hd : d = 0
    · exact f1_kill_023_zz c d hc hd h0 h2 h3
    · exact f1_kill_023_znz c d hc hd h0 h2 h3
  · by_cases hd : d = 0
    · exact f1_kill_023_nzz c d hc hd h0 h2 h3
    · exact f1_kill_023_nznz c d hc hd h0 h2 h3

private theorem f23_c_0_001 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : al*f 7 - f 15 + f 7 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_002 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : -al*f 6 + f 14 + f 15 - f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_003 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : -f 14 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 0 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_010 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : -al*f 3 + f 11 - f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_012 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : al*f 4 + f 10 - f 12 - f 13 + f 4 + f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_013 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : f 12 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_020 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : al*f 1 + f 1 + f 3 - f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_021 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : -al*f 0 - f 0 - f 2 + f 5 + f 8 + f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_022 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : -f 4 - f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_030 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : -f 1 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_0_031 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 0 = 0) : f 0 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 3 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_2_003 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 2 = 0) : al*f 4 - f 12 - f 13 - f 14 + f 4 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 0 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_2_020 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 2 = 0) : al^2*f 2 - al*f 10 + al*f 2 + f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_2_021 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 2 = 0) : -al^2*f 0 - al*f 0 + al*f 10 + al*f 6 + al*f 8 - f 1 - f 2 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_2_030 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 2 = 0) : -al*f 2 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_3_010 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 3 = 0) : -al^2*f 6 + al*f 14 - al*f 3 - al*f 6 + f 11 - f 3 - f 7 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_3_012 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 3 = 0) : -al*f 0 + al*f 12 - f 0 + f 10 - f 4 + f 8 + f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_3_013 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 3 = 0) : -f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_3_020 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 3 = 0) : al^2*f 2 - al*f 10 + al*f 2 + al*f 6 + f 3 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_3_021 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 3 = 0) : -al^2*f 0 - al*f 0 + al*f 10 - al*f 4 + al*f 8 - f 1 - f 2 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_3_030 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 3 = 0) : -al*f 2 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 3 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_4_001 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 4 = 0) : f 15 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 0 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_4_002 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 4 = 0) : -f 13 - f 14 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 0 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_4_010 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 4 = 0) : -f 7 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 0)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_4_011 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 4 = 0) : -al*f 14 - f 11 + f 5 + f 6 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_4_012 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 4 = 0) : al*f 12 + f 10 - f 4 + f 9 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 2)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_4_013 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 4 = 0) : -f 8 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 1 3)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_c_4_021 (al : K) {f : Fin 16 → K}
    (h : clearedPoly3 f (f23A al) f23B 4 = 0) : al*f 10 - al*f 4 - f 1 - f 2 = 0 := by
  have h1 := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (mon3 0 2 1)) h
  rw [m3_coeff_zero, coeff_clearedPoly3] at h1
  simp only [f23A, f23B, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceLT, Fin.reduceSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, neg_lin3] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp (config := { singlePass := true }) only [coeff_lin3_mul] at h1
  simp only [Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at h1
  simp only [coeff_lin3_mon3, Nat.reduceEqDiff, and_true, true_and, and_false, false_and,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_zero] at h1
  linear_combination h1

private theorem f23_kill_s1_nz (al : K) (hal : al ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h2 : clearedPoly3 f (f23A al) f23B 2 = 0)
    (h3 : clearedPoly3 f (f23A al) f23B 3 = 0)
    (h4 : clearedPoly3 f (f23A al) f23B 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    try simp only [hf0, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_3_013 al h3
    try simp only [hf0, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_4_010 al h4
    try simp only [hf0, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_4_001 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_4_002 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_2_030 al h2
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-al) * f 2 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hal)
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_4_021 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (al) * f 10 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hal)
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_4_012 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_0_020 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_0_021 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_4_011 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, hf11, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s1_z (al : K) (hal : al = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h2 : clearedPoly3 f (f23A al) f23B 2 = 0)
    (h3 : clearedPoly3 f (f23A al) f23B 3 = 0)
    (h4 : clearedPoly3 f (f23A al) f23B 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    subst hal
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_2_020 al h2
    subst hal
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    subst hal
    try simp only [hf0, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    subst hal
    try simp only [hf0, hf3, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_3_013 al h3
    subst hal
    try simp only [hf0, hf3, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_4_010 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_4_001 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_2_021 al h2
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_4_002 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_0_020 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_4_012 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_0_002 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_4_011 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, hf10, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s1 (al : K) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0) (h2 : clearedPoly3 f (f23A al) f23B 2 = 0) (h3 : clearedPoly3 f (f23A al) f23B 3 = 0) (h4 : clearedPoly3 f (f23A al) f23B 4 = 0) : ∀ m : Fin 16, f m = 0 := by
  by_cases hal : al = 0
  · exact f23_kill_s1_z al hal h0 h2 h3 h4
  · exact f23_kill_s1_nz al hal h0 h2 h3 h4

private theorem f23_kill_s2_nz (al : K) (hal : al ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h1 : clearedPoly3 f (f23A al) f23B 1 = 0)
    (h3 : clearedPoly3 f (f23A al) f23B 3 = 0)
    (h4 : clearedPoly3 f (f23A al) f23B 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    try simp only [hf0, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_3_013 al h3
    try simp only [hf0, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_4_010 al h4
    try simp only [hf0, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_4_001 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_4_002 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_3_030 al h3
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-al) * f 2 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hal)
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_4_021 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (al) * f 10 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hal)
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_4_012 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_0_020 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_0_021 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_4_011 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, hf11, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s2_z (al : K) (hal : al = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h1 : clearedPoly3 f (f23A al) f23B 1 = 0)
    (h3 : clearedPoly3 f (f23A al) f23B 3 = 0)
    (h4 : clearedPoly3 f (f23A al) f23B 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    subst hal
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_3_020 al h3
    subst hal
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    subst hal
    try simp only [hf0, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    subst hal
    try simp only [hf0, hf3, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_3_013 al h3
    subst hal
    try simp only [hf0, hf3, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_4_010 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_4_001 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_3_021 al h3
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_4_002 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_0_020 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_4_012 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_0_002 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_4_011 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, hf10, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s2 (al : K) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0) (h1 : clearedPoly3 f (f23A al) f23B 1 = 0) (h3 : clearedPoly3 f (f23A al) f23B 3 = 0) (h4 : clearedPoly3 f (f23A al) f23B 4 = 0) : ∀ m : Fin 16, f m = 0 := by
  by_cases hal : al = 0
  · exact f23_kill_s2_z al hal h0 h1 h3 h4
  · exact f23_kill_s2_nz al hal h0 h1 h3 h4

private theorem f23_kill_s3_nz (al : K) (hal : al ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h1 : clearedPoly3 f (f23A al) f23B 1 = 0)
    (h2 : clearedPoly3 f (f23A al) f23B 2 = 0)
    (h4 : clearedPoly3 f (f23A al) f23B 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    try simp only [hf0, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_4_013 al h4
    try simp only [hf0, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_4_010 al h4
    try simp only [hf0, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_4_001 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_4_002 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_2_030 al h2
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-al) * f 2 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hal)
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_4_021 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (al) * f 10 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hal)
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_4_012 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_0_020 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_0_021 al h0
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_4_011 al h4
    try simp only [hf0, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf13, hf2, hf10, hf9, hf3, hf11, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s3_z (al : K) (hal : al = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h1 : clearedPoly3 f (f23A al) f23B 1 = 0)
    (h2 : clearedPoly3 f (f23A al) f23B 2 = 0)
    (h4 : clearedPoly3 f (f23A al) f23B 4 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    subst hal
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_2_020 al h2
    subst hal
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    subst hal
    try simp only [hf0, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    subst hal
    try simp only [hf0, hf3, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_4_013 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_4_010 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_4_001 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_2_021 al h2
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_4_002 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_0_020 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_4_012 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_0_002 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_4_011 al h4
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf7, hf15, hf14, hf4, hf11, hf2, hf13, hf9, hf10, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s3 (al : K) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0) (h1 : clearedPoly3 f (f23A al) f23B 1 = 0) (h2 : clearedPoly3 f (f23A al) f23B 2 = 0) (h4 : clearedPoly3 f (f23A al) f23B 4 = 0) : ∀ m : Fin 16, f m = 0 := by
  by_cases hal : al = 0
  · exact f23_kill_s3_z al hal h0 h1 h2 h4
  · exact f23_kill_s3_nz al hal h0 h1 h2 h4

private theorem f23_kill_s4_nz (al : K) (hal : al ≠ 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h1 : clearedPoly3 f (f23A al) f23B 1 = 0)
    (h2 : clearedPoly3 f (f23A al) f23B 2 = 0)
    (h3 : clearedPoly3 f (f23A al) f23B 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    try simp only [hf0, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_3_013 al h3
    try simp only [hf0, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    try simp only [hf0, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    try simp only [hf0, hf1, hf12, hf8, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_2_003 al h2
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_2_030 al h2
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (-al) * f 2 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hal)
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_3_021 al h3
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    have hmul : (al) * f 10 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp hmul).resolve_left (hal)
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_2_020 al h2
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, hf10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, hf10, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_0_020 al h0
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, hf10, hf3, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_0_021 al h0
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, hf10, hf3, hf11, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_0_012 al h0
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, hf10, hf3, hf11, hf9, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_0_002 al h0
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, hf10, hf3, hf11, hf9, hf5, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_3_010 al h3
    try simp only [hf0, hf1, hf12, hf8, hf14, hf4, hf13, hf2, hf10, hf3, hf11, hf9, hf5, hf6, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s4_z (al : K) (hal : al = 0) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0)
    (h1 : clearedPoly3 f (f23A al) f23B 1 = 0)
    (h2 : clearedPoly3 f (f23A al) f23B 2 = 0)
    (h3 : clearedPoly3 f (f23A al) f23B 3 = 0)
    : ∀ m : Fin 16, f m = 0 := by
  have hf0 : f 0 = 0 := by
    have hc0 := f23_c_0_031 al h0
    subst hal
    linear_combination hc0
  have hf3 : f 3 = 0 := by
    have hc0 := f23_c_2_020 al h2
    subst hal
    try simp only [hf0, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf1 : f 1 = 0 := by
    have hc0 := f23_c_0_030 al h0
    subst hal
    try simp only [hf0, hf3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf12 : f 12 = 0 := by
    have hc0 := f23_c_0_013 al h0
    subst hal
    try simp only [hf0, hf3, hf1, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf8 : f 8 = 0 := by
    have hc0 := f23_c_3_013 al h3
    subst hal
    try simp only [hf0, hf3, hf1, hf12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf14 : f 14 = 0 := by
    have hc0 := f23_c_0_003 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf4 : f 4 = 0 := by
    have hc0 := f23_c_0_022 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf11 : f 11 = 0 := by
    have hc0 := f23_c_0_010 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf2 : f 2 = 0 := by
    have hc0 := f23_c_2_021 al h2
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf9 : f 9 = 0 := by
    have hc0 := f23_c_0_020 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, hf2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf7 : f 7 = 0 := by
    have hc0 := f23_c_3_010 al h3
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, hf2, hf9, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf15 : f 15 = 0 := by
    have hc0 := f23_c_0_001 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, hf2, hf9, hf7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf6 : f 6 = 0 := by
    have hc0 := f23_c_0_002 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, hf2, hf9, hf7, hf15, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf13 : f 13 = 0 := by
    have hc0 := f23_c_2_003 al h2
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, hf2, hf9, hf7, hf15, hf6, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination -hc0
  have hf5 : f 5 = 0 := by
    have hc0 := f23_c_0_021 al h0
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, hf2, hf9, hf7, hf15, hf6, hf13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  have hf10 : f 10 = 0 := by
    have hc0 := f23_c_3_012 al h3
    subst hal
    try simp only [hf0, hf3, hf1, hf12, hf8, hf14, hf4, hf11, hf2, hf9, hf7, hf15, hf6, hf13, hf5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hc0
    linear_combination hc0
  intro m; fin_cases m <;> assumption

private theorem f23_kill_s4 (al : K) {f : Fin 16 → K}
    (h0 : clearedPoly3 f (f23A al) f23B 0 = 0) (h1 : clearedPoly3 f (f23A al) f23B 1 = 0) (h2 : clearedPoly3 f (f23A al) f23B 2 = 0) (h3 : clearedPoly3 f (f23A al) f23B 3 = 0) : ∀ m : Fin 16, f m = 0 := by
  by_cases hal : al = 0
  · exact f23_kill_s4_z al hal h0 h1 h2 h3
  · exact f23_kill_s4_nz al hal h0 h1 h2 h3


private theorem eval_aeval_eq {σ τ : Type*} (v : τ → K) (g : σ → MvPolynomial τ K)
    (F : MvPolynomial σ K) : eval v (aeval g F) = eval (fun i ↦ eval v (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp]

private theorem mask_bit_recover (a0 a1 a2 a3 : ℕ)
    (h0 : a0 ≤ 1) (h1 : a1 ≤ 1) (h2 : a2 ≤ 1) (h3 : a3 ≤ 1) (i : Fin 4) :
    (if (((if a0 = 0 then 0 else 1) + (if a1 = 0 then 0 else 2) +
          (if a2 = 0 then 0 else 4) + (if a3 = 0 then 0 else 8)) >>> i.1) % 2 = 1 then 1 else 0) =
      ![a0, a1, a2, a3] i := by
  interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;>
    fin_cases i <;> decide

private theorem multiaffine4_eval_eq {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1) (z : Fin 4 → K) :
    eval z F = ∑ mask : Fin 16, F.coeff (maskMon4 mask) *
      ∏ i : Fin 4, if (mask.1 >>> i.1) % 2 = 1 then z i else 1 := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  let toMask : (Fin 4 →₀ ℕ) → Fin 16 := fun d ↦
    ⟨(if d 0 = 0 then 0 else 1) + (if d 1 = 0 then 0 else 2) +
     (if d 2 = 0 then 0 else 4) + (if d 3 = 0 then 0 else 8), by
      have h0 : (if d 0 = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
      have h1 : (if d 1 = 0 then 0 else 2) ≤ 2 := by split_ifs <;> omega
      have h2 : (if d 2 = 0 then 0 else 4) ≤ 4 := by split_ifs <;> omega
      have h3 : (if d 3 = 0 then 0 else 8) ≤ 8 := by split_ifs <;> omega
      omega⟩
  have hmask_val (mask : Fin 16) (i : Fin 4) :
      maskMon4 mask i = if (mask.1 >>> i.1) % 2 = 1 then 1 else 0 := by
    unfold maskMon4
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro k _ hki; split_ifs <;> simp [Finsupp.single_apply, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hmon_eq (d : Fin 4 →₀ ℕ) (hd : d ∈ F.support) : maskMon4 (toMask d) = d := by
    ext i
    rw [hmask_val]
    have h0 : d 0 ≤ 1 := (monomial_le_degreeOf 0 hd).trans (hMA 0)
    have h1 : d 1 ≤ 1 := (monomial_le_degreeOf 1 hd).trans (hMA 1)
    have h2 : d 2 ≤ 1 := (monomial_le_degreeOf 2 hd).trans (hMA 2)
    have h3 : d 3 ≤ 1 := (monomial_le_degreeOf 3 hd).trans (hMA 3)
    dsimp [toMask]
    rw [mask_bit_recover (d 0) (d 1) (d 2) (d 3) h0 h1 h2 h3 i]
    fin_cases i <;> rfl
  have hterm (mask : Fin 16) :
      eval z (monomial (maskMon4 mask) (F.coeff (maskMon4 mask))) =
        F.coeff (maskMon4 mask) * ∏ i : Fin 4, if (mask.1 >>> i.1) % 2 = 1 then z i else 1 := by
    rw [eval_monomial]; congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hmask_val]; split_ifs <;> simp
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (F.support.image toMask))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [← hterm (toMask d), hmon_eq d hd]
    · intro d1 hd1 d2 hd2 heq
      rw [← hmon_eq d1 hd1, ← hmon_eq d2 hd2, heq]
  · intro mask _ hnot
    have h0 : F.coeff (maskMon4 mask) = 0 := by
      by_contra hne
      have hmem : maskMon4 mask ∈ F.support := mem_support_iff.mpr hne
      apply hnot; refine Finset.mem_image.mpr ⟨maskMon4 mask, hmem, ?_⟩
      ext
      dsimp only [toMask]
      rw [hmask_val mask 0, hmask_val mask 1, hmask_val mask 2, hmask_val mask 3]
      have hlt := mask.2
      interval_cases (mask.1) <;> decide
    rw [h0, zero_mul]

private theorem multiaffine4_eq_zero_of_coeff_mask_zero {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1)
    (h0 : ∀ mask : Fin 16, F.coeff (maskMon4 mask) = 0) : F = 0 := by
  ext d
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hd : d ∈ F.support := mem_support_iff.mpr hne
  have hle (i : Fin 4) : d i ≤ 1 := (monomial_le_degreeOf i hd).trans (hMA i)
  let mask : Fin 16 :=
    ⟨(if d 0 = 0 then 0 else 1) + (if d 1 = 0 then 0 else 2) +
     (if d 2 = 0 then 0 else 4) + (if d 3 = 0 then 0 else 8), by
      have h0' : (if d 0 = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
      have h1' : (if d 1 = 0 then 0 else 2) ≤ 2 := by split_ifs <;> omega
      have h2' : (if d 2 = 0 then 0 else 4) ≤ 4 := by split_ifs <;> omega
      have h3' : (if d 3 = 0 then 0 else 8) ≤ 8 := by split_ifs <;> omega
      omega⟩
  have hmeq : maskMon4 mask = d := by
    ext i
    have hmv : maskMon4 mask i = if (mask.1 >>> i.1) % 2 = 1 then 1 else 0 := by
      unfold maskMon4; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · split_ifs <;> simp
      · intro k _ hki; split_ifs <;> simp [Finsupp.single_apply, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hmv]
    have h0' := hle 0; have h1' := hle 1; have h2' := hle 2; have h3' := hle 3
    dsimp [mask]
    rw [mask_bit_recover (d 0) (d 1) (d 2) (d 3) h0' h1' h2' h3' i]
    fin_cases i <;> rfl
  exact hne (hmeq ▸ h0 mask)

private theorem clearedPoly3_eq_zero_of_eval_vanish [Infinite K]
    {a b : Fin 4 → K} (A B : Fin 5 → MvPolynomial (Fin 3) K)
    (hA_ne : ∀ k : Fin 5, A k ≠ 0)
    (hA_ev : ∀ (k : Fin 5) (v : Fin 3 → K),
      eval v (A k) = ∑ m : Fin 4, a m * (![v 0, v 1, v 2, 1, 0] : Fin 5 → K) (k.succAbove m))
    (hB_ev : ∀ (k : Fin 5) (v : Fin 3 → K),
      eval v (B k) = ∑ m : Fin 4, b m * (![v 0, v 1, v 2, 1, 0] : Fin 5 → K) (k.succAbove m))
    {F : MvPolynomial (Fin 4) K} (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1)
    (j : Fin 5)
    (hF : ∀ (u : Fin 5 → K),
      (∀ k : Fin 5, ∑ m : Fin 4, a m * u (k.succAbove m) ≠ 0) →
      eval (fun i : Fin 4 ↦
        -(∑ m : Fin 4, b m * u ((j.succAbove i).succAbove m)) /
         (∑ m : Fin 4, a m * u ((j.succAbove i).succAbove m))) F = 0) :
    clearedPoly3 (fun mask ↦ F.coeff (maskMon4 mask)) A B j = 0 := by
  have hprod_ne : (∏ k : Fin 5, A k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun v hv ↦ ?_
  rw [map_prod] at hv
  have hvA : ∀ k : Fin 5, eval v (A k) ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mp hv k (Finset.mem_univ k)
  let u : Fin 5 → K := ![v 0, v 1, v 2, 1, 0]
  have huA : ∀ k : Fin 5, ∑ m : Fin 4, a m * u (k.succAbove m) ≠ 0 := fun k ↦ by
    rw [← hA_ev k v]; exact hvA k
  have hFz := hF u huA
  rw [multiaffine4_eval_eq hMA] at hFz
  have hclear : eval v (clearedPoly3 (fun mask ↦ F.coeff (maskMon4 mask)) A B j) =
      (∏ i : Fin 4, eval v (A (j.succAbove i))) *
        ∑ mask : Fin 16, F.coeff (maskMon4 mask) *
          ∏ i : Fin 4, if (mask.1 >>> i.1) % 2 = 1 then
            -(∑ m : Fin 4, b m * u ((j.succAbove i).succAbove m)) /
             (∑ m : Fin 4, a m * u ((j.succAbove i).succAbove m))
          else 1 := by
    rw [clearedPoly3, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mask _ ↦ ?_
    rw [map_mul, eval_C, map_prod, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [map_neg, ← hA_ev (j.succAbove i) v, ← hB_ev (j.succAbove i) v]
      exact (mul_div_cancel₀ _ (hvA (j.succAbove i))).symm
    · rw [mul_one]
  rw [hclear, hFz, mul_zero]

/-- **Form 2 (`a = ![1, 0, 0, -1], b = ![0, 0, 1, -1]`):** direct algebraic proof! -/
private theorem form2_kill [Infinite K] {skip : Fin 5} (hskip0 : skip ≠ 0)
    {F : MvPolynomial (Fin 4) K} (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1)
    (hF : ∀ (u : Fin 5 → K),
      (∀ k : Fin 5, ∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (k.succAbove m) ≠ 0) →
      ∀ j : Fin 5, j ≠ skip →
        eval (fun i : Fin 4 ↦
          -(∑ m : Fin 4, (![0, 0, 1, -1] : Fin 4 → K) m * u ((j.succAbove i).succAbove m)) /
           (∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u ((j.succAbove i).succAbove m))) F = 0) :
    F = 0 := by
  have h12 : ∀ (w x y : K), w ≠ 0 → x ≠ 0 → x + 1 ≠ 0 →
      eval ![w, x, y, (y - x) / (1 + x)] F = 0 := by
    intro w x y hw hx hx1
    let u : Fin 5 → K := ![-x⁻¹, -w⁻¹, y / x, 1, 0]
    have hu_nz : ∀ k : Fin 5, ∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (k.succAbove m) ≠ 0 := by
      intro k; fin_cases k <;> simp [u, Fin.sum_univ_four, Fin.succAbove]
      · exact hw
      · exact hx
      · exact hx
      · exact hx
      · intro h0
        have h1 : x * (-x⁻¹ - 1) = 0 := by linear_combination x * h0
        have h2 : x * (-x⁻¹ - 1) = -(1 + x) := by field_simp [hx]; ring
        rw [h2] at h1; exact hx1 (by linear_combination -h1)
    have h1or2 : (1 : Fin 5) ≠ skip ∨ (2 : Fin 5) ≠ skip := by
      by_cases h1 : (1 : Fin 5) = skip
      · right; rw [← h1]; decide
      · left; exact h1
    rcases h1or2 with h1 | h2
    · have hv := hF u hu_nz 1 h1
      have hx1' : 1 + x ≠ 0 := fun h ↦ hx1 (by linear_combination h)
      have hneg : -1 - x ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
      have hinv : (-1 - x) * (-1 - x)⁻¹ = 1 := mul_inv_cancel₀ hneg
      have hden4 : -x⁻¹ + -1 ≠ 0 := by simpa [u, Fin.sum_univ_four, Fin.succAbove] using hu_nz 4
      have heq : (![w, x, y, (y - x) / (1 + x)] : Fin 4 → K) =
          (fun i : Fin 4 ↦
            -(∑ m : Fin 4, (![0, 0, 1, -1] : Fin 4 → K) m * u (((1 : Fin 5).succAbove i).succAbove m)) /
             (∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (((1 : Fin 5).succAbove i).succAbove m))) := by
        ext i; fin_cases i <;> (
          dsimp only
          simp [u, Fin.sum_univ_four, Fin.succAbove]
          try field_simp [hw, hx, hx1', hden4, hneg]
          try linear_combination -(y - x) * hinv
          try ring)
      rw [heq]; exact hv
    · have hv := hF u hu_nz 2 h2
      have hx1' : 1 + x ≠ 0 := fun h ↦ hx1 (by linear_combination h)
      have hneg : -1 - x ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
      have hinv : (-1 - x) * (-1 - x)⁻¹ = 1 := mul_inv_cancel₀ hneg
      have hden4 : -x⁻¹ + -1 ≠ 0 := by simpa [u, Fin.sum_univ_four, Fin.succAbove] using hu_nz 4
      have heq : (![w, x, y, (y - x) / (1 + x)] : Fin 4 → K) =
          (fun i : Fin 4 ↦
            -(∑ m : Fin 4, (![0, 0, 1, -1] : Fin 4 → K) m * u (((2 : Fin 5).succAbove i).succAbove m)) /
             (∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (((2 : Fin 5).succAbove i).succAbove m))) := by
        ext i; fin_cases i <;> (
          dsimp only
          simp [u, Fin.sum_univ_four, Fin.succAbove]
          try field_simp [hw, hx, hx1', hden4, hneg]
          try linear_combination -(y - x) * hinv
          try ring)
      rw [heq]; exact hv
  have h34 : ∀ (w x t : K), w ≠ 0 → x ≠ 0 → x + 1 ≠ 0 →
      eval ![w, x, x, t] F = 0 := by
    intro w x t hw hx hx1
    have h3or4 : (3 : Fin 5) ≠ skip ∨ (4 : Fin 5) ≠ skip := by
      by_cases h3 : (3 : Fin 5) = skip
      · right; rw [← h3]; decide
      · left; exact h3
    rcases h3or4 with h3 | h4
    · let u : Fin 5 → K := ![-x⁻¹, -w⁻¹, (t * (1 + x) + x) / x, 1, 0]
      have hu_nz : ∀ k : Fin 5, ∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (k.succAbove m) ≠ 0 := by
        intro k; fin_cases k <;> simp [u, Fin.sum_univ_four, Fin.succAbove]
        · exact hw
        · exact hx
        · exact hx
        · exact hx
        · intro h0
          have h1 : x * (-x⁻¹ - 1) = 0 := by linear_combination x * h0
          have h2 : x * (-x⁻¹ - 1) = -(1 + x) := by field_simp [hx]; ring
          rw [h2] at h1; exact hx1 (by linear_combination -h1)
      have hv := hF u hu_nz 3 h3
      have hx1' : 1 + x ≠ 0 := fun h ↦ hx1 (by linear_combination h)
      have hneg : -1 - x ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
      have hinv : (-1 - x) * (-1 - x)⁻¹ = 1 := mul_inv_cancel₀ hneg
      have hden4 : -x⁻¹ + -1 ≠ 0 := by simpa [u, Fin.sum_univ_four, Fin.succAbove] using hu_nz 4
      have heq : (![w, x, x, t] : Fin 4 → K) =
          (fun i : Fin 4 ↦
            -(∑ m : Fin 4, (![0, 0, 1, -1] : Fin 4 → K) m * u (((3 : Fin 5).succAbove i).succAbove m)) /
             (∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (((3 : Fin 5).succAbove i).succAbove m))) := by
        ext i; fin_cases i <;> (
          dsimp only
          simp [u, Fin.sum_univ_four, Fin.succAbove]
          try field_simp [hw, hx, hx1', hden4, hneg]
          try linear_combination -t * hinv
          try ring)
      rw [heq]; exact hv
    · let u : Fin 5 → K := ![-x⁻¹, -w⁻¹, t / x, 1, 0]
      have hu_nz : ∀ k : Fin 5, ∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (k.succAbove m) ≠ 0 := by
        intro k; fin_cases k <;> simp [u, Fin.sum_univ_four, Fin.succAbove]
        · exact hw
        · exact hx
        · exact hx
        · exact hx
        · intro h0
          have h1 : x * (-x⁻¹ - 1) = 0 := by linear_combination x * h0
          have h2 : x * (-x⁻¹ - 1) = -(1 + x) := by field_simp [hx]; ring
          rw [h2] at h1; exact hx1 (by linear_combination -h1)
      have hv := hF u hu_nz 4 h4
      have hx1' : 1 + x ≠ 0 := fun h ↦ hx1 (by linear_combination h)
      have hneg : -1 - x ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
      have hden4 : -x⁻¹ + -1 ≠ 0 := by simpa [u, Fin.sum_univ_four, Fin.succAbove] using hu_nz 4
      have heq : (![w, x, x, t] : Fin 4 → K) =
          (fun i : Fin 4 ↦
            -(∑ m : Fin 4, (![0, 0, 1, -1] : Fin 4 → K) m * u (((4 : Fin 5).succAbove i).succAbove m)) /
             (∑ m : Fin 4, (![1, 0, 0, -1] : Fin 4 → K) m * u (((4 : Fin 5).succAbove i).succAbove m))) := by
        ext i; fin_cases i <;> (
          dsimp only
          simp [u, Fin.sum_univ_four, Fin.succAbove]
          try field_simp [hw, hx, hx1', hden4, hneg]
          try field_simp [hw, hx, hx1', hden4, hneg]
          try ring)
      rw [heq]; exact hv
  let Fdiag : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, X 1, X 2] F
  have hFdiag : Fdiag = 0 := by
    have hnz : (X 0 * X 1 * (X 1 + 1) : MvPolynomial (Fin 3) K) ≠ 0 := by
      intro h0
      obtain ⟨x, -, hx⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff ({0, -1} : Set K).toFinite).nonempty
      have hx0 : x ≠ 0 := fun h ↦ hx (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; left; exact h)
      have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; right; linear_combination h)
      have h1 := congrArg (MvPolynomial.eval ![1, x, 0]) h0
      simp only [map_mul, map_add, eval_X, map_one, map_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, one_mul] at h1
      exact mul_ne_zero hx0 hx1 h1
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz fun v hv ↦ ?_
    simp only [map_mul, map_add, eval_X, map_one] at hv
    have hv1 := mul_ne_zero_iff.mp hv
    have hv0 := mul_ne_zero_iff.mp hv1.1
    dsimp only [Fdiag]; rw [eval_aeval_eq]
    have heq : (fun i : Fin 4 ↦ eval v (![X 0, X 1, X 1, X 2] i)) = ![v 0, v 1, v 1, v 2] := by
      ext i; fin_cases i <;> simp
    rw [heq]; exact h34 (v 0) (v 1) (v 2) hv0.1 hv0.2 hv1.2
  have hF_lin (w x y t : K) :
      eval ![w, x, y, t] F = (x - y) * eval ![w, 1, 0, t] F := by
    have hd_ev (a b c : K) : eval ![a, b, b, c] F = 0 := by
      have h1 := congrArg (MvPolynomial.eval ![a, b, c]) hFdiag
      rw [map_zero] at h1; dsimp only [Fdiag] at h1; rw [eval_aeval_eq] at h1
      have heq : (![a, b, b, c] : Fin 4 → K) = fun i : Fin 4 ↦ eval ![a, b, c] (![X 0, X 1, X 1, X 2] i) := by
        ext i; fin_cases i <;> simp
      rw [heq]; exact h1
    let p00 := eval ![w, 0, 0, t] F
    let p10 := eval ![w, 1, 0, t] F
    let p01 := eval ![w, 0, 1, t] F
    let p11 := eval ![w, 1, 1, t] F
    have h00 : p00 = 0 := hd_ev w 0 t
    have h11 : p11 = 0 := hd_ev w 1 t
    have hbi (a b : K) : eval ![w, a, b, t] F =
        (1 - a) * (1 - b) * p00 + a * (1 - b) * p10 + (1 - a) * b * p01 + a * b * p11 := by
      have ha := eval_update_of_degreeOf_le_one (hMA 1) ![w, 0, b, t] a
      have ha1 := eval_update_of_degreeOf_le_one (hMA 1) ![w, 0, b, t] 1
      have hpa : eval ![w, a, b, t] F = (1 - a) * eval ![w, 0, b, t] F + a * eval ![w, 1, b, t] F := by
        have e1 : update (![w, 0, b, t] : Fin 4 → K) 1 a = ![w, a, b, t] := by ext i; fin_cases i <;> simp
        have e2 : update (![w, 0, b, t] : Fin 4 → K) 1 1 = ![w, 1, b, t] := by ext i; fin_cases i <;> simp
        have e0 : update (![w, 0, b, t] : Fin 4 → K) 1 0 = ![w, 0, b, t] := by ext i; fin_cases i <;> simp
        rw [e1, e0] at ha; rw [e2, e0] at ha1; linear_combination ha - a * ha1
      have hb0 := eval_update_of_degreeOf_le_one (hMA 2) ![w, 0, 0, t] b
      have hb01 := eval_update_of_degreeOf_le_one (hMA 2) ![w, 0, 0, t] 1
      have hp0 : eval ![w, 0, b, t] F = (1 - b) * p00 + b * p01 := by
        have e1 : update (![w, 0, 0, t] : Fin 4 → K) 2 b = ![w, 0, b, t] := by ext i; fin_cases i <;> simp
        have e2 : update (![w, 0, 0, t] : Fin 4 → K) 2 1 = ![w, 0, 1, t] := by ext i; fin_cases i <;> simp
        have e0 : update (![w, 0, 0, t] : Fin 4 → K) 2 0 = ![w, 0, 0, t] := by ext i; fin_cases i <;> simp
        rw [e1, e0] at hb0; rw [e2, e0] at hb01; linear_combination hb0 - b * hb01
      have hb1 := eval_update_of_degreeOf_le_one (hMA 2) ![w, 1, 0, t] b
      have hb11 := eval_update_of_degreeOf_le_one (hMA 2) ![w, 1, 0, t] 1
      have hp1 : eval ![w, 1, b, t] F = (1 - b) * p10 + b * p11 := by
        have e1 : update (![w, 1, 0, t] : Fin 4 → K) 2 b = ![w, 1, b, t] := by ext i; fin_cases i <;> simp
        have e2 : update (![w, 1, 0, t] : Fin 4 → K) 2 1 = ![w, 1, 1, t] := by ext i; fin_cases i <;> simp
        have e0 : update (![w, 1, 0, t] : Fin 4 → K) 2 0 = ![w, 1, 0, t] := by ext i; fin_cases i <;> simp
        rw [e1, e0] at hb1; rw [e2, e0] at hb11; linear_combination hb1 - b * hb11
      rw [hpa, hp0, hp1]; ring
    have hdiag_t (a : K) : a * (1 - a) * (p10 + p01) = 0 := by
      have h1 := hbi a a
      rw [hd_ev w a t, h00, h11] at h1
      linear_combination -h1
    obtain ⟨a, -, ha⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
      ({0, 1} : Set K).toFinite).nonempty
    have ha0 : a ≠ 0 := fun h ↦ ha (by simp [h])
    have ha1 : 1 - a ≠ 0 := fun h ↦ ha (by simp [sub_eq_zero.mp h])
    have hsum0 : p10 + p01 = 0 := (mul_eq_zero.mp (hdiag_t a)).resolve_left (mul_ne_zero ha0 ha1)
    rw [hbi x y, h00, h11]
    linear_combination (y - x * y) * hsum0
  have hG0 : ∀ (w t : K), w ≠ 0 → eval ![w, 1, 0, t] F = 0 := by
    intro w t hw
    suffices hne0 : ∀ t : K, t ≠ 0 → eval ![w, 1, 0, t] F = 0 by
      obtain ⟨t1, -, ht1⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff ({0} : Set K).toFinite).nonempty
      obtain ⟨t2, -, ht2⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff ({0, t1} : Set K).toFinite).nonempty
      have ht1_0 : t1 ≠ 0 := fun h ↦ ht1 (by simp [h])
      have ht2_0 : t2 ≠ 0 := fun h ↦ ht2 (by simp [h])
      have ht12 : t2 - t1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ht2 (by simp [h])
      have h1 := eval_update_of_degreeOf_le_one (hMA 3) ![w, 1, 0, t1] t2
      have h10 := eval_update_of_degreeOf_le_one (hMA 3) ![w, 1, 0, t1] t1
      have h2 := eval_update_of_degreeOf_le_one (hMA 3) ![w, 1, 0, t1] t
      have e1 : update (![w, 1, 0, t1] : Fin 4 → K) 3 t2 = ![w, 1, 0, t2] := by ext i; fin_cases i <;> simp
      have e10 : update (![w, 1, 0, t1] : Fin 4 → K) 3 t1 = ![w, 1, 0, t1] := by ext i; fin_cases i <;> simp
      have e2 : update (![w, 1, 0, t1] : Fin 4 → K) 3 t = ![w, 1, 0, t] := by ext i; fin_cases i <;> simp
      rw [e1] at h1; rw [e10] at h10; rw [e2] at h2
      have hpd_mul : (t2 - t1) * eval ![w, 1, 0, t1] (pderiv 3 F) = 0 := by
        have hd := hne0 t2 ht2_0; have hd1 := hne0 t1 ht1_0
        linear_combination -h1 + h10 + hd - hd1
      have hpd : eval ![w, 1, 0, t1] (pderiv 3 F) = 0 :=
        (mul_eq_zero.mp hpd_mul).resolve_left ht12
      have hd1 := hne0 t1 ht1_0
      linear_combination h2 - h10 + hd1 + (t - t1) * hpd
    intro t ht
    obtain ⟨x, -, hx_nb⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
      ({0, -1} : Set K).toFinite).nonempty
    have hx0 : x ≠ 0 := fun h ↦ hx_nb (by simp [h])
    have hx1 : x + 1 ≠ 0 := fun h ↦ hx_nb (by
      have : x = -1 := by linear_combination h
      simp [this])
    have hx1' : 1 + x ≠ 0 := fun h ↦ hx1 (by linear_combination h)
    have hxy : x - (t * (1 + x) + x) ≠ 0 := by
      have heq : x - (t * (1 + x) + x) = -(t * (1 + x)) := by ring
      rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero ht hx1')
    have hev := h12 w x (t * (1 + x) + x) hw hx0 hx1
    have ht_eq : (t * (1 + x) + x - x) / (1 + x) = t := by
      field_simp [hx1']; try ring
    rw [ht_eq, hF_lin] at hev
    exact (mul_eq_zero.mp hev).resolve_left hxy
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (R := K) (0 : Fin 4)) fun v hv ↦ ?_
  have hw : v 0 ≠ 0 := by simpa using hv
  have hv_eq : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  rw [hv_eq, hF_lin, hG0 (v 0) (v 3) hw, mul_zero]

private def mobiusTransform4 (p q r s : K) (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  ∑ mask : Fin 16, C (F.coeff (maskMon4 mask)) *
    ∏ i : Fin 4, if (mask.1 >>> i.1) % 2 = 1 then C p * X i + C r else C q * X i + C s

private theorem degreeOf_mobiusTransform4_le_one (p q r s : K) (F : MvPolynomial (Fin 4) K) (k : Fin 4) :
    (mobiusTransform4 p q r s F).degreeOf k ≤ 1 := by
  unfold mobiusTransform4
  have hsum (S : Finset (Fin 16))
      (hS : ∀ m ∈ S, (C (F.coeff (maskMon4 m)) *
        ∏ i : Fin 4, if (m.1 >>> i.1) % 2 = 1 then C p * X i + C r else C q * X i + C s).degreeOf k ≤ 1) :
      (∑ m ∈ S, C (F.coeff (maskMon4 m)) *
        ∏ i : Fin 4, if (m.1 >>> i.1) % 2 = 1 then C p * X i + C r else C q * X i + C s).degreeOf k ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (degreeOf_add_le k _ _).trans (max_le (hS a (Finset.mem_insert_self a S))
        (ih fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)))
  refine hsum Finset.univ fun m _ ↦ (degreeOf_mul_le k _ _).trans ?_
  rw [degreeOf_C, zero_add]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  refine (degreeOf_mul_le k _ _).trans ?_
  have hk_le : (if (m.1 >>> k.1) % 2 = 1 then C p * X k + C r else C q * X k + C s).degreeOf k ≤ 1 := by
    split_ifs <;> (
      refine (degreeOf_add_le k _ _).trans (max_le ?_ (by simp))
      refine (degreeOf_mul_le k _ _).trans ?_
      simp)
  have hrest0 (S : Finset (Fin 4)) (hS : ∀ i ∈ S, i ≠ k) :
      (∏ i ∈ S, if (m.1 >>> i.1) % 2 = 1 then C p * X i + C r else C q * X i + C s).degreeOf k = 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le k _ _).trans ?_)
      have ha0 : (if (m.1 >>> a.1) % 2 = 1 then C p * X a + C r else C q * X a + C s).degreeOf k = 0 := by
        have hne := hS a (Finset.mem_insert_self a S)
        split_ifs <;> (
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le k _ _).trans (max_le ?_ (by simp)))
          refine (degreeOf_mul_le k _ _).trans ?_
          rw [degreeOf_C, zero_add, degreeOf_X]; simp [hne, Ne.symm hne])
      rw [ha0, ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)]
  rw [hrest0 _ fun i hi ↦ (Finset.mem_erase.mp hi).1, add_zero]
  exact hk_le

private theorem eval_mobiusTransform4 {p q r s : K} {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1) (z' : Fin 4 → K)
    (hden : ∀ i : Fin 4, q * z' i + s ≠ 0) :
    eval z' (mobiusTransform4 p q r s F) =
      (∏ i : Fin 4, (q * z' i + s)) * eval (fun i ↦ (p * z' i + r) / (q * z' i + s)) F := by
  rw [mobiusTransform4, map_sum, multiaffine4_eval_eq hMA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mask _ ↦ ?_
  rw [map_mul, eval_C, map_prod, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · simp only [map_add, map_mul, eval_C, eval_X]
    exact (mul_div_cancel₀ _ (hden i)).symm
  · simp only [map_add, map_mul, eval_C, eval_X, mul_one]

private theorem eq_zero_of_mobiusTransform4_eq_zero [Infinite K] {p q r s : K}
    (hdet : p * s - q * r ≠ 0) {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1)
    (h0 : mobiusTransform4 p q r s F = 0) : F = 0 := by
  have hfac_ne (i : Fin 4) : (-C q * X i + C p : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro hz
    have he0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hz
    have he1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hz
    simp at he0 he1
    have hq0 : q = 0 := by linear_combination -he1 + he0
    rw [he0, hq0] at hdet; simp at hdet
  have hprod_ne : (∏ i : Fin 4, (-C q * X i + C p : MvPolynomial (Fin 4) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac_ne i
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun z hz ↦ ?_
  rw [map_prod] at hz
  have hz_i (i : Fin 4) : -q * z i + p ≠ 0 := by
    have h1 := Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)
    simpa using h1
  let z' : Fin 4 → K := fun i ↦ (s * z i - r) / (-q * z i + p)
  have hden_eq (i : Fin 4) : q * z' i + s = (p * s - q * r) / (-q * z i + p) := by
    dsimp only [z']; rw [mul_div_assoc', div_add' _ _ _ (hz_i i)]; congr 1; ring
  have hden (i : Fin 4) : q * z' i + s ≠ 0 := by
    rw [hden_eq i]; exact div_ne_zero hdet (hz_i i)
  have hback (i : Fin 4) : (p * z' i + r) / (q * z' i + s) = z i := by
    have h2 : p * z' i + r = (p * s - q * r) * z i / (-q * z i + p) := by
      dsimp only [z']; rw [mul_div_assoc', div_add' _ _ _ (hz_i i)]; congr 1; ring
    rw [hden_eq i, h2, div_div_div_cancel_right₀ (hz_i i), mul_div_cancel_left₀ _ hdet]
  have hev := congrArg (MvPolynomial.eval z') h0
  rw [map_zero, eval_mobiusTransform4 hMA z' hden] at hev
  have hfn : (fun i : Fin 4 ↦ (p * z' i + r) / (q * z' i + s)) = z := funext hback
  rw [hfn] at hev
  exact (mul_eq_zero.mp hev).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i)

private theorem nullspace_skip_ne_zero [Infinite K]
    {a b : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0)
    (hb_sum : ∑ m : Fin 4, b m = 0)
    (hrank : ∃ m₁ m₂ : Fin 4, a m₁ * b m₂ ≠ b m₁ * a m₂)
    {skip : Fin 5} (hskip0 : skip ≠ 0)
    {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1)
    (hF : ∀ (u : Fin 5 → K),
      (∀ k : Fin 5, ∑ m : Fin 4, a m * u (k.succAbove m) ≠ 0) →
      ∀ j : Fin 5, j ≠ skip →
        eval (fun i : Fin 4 ↦
          -(∑ m : Fin 4, b m * u ((j.succAbove i).succAbove m)) /
           (∑ m : Fin 4, a m * u ((j.succAbove i).succAbove m))) F = 0) :
    F = 0 := by
  have hGL2 (p q r s : K) (hdet : p * s - q * r ≠ 0) :
      let a' : Fin 4 → K := fun m ↦ p * a m + q * b m
      let b' : Fin 4 → K := fun m ↦ r * a m + s * b m
      ∀ (u : Fin 5 → K),
        (∀ k : Fin 5, ∑ m : Fin 4, a' m * u (k.succAbove m) ≠ 0) →
        ∀ j : Fin 5, j ≠ skip →
          eval (fun i : Fin 4 ↦
            -(∑ m : Fin 4, b' m * u ((j.succAbove i).succAbove m)) /
             (∑ m : Fin 4, a' m * u ((j.succAbove i).succAbove m)))
            (mobiusTransform4 p q r s F) = 0 := by
    intro a' b' u huA' j hj
    let A5 (k : Fin 5) : MvPolynomial (Fin 5) K := ∑ m : Fin 4, C (a m) * X (k.succAbove m)
    let B5 (k : Fin 5) : MvPolynomial (Fin 5) K := ∑ m : Fin 4, C (b m) * X (k.succAbove m)
    let A5' (k : Fin 5) : MvPolynomial (Fin 5) K := ∑ m : Fin 4, C (a' m) * X (k.succAbove m)
    let B5' (k : Fin 5) : MvPolynomial (Fin 5) K := ∑ m : Fin 4, C (b' m) * X (k.succAbove m)
    have hA5_ne (k : Fin 5) : A5 k ≠ 0 := by
      obtain ⟨m₁, m₂, hne⟩ := hrank
      have hm_ne : ∃ m : Fin 4, a m ≠ 0 := by
        by_contra h0; push Not at h0; rw [h0 m₁, h0 m₂] at hne; simp at hne
      obtain ⟨m, hm⟩ := hm_ne
      intro hz
      have h1 := congrArg (MvPolynomial.eval (fun r : Fin 5 ↦ if r = k.succAbove m then (1 : K) else 0)) hz
      rw [map_zero, map_sum, Finset.sum_eq_single m] at h1
      · simp at h1; exact hm h1
      · intro n _ hnm; simp [Fin.succAbove_right_injective.ne hnm]
      · intro hn; exact absurd (Finset.mem_univ m) hn
    have hA5'_ne (k : Fin 5) : A5' k ≠ 0 := by
      intro hz
      have h1 := congrArg (MvPolynomial.eval u) hz
      rw [map_zero, map_sum] at h1
      simp only [map_mul, eval_C, eval_X] at h1
      exact huA' k h1
    let F' := mobiusTransform4 p q r s F
    have hF'MA : ∀ i : Fin 4, F'.degreeOf i ≤ 1 := degreeOf_mobiusTransform4_le_one p q r s F
    let Cpoly : MvPolynomial (Fin 5) K :=
      ∑ mask : Fin 16, C (F'.coeff (maskMon4 mask)) *
        ∏ i : Fin 4, if (mask.1 >>> i.1) % 2 = 1 then -B5' (j.succAbove i) else A5' (j.succAbove i)
    have hCpoly_ev (w : Fin 5 → K) (hw' : ∀ k : Fin 5, eval w (A5' k) ≠ 0) :
        eval w Cpoly = (∏ i : Fin 4, eval w (A5' (j.succAbove i))) *
          eval (fun i : Fin 4 ↦ -eval w (B5' (j.succAbove i)) / eval w (A5' (j.succAbove i))) F' := by
      dsimp only [Cpoly]; rw [map_sum, multiaffine4_eval_eq hF'MA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mask _ ↦ ?_
      rw [map_mul, eval_C, map_prod, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [map_neg]; exact (mul_div_cancel₀ _ (hw' (j.succAbove i))).symm
      · rw [mul_one]
    have hCpoly0 : Cpoly = 0 := by
      have hnz : (∏ k : Fin 5, A5 k) * (∏ k : Fin 5, A5' k) ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA5_ne k)
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA5'_ne k)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz fun w hw ↦ ?_
      rw [map_mul, map_prod, map_prod] at hw
      have hw1 := mul_ne_zero_iff.mp hw
      have hwA (k : Fin 5) : eval w (A5 k) ≠ 0 := Finset.prod_ne_zero_iff.mp hw1.1 k (Finset.mem_univ k)
      have hwA' (k : Fin 5) : eval w (A5' k) ≠ 0 := Finset.prod_ne_zero_iff.mp hw1.2 k (Finset.mem_univ k)
      rw [hCpoly_ev w hwA']
      have hrel (k : Fin 5) :
          eval w (A5' k) = p * eval w (A5 k) + q * eval w (B5 k) ∧
          eval w (B5' k) = r * eval w (A5 k) + s * eval w (B5 k) := by
        constructor <;> (
          simp only [A5, B5, A5', B5', a', b', map_sum, map_mul, eval_C, eval_X,
            add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc])
      let z' : Fin 4 → K := fun i ↦ -eval w (B5' (j.succAbove i)) / eval w (A5' (j.succAbove i))
      have hden_eq (i : Fin 4) : q * z' i + s =
          (p * s - q * r) * eval w (A5 (j.succAbove i)) / eval w (A5' (j.succAbove i)) := by
        dsimp only [z']
        rw [mul_div_assoc', div_add' _ _ _ (hwA' (j.succAbove i))]
        congr 1; rw [(hrel _).1, (hrel _).2]; ring
      have hden (i : Fin 4) : q * z' i + s ≠ 0 := by
        rw [hden_eq i]; exact div_ne_zero (mul_ne_zero hdet (hwA _)) (hwA' _)
      have hback (i : Fin 4) : (p * z' i + r) / (q * z' i + s) =
          -eval w (B5 (j.succAbove i)) / eval w (A5 (j.succAbove i)) := by
        have h2 : p * z' i + r =
            -(p * s - q * r) * eval w (B5 (j.succAbove i)) / eval w (A5' (j.succAbove i)) := by
          dsimp only [z']
          rw [mul_div_assoc', div_add' _ _ _ (hwA' (j.succAbove i))]
          congr 1; rw [(hrel _).1, (hrel _).2]; ring
        rw [hden_eq i, h2, div_div_div_cancel_right₀ (hwA' (j.succAbove i))]
        have : -(p * s - q * r) * eval w (B5 (j.succAbove i)) =
            (p * s - q * r) * (-eval w (B5 (j.succAbove i))) := by ring
        rw [this, mul_div_mul_left _ _ hdet]
      rw [eval_mobiusTransform4 hMA z' hden]
      have hfn : (fun i : Fin 4 ↦ (p * z' i + r) / (q * z' i + s)) =
          fun i : Fin 4 ↦ -(∑ m : Fin 4, b m * w ((j.succAbove i).succAbove m)) /
            (∑ m : Fin 4, a m * w ((j.succAbove i).succAbove m)) := by
        funext i; rw [hback i]; simp [A5, B5]
      rw [hfn, hF w (fun k ↦ by simpa [A5] using hwA k) j hj, mul_zero, mul_zero]
    have hev := congrArg (MvPolynomial.eval u) hCpoly0
    have huA'_ev : ∀ k : Fin 5, eval u (A5' k) ≠ 0 := fun k ↦ by simpa [A5'] using huA' k
    rw [map_zero, hCpoly_ev u huA'_ev] at hev
    have h0 := (mul_eq_zero.mp hev).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ huA'_ev (j.succAbove i))
    simpa [A5', B5', F'] using h0
  let D01 := a 0 * b 1 - b 0 * a 1
  let D02 := a 0 * b 2 - b 0 * a 2
  let D12 := a 1 * b 2 - b 1 * a 2
  have ha3 : a 3 = -(a 0 + a 1 + a 2) := by
    rw [Fin.sum_univ_four] at ha_sum; linear_combination ha_sum
  have hb3 : b 3 = -(b 0 + b 1 + b 2) := by
    rw [Fin.sum_univ_four] at hb_sum; linear_combination hb_sum
  by_cases hD01 : D01 ≠ 0
  · let p := b 1 / D01; let q := -a 1 / D01; let r := -b 0 / D01; let s := a 0 / D01
    have hdet : p * s - q * r ≠ 0 := by
      have : p * s - q * r = D01⁻¹ := by dsimp only [p, q, r, s, D01]; field_simp [hD01]; try ring
      rw [this]; exact inv_ne_zero hD01
    have hdet_inv : s * p - (-q) * (-r) ≠ 0 := fun h ↦ hdet (by linear_combination h)
    let c := p * a 2 + q * b 2
    let d := r * a 2 + s * b 2
    let F' := mobiusTransform4 p q r s F
    have hF'MA : ∀ i : Fin 4, F'.degreeOf i ≤ 1 := degreeOf_mobiusTransform4_le_one p q r s F
    have ha'_eq : (fun m : Fin 4 ↦ p * a m + q * b m) = ![1, 0, c, -(1 + c)] := by
      ext m; fin_cases m
      · show p * a 0 + q * b 0 = 1
        dsimp only [p, q]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD01]
        dsimp only [D01]; ring
      · show p * a 1 + q * b 1 = 0
        dsimp only [p, q]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD01]
        ring
      · rfl
      · show p * a 3 + q * b 3 = -(1 + c)
        rw [ha3, hb3]; dsimp only [c, p, q]
        field_simp [hD01]; dsimp only [D01]; ring
    have hb'_eq : (fun m : Fin 4 ↦ r * a m + s * b m) = ![0, 1, d, -(1 + d)] := by
      ext m; fin_cases m
      · show r * a 0 + s * b 0 = 0
        dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD01]
        ring
      · show r * a 1 + s * b 1 = 1
        dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD01]
        dsimp only [D01]; ring
      · rfl
      · show r * a 3 + s * b 3 = -(1 + d)
        rw [ha3, hb3]; dsimp only [d, r, s]
        field_simp [hD01]; dsimp only [D01]; ring
    have hF'v := hGL2 p q r s hdet
    rw [ha'_eq, hb'_eq] at hF'v
    have hcl (j : Fin 5) (hj : j ≠ skip) :
        clearedPoly3 (fun mask ↦ F'.coeff (maskMon4 mask)) (f1A c) (f1B d) j = 0 := by
      refine clearedPoly3_eq_zero_of_eval_vanish (f1A c) (f1B d) ?_ ?_ ?_ hF'MA j (fun u hu ↦ hF'v u hu j hj)
      · intro k; fin_cases k
        · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0, 0]) h0
          have h2 := congrArg (MvPolynomial.eval ![0, 1, 0]) h0
          simp [f1A, lin3] at h1 h2; exact one_ne_zero (by linear_combination h2 - h1)
        · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0, 0]) h0
          have h2 := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
          simp [f1A, lin3] at h1 h2; exact one_ne_zero (by linear_combination h2 - h1)
        · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0, 0]) h0
          have h2 := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
          simp [f1A, lin3] at h1 h2; exact one_ne_zero (by linear_combination h2 - h1)
        · intro h0; have h2 := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
          simp [f1A, lin3] at h2
        · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0, 0]) h0
          have h2 := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
          simp [f1A, lin3] at h1 h2; exact one_ne_zero (by linear_combination -h1 - h2)
      · intro k v; fin_cases k <;> (simp [f1A, lin3, Fin.sum_univ_four, Fin.succAbove]; try ring)
      · intro k v; fin_cases k <;> (simp [f1B, lin3, Fin.sum_univ_four, Fin.succAbove]; try ring)
    have hF'0 : F' = 0 := by
      refine multiaffine4_eq_zero_of_coeff_mask_zero hF'MA ?_
      fin_cases skip
      · exact absurd rfl hskip0
      · exact f1_kill_023 c d (hcl 0 (by decide)) (hcl 2 (by decide)) (hcl 3 (by decide))
      · exact f1_kill_013 c d (hcl 0 (by decide)) (hcl 1 (by decide)) (hcl 3 (by decide))
      · exact f1_kill_014 c d (hcl 0 (by decide)) (hcl 1 (by decide)) (hcl 4 (by decide))
      · exact f1_kill_013 c d (hcl 0 (by decide)) (hcl 1 (by decide)) (hcl 3 (by decide))
    exact eq_zero_of_mobiusTransform4_eq_zero hdet hMA hF'0
  · push Not at hD01
    by_cases hD12 : D12 ≠ 0
    · let p := b 2 / D12; let q := -a 2 / D12; let r := -b 1 / D12; let s := a 1 / D12
      have hdet : p * s - q * r ≠ 0 := by
        have : p * s - q * r = D12⁻¹ := by dsimp only [p, q, r, s, D12]; field_simp [hD12]; try ring
        rw [this]; exact inv_ne_zero hD12
      let al := p * a 0 + q * b 0
      let F' := mobiusTransform4 p q r s F
      have hF'MA : ∀ i : Fin 4, F'.degreeOf i ≤ 1 := degreeOf_mobiusTransform4_le_one p q r s F
      have ha'_eq : (fun m : Fin 4 ↦ p * a m + q * b m) = ![al, 1, 0, -(1 + al)] := by
        ext m; fin_cases m
        · rfl
        · show p * a 1 + q * b 1 = 1
          dsimp only [p, q]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD12]
          dsimp only [D12]; ring
        · show p * a 2 + q * b 2 = 0
          dsimp only [p, q]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD12]
          ring
        · show p * a 3 + q * b 3 = -(1 + al)
          rw [ha3, hb3]; dsimp only [al, p, q]
          field_simp [hD12]; dsimp only [D12]; ring
      have hb'_eq : (fun m : Fin 4 ↦ r * a m + s * b m) = ![0, 0, 1, -1] := by
        ext m; fin_cases m
        · show r * a 0 + s * b 0 = 0
          dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD12]
          dsimp only [D01] at hD01; linear_combination -hD01
        · show r * a 1 + s * b 1 = 0
          dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD12]
          ring
        · show r * a 2 + s * b 2 = 1
          dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD12]
          dsimp only [D12]; ring
        · show r * a 3 + s * b 3 = -1
          rw [ha3, hb3]; dsimp only [r, s]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD12]
          dsimp only [D01] at hD01; dsimp only [D12]; linear_combination hD01
      have hF'v := hGL2 p q r s hdet
      rw [ha'_eq, hb'_eq] at hF'v
      have hcl (j : Fin 5) (hj : j ≠ skip) :
          clearedPoly3 (fun mask ↦ F'.coeff (maskMon4 mask)) (f23A al) f23B j = 0 := by
        refine clearedPoly3_eq_zero_of_eval_vanish (f23A al) f23B ?_ ?_ ?_ hF'MA j (fun u hu ↦ hF'v u hu j hj)
        · intro k; fin_cases k
          · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0, 1]) h0; simp [f23A, lin3] at h1
          · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0, 1]) h0; simp [f23A, lin3] at h1
          · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 1, 0]) h0; simp [f23A, lin3] at h1
          · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 1, 0]) h0; simp [f23A, lin3] at h1
          · intro h0; have h1 := congrArg (MvPolynomial.eval ![0, 0, 0]) h0
            have h2 := congrArg (MvPolynomial.eval ![0, 1, 0]) h0
            simp [f23A, lin3] at h1 h2; exact one_ne_zero (by linear_combination -h1 - h2)
        · intro k v; fin_cases k <;> (simp [f23A, lin3, Fin.sum_univ_four, Fin.succAbove]; try ring)
        · intro k v; fin_cases k <;> (simp [f23B, lin3, Fin.sum_univ_four, Fin.succAbove]; try ring)
      have hF'0 : F' = 0 := by
        refine multiaffine4_eq_zero_of_coeff_mask_zero hF'MA ?_
        fin_cases skip
        · exact absurd rfl hskip0
        · exact f23_kill_s1 al (hcl 0 (by decide)) (hcl 2 (by decide)) (hcl 3 (by decide)) (hcl 4 (by decide))
        · exact f23_kill_s2 al (hcl 0 (by decide)) (hcl 1 (by decide)) (hcl 3 (by decide)) (hcl 4 (by decide))
        · exact f23_kill_s3 al (hcl 0 (by decide)) (hcl 1 (by decide)) (hcl 2 (by decide)) (hcl 4 (by decide))
        · exact f23_kill_s4 al (hcl 0 (by decide)) (hcl 1 (by decide)) (hcl 2 (by decide)) (hcl 3 (by decide))
      exact eq_zero_of_mobiusTransform4_eq_zero hdet hMA hF'0
    · push Not at hD12
      have hD02 : D02 ≠ 0 := by
        intro h0
        dsimp only [D01, D02, D12] at hD01 hD12 h0
        obtain ⟨m₁, m₂, hne⟩ := hrank
        apply hne
        fin_cases m₁ <;> fin_cases m₂ <;> (
          dsimp only
          simp only [show (⟨0, by decide⟩ : Fin 4) = 0 by rfl, show (⟨1, by decide⟩ : Fin 4) = 1 by rfl,
            show (⟨2, by decide⟩ : Fin 4) = 2 by rfl, show (⟨3, by decide⟩ : Fin 4) = 3 by rfl, ha3, hb3])
        · ring
        · linear_combination hD01
        · linear_combination h0
        · linear_combination -hD01 - h0
        · linear_combination -hD01
        · ring
        · linear_combination hD12
        · linear_combination hD01 - hD12
        · linear_combination -h0
        · linear_combination -hD12
        · ring
        · linear_combination h0 + hD12
        · linear_combination hD01 + h0
        · linear_combination -hD01 + hD12
        · linear_combination -h0 - hD12
        · ring
      let p := b 2 / D02; let q := -a 2 / D02; let r := -b 0 / D02; let s := a 0 / D02
      have hdet : p * s - q * r ≠ 0 := by
        have : p * s - q * r = D02⁻¹ := by dsimp only [p, q, r, s, D02]; field_simp [hD02]; try ring
        rw [this]; exact inv_ne_zero hD02
      let F' := mobiusTransform4 p q r s F
      have hF'MA : ∀ i : Fin 4, F'.degreeOf i ≤ 1 := degreeOf_mobiusTransform4_le_one p q r s F
      have ha'_eq : (fun m : Fin 4 ↦ p * a m + q * b m) = ![1, 0, 0, -1] := by
        ext m; fin_cases m
        · show p * a 0 + q * b 0 = 1
          dsimp only [p, q]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          dsimp only [D02]; ring
        · show p * a 1 + q * b 1 = 0
          dsimp only [p, q]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          dsimp only [D12] at hD12; linear_combination hD12
        · show p * a 2 + q * b 2 = 0
          dsimp only [p, q]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          ring
        · show p * a 3 + q * b 3 = -1
          rw [ha3, hb3]; dsimp only [p, q]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          dsimp only [D12] at hD12; dsimp only [D02]; linear_combination -hD12
      have hb'_eq : (fun m : Fin 4 ↦ r * a m + s * b m) = ![0, 0, 1, -1] := by
        ext m; fin_cases m
        · show r * a 0 + s * b 0 = 0
          dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          ring
        · show r * a 1 + s * b 1 = 0
          dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          dsimp only [D01] at hD01; linear_combination hD01
        · show r * a 2 + s * b 2 = 1
          dsimp only [r, s]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          dsimp only [D02]; ring
        · show r * a 3 + s * b 3 = -1
          rw [ha3, hb3]; dsimp only [r, s]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD02]
          dsimp only [D01] at hD01; dsimp only [D02]; linear_combination -hD01
      have hF'v := hGL2 p q r s hdet
      rw [ha'_eq, hb'_eq] at hF'v
      exact eq_zero_of_mobiusTransform4_eq_zero hdet hMA (form2_kill hskip0 hF'MA hF'v)

/-- **The 4-of-5 Multiaffine Nullspace Theorem (`multiaffine4_eq_zero_of_four_of_five_upper_vanish`):**
Over ANY infinite field `K`, if `a, b : Fin 4 → K` have zero sum and rank 2, and a multiaffine
polynomial `F : MvPolynomial (Fin 4) K` vanishes on `Z_{-j}(u)` for 4 of the 5 upper faces `j ≠ skip`,
then **`F = 0`**! -/
theorem multiaffine4_eq_zero_of_four_of_five_upper_vanish [Infinite K]
    {a b : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0)
    (hb_sum : ∑ m : Fin 4, b m = 0)
    (hrank : ∃ m₁ m₂ : Fin 4, a m₁ * b m₂ ≠ b m₁ * a m₂)
    (skip : Fin 5)
    {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1)
    (hF : ∀ (u : Fin 5 → K),
      (∀ k : Fin 5, ∑ m : Fin 4, a m * u (k.succAbove m) ≠ 0) →
      ∀ j : Fin 5, j ≠ skip →
        eval (fun i : Fin 4 ↦
          -(∑ m : Fin 4, b m * u ((j.succAbove i).succAbove m)) /
           (∑ m : Fin 4, a m * u ((j.succAbove i).succAbove m))) F = 0) :
    F = 0 := by
  by_cases hskip0 : skip ≠ 0
  · exact nullspace_skip_ne_zero ha_sum hb_sum hrank hskip0 hMA hF
  · push Not at hskip0
    subst hskip0
    let aR : Fin 4 → K := fun m ↦ a m.rev
    let bR : Fin 4 → K := fun m ↦ b m.rev
    let FR : MvPolynomial (Fin 4) K := rename Fin.rev F
    have hrev_succ (k : Fin 5) (m : Fin 4) : (k.rev.succAbove m.rev) = (k.succAbove m).rev := by
      revert k m; decide
    have hrev_sum (g : Fin 4 → K) : ∑ m : Fin 4, g m.rev = ∑ m : Fin 4, g m := by
      refine Equiv.sum_comp Fin.revPerm g
    have hFR_MA : ∀ i : Fin 4, FR.degreeOf i ≤ 1 := fun i ↦ by
      have h1 : FR.degreeOf i = F.degreeOf i.rev := by
        dsimp only [FR]
        have hle1 : (rename Fin.rev F).degreeOf i ≤ F.degreeOf i.rev := by
          refine MvPolynomial.degreeOf_le_iff.mpr fun d hd ↦ ?_
          obtain ⟨m, hmeq, hm⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hd)
          have hdm : d i = m i.rev := by
            rw [← hmeq]; conv_lhs => rw [← Fin.rev_rev i]
            exact Finsupp.mapDomain_apply_of_injective Fin.rev_injective m i.rev
          rw [hdm]; exact MvPolynomial.le_degreeOf_of_mem_support i.rev (mem_support_iff.mpr hm)
        have hle2 : F.degreeOf i.rev ≤ (rename Fin.rev F).degreeOf i := by
          refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
          have hmem : Finsupp.mapDomain Fin.rev m ∈ (rename Fin.rev F).support := by
            rw [mem_support_iff, coeff_rename_mapDomain _ Fin.rev_injective]
            exact mem_support_iff.mp hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support i hmem
          conv_lhs at hle => rw [← Fin.rev_rev i]
          rwa [Finsupp.mapDomain_apply_of_injective Fin.rev_injective] at hle
        exact le_antisymm hle1 hle2
      rw [h1]; exact hMA i.rev
    have hFR_van : ∀ (u : Fin 5 → K),
        (∀ k : Fin 5, ∑ m : Fin 4, aR m * u (k.succAbove m) ≠ 0) →
        ∀ j : Fin 5, j ≠ (4 : Fin 5) →
          eval (fun i : Fin 4 ↦
            -(∑ m : Fin 4, bR m * u ((j.succAbove i).succAbove m)) /
             (∑ m : Fin 4, aR m * u ((j.succAbove i).succAbove m))) FR = 0 := by
      intro u huA j hj
      let uR : Fin 5 → K := fun r ↦ u r.rev
      have hrev_succ2 (k : Fin 5) (m : Fin 4) : (k.succAbove m.rev).rev = k.rev.succAbove m := by
        revert k m; decide
      have hsum_eq (g : Fin 4 → K) (k : Fin 5) :
          ∑ m : Fin 4, g m * uR (k.succAbove m) = ∑ m : Fin 4, g m.rev * u (k.rev.succAbove m) := by
        rw [← hrev_sum (fun m ↦ g m * uR (k.succAbove m))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [uR]; rw [hrev_succ2 k m]
      have huR : ∀ k : Fin 5, ∑ m : Fin 4, a m * uR (k.succAbove m) ≠ 0 := fun k ↦ by
        rw [hsum_eq a k]; exact huA k.rev
      have hjR : j.rev ≠ (0 : Fin 5) := fun h ↦ hj (by
        have h1 := congrArg Fin.rev h
        rw [Fin.rev_rev] at h1
        exact h1)
      have hv := hF uR huR j.rev hjR
      dsimp only [FR]; rw [eval_rename]
      have heq : ((fun i : Fin 4 ↦
            -(∑ m : Fin 4, bR m * u ((j.succAbove i).succAbove m)) /
             (∑ m : Fin 4, aR m * u ((j.succAbove i).succAbove m))) ∘ Fin.rev) =
          (fun i : Fin 4 ↦
            -(∑ m : Fin 4, b m * uR ((j.rev.succAbove i).succAbove m)) /
             (∑ m : Fin 4, a m * uR ((j.rev.succAbove i).succAbove m))) := by
        ext i; simp only [Function.comp_apply]
        rw [hsum_eq a (j.rev.succAbove i), hsum_eq b (j.rev.succAbove i)]
        have hi_eq : (j.rev.succAbove i).rev = j.succAbove i.rev :=
          (by decide : ∀ (j : Fin 5) (i : Fin 4), (j.rev.succAbove i).rev = j.succAbove i.rev) j i
        rw [hi_eq]
      rw [heq]; exact hv
    have hrankR : ∃ m₁ m₂ : Fin 4, aR m₁ * bR m₂ ≠ bR m₁ * aR m₂ := by
      obtain ⟨m₁, m₂, hne⟩ := hrank
      exact ⟨m₁.rev, m₂.rev, by simp only [aR, bR, Fin.rev_rev]; exact hne⟩
    have hFR0 : FR = 0 := nullspace_skip_ne_zero (hrev_sum a ▸ ha_sum) (hrev_sum b ▸ hb_sum)
      hrankR (by decide : (4 : Fin 5) ≠ 0) hFR_MA hFR_van
    have hback := congrArg (rename Fin.rev) hFR0
    rw [map_zero] at hback
    have hinv : rename Fin.rev (rename Fin.rev F) = F := by
      rw [rename_rename]
      have : Fin.rev ∘ Fin.rev = (id : Fin 4 → Fin 4) := funext Fin.rev_rev
      rw [this, rename_id, AlgHom.id_apply]
    rwa [hinv] at hback

end Nullspace4of5

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
