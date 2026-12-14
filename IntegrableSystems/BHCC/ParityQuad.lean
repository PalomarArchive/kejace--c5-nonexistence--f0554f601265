module

public import IntegrableSystems.BHCC.Consistent5Cross
public import IntegrableSystems.Classification.OppositeVertex4

/-!
# Parity-sum quadrics on the four-dimensional cube

For the sums `E` and `O` of the even and odd vertices, respectively, the autonomous
four-cube equation `a * E * O + b * E + c * O + d = 0` can be consistent on the
five-cube in characteristic zero only when `a = 0`.

The obstruction compares two upper faces at six sparse data. Only the lower
slopes need to be nonzero; no upper-slope or irreducibility hypothesis is used.
This is a named coefficient-family obstruction, not a general BHCC no-go.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

/-- Sum of the values at the even (`false`) or odd (`true`) four-cube vertices. -/
def paritySum4 {R : Type*} [AddCommMonoid R] (odd : Bool) (f : Cube.Vertex 4 → R) : R :=
  ∑ v, if decide (Odd (Cube.weight v)) = odd then f v else 0

/-- The four-parameter parity-sum quadric `aEO + bE + cO + d`. -/
def parityQuad {R : Type*} [CommRing R] (a b c d : R) (f : Cube.Vertex 4 → R) : R :=
  a * paritySum4 false f * paritySum4 true f + b * paritySum4 false f +
    c * paritySum4 true f + d

/-- Polynomial form of the parity-sum quadric. -/
noncomputable def parityQuadPoly {K : Type*} [Field K] (a b c d : K) :
    MvPolynomial (Cube.Vertex 4) K :=
  parityQuad (C a) (C b) (C c) (C d) X

variable {K : Type*} [Field K]

theorem polyFn_parityQuadPoly (a b c d : K) :
    polyFn (parityQuadPoly a b c d) = parityQuad a b c d := by
  funext f
  simp [polyFn, parityQuadPoly, parityQuad, paritySum4, apply_ite]

private theorem paritySum4_even {R : Type*} [AddCommMonoid R] (f : Cube.Vertex 4 → R) :
    paritySum4 false f = f (OppositeVertex4.vertex 0) + f (OppositeVertex4.vertex 3) +
      f (OppositeVertex4.vertex 5) + f (OppositeVertex4.vertex 6) +
      f (OppositeVertex4.vertex 9) + f (OppositeVertex4.vertex 10) +
      f (OppositeVertex4.vertex 12) + f (OppositeVertex4.vertex 15) := by
  have hs : (Finset.univ.filter fun v : Cube.Vertex 4 ↦
      decide (Odd (Cube.weight v)) = false) =
      {OppositeVertex4.vertex 0, OppositeVertex4.vertex 3, OppositeVertex4.vertex 5,
        OppositeVertex4.vertex 6, OppositeVertex4.vertex 9, OppositeVertex4.vertex 10,
        OppositeVertex4.vertex 12, OppositeVertex4.vertex 15} := by decide
  rw [paritySum4, ← Finset.sum_filter, hs]
  simp +decide [Finset.sum_insert, add_assoc]

private theorem paritySum4_odd {R : Type*} [AddCommMonoid R] (f : Cube.Vertex 4 → R) :
    paritySum4 true f = f (OppositeVertex4.vertex 1) + f (OppositeVertex4.vertex 2) +
      f (OppositeVertex4.vertex 4) + f (OppositeVertex4.vertex 7) +
      f (OppositeVertex4.vertex 8) + f (OppositeVertex4.vertex 11) +
      f (OppositeVertex4.vertex 13) + f (OppositeVertex4.vertex 14) := by
  have hs : (Finset.univ.filter fun v : Cube.Vertex 4 ↦
      decide (Odd (Cube.weight v)) = true) =
      {OppositeVertex4.vertex 1, OppositeVertex4.vertex 2, OppositeVertex4.vertex 4,
        OppositeVertex4.vertex 7, OppositeVertex4.vertex 8, OppositeVertex4.vertex 11,
        OppositeVertex4.vertex 13, OppositeVertex4.vertex 14} := by decide
  rw [paritySum4, ← Finset.sum_filter, hs]
  simp +decide [Finset.sum_insert, add_assoc]

theorem multiAffine4_parityQuad (a b c d : K) : MultiAffine4 (parityQuad a b c d) := by
  intro f v y
  obtain ⟨m, rfl⟩ : ∃ m : Fin 16, v = OppositeVertex4.vertex m.val := by
    revert v
    decide
  fin_cases m <;>
    simp +decide [parityQuad, paritySum4_even, paritySum4_odd] <;> ring

theorem slope4_parityQuad (a b c d : K) (f : Cube.Vertex 4 → K) :
    slope4 (parityQuad a b c d) f = a * paritySum4 true f + b := by
  simp +decide [slope4, parityQuad, paritySum4_even, paritySum4_odd, update_apply]
  ring

/-- Sparse data: base value `t`, the two singletons `{0}` and `{1}` equal to `q`. -/
private def pqPacket (q t : K) : Cube.InitialData 4 K := fun v ↦
  if v.val = OppositeVertex4.vertex 0 then t
  else if v.val = OppositeVertex4.vertex 1 ∨ v.val = OppositeVertex4.vertex 2 then q
  else 0

private theorem pqPacket_lower (q t : K) (j : Fin 5) :
    paritySum4 false (lower4 (pqPacket q t) j) = t ∧
      paritySum4 true (lower4 (pqPacket q t) j) = if j = 0 ∨ j = 1 then q else 2 * q := by
  fin_cases j <;>
    simp +decide [paritySum4_even, paritySum4_odd, lower4, ext0, pqPacket] <;> ring

private theorem pqPacket_lowerVal (a b c d q t : K)
    (hA : a * q + b ≠ 0) (hB : 2 * a * q + b ≠ 0) (j : Fin 5) :
    lowerVal4 (parityQuad a b c d) (pqPacket q t) j =
      if j = 0 ∨ j = 1 then -t - (c * q + d) / (a * q + b)
      else -t - (c * (2 * q) + d) / (2 * a * q + b) := by
  rw [lowerVal4, solve4, lower4_update_top, slope4_parityQuad, parityQuad,
    (pqPacket_lower q t j).1, (pqPacket_lower q t j).2]
  split_ifs
  · apply (div_eq_iff hA).2
    rw [sub_mul, div_mul_cancel₀ _ hA]
    ring
  · rw [show a * (2 * q) + b = 2 * a * q + b by ring]
    apply (div_eq_iff hB).2
    rw [sub_mul, div_mul_cancel₀ _ hB]
    ring

private theorem pqPacket_upper (a b c d q t : K)
    (hA : a * q + b ≠ 0) (hB : 2 * a * q + b ≠ 0) :
    paritySum4 false (upper4 (parityQuad a b c d) (pqPacket q t) 0) = q ∧
      paritySum4 true (upper4 (parityQuad a b c d) (pqPacket q t) 0) =
        -4 * t - (c * q + d) / (a * q + b) -
          3 * ((c * (2 * q) + d) / (2 * a * q + b)) ∧
      paritySum4 false (upper4 (parityQuad a b c d) (pqPacket q t) 2) = 0 ∧
      paritySum4 true (upper4 (parityQuad a b c d) (pqPacket q t) 2) =
        -4 * t - 2 * ((c * q + d) / (a * q + b)) -
          2 * ((c * (2 * q) + d) / (2 * a * q + b)) := by
  simp +decide [paritySum4_even, paritySum4_odd, upper4, ext1, pqPacket,
    pqPacket_lowerVal a b c d q t hA hB, missCoord]
  constructor <;> ring

private def pqCross (a b c d q t r s : K) : K :=
  let u := -4 * t - r - 3 * s
  let v := -4 * t - 2 * r - 2 * s
  q * (a * u + b) * (a * v + b) +
    (c * u + d) * (a * v + b) - (c * v + d) * (a * u + b)

private theorem pqCross_second_difference (a b c d q r s : K) :
    pqCross a b c d q 0 r s - 2 * pqCross a b c d q 1 r s +
      pqCross a b c d q 2 r s = 32 * q * a ^ 2 := by
  unfold pqCross
  ring

private theorem pqCross_zero_of_consistent5 [Infinite K] (a b c d q t : K)
    (hc : Consistent5 (parityQuad a b c d))
    (hA : a * q + b ≠ 0) (hB : 2 * a * q + b ≠ 0) :
    pqCross a b c d q t ((c * q + d) / (a * q + b))
      ((c * (2 * q) + d) / (2 * a * q + b)) = 0 := by
  have hQ := multiAffine4_parityQuad a b c d
  have hlow : ∀ j, slope4 (parityQuad a b c d) (lower4 (pqPacket q t) j) ≠ 0 := by
    intro j
    rw [slope4_parityQuad, (pqPacket_lower q t j).2]
    split_ifs
    · exact hA
    · convert hB using 1; ring
  have hcross := congrArg (MvPolynomial.eval (pqPacket q t))
    (crossPoly4_eq_zero_of_consistent5 hQ hc 0 2)
  simp only [crossPoly4, map_sub, map_mul, map_zero,
    eval_upperB4 hQ _ hlow, eval_upperA4 hQ _ hlow] at hcross
  have hraw :
      parityQuad a b c d (upper4 (parityQuad a b c d) (pqPacket q t) 0) *
          slope4 (parityQuad a b c d) (upper4 (parityQuad a b c d) (pqPacket q t) 2) -
        parityQuad a b c d (upper4 (parityQuad a b c d) (pqPacket q t) 2) *
          slope4 (parityQuad a b c d) (upper4 (parityQuad a b c d) (pqPacket q t) 0) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (upperScale4_ne_zero hQ _ hlow 0)
      (upperScale4_ne_zero hQ _ hlow 2))
    linear_combination hcross
  obtain ⟨hE0, hO0, hE2, hO2⟩ := pqPacket_upper a b c d q t hA hB
  simp only [slope4_parityQuad, parityQuad, hE0, hO0, hE2, hO2] at hraw
  unfold pqCross
  linear_combination hraw

private theorem pq_exists_regular [CharZero K] (a b : K) (ha : a ≠ 0) :
    ∃ q : K, q ≠ 0 ∧ a * q + b ≠ 0 ∧ 2 * a * q + b ≠ 0 := by
  by_cases hA : a + b = 0
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · intro h
      apply ha
      linear_combination (1 / 2 : K) * (h - hA)
    · intro h
      apply ha
      linear_combination (1 / 5 : K) * (h - hA)
  · by_cases hB : 2 * a + b = 0
    · refine ⟨3, by norm_num, ?_, ?_⟩
      · intro h
        apply ha
        linear_combination h - hB
      · intro h
        apply ha
        linear_combination (1 / 4 : K) * (h - hB)
    · exact ⟨1, one_ne_zero, by simpa using hA, by simpa using hB⟩

/-- Five-cube consistency eliminates the genuinely quadratic coefficient of this family. -/
theorem parityQuad_quadraticCoeff_eq_zero_of_consistent5 [CharZero K] (a b c d : K)
    (hc : Consistent5 (parityQuad a b c d)) : a = 0 := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  by_contra ha
  obtain ⟨q, hq, hA, hB⟩ := pq_exists_regular a b ha
  have hdiff := pqCross_second_difference a b c d q
    ((c * q + d) / (a * q + b)) ((c * (2 * q) + d) / (2 * a * q + b))
  simp only [pqCross_zero_of_consistent5 a b c d q _ hc hA hB, mul_zero, sub_self,
    add_zero] at hdiff
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero _ ha)) hdiff.symm

/-- Exact coefficient restrictions on a consistent member of the parity-sum family. -/
theorem parityQuad_coefficients_of_consistent5 [CharZero K] (a b c d : K)
    (hc : Consistent5 (parityQuad a b c d)) : a = 0 ∧ b ≠ 0 ∧ c ^ 2 = b ^ 2 := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  have ha := parityQuad_quadraticCoeff_eq_zero_of_consistent5 a b c d hc
  subst a
  have hb : b ≠ 0 := by
    intro hb
    obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_consistent5
      (multiAffine4_parityQuad 0 b c d) hc
    simp [slope4_parityQuad, hb] at hf
  refine ⟨rfl, hb, ?_⟩
  have hx := pqCross_zero_of_consistent5 0 b c d 1 0 hc
    (by simpa using hb) (by simpa using hb)
  have he : pqCross 0 b c d 1 0 ((c * 1 + d) / (0 * 1 + b))
      ((c * (2 * 1) + d) / (2 * 0 * 1 + b)) = b ^ 2 - c ^ 2 := by
    unfold pqCross
    field_simp [hb]
    ring
  rw [he] at hx
  exact (sub_eq_zero.mp hx).symm

end IntegrableSystems.BHCC
