module

public import IntegrableSystems.BHCC.ParityQuad

/-!
# Exact consistency classification of parity-sum quadrics

The necessary restrictions from `ParityQuad` are sufficient: `aEO + bE + cO + d`
is consistent in characteristic zero exactly when `a = 0`, `b ≠ 0` and `c² = b²`.
The constant `d` is unrestricted. Sufficiency holds over every field and on all
initial data. These affine survivors do not supply an essentially nonlinear BHCC rule.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K]

private def pqWeighted {n : ℕ} (r : K) (f : Cube.Vertex n → K) : K :=
  ∑ v, r ^ Cube.weight v * f v

private theorem pqWeighted_split (r : K) (f : Cube.Vertex 5 → K) (i : Fin 5) :
    pqWeighted r f = pqWeighted r (fun v ↦ f (Fin.insertNth i false v)) +
      r * pqWeighted r (fun v ↦ f (Fin.insertNth i true v)) := by
  rw [pqWeighted, ← (Fin.insertNthEquiv (fun _ : Fin 5 ↦ Bool) i).sum_comp,
    Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, MixedDifference.weight_insertNth, pqWeighted,
    pow_add, Finset.mul_sum, mul_assoc, add_comm]

private theorem pq_weight_coeff (r : K) (hr : r ^ 2 = 1) (n : ℕ) :
    r ^ n = if Odd n then r else 1 := by
  rcases sq_eq_one_iff.mp hr with rfl | rfl
  · simp
  · by_cases h : Odd n
    · simp [h, h.neg_one_pow]
    · have he : Even n := Nat.not_odd_iff_even.mp h
      simp [h, he.neg_one_pow]

private theorem parityQuad_eq_weighted (b r d : K) (hr : r ^ 2 = 1)
    (f : Cube.Vertex 4 → K) :
    parityQuad 0 b (b * r) d f = b * pqWeighted r f + d := by
  simp only [parityQuad, zero_mul, zero_add]
  simp only [paritySum4, pqWeighted, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [pq_weight_coeff r hr]
  by_cases h : Odd (Cube.weight v) <;> simp [h, mul_assoc]

private theorem parityQuad_face_split (b r d : K) (hr : r ^ 2 = 1)
    (f : Cube.Vertex 5 → K) (i : Fin 5) :
    parityQuad 0 b (b * r) d (fun v ↦ f (Fin.insertNth i false v)) +
        r * parityQuad 0 b (b * r) d (fun v ↦ f (Fin.insertNth i true v)) =
      b * pqWeighted r f + (1 + r) * d := by
  rw [parityQuad_eq_weighted b r d hr, parityQuad_eq_weighted b r d hr,
    pqWeighted_split r f i]
  ring

private theorem pq_consistentOn (b r d : K) (hb : b ≠ 0) (hr : r ^ 2 = 1) :
    Cube.ConsistentOn (equation (parityQuad 0 b (b * r) d)) (fun _ _ ↦ True) := by
  intro p u _
  let Q := parityQuad 0 b (b * r) d
  have hQ : MultiAffine4 Q := multiAffine4_parityQuad 0 b (b * r) d
  have hreg : ForwardRegular4 Q u := by
    constructor <;> intro j <;> simpa [Q, slope4_parityQuad] using hb
  have hlow (i : Fin 5) : Q (fun v ↦ fill4 Q u (Fin.insertNth i false v)) = 0 := by
    rw [lowerFace_eq (fill4_extends Q u) i]
    have hne : Fin.insertNth i false top4V ≠ top5V := fun h ↦
      Bool.false_ne_true ((insertNth_eq_top5_iff i false top4V).1 h).1
    rw [fill4, update_of_ne hne, ext1_lowerTop]
    exact (solve4_spec hQ _ (hreg.1 i) _).2 rfl
  have hoff : ∀ x, x ≠ top5V → fill4 Q u x = ext1 Q u x :=
    fun x hx ↦ update_of_ne hx _ _
  have hup (i : Fin 5) : Q (fun v ↦ fill4 Q u (Fin.insertNth i true v)) =
      Q (update (upper4 Q u i) top4V (top4 Q u 0)) := by
    rw [upperFace_eq hoff i, fill4, update_self]
  have hU0 : Q (fun v ↦ fill4 Q u (Fin.insertNth 0 true v)) = 0 := by
    rw [hup]
    exact (solve4_spec hQ _ (hreg.2 0) _).2 rfl
  have hr0 : r ≠ 0 := by
    intro hz
    simp [hz] at hr
  have hU (i : Fin 5) : Q (fun v ↦ fill4 Q u (Fin.insertNth i true v)) = 0 := by
    have hi := parityQuad_face_split b r d hr (fill4 Q u) i
    have h0 := parityQuad_face_split b r d hr (fill4 Q u) 0
    change Q (fun v ↦ fill4 Q u (Fin.insertNth i false v)) +
      r * Q (fun v ↦ fill4 Q u (Fin.insertNth i true v)) = _ at hi
    change Q (fun v ↦ fill4 Q u (Fin.insertNth 0 false v)) +
      r * Q (fun v ↦ fill4 Q u (Fin.insertNth 0 true v)) = _ at h0
    rw [hlow i, zero_add] at hi
    rw [hlow 0, hU0, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp (hi.trans h0.symm)).resolve_left hr0
  refine ⟨fill4 Q u, ⟨fill4_extends Q u, ?_⟩, ?_⟩
  · intro i s
    cases s
    · exact hlow i
    · exact hU i
  · rintro f ⟨hext, hfaces⟩
    exact (agree4_of_satisfiesFaces hQ hreg hext hfaces).2

/-- Affine parity-sum survivors are consistent on every initial datum, over every field. -/
theorem consistentOn_parityQuad_linear (b c d : K) (hb : b ≠ 0) (hcb : c ^ 2 = b ^ 2) :
    Cube.ConsistentOn (equation (parityQuad 0 b c d)) (fun _ _ ↦ True) := by
  have hr : (c / b) ^ 2 = 1 := by
    rw [div_pow, hcb, div_self (pow_ne_zero _ hb)]
  have h := pq_consistentOn b (c / b) d hb hr
  simpa [mul_div_cancel₀ c hb] using h

/-- The affine coefficient conditions suffice without a characteristic restriction. -/
theorem consistent5_parityQuad_linear (b c d : K) (hb : b ≠ 0) (hcb : c ^ 2 = b ^ 2) :
    Consistent5 (parityQuad 0 b c d) := by
  refine ⟨1, ⟨0, by simp⟩, ?_⟩
  exact fun p u _ ↦ consistentOn_parityQuad_linear b c d hb hcb p u trivial

/-- Complete consistency classification of the four-parameter parity-sum quadric family. -/
theorem consistent5_parityQuad_iff [CharZero K] (a b c d : K) :
    Consistent5 (parityQuad a b c d) ↔ a = 0 ∧ b ≠ 0 ∧ c ^ 2 = b ^ 2 := by
  refine ⟨parityQuad_coefficients_of_consistent5 a b c d, ?_⟩
  rintro ⟨rfl, hb, hcb⟩
  exact consistent5_parityQuad_linear b c d hb hcb

end IntegrableSystems.BHCC
