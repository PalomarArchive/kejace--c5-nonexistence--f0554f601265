module

public import IntegrableSystems.BHCC.ParityQuadLinear
public import IntegrableSystems.BHCC.AffineExclusion
public import IntegrableSystems.Classification.LinearAugmentedConsistency

/-!
# Five-cube obstruction for the full symmetric quadratic family

In characteristic zero the displayed polynomial is `a e₂ + b e₁ + c` on all sixteen
vertices. A two-parameter packet gives a nonzero original cleared cross whenever
`a ≠ 0`. The affine survivors are classified and fail repaired BHCC. This is a
classification of the stated family, not an exhaustion theorem for a symmetry class.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial
open scoped Classical

variable {K : Type*} [Field K]

/-- The full symmetric multiaffine quadratic, normalized so every distinct pair has
coefficient `a` when two is invertible. -/
def symmetricQuad (a b c : K) (f : Cube.Vertex 4 → K) : K :=
  a / 2 * ((∑ v, f v) ^ 2 - ∑ v, f v ^ 2) + b * ∑ v, f v + c

/-- Literal polynomial form of the full symmetric quadratic family. -/
noncomputable def symmetricQuadPoly (a b c : K) : MvPolynomial (Cube.Vertex 4) K :=
  C (a / 2) * ((∑ v, X v) ^ 2 - ∑ v, X v ^ 2) + C b * ∑ v, X v + C c

theorem polyFn_symmetricQuadPoly (a b c : K) :
    polyFn (symmetricQuadPoly a b c) = symmetricQuad a b c := by
  funext f
  simp [polyFn, symmetricQuadPoly, symmetricQuad]

private theorem sum_square_update (f : Cube.Vertex 4 → K) (v : Cube.Vertex 4) (y : K) :
    (∑ u, update f v y u ^ 2) = y ^ 2 + ∑ u ∈ Finset.univ \ {v}, f u ^ 2 := by
  have he : (fun u ↦ update f v y u ^ 2) = update (fun u ↦ f u ^ 2) v (y ^ 2) := by
    funext u
    by_cases hu : u = v <;> simp [hu]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ v)]

/-- Every member is affine in each vertex separately. -/
theorem multiAffine4_symmetricQuad (a b c : K) : MultiAffine4 (symmetricQuad a b c) := by
  intro f v y
  simp only [symmetricQuad, Finset.sum_update_of_mem (Finset.mem_univ v), sum_square_update]
  ring

/-- The actual top slope, with the top entry removed from the sum. -/
theorem slope4_symmetricQuad [CharZero K] (a b c : K) (f : Cube.Vertex 4 → K) :
    slope4 (symmetricQuad a b c) f = a * (∑ v, update f top4V 0 v) + b := by
  simp only [slope4, symmetricQuad, Finset.sum_update_of_mem (Finset.mem_univ top4V),
    sum_square_update]
  field_simp
  ring

/-- Constant initial data except for the singleton `{0}`, whose value is `t+h`. -/
def symmetricQuadPacket (t h : K) : Cube.InitialData 4 K := fun v ↦
  if v.val = OppositeVertex4.vertex 1 then t + h else t

private theorem sqPacket_lower_moments (t h : K) (j : Fin 5) :
    (∑ v, lower4 (symmetricQuadPacket t h) j v) = 15 * t + (if j = 0 then 0 else h) ∧
      (∑ v, lower4 (symmetricQuadPacket t h) j v ^ 2) =
        15 * t ^ 2 + (if j = 0 then 0 else 2 * t * h + h ^ 2) := by
  fin_cases j <;>
    simp +decide [LinearAugmentedConsistency.sum_vertex4, Finset.sum_range_succ,
      lower4, ext0, symmetricQuadPacket] <;> constructor <;> ring

private theorem sqPacket_lower_slope [CharZero K] (a b c t h : K) (j : Fin 5) :
    slope4 (symmetricQuad a b c) (lower4 (symmetricQuadPacket t h) j) =
      if j = 0 then 15 * a * t + b else 15 * a * t + b + a * h := by
  rw [slope4_symmetricQuad, lower4_update_top, (sqPacket_lower_moments t h j).1]
  split_ifs <;> ring

private theorem sqPacket_lower_value [CharZero K] (a b c t h : K) (j : Fin 5) :
    lowerVal4 (symmetricQuad a b c) (symmetricQuadPacket t h) j =
      if j = 0 then -(105 * a * t ^ 2 + 15 * b * t + c) / (15 * a * t + b)
      else -(105 * a * t ^ 2 + 15 * b * t + c + h * (14 * a * t + b)) /
        (15 * a * t + b + a * h) := by
  rw [lowerVal4, solve4, lower4_update_top, sqPacket_lower_slope, symmetricQuad,
    (sqPacket_lower_moments t h j).1, (sqPacket_lower_moments t h j).2]
  split_ifs <;> congr 1 <;> field_simp <;> ring

private theorem sqPacket_upper_moments (Q : (Cube.Vertex 4 → K) → K) (t h u v : K)
    (hl : ∀ j, lowerVal4 Q (symmetricQuadPacket t h) j = if j = 0 then u else v) :
    (∑ w, upper4 Q (symmetricQuadPacket t h) 0 w) = 11 * t + h + 4 * v ∧
      (∑ w, upper4 Q (symmetricQuadPacket t h) 0 w ^ 2) =
        11 * t ^ 2 + 2 * t * h + h ^ 2 + 4 * v ^ 2 ∧
      (∑ w, upper4 Q (symmetricQuadPacket t h) 1 w) = 11 * t + u + 3 * v ∧
      (∑ w, upper4 Q (symmetricQuadPacket t h) 1 w ^ 2) = 11 * t ^ 2 + u ^ 2 + 3 * v ^ 2 := by
  simp +decide [LinearAugmentedConsistency.sum_vertex4, Finset.sum_range_succ,
    upper4, ext1, symmetricQuadPacket, hl, missCoord]
  ring_nf; simp

private theorem prod_vertex4 {M : Type*} [CommMonoid M] (F : Cube.Vertex 4 → M) :
    ∏ v, F v = ∏ i ∈ Finset.range 16, F (OppositeVertex4.vertex i) := by
  have huniv : (Finset.univ : Finset (Cube.Vertex 4)) =
      (Finset.range 16).image (OppositeVertex4.vertex (n := 4)) := by decide
  rw [huniv, Finset.prod_image]
  intro x hx y hy he
  have hi : ∀ p q : Fin 16,
      OppositeVertex4.vertex (n := 4) p.val = OppositeVertex4.vertex q.val → p.val = q.val :=
    by decide
  exact hi ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ he

private theorem sqPacket_scales [CharZero K] (a b c t h : K) :
    upperScale4 (symmetricQuad a b c) (symmetricQuadPacket t h) 0 = (15 * a * t + b + a * h) ^ 4 ∧
      upperScale4 (symmetricQuad a b c) (symmetricQuadPacket t h) 1 =
        (15 * a * t + b) * (15 * a * t + b + a * h) ^ 3 := by
  simp +decide [upperScale4, prod_vertex4, Finset.prod_range_succ, upperD4,
    eval_lowerA4 (multiAffine4_symmetricQuad a b c), sqPacket_lower_slope, missCoord]
  constructor <;> ring

private def sqRaw (a b c t h u v : K) : K :=
  let A₀ := a * (11 * t + h + 4 * v) + b
  let A₁ := a * (11 * t + u + 3 * v) + b
  let B₀ := a * (55 * t ^ 2 + 10 * t * h + 44 * t * v + 4 * h * v + 6 * v ^ 2) +
    b * (11 * t + h + 4 * v) + c
  let B₁ := a * (55 * t ^ 2 + 11 * t * u + 33 * t * v + 3 * u * v + 3 * v ^ 2) +
    b * (11 * t + u + 3 * v) + c
  B₀ * A₁ - B₁ * A₀

private theorem sqRaw_identity (a b c t h : K)
    (hA : 15 * a * t + b ≠ 0) (hD : 15 * a * t + b + a * h ≠ 0) :
    (15 * a * t + b) * (15 * a * t + b + a * h) ^ 3 *
      sqRaw a b c t h (-(105 * a * t ^ 2 + 15 * b * t + c) / (15 * a * t + b))
        (-(105 * a * t ^ 2 + 15 * b * t + c + h * (14 * a * t + b)) /
          (15 * a * t + b + a * h)) =
      6 * a ^ 3 * h * (120 * a * t ^ 2 + 16 * b * t + c + h * (15 * a * t + b)) ^ 3 := by
  unfold sqRaw
  field_simp [hA, hD]
  ring

/-- The exact original cleared cross at a constant packet with one perturbed singleton.
Only the two actual lower slopes are required nonzero. -/
theorem symmetricQuad_packet_cross [CharZero K] (a b c t h : K)
    (hA : 15 * a * t + b ≠ 0) (hD : 15 * a * t + b + a * h ≠ 0) :
    eval (symmetricQuadPacket t h) (crossPoly4 (symmetricQuad a b c) 0 1) =
      6 * a ^ 3 * h * (120 * a * t ^ 2 + 16 * b * t + c + h * (15 * a * t + b)) ^ 3 *
        (15 * a * t + b + a * h) ^ 4 := by
  have hQ := multiAffine4_symmetricQuad a b c
  have hl (j : Fin 5) : slope4 (symmetricQuad a b c) (lower4 (symmetricQuadPacket t h) j) ≠ 0 := by
    rw [sqPacket_lower_slope]
    split_ifs <;> assumption
  let u := -(105 * a * t ^ 2 + 15 * b * t + c) / (15 * a * t + b)
  let v := -(105 * a * t ^ 2 + 15 * b * t + c + h * (14 * a * t + b)) /
    (15 * a * t + b + a * h)
  obtain ⟨hS₀, hT₀, hS₁, hT₁⟩ := sqPacket_upper_moments (symmetricQuad a b c) t h u v
    (sqPacket_lower_value a b c t h)
  have hraw : symmetricQuad a b c (upper4 (symmetricQuad a b c) (symmetricQuadPacket t h) 0) *
        slope4 (symmetricQuad a b c) (upper4 (symmetricQuad a b c) (symmetricQuadPacket t h) 1) -
      symmetricQuad a b c (upper4 (symmetricQuad a b c) (symmetricQuadPacket t h) 1) *
        slope4 (symmetricQuad a b c) (upper4 (symmetricQuad a b c) (symmetricQuadPacket t h) 0) =
        sqRaw a b c t h u v := by
    rw [slope4_symmetricQuad, slope4_symmetricQuad, upper4_update_top, upper4_update_top]
    simp only [symmetricQuad, hS₀, hT₀, hS₁, hT₁, sqRaw]
    field_simp
    ring
  have he := sqRaw_identity a b c t h hA hD
  change (15 * a * t + b) * (15 * a * t + b + a * h) ^ 3 * sqRaw a b c t h u v = _ at he
  rw [crossPoly4, map_sub, map_mul, map_mul, eval_upperB4 hQ _ hl, eval_upperA4 hQ _ hl,
    eval_upperB4 hQ _ hl, eval_upperA4 hQ _ hl]
  rw [(sqPacket_scales a b c t h).1, (sqPacket_scales a b c t h).2]
  calc
    _ = (15 * a * t + b + a * h) ^ 4 *
        ((15 * a * t + b) * (15 * a * t + b + a * h) ^ 3 * sqRaw a b c t h u v) := by
      rw [← hraw]
      ring
    _ = _ := by rw [he]; ring

private theorem sq_exists_h [CharZero K] (a A F : K) (ha : a ≠ 0) (hA : A ≠ 0) :
    ∃ h : K, (h = 1 ∨ h = 2 ∨ h = 3) ∧ h ≠ 0 ∧ A + a * h ≠ 0 ∧ F + h * A ≠ 0 := by
  by_cases hd1 : A + a = 0
  · have hd2 : A + a * 2 ≠ 0 := by
      intro he
      apply ha
      linear_combination he - hd1
    by_cases hf2 : F + 2 * A = 0
    · refine ⟨3, Or.inr (Or.inr rfl), by norm_num, ?_, ?_⟩
      · intro he
        apply ha
        linear_combination (1 / 2 : K) * (he - hd1)
      · intro he
        apply hA
        linear_combination he - hf2
    · exact ⟨2, Or.inr (Or.inl rfl), by norm_num, hd2, hf2⟩
  · by_cases hf1 : F + A = 0
    · by_cases hd2 : A + a * 2 = 0
      · refine ⟨3, Or.inr (Or.inr rfl), by norm_num, ?_, ?_⟩
        · intro he
          apply ha
          linear_combination he - hd2
        · intro he
          apply hA
          linear_combination (1 / 2 : K) * (he - hf1)
      · refine ⟨2, Or.inr (Or.inl rfl), by norm_num, hd2, ?_⟩
        intro he
        apply hA
        linear_combination he - hf1
    · exact ⟨1, Or.inl rfl, one_ne_zero, by simpa using hd1, by simpa using hf1⟩

/-- A nonzero quadratic coefficient admits an exact regular packet with `t∈{0,1}`
and `h∈{1,2,3}`; both lower slopes and the cross numerator are nonzero. -/
theorem symmetricQuad_packet_parameters [CharZero K] (a b c : K) (ha : a ≠ 0) :
    ∃ t h : K, (t = 0 ∨ t = 1) ∧ (h = 1 ∨ h = 2 ∨ h = 3) ∧ h ≠ 0 ∧
      15 * a * t + b ≠ 0 ∧ 15 * a * t + b + a * h ≠ 0 ∧
      120 * a * t ^ 2 + 16 * b * t + c + h * (15 * a * t + b) ≠ 0 := by
  have ht : ∃ t : K, (t = 0 ∨ t = 1) ∧ 15 * a * t + b ≠ 0 := by
    by_cases hb : b = 0
    · refine ⟨1, Or.inr rfl, ?_⟩
      simpa [hb] using mul_ne_zero (by norm_num : (15 : K) ≠ 0) ha
    · exact ⟨0, Or.inl rfl, by simpa using hb⟩
  obtain ⟨t, ht, hA⟩ := ht
  obtain ⟨h, hh, hh0, hD, hF⟩ := sq_exists_h a (15 * a * t + b)
    (120 * a * t ^ 2 + 16 * b * t + c) ha hA
  exact ⟨t, h, ht, hh, hh0, hA, hD, hF⟩

/-- Original five-cube consistency forces the quadratic coefficient to vanish.
The obstruction retains all parameter degeneracies and assumes no upper regularity. -/
theorem symmetricQuad_quadraticCoeff_eq_zero_of_consistent5 [CharZero K] (a b c : K)
    (hc : Consistent5 (symmetricQuad a b c)) : a = 0 := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  by_contra ha
  obtain ⟨t, h, _, _, hh, hA, hD, hF⟩ := symmetricQuad_packet_parameters a b c ha
  have he := congrArg (MvPolynomial.eval (symmetricQuadPacket t h))
    (crossPoly4_eq_zero_of_consistent5 (multiAffine4_symmetricQuad a b c) hc 0 1)
  rw [symmetricQuad_packet_cross a b c t h hA hD, map_zero] at he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)) hh) (pow_ne_zero 3 hF))
      (pow_ne_zero 4 hD)) he

private theorem symmetricQuad_zero (b c : K) : symmetricQuad 0 b c = parityQuad 0 b b c := by
  funext f
  have hs : paritySum4 false f + paritySum4 true f = ∑ v, f v := by
    rw [paritySum4, paritySum4, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : Odd (Cube.weight v) <;> simp [hv]
  simp only [symmetricQuad, parityQuad, zero_div, zero_mul, zero_add]
  rw [← mul_add, hs]

/-- Exact consistency classification of the displayed full symmetric quadratic family. -/
theorem consistent5_symmetricQuad_iff [CharZero K] (a b c : K) :
    Consistent5 (symmetricQuad a b c) ↔ a = 0 ∧ b ≠ 0 := by
  constructor
  · intro hc
    have ha := symmetricQuad_quadraticCoeff_eq_zero_of_consistent5 a b c hc
    subst a
    rw [symmetricQuad_zero] at hc
    exact ⟨rfl, ((consistent5_parityQuad_iff 0 b b c).mp hc).2.1⟩
  · rintro ⟨rfl, hb⟩
    rw [symmetricQuad_zero]
    exact consistent5_parityQuad_linear b b c hb rfl

/-- No polynomial in the displayed family satisfies repaired BHCC: its only consistent
members are affine, and their actual admissible solution domains fail essentiality. -/
theorem not_isBHCCPoly_symmetricQuadPoly [CharZero K] (a b c : K) :
    ¬ IsBHCCPoly (symmetricQuadPoly a b c) := by
  intro h
  obtain ⟨A, _, hc, _, _⟩ := h.2
  rw [polyFn_symmetricQuadPoly] at hc
  have ha := (consistent5_symmetricQuad_iff a b c).mp hc |>.1
  subst a
  apply not_isBHCCPoly_of_affine c (fun _ ↦ b) _ h
  intro f
  rw [polyFn_symmetricQuadPoly]
  simp [symmetricQuad, Finset.mul_sum, add_comm]

end IntegrableSystems.BHCC
