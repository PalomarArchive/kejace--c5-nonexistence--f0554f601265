module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data
public import IntegrableSystems.Algebra.PolynomialJetChunks
public import IntegrableSystems.BHCC.AffineExclusion

/-! The zero-parameter survivor of the explicit all-minus family is affine. -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

variable {K : Type*} [Field K]

private theorem mono_eval_congr (m : FMono) (c d : ℕ → K)
    (h : ∀ v ∈ m, c v.1 = d v.1) : FMono.eval m c = FMono.eval m d := by
  induction m with
  | nil => rfl
  | cons v m ih =>
    change c v.1 ^ v.2 * FMono.eval m c = d v.1 ^ v.2 * FMono.eval m d
    rw [h v (by simp), ih (fun w hw ↦ h w (by simp [hw]))]

private theorem coeff_eval_congr (p : FPoly) (c d : ℕ → K)
    (h : ∀ t ∈ p, ∀ v ∈ t.2, c v.1 = d v.1) : FPoly.eval p c = FPoly.eval p d := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [FPoly.eval_cons]
    rw [mono_eval_congr t.2 c d (h t (by simp)), ih (fun s hs ↦ h s (by simp [hs]))]

private theorem coeff_eval_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : FPoly) (c : ℕ → R) :
    f (FPoly.eval p c) = FPoly.eval p (fun j ↦ f (c j)) := by
  simp [FPoly.eval, FMono.eval, map_list_sum, map_list_prod, List.map_map, Function.comp_def]

theorem family_parameter_bound : ∀ t ∈ family, ∀ a ∈ t.2, ∀ v ∈ a.2, v.1 < 11 := by
  decide +kernel

theorem family_tail_at_zero :
    ∀ t ∈ family.drop 16, FPoly.eval t.2 (fun _ ↦ (0 : ℤ)) = 0 := by
  decide +kernel

private theorem polyOf_congr (c d : ℕ → K) (terms : Family (Vertex 4))
    (h : ∀ t ∈ terms, FPoly.eval t.2 c = FPoly.eval t.2 d) :
    polyOf c terms = polyOf d terms := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    simp only [polyOf]
    rw [h t (by simp), ih (fun s hs ↦ h s (by simp [hs]))]

private theorem polyOf_eq_zero (c : ℕ → K) (terms : Family (Vertex 4))
    (h : ∀ t ∈ terms, FPoly.eval t.2 c = 0) : polyOf c terms = 0 := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    simp only [polyOf]
    rw [h t (by simp), map_zero, zero_mul, zero_add, ih (fun s hs ↦ h s (by simp [hs]))]

/-- Only the eleven declared parameters affect this family. When they vanish,
all 120 quadratic terms disappear. -/
theorem family_eq_linear_part (c : ℕ → K) (hc : ∀ j, j < 11 → c j = 0) :
    polyOf c family = polyOf (fun _ ↦ (0 : K)) (family.take 16) := by
  have he : polyOf c family = polyOf (fun _ ↦ (0 : K)) family := by
    apply polyOf_congr
    intro t ht
    apply coeff_eval_congr
    intro a ha v hv
    exact hc v.1 (family_parameter_bound t ht a ha v hv)
  have hz : polyOf (fun _ ↦ (0 : K)) (family.drop 16) = 0 := by
    apply polyOf_eq_zero
    intro t ht
    have h := coeff_eval_map (Int.castRingHom K) t.2 (fun _ ↦ (0 : ℤ))
    rw [family_tail_at_zero t ht, map_zero] at h
    simpa using h.symm
  rw [he, ← List.take_append_drop 16 family, polyOf_append]
  simp only [List.take_append_drop, hz, add_zero]

theorem linear_part_eval (f : Vertex 4 → K) :
    polyFn (polyOf (fun _ ↦ (0 : K)) (family.take 16)) f =
      ∑ v, (-1 : K) ^ weight v * f v := by
  change MvPolynomial.eval₂ (RingHom.id K) f _ = _
  rw [eval₂_polyOf, LinearAugmentedConsistency.sum_vertex4]
  have hw0 : weight (OppositeVertex4.vertex 0 : Vertex 4) = 0 := by decide +kernel
  have hw1 : weight (OppositeVertex4.vertex 1 : Vertex 4) = 1 := by decide +kernel
  have hw2 : weight (OppositeVertex4.vertex 2 : Vertex 4) = 1 := by decide +kernel
  have hw3 : weight (OppositeVertex4.vertex 3 : Vertex 4) = 2 := by decide +kernel
  have hw4 : weight (OppositeVertex4.vertex 4 : Vertex 4) = 1 := by decide +kernel
  have hw5 : weight (OppositeVertex4.vertex 5 : Vertex 4) = 2 := by decide +kernel
  have hw6 : weight (OppositeVertex4.vertex 6 : Vertex 4) = 2 := by decide +kernel
  have hw7 : weight (OppositeVertex4.vertex 7 : Vertex 4) = 3 := by decide +kernel
  have hw8 : weight (OppositeVertex4.vertex 8 : Vertex 4) = 1 := by decide +kernel
  have hw9 : weight (OppositeVertex4.vertex 9 : Vertex 4) = 2 := by decide +kernel
  have hw10 : weight (OppositeVertex4.vertex 10 : Vertex 4) = 2 := by decide +kernel
  have hw11 : weight (OppositeVertex4.vertex 11 : Vertex 4) = 3 := by decide +kernel
  have hw12 : weight (OppositeVertex4.vertex 12 : Vertex 4) = 2 := by decide +kernel
  have hw13 : weight (OppositeVertex4.vertex 13 : Vertex 4) = 3 := by decide +kernel
  have hw14 : weight (OppositeVertex4.vertex 14 : Vertex 4) = 3 := by decide +kernel
  have hw15 : weight (OppositeVertex4.vertex 15 : Vertex 4) = 4 := by decide +kernel
  norm_num [family, Finset.sum_range_succ, Finset.sum_range_zero,
    FPoly.eval, FMono.eval, parsePoly, parseAux, termOf, pairsOf,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15]
  ring

theorem not_isBHCCPoly_of_parameters_zero (c : ℕ → K)
    (hc : ∀ j, j < 11 → c j = 0) : ¬ IsBHCCPoly (polyOf c family) := by
  apply not_isBHCCPoly_of_affine 0 (fun v ↦ (-1 : K) ^ weight v)
  intro f
  rw [family_eq_linear_part c hc, linear_part_eval, zero_add]

end IntegrableSystems.BHCC.AllMinusQuadrics
