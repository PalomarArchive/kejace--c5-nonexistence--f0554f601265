module

public import IntegrableSystems.BHCC.Quadric.OneStepSetup
public import IntegrableSystems.BHCC.Quadric.OneStepNormalForm
public import IntegrableSystems.BHCC.Quadric.OneStepRankOne
public import IntegrableSystems.BHCC.Quadric.OneStepDeficient
public import IntegrableSystems.BHCC.Quadric.OneStepZeroMiddle
public import IntegrableSystems.BHCC.Quadric.OneStepSparse

/-!
# Complete exclusion of the quadratic one-step layer form (`ONE`)

Assembles the complete chain of exclusions for an irreducible multiaffine quadric `P` over a
characteristic-zero field `K` satisfying `Consistent5 (polyFn P)`, `Consistent5 (polyFn (complementPoly P))`,
and `IsOneStepLayerForm P a b c d`:
1. `OneStepNormalForm.constGrad_and_exists_L_ne_zero`: proves constant lower gradient `g_v ∈ K`,
   non-vanishing first upper slopes (`∃ i, L_i ≠ 0`), and either rank ≥ 2 or nonzero singleton block.
2. `OneStepRankOne.exists_F_of_constGrad`: rules out rank-1 first upper slopes (reciprocal and
   single-defect cases) and produces the common linear factor `F` with `Q_i = L_i * F`.
3. `OneStepDeficient.isSparseGrad_of_factor` and `gE_complementPoly_eq_hK`: proves both `g` and
   `g' = hK P ∘ vertexComplement` belong to the sparse 1/2-singleton families `IsSparseGrad`.
4. `OneStepZeroMiddle.d_ne_zero_of_sparse_factor`: excludes `d = 0` (and, applied to
   `complementPoly P`, excludes `c = 0`).
5. `OneStepZeroMiddle.not_sparse_nonzero_middle` + `OneStepSparse.not_sparse_template`: reduces
   `c * d ≠ 0` to the eight sparse templates modulo `revDirPoly` and contradicts every template.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function OneStep

/-- Helper: `hK (complementPoly P) (vertexComplement v) = quadCoeff P bot4V v`. -/
private theorem hK_complementPoly_comp {K : Type*} [Field K]
    (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    hK (complementPoly P) (vertexComplement v) = quadCoeff P bot4V v := by
  have hcomp_bot : vertexComplement bot4V = top4V := by decide
  have hinj : Function.Injective (vertexComplement : Vertex 4 → Vertex 4) := fun u w h ↦ by
    have := congrArg vertexComplement h
    simpa [vertexComplement_involutive] using this
  by_cases hv : bot4V = v
  · subst hv; simp [hK, quadCoeff, hcomp_bot]
  · have hvc : top4V ≠ vertexComplement v := fun h ↦ hv (hinj (hcomp_bot.trans h))
    simp only [hK, quadCoeff, hv, hvc, ite_false, complementPoly]
    have hmap : Finsupp.mapDomain vertexComplement
        (Finsupp.single bot4V (1 : ℕ) + Finsupp.single v 1) =
        Finsupp.single top4V 1 + Finsupp.single (vertexComplement v) 1 := by
      simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hcomp_bot]
    rw [← hmap, coeff_rename_mapDomain vertexComplement hinj]

/-- **Main Theorem (`ONE`)**: No quadratic candidate `P` over a characteristic-zero field `K`
whose vertex-complemented rule is also `Consistent5` can have a one-step layer polynomial
`IsOneStepLayerForm P a b c d`. -/
theorem not_isOneStepLayerForm {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Cube.Vertex 4) K}
    (h : QuadricCandidate P)
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) : False := by
  have ha : a ≠ 0 := h1.1
  have hQ : IsQuadric P := h.isQuadric
  have hIrr : Irreducible P := h.irreducible
  have hc : Consistent5 (polyFn P) := h.consistent
  -- Step 1: Forward normal form, rank-1 exclusion (`Q_i = L_i * F`), and sparse gradient `g`.
  obtain ⟨⟨g, hg⟩, hLne, hM1⟩ := constGrad_and_exists_L_ne_zero hQ hIrr hc h1
  obtain ⟨f, hQF⟩ := exists_F_of_constGrad hQ hIrr hc h1 hg hLne hM1
  have hgs : IsSparseGrad a c d g := isSparseGrad_of_factor hQ hIrr h1 hg hLne hQF
  -- Step 2: Same chain on `P' = complementPoly P` with parameters `(a⁻¹, b/a, d/a, c/a)`.
  have hQ' : IsQuadric (complementPoly P) := isQuadric_complementPoly hQ
  have hIrr' : Irreducible (complementPoly P) := irreducible_complementPoly hIrr
  have h1' : IsOneStepLayerForm (complementPoly P) a⁻¹ (b / a) (d / a) (c / a) :=
    isOneStepLayerForm_complementPoly h1
  have hg' : ∀ v : Vertex 4,
      gE (complementPoly P) a⁻¹ (b / a) (d / a) (c / a) v =
        toE (hK P (vertexComplement v)) :=
    gE_complementPoly_eq_hK hQ h1 hg
  obtain ⟨_, hLne', hM1'⟩ := constGrad_and_exists_L_ne_zero hQ' hIrr' hcRev h1'
  obtain ⟨f', hQF'⟩ := exists_F_of_constGrad hQ' hIrr' hcRev h1' hg' hLne' hM1'
  have hhs : IsSparseGrad a⁻¹ (d / a) (c / a) (fun v ↦ hK P (vertexComplement v)) :=
    isSparseGrad_of_factor hQ' hIrr' h1' hg' hLne' hQF'
  -- Step 3: Exclude `d = 0` on `P`, and exclude `c = 0` via `d' = c / a ≠ 0` on `complementPoly P`.
  have hd : d ≠ 0 := d_ne_zero_of_sparse_factor hQ h1 hg hgs hhs hQF
  have hgs' : IsSparseGrad (a⁻¹)⁻¹ ((c / a) / a⁻¹) ((d / a) / a⁻¹)
      (fun v ↦ hK (complementPoly P) (vertexComplement v)) := by
    have hfun : (fun v ↦ hK (complementPoly P) (vertexComplement v)) = g := by
      funext v
      rw [hK_complementPoly_comp, (constGrad_coeffs hQ h1 hg).1 v]
    have ha1 : (a⁻¹ : K)⁻¹ = a := inv_inv a
    have hc1 : (c / a) / a⁻¹ = c := by rw [div_inv_eq_mul, div_mul_cancel₀ c ha]
    have hd1 : (d / a) / a⁻¹ = d := by rw [div_inv_eq_mul, div_mul_cancel₀ d ha]
    rw [hfun, ha1, hc1, hd1]
    exact hgs
  have hca_ne : c / a ≠ 0 := d_ne_zero_of_sparse_factor hQ' h1' hg' hhs hgs' hQF'
  have hc_ne : c ≠ 0 := fun hc0 ↦ hca_ne (by simp [hc0])
  -- Step 4: With `c ≠ 0` and `d ≠ 0`, `not_sparse_nonzero_middle` reduces to the 8 templates and closes!
  exact not_sparse_nonzero_middle hQ h1 hc_ne hd hg hgs hhs hQF

end IntegrableSystems.BHCC.Quadric
