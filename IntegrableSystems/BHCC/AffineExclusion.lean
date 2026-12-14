module

public import IntegrableSystems.BHCC.Spec

/-!
# Affine equations fail the BHCC essentiality condition

Every affine scalar equation on the sixteen vertices fails the repaired BHCC specification,
over every field. The proof uses the actual admissible domain containing a solution. This
provides the essentiality step for bounded consistency classifications with affine survivors.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial

variable {K : Type*} [Field K]

/-- An affine polynomial with a coefficient at each vertex. -/
def affinePoly4 (c : K) (l : Vertex 4 → K) : MvPolynomial (Vertex 4) K :=
  C c + ∑ v, C (l v) * X v

theorem polyFn_affinePoly4 (c : K) (l : Vertex 4 → K) (f : Vertex 4 → K) :
    polyFn (affinePoly4 c l) f = c + ∑ v, l v * f v := by
  simp [polyFn, affinePoly4]

private theorem affine_pull_one (f : Vertex 4 → K) : pull (1 : MobPair K) false f = f := by
  funext v
  simp only [pull]
  simp [component, mob]

/-- An affine equation with a nonzero coefficient vector fails E3 on any admissible domain
containing a solution. -/
theorem not_e3Core_of_affine {Q : (Vertex 4 → K) → K} (c : K) (l : Vertex 4 → K)
    (hl : l ≠ 0) (hQ : ∀ f, Q f = c + ∑ v, l v * f v) (A : AdmissibleData Q)
    (hsol : ∃ f ∈ A.Domain, Q f = 0) : ¬ E3Core Q A := by
  obtain ⟨f, hfA, hfQ⟩ := hsol
  have hfZ : f ∈ SolLocus Q 1 false := by simpa only [solLocus_one, Set.mem_ofPred_eq] using hfQ
  have hfT : f ∈ TransDomain A 1 false := ⟨hfZ.1, by simpa [affine_pull_one] using hfA⟩
  refine fun hE ↦ hE 1 false c l ⟨hl, ⟨f, hfT, hfZ.1⟩, ?_⟩
  intro g _ _
  change Q (pull 1 false g) = 0 ↔ c + ∑ v, l v * g v = 0
  rw [affine_pull_one, hQ]

/-- Every polynomial whose equation is affine fails the repaired BHCC specification.
The zero coefficient case fails unique solvability; every other case fails E3. -/
theorem not_isBHCCPoly_of_affine {P : MvPolynomial (Vertex 4) K}
    (c : K) (l : Vertex 4 → K)
    (hQ : ∀ f, polyFn P f = c + ∑ v, l v * f v) : ¬ IsBHCCPoly P := by
  intro h
  obtain ⟨A, _, _, he3, hsol⟩ := h.exists_solution_mem_domain
  by_cases hl : l = 0
  · simp only [hl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hQ
    obtain ⟨f, hfA, hfQ⟩ := hsol
    have hc : c = 0 := (hQ f).symm.trans hfQ
    obtain ⟨y, _, hy⟩ := (A.solvable (fun _ ↦ false)).2.2 f (hfA _)
    exact zero_ne_one ((hy 0 ((hQ _).trans hc)).trans (hy 1 ((hQ _).trans hc)).symm)
  · exact not_e3Core_of_affine c l hl hQ A hsol he3

/-- No affine sixteen-vertex polynomial satisfies the repaired BHCC specification,
including constant and zero polynomials. -/
theorem not_isBHCCPoly_affinePoly4 (c : K) (l : Vertex 4 → K) :
    ¬ IsBHCCPoly (affinePoly4 c l) :=
  not_isBHCCPoly_of_affine c l (polyFn_affinePoly4 c l)

end IntegrableSystems.BHCC
