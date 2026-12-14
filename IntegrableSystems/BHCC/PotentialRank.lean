module

public import IntegrableSystems.BHCC.PotentialNonconstant
public import IntegrableSystems.BHCC.BilinearRank

/-!
# Finite section minors forced by original rational edge potentials

The identity-gauge implication uses the original lift predicate, including its arbitrary lower
relation. No degree bound is imposed on the rational potentials or principal-open witness.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial PolynomialTangency BilinearRank

variable {K : Type*} [Field K]

/-- An edge-bilinear polynomial restricts to the bilinear polynomial of its four coefficients. -/
theorem edgeRestrict_eq_bilinearPoly [Infinite K] (d : Fin 4) (w : Vertex 3)
    (P : MvPolynomial (Vertex 4) K)
    (h0 : P.degreeOf (Fin.insertNth d false w) ≤ 1)
    (h1 : P.degreeOf (Fin.insertNth d true w) ≤ 1) (f : Vertex 4 → K) :
    edgeRestrict d w f P = bilinearPoly (edgeCoeffs d w P f) := by
  exact MvPolynomial.funext fun p ↦ by
    simpa only [eval_edgeRestrict, eval_bilinearPoly] using
      (edgeBilinear_eval d w P h0 h1).1 f p

/-- Restricting an embedded edge polynomial recovers that polynomial. -/
theorem edgeRestrict_edgeEmbed [Infinite K] (d : Fin 4) (w : Vertex 3)
    (f : Vertex 4 → K) (F : MvPolynomial (Fin 2) K) :
    edgeRestrict d w f (edgeEmbed d w F) = F := by
  exact MvPolynomial.funext fun p ↦ by
    simp only [eval_edgeRestrict, eval_edgeEmbed, edgePair_replaceEdge]

/-- An edge-supported polynomial has the same restriction in every outside context. -/
theorem edgeRestrict_eq_of_supported (d : Fin 4) (w : Vertex 3)
    (H : MvPolynomial (Vertex 4) K)
    (hH : ∀ v, v ≠ Fin.insertNth d false w → v ≠ Fin.insertNth d true w → v ∉ H.vars)
    (f g : Vertex 4 → K) : edgeRestrict d w f H = edgeRestrict d w g H := by
  refine eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
  by_cases h1 : v = Fin.insertNth d true w <;>
    by_cases h0 : v = Fin.insertNth d false w <;> simp_all

/-- The global tangent equation restricts to the same tangent field on each edge section. -/
theorem edgeRestrict_edgeTangencyPolynomial [Infinite K] (d : Fin 4) (w : Vertex 3)
    (f : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) (φ : RatFun2 K) :
    edgeRestrict d w f (edgeTangencyPolynomial P d w φ) =
      differentialNumerator φ.num φ.den 0 * pderiv 1 (edgeRestrict d w f P) -
        differentialNumerator φ.num φ.den 1 * pderiv 0 (edgeRestrict d w f P) := by
  refine MvPolynomial.funext fun p ↦ ?_
  rw [show pderiv (1 : Fin 2) (edgeRestrict d w f P) =
      edgeRestrict d w f (pderiv (Fin.insertNth d true w) P) from
        pderiv_edgeRestrict d w f P true,
    show pderiv (0 : Fin 2) (edgeRestrict d w f P) =
      edgeRestrict d w f (pderiv (Fin.insertNth d false w) P) from
        pderiv_edgeRestrict d w f P false]
  simp only [edgeTangencyPolynomial, eval_edgeRestrict, map_sub, map_mul,
    eval_edgeEmbed, edgePair_replaceEdge]

/-- Every triple of edge sections of an irreducible edge-bilinear equation admitting an
original identity-gauge lift has all four maximal coefficient minors zero. -/
theorem PotentialLift.edge_section_minors_eq_zero [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hirr : Irreducible P) {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) (w : Vertex 3)
    (hv : Fin.insertNth d false w ∈ P.vars)
    (h0 : P.degreeOf (Fin.insertNth d false w) ≤ 1)
    (h1 : P.degreeOf (Fin.insertNth d true w) ≤ 1) (f : Fin 3 → Vertex 4 → K) :
    let c := fun i ↦ edgeCoeffs d w P (f i)
    coefficientMinor c 1 2 3 = 0 ∧ coefficientMinor c 0 1 3 = 0 ∧
      coefficientMinor c 0 2 3 = 0 ∧ coefficientMinor c 0 1 2 = 0 := by
  obtain ⟨H, hH, hsupp⟩ := hL.exists_edge_cofactor hirr w
  obtain ⟨i, hi⟩ := hL.exists_differentialNumerator_ne_zero hirr w hv
  have hne : differentialNumerator (φ w).num (φ w).den 0 ≠ 0 ∨
      differentialNumerator (φ w).num (φ w).den 1 ≠ 0 := by
    fin_cases i <;> simp_all
  refine coefficientMinors_eq_zero_of_tangent _
    (differentialNumerator (φ w).num (φ w).den 0)
    (differentialNumerator (φ w).num (φ w).den 1) (edgeRestrict d w 0 H) hne ?_
  intro j
  rw [← edgeRestrict_eq_bilinearPoly d w P h0 h1 (f j),
    ← edgeRestrict_edgeTangencyPolynomial, hH,
    ← edgeRestrict_eq_of_supported d w H hsupp (f j) 0]
  exact map_mul (aeval _) P H

end IntegrableSystems.BHCC
