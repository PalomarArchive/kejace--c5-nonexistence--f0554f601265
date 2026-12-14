module

public import IntegrableSystems.BHCC.EdgeSectionPencil
public import IntegrableSystems.BHCC.AdmissibleGeneric

/-!
# Original potential lifts from bilinear edge pencils

The lower relation is the image of the retained solution locus under the pencil quotients.
The edge saturation theorem proves the required equivalence, with no extra regularity
assumption on that lower relation.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial BilinearRank

variable {K : Type*} [Field K]

/-- A full-support irreducible equation cannot divide a nonzero polynomial on one edge. -/
theorem not_dvd_edgeEmbed_of_full_support [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : Irreducible P) (hall : ∀ v, v ∈ P.vars) (d : Fin 4) (w : Vertex 3)
    {F : MvPolynomial (Fin 2) K} (hF : F ≠ 0) : ¬ P ∣ edgeEmbed d w F := by
  have hE : edgeEmbed d w F ≠ 0 := by
    intro hz
    have hr := edgeRestrict_edgeEmbed d w (fun _ ↦ 0) F
    rw [hz] at hr
    simp only [edgeRestrict, map_zero] at hr
    exact hF hr.symm
  obtain ⟨w', hw⟩ := exists_ne w
  have h0 : (Fin.insertNth d false w' : Vertex 4) ≠ Fin.insertNth d false w := by
    intro he
    exact hw (by simpa using congrArg (Fin.removeNth d) he)
  have h1 : (Fin.insertNth d false w' : Vertex 4) ≠ Fin.insertNth d true w := by
    intro he
    exact hw (by simpa using congrArg (Fin.removeNth d) he)
  rintro ⟨q, hq⟩
  have hdeg := degreeOf_edgeEmbed_of_ne d w F h0 h1
  rw [hq, degreeOf_mul_eq hP.ne_zero (right_ne_zero_of_mul (hq ▸ hE))] at hdeg
  exact (mem_vars_iff_degreeOf_ne_zero.mp (hall _))
    (Nat.eq_zero_of_add_eq_zero_right hdeg)

/-- The rational potential supplied by a bilinear pencil, with its nonzero generator below. -/
noncomputable def pencilPotential (u v : Fin 4 → K) : RatFun2 K := ⟨bilinearPoly v, bilinearPoly u⟩

/-- The common domain excludes the eight bilinear denominator zero sets. -/
noncomputable def pencilWitness (d : Fin 4) (u : Vertex 3 → Fin 4 → K) :
    MvPolynomial (Vertex 4) K := ∏ w, edgeEmbed d w (bilinearPoly (u w))

/-- The common witness is nonzero exactly when each edge denominator is nonzero. -/
theorem eval_pencilWitness_ne_zero_iff (d : Fin 4) (u : Vertex 3 → Fin 4 → K)
    (f : Vertex 4 → K) :
    eval f (pencilWitness d u) ≠ 0 ↔
      ∀ w, eval (edgePair d w f) (bilinearPoly (u w)) ≠ 0 := by
  simp [pencilWitness, map_prod, eval_edgeEmbed, Finset.prod_ne_zero_iff]

/-- Bilinear edge pencils produce a lift with the original genericity and arbitrary-predicate
contract, using their explicit quotient potentials and common denominator witness. -/
theorem potentialLift_of_edgeSectionPencils [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P) (hall : ∀ v, v ∈ P.vars)
    (d : Fin 4) (b : Bool) (u v : Vertex 3 → Fin 4 → K)
    (hpens : ∀ w, EdgeSectionPencil P d w (u w) (v w)) :
    ∃ R, PotentialLift (polyFn P) d 1 b (fun w ↦ pencilPotential (u w) (v w))
      R (pencilWitness d u) := by
  have hnot : ¬ P ∣ pencilWitness d u := by
    exact hP.prime.not_dvd_finsetProd fun w _ ↦
      not_dvd_edgeEmbed_of_full_support hP hall d w (bilinearPoly_ne_zero (hpens w).1)
  refine ⟨fun y ↦ ∃ g, eval g (pencilWitness d u) ≠ 0 ∧ eval g P = 0 ∧
    (fun w ↦ (pencilPotential (u w) (v w)).eval (edgePair d w g 0) (edgePair d w g 1)) = y,
    ?_, ?_⟩
  · simpa only [solLocus_one, polyFn] using genericIn_zeroLocus_of_not_dvd hP hnot
  · intro f hf
    have hfden := (eval_pencilWitness_ne_zero_iff d u f).mp hf
    have hLP : LocalPoleFree (1 : MobPair K) b f := by
      intro x
      simp [NonPole, component]
    refine ⟨hLP, fun w ↦ hfden w, ?_⟩
    have hact : actSystem (1 : MobPair K) (autonomous (polyFn P)) b f ↔ eval f P = 0 := by
      have hh := Set.ext_iff.mp (solLocus_one (polyFn P) b) f
      simpa only [SolLocus, Set.mem_ofPred_eq, hLP, true_and, polyFn] using hh
    rw [hact]
    constructor
    · intro hz
      exact ⟨f, hf, hz, rfl⟩
    · rintro ⟨g, hg, hgP, hgf⟩
      have hgden := (eval_pencilWitness_ne_zero_iff d u g).mp hg
      apply (zero_iff_of_edgeSectionPencils hpens hgden hfden ?_).mp hgP
      intro w
      apply (div_eq_div_iff (hgden w) (hfden w)).mp
      simpa [pencilPotential, RatFun2.eval, edgePair] using congrFun hgf w

/-- Vanishing section minors in one direction produce an original identity-gauge lift. -/
theorem exists_potentialLift_one_of_sectionMinors [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P)
    (hma : ∀ x, P.degreeOf x ≤ 1) (hall : ∀ x, x ∈ P.vars) (d : Fin 4) (b : Bool)
    (hm : ∀ w, EdgeSectionMinorsZero P d w) :
    ∃ φ R h, PotentialLift (polyFn P) d 1 b φ R h := by
  choose u v hpens using fun w ↦
    exists_edgeSectionPencil_of_minors d w hP.ne_zero (hma _) (hma _) (hm w)
  obtain ⟨R, hR⟩ := potentialLift_of_edgeSectionPencils hP hall d b u v hpens
  exact ⟨_, R, _, hR⟩

/-- Exact finite section-minor criterion for the original lift in the identity gauge.
The arbitrary rational potentials, generic witness, and arbitrary lower relation are eliminated. -/
theorem exists_potentialLift_one_iff_sectionMinors [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P)
    (hma : ∀ x, P.degreeOf x ≤ 1) (hall : ∀ x, x ∈ P.vars) (d : Fin 4) (b : Bool) :
    (∃ φ R h, PotentialLift (polyFn P) d 1 b φ R h) ↔
      ∀ w, EdgeSectionMinorsZero P d w := by
  constructor
  · rintro ⟨φ, R, h, hL⟩ w f
    exact hL.edge_section_minors_eq_zero hP w (hall _) (hma _) (hma _) f
  · exact exists_potentialLift_one_of_sectionMinors hP hma hall d b

end IntegrableSystems.BHCC
