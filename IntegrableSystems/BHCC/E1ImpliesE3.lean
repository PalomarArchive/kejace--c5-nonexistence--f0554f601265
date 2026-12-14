module

public import IntegrableSystems.BHCC.CoefficientNormalForm
public import IntegrableSystems.BHCC.PotentialMobiusLift

/-!
# E1 implies the original E3-core for irreducible polynomial equations

A linear presentation on the original transported admissible domain yields an
identity-gauge rational edge-potential lift. Irreducibility and full support keep
the admissibility and Möbius-pole guards generic in the original solution locus.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial

variable {K : Type*} [Field K]

/-- A full-support equation in at least two variables cannot divide a nonzero unary affine factor. -/
theorem not_dvd_unary_affine_of_fullSupport {σ : Type*} [Nontrivial σ]
    {P : MvPolynomial σ K} (hP : P ≠ 0) (hall : ∀ i, i ∈ P.vars)
    (v : σ) (a b : K) (hL : C a * X v + C b ≠ (0 : MvPolynomial σ K)) :
    ¬ P ∣ C a * X v + C b := by
  classical
  obtain ⟨w, hw⟩ := exists_ne v
  have hd : (C a * X v + C b : MvPolynomial σ K).degreeOf w = 0 := by
    apply Nat.le_zero.mp
    apply (degreeOf_add_le w _ _).trans
    apply max_le
    · exact (degreeOf_C_mul_le (X v) w a).trans_eq (degreeOf_X_of_ne hw)
    · simp
  rintro ⟨R, hR⟩
  have hn : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hL)
  rw [hR, degreeOf_mul_eq hP hn] at hd
  exact (mem_vars_iff_degreeOf_ne_zero.mp (hall w)) (Nat.eq_zero_of_add_eq_zero_right hd)

/-- An irreducible full-support equation cannot be contained in any Möbius pole divisor. -/
theorem not_dvd_polePoly_of_fullSupport {P : MvPolynomial (Vertex 4) K}
    (hP : Irreducible P) (hall : ∀ v, v ∈ P.vars) (γ : MobPair K) (b : Bool) :
    ¬ P ∣ polePoly γ b := by
  classical
  exact hP.prime.not_dvd_finsetProd fun v _ ↦
    not_dvd_unary_affine_of_fullSupport hP.ne_zero hall v _ _
      (mob_denominator_ne_zero (component γ (vertexParity b v))⁻¹ v)

/-- A linearization on an original transported admissible domain gives a rational edge lift
on an explicit principal open generic in the original hypersurface. -/
theorem potentialLift_one_of_linearOn_admissible [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P)
    (A : AdmissibleData (polyFn P)) {γ : MobPair K} {b : Bool} {c : K}
    {ℓ : Vertex 4 → K} (hlin : LinearOn (polyFn P) γ b c ℓ (TransDomain A γ b))
    (d : Fin 4) :
    ∃ (φ : Vertex 3 → RatFun2 K) (H : MvPolynomial (Vertex 4) K),
      PotentialLift (polyFn P) d 1 b φ (fun y ↦ c + ∑ w, y w = 0) H := by
  classical
  let g : Vertex 4 → GL (Fin 2) K := fun v ↦ component γ (vertexParity b v)
  let ψ : Vertex 3 → RatFun2 K := fun w ↦
    ⟨C (ℓ (Fin.insertNth d false w)) * X 0 + C (ℓ (Fin.insertNth d true w)) * X 1, 1⟩
  let φ := fun w ↦ (ψ w).compMobius (edgePair d w g)
  let H := (∏ v, A.witness v) * polePoly γ⁻¹ b
  have hnot : ¬ P ∣ H := hP.prime.not_dvd_mul
    (hP.prime.not_dvd_finsetProd fun v _ ↦ (A.solvable v).not_dvd_witness)
    (not_dvd_polePoly_of_fullSupport hP
      (fun v ↦ mem_vars_of_uniquelySolvableAt (A.solvable v)) γ⁻¹ b)
  refine ⟨φ, H, ?_, ?_⟩
  · simpa only [solLocus_one, polyFn] using genericIn_zeroLocus_of_not_dvd hP hnot
  · intro f hf
    have hAf : f ∈ A.Domain ∧ LocalPoleFree γ⁻¹ b f := by
      simpa only [H, map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff,
        Finset.mem_univ, forall_const, ← eval_polePoly_ne_zero_iff,
        AdmissibleData.Domain, Set.mem_ofPred_eq] using hf
    let y := pull γ⁻¹ b f
    have hpf : LocalPoleFree γ b y := by
      simpa only [inv_inv] using localPoleFree_inv_pull hAf.2
    have hundo : pull γ b y = f := by
      simpa only [inv_inv] using pull_inv_pull hAf.2
    have hlinear : eval f P = 0 ↔ c + ∑ v, ℓ v * y v = 0 := by
      have h := hlin.2.2 y ⟨hpf, by rw [hundo]; exact hAf.1⟩ hpf
      change eval (pull γ b y) P = 0 ↔ _ at h
      rwa [hundo] at h
    have hnp : ∀ v, NonPole (g v) (f v) := (localPoleFree_inv_iff γ b f).mp hAf.2
    have hedge (w : Vertex 3) (j : Fin 2) :
        NonPole (edgePair d w g j) (edgePair d w f j) := by
      fin_cases j <;> exact hnp _
    have heval (w : Vertex 3) :
        (φ w).eval (f (Fin.insertNth d false w)) (f (Fin.insertNth d true w)) =
          ℓ (Fin.insertNth d false w) * y (Fin.insertNth d false w) +
            ℓ (Fin.insertNth d true w) * y (Fin.insertNth d true w) := by
      change eval (edgePair d w f) (φ w).num / eval (edgePair d w f) (φ w).den = _
      rw [(ψ w).compMobius_eval (edgePair d w g) (edgePair d w f) (hedge w) (by simp [ψ])]
      simp [ψ, edgePair, y, pull_inv_apply, g]
    refine ⟨?_, ?_, ?_⟩
    · intro v
      simp [NonPole, component]
    · intro w
      change eval (edgePair d w f) (φ w).den ≠ 0
      exact ((ψ w).compMobius_den_ne_zero_iff (edgePair d w g)
        (edgePair d w f) (hedge w)).mpr (by simp [ψ])
    · have hpull : pull (1 : MobPair K) b f = f := by
        funext v
        simp [pull, component, mob]
      change eval (pull (1 : MobPair K) b f) P = 0 ↔ _
      rw [hpull]
      simpa only [heval, sum_vertex_insertNth d] using hlinear

/-- For an irreducible polynomial over an algebraically closed field, E1-edge already
implies the original E3-core for every original admissible-data witness. -/
theorem e3Core_of_e1Edge_of_irreducible [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P)
    (A : AdmissibleData (polyFn P)) (hE : E1Edge (polyFn P)) : E3Core (polyFn P) A := by
  intro γ b c ℓ hlin
  obtain ⟨φ, H, hφ⟩ := potentialLift_one_of_linearOn_admissible hP A hlin 0
  exact hE 0 1 b φ _ H hφ

/-- Canonical E3 is automatic from E1 on the full-support irreducible multiaffine locus. -/
theorem canonicalE3_of_e1Edge [IsAlgClosed K] {P : MvPolynomial (Vertex 4) K}
    (hP : Irreducible P) (hma : ∀ v, P.degreeOf v ≤ 1) (hall : ∀ v, v ∈ P.vars)
    (hE : E1Edge (polyFn P)) : CanonicalE3 P :=
  (canonicalE3_iff hma hall).mpr
    (e3Core_of_e1Edge_of_irreducible hP (admissibleData_of_multiaffine hma hall) hE)

/-- The original BHCC predicate needs no independent E3 search after its other canonical clauses. -/
theorem isBHCCPoly_iff_without_e3 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} :
    IsBHCCPoly P ↔ ∃ _hma : ∀ v, P.degreeOf v ≤ 1, ∃ _hall : ∀ v, v ∈ P.vars,
      Irreducible P ∧ Consistent5 (polyFn P) ∧ E1Edge (polyFn P) := by
  rw [isBHCCPoly_iff_canonical]
  constructor
  · rintro ⟨hma, hall, hi, hc, he, _⟩
    exact ⟨hma, hall, hi, hc, he⟩
  · rintro ⟨hma, hall, hi, hc, he⟩
    exact ⟨hma, hall, hi, hc, he,
      e3Core_of_e1Edge_of_irreducible hi (admissibleData_of_multiaffine hma hall) he⟩

end IntegrableSystems.BHCC
