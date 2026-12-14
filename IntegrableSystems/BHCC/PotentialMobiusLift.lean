module

public import IntegrableSystems.BHCC.MobiusPolynomialPair
public import IntegrableSystems.BHCC.PotentialPencilLift

/-!
# Transport of original potential lifts to the identity gauge

Transport composes the arbitrary rational potentials with the forward Möbius maps.
An actual retained solution certifies that the cleared witness remains generic on
an irreducible equation's original hypersurface.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial

variable {K : Type*} [Field K]

/-- Taking the inverse of a parity pair inverts its selected component. -/
theorem component_inv (γ : MobPair K) (b : Bool) :
    component γ⁻¹ b = (component γ b)⁻¹ := by cases b <;> rfl

/-- The inverse pullback is the coordinatewise forward Möbius map. -/
theorem pull_inv_apply (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) (v : Vertex 4) :
    pull γ⁻¹ b f v = mob (component γ (vertexParity b v)) (f v) := by
  simp only [pull, component_inv, inv_inv]

/-- The inverse-gauge pole condition is precisely the forward input chart. -/
theorem localPoleFree_inv_iff (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) :
    LocalPoleFree γ⁻¹ b f ↔ ∀ v, NonPole (component γ (vertexParity b v)) (f v) := by
  simp only [LocalPoleFree, component_inv, inv_inv]

/-- Pullback of a pole-free point lies in the forward input chart. -/
theorem localPoleFree_inv_pull {γ : MobPair K} {b : Bool} {f : Vertex 4 → K}
    (hf : LocalPoleFree γ b f) : LocalPoleFree γ⁻¹ b (pull γ b f) := by
  rw [localPoleFree_inv_iff]
  exact fun v ↦ nonPole_mob_inv (hf v)

/-- Forward transport undoes pullback on the original pole-free chart. -/
theorem pull_inv_pull {γ : MobPair K} {b : Bool} {f : Vertex 4 → K}
    (hf : LocalPoleFree γ b f) : pull γ⁻¹ b (pull γ b f) = f := by
  funext v
  rw [pull_inv_apply]
  exact mob_mob_inv (hf v)

/-- The two edge values transform by their corresponding forward Möbius components. -/
theorem edgePair_pull_inv (γ : MobPair K) (b : Bool) (d : Fin 4) (w : Vertex 3)
    (f : Vertex 4 → K) :
    edgePair d w (pull γ⁻¹ b f) = fun j ↦
      mob (edgePair d w (fun v ↦ component γ (vertexParity b v)) j) (edgePair d w f j) := by
  funext j
  fin_cases j <;> simp [edgePair, pull_inv_apply]

/-- An original lift in any allowed gauge transports to an original identity-gauge lift.
No multiaffinity or degree bound on the equation, witness, or potentials is assumed. -/
theorem PotentialLift.exists_identity [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P)
    {d : Fin 4} {γ : MobPair K} {b : Bool} {φ : Vertex 3 → RatFun2 K}
    {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d γ b φ R h) :
    ∃ ψ H, PotentialLift (polyFn P) d 1 b ψ R H := by
  let G : Vertex 4 → GL (Fin 2) K := fun v ↦ component γ (vertexParity b v)
  let pair := mobiusPolynomialPair G h
  let H := pair.1 * polePoly γ⁻¹ b
  let ψ := fun w ↦ (φ w).compMobius (edgePair d w G)
  have hspec (f : Vertex 4 → K) (hf : LocalPoleFree γ⁻¹ b f) :
      eval f pair.2 ≠ 0 ∧ eval f pair.1 = eval f pair.2 * eval (pull γ⁻¹ b f) h := by
    have hs := mobiusPolynomialPair_spec G h f ((localPoleFree_inv_iff γ b f).mp hf)
    have he : (fun v ↦ mob (G v) (f v)) = pull γ⁻¹ b f := by
      funext v
      exact (pull_inv_apply γ b f v).symm
    rw [he] at hs
    exact hs
  have hdomain {f : Vertex 4 → K} (hf : eval f H ≠ 0) :
      LocalPoleFree γ⁻¹ b f ∧ eval (pull γ⁻¹ b f) h ≠ 0 := by
    have hm : eval f pair.1 ≠ 0 ∧ eval f (polePoly γ⁻¹ b) ≠ 0 := by
      simpa only [H, map_mul, mul_ne_zero_iff] using hf
    have hpf := (eval_polePoly_ne_zero_iff γ⁻¹ b f).mp hm.2
    have hn := hm.1
    rw [(hspec f hpf).2] at hn
    exact ⟨hpf, right_ne_zero_of_mul hn⟩
  obtain ⟨z, hzZ, hzh⟩ := hL.1.nonempty
  change LocalPoleFree γ b z ∧ eval (pull γ b z) P = 0 at hzZ
  have hzpf := localPoleFree_inv_pull hzZ.1
  have hzH : eval (pull γ b z) H ≠ 0 := by
    change eval (pull γ b z) (pair.1 * polePoly γ⁻¹ b) ≠ 0
    rw [map_mul, (hspec _ hzpf).2, pull_inv_pull hzZ.1]
    exact mul_ne_zero (mul_ne_zero (hspec _ hzpf).1 hzh)
      ((eval_polePoly_ne_zero_iff γ⁻¹ b _).mpr hzpf)
  have hnot : ¬ P ∣ H := by
    rintro ⟨q, hq⟩
    apply hzH
    rw [hq, map_mul, hzZ.2, zero_mul]
  refine ⟨ψ, H, ?_, ?_⟩
  · simpa only [solLocus_one, polyFn] using genericIn_zeroLocus_of_not_dvd hP hnot
  · intro f hf
    obtain ⟨hpf, hfh⟩ := hdomain hf
    have hOld := hL.2 (pull γ⁻¹ b f) hfh
    have hnp := (localPoleFree_inv_iff γ b f).mp hpf
    have hedge (w : Vertex 3) (j : Fin 2) :
        NonPole (edgePair d w G j) (edgePair d w f j) := by
      fin_cases j <;> exact hnp _
    have hpair (w : Vertex 3) : edgePair d w (pull γ⁻¹ b f) =
        fun j ↦ mob (edgePair d w G j) (edgePair d w f j) := edgePair_pull_inv γ b d w f
    have hden (w : Vertex 3) :
        eval (fun j ↦ mob (edgePair d w G j) (edgePair d w f j)) (φ w).den ≠ 0 := by
      rw [← hpair w]
      exact hOld.2.1 w
    have heval (w : Vertex 3) :
        (ψ w).eval (f (Fin.insertNth d false w)) (f (Fin.insertNth d true w)) =
          (φ w).eval (pull γ⁻¹ b f (Fin.insertNth d false w))
            (pull γ⁻¹ b f (Fin.insertNth d true w)) := by
      change eval (edgePair d w f) (ψ w).num / eval (edgePair d w f) (ψ w).den =
        eval (edgePair d w (pull γ⁻¹ b f)) (φ w).num /
          eval (edgePair d w (pull γ⁻¹ b f)) (φ w).den
      rw [hpair w]
      exact (φ w).compMobius_eval (edgePair d w G) (edgePair d w f) (hedge w) (hden w)
    have hLP : LocalPoleFree (1 : MobPair K) b f := by
      intro x
      simp [NonPole, component]
    refine ⟨hLP, fun w ↦ ?_, ?_⟩
    · exact ((φ w).compMobius_den_ne_zero_iff (edgePair d w G)
        (edgePair d w f) (hedge w)).mpr (hden w)
    · have hact : actSystem (1 : MobPair K) (autonomous (polyFn P)) b f ↔ eval f P = 0 := by
        have hh := Set.ext_iff.mp (solLocus_one (polyFn P) b) f
        simpa only [SolLocus, Set.mem_ofPred_eq, hLP, true_and, polyFn] using hh
      have hundo : pull γ b (pull γ⁻¹ b f) = f := by
        simpa only [inv_inv] using pull_inv_pull hpf
      have hR := hOld.2.2
      change eval (pull γ b (pull γ⁻¹ b f)) P = 0 ↔ _ at hR
      rw [hundo] at hR
      rw [hact]
      simpa only [heval] using hR

/-- Every original gauge lift forces the same finite section minors on the original equation. -/
theorem PotentialLift.sectionMinorsZero [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P)
    {d : Fin 4} {γ : MobPair K} {b : Bool} {φ : Vertex 3 → RatFun2 K}
    {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d γ b φ R h) (w : Vertex 3)
    (hv : Fin.insertNth d false w ∈ P.vars)
    (h0 : P.degreeOf (Fin.insertNth d false w) ≤ 1)
    (h1 : P.degreeOf (Fin.insertNth d true w) ≤ 1) : EdgeSectionMinorsZero P d w := by
  obtain ⟨ψ, H, hI⟩ := hL.exists_identity hP
  exact fun f ↦ hI.edge_section_minors_eq_zero hP w hv h0 h1 f

/-- The original E1-edge predicate, including every allowed gauge, has a finite section test. -/
theorem e1Edge_iff_sectionMinors [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hP : Irreducible P)
    (hma : ∀ v, P.degreeOf v ≤ 1) (hall : ∀ v, v ∈ P.vars) :
    E1Edge (polyFn P) ↔ ∀ d, ∃ w, ¬ EdgeSectionMinorsZero P d w := by
  constructor
  · intro hE d
    by_contra! hm
    obtain ⟨φ, R, h, hL⟩ := exists_potentialLift_one_of_sectionMinors hP hma hall d false hm
    exact hE d 1 false φ R h hL
  · intro hm d γ b φ R h hL
    obtain ⟨w, hw⟩ := hm d
    exact hw (hL.sectionMinorsZero hP w (hall _) (hma _) (hma _))

end IntegrableSystems.BHCC
