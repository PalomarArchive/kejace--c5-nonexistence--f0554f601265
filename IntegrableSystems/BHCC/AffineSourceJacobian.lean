module

public import IntegrableSystems.BHCC.AffineSourceDefects
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tangent completion and the actual five-cube Jacobian

On a regular source background, formal completion gives every prescribed initial
variation a tangent extension. Coefficient preservation proves uniqueness. Thus
Jacobian constraints are consequences of source consistency, not extra rank premises.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.AffineSource

open MvPolynomial PowerSeries Matrix

variable {R K : Type*} [CommRing R] [Field K]
variable (d n : MvPolynomial Input R) (f : R →+* K)

/-- The actual 10-by-32 source Jacobian at a stated full background. -/
def jacobian (b : Cube.Vertex 5 → K) : Matrix (Fin 5 × Bool) (Cube.Vertex 5) K :=
  fun j v ↦ eval b (pderiv v (facePolynomial d n f j))

/-- A full first-order perturbation of a five-cube background. -/
def firstJet (b w : Cube.Vertex 5 → K) (v : Cube.Vertex 5) : PowerSeries K :=
  PowerSeries.C (b v) + PowerSeries.X * PowerSeries.C (w v)

/-- The perturbation retains exactly the stated constant background. -/
@[simp] theorem constant_firstJet (b w : Cube.Vertex 5 → K) :
    PowerSeries.constantCoeff ∘ firstJet b w = b := by
  funext v
  simp [firstJet]

/-- The perturbation has precisely the stated first coefficient. -/
@[simp] theorem coeff_one_firstJet (b w : Cube.Vertex 5 → K) (v : Cube.Vertex 5) :
    coeff 1 (firstJet b w v) = w v := by
  simp [firstJet, coeff_mul_C]

/-- The constant face residual is the original scalar residual at the constant data. -/
theorem constant_equation (a : Cube.Vertex 4 → PowerSeries K) :
    constantCoeff (equation d n (PowerSeries.C.comp f) a) =
      equation d n f (PowerSeries.constantCoeff ∘ a) := by
  simpa only [← RingHom.comp_assoc, PowerSeries.constantCoeff_comp_C, RingHom.id_comp]
    using map_equation d n (PowerSeries.C.comp f) PowerSeries.constantCoeff a

/-- The first face coefficient is the actual Jacobian applied to the first input coefficients. -/
theorem coeff_one_face (x : Cube.Vertex 5 → PowerSeries K) (j : Fin 5 × Bool) :
    coeff 1 (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth j.1 j.2 v))) =
      (jacobian d n f (PowerSeries.constantCoeff ∘ x) *ᵥ (coeff 1 ∘ x)) j := by
  simpa only [eval_facePolynomial, jacobian, Matrix.mulVec, dotProduct,
    Function.comp_def] using FormalCoefficientComparison.coeff_one_eval
      (facePolynomial d n f j) x

/-- A perturbation solving the linearized equations solves each face through order one. -/
theorem firstJet_faces_below_two (b w : Cube.Vertex 5 → K) (j : Fin 5 × Bool)
    (hb : equation d n f (fun v ↦ b (Fin.insertNth j.1 j.2 v)) = 0)
    (hw : (jacobian d n f b *ᵥ w) j = 0) :
    ∀ k, k < 2 → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ firstJet b w (Fin.insertNth j.1 j.2 v))) = 0 := by
  intro k hk
  interval_cases k
  · simpa [coeff_zero_eq_constantCoeff, constant_equation, Function.comp_def,
      firstJet] using hb
  · rw [coeff_one_face]
    simpa [Function.comp_def, firstJet, coeff_mul_C] using hw

/-- On a regular scalar solution of the six solving faces, first-order source completion
preserves the entire tangent vector whenever it satisfies the ten Jacobian equations. -/
theorem tangent_prefix (b w : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun v : Cube.InitialVertex 4 ↦ b v.val))
    (hl : ∀ i, equation d n f (fun v ↦ b (Fin.insertNth i false v)) = 0)
    (hu : equation d n f (fun v ↦ b (Fin.insertNth 0 true v)) = 0)
    (hw : jacobian d n f b *ᵥ w = 0) :
    ∀ v, w v = coeff 1 (completed d n f
      (fun i : Cube.InitialVertex 4 ↦ firstJet b w i.val) v) := by
  have hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ constantCoeff (firstJet b w v.val)) := by
    simpa [firstJet] using hr
  have h := completed_prefix d n f 2 (firstJet b w) hx
    (fun i ↦ firstJet_faces_below_two d n f b w (i, false) (hl i) (congrFun hw (i, false)))
    (firstJet_faces_below_two d n f b w (0, true) hu (congrFun hw (0, true)))
  intro v
  simpa only [coeff_one_firstJet] using h v 1 (by decide)

/-- Every initial variation has a tangent completion, derived from actual source consistency. -/
theorem tangent_exists (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (b : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun v : Cube.InitialVertex 4 ↦ b v.val))
    (hl : ∀ i, equation d n f (fun v ↦ b (Fin.insertNth i false v)) = 0)
    (hu : equation d n f (fun v ↦ b (Fin.insertNth 0 true v)) = 0)
    (a : Cube.InitialVertex 4 → K) :
    ∃ w : Cube.Vertex 5 → K,
      (∀ v : Cube.InitialVertex 4, w v.val = a v) ∧ jacobian d n f b *ᵥ w = 0 := by
  let u : Cube.Vertex 5 → K := fun v ↦ if h : Cube.weight v < 4 then a ⟨v, h⟩ else 0
  let x := firstJet b u
  let y := completed d n f (fun v : Cube.InitialVertex 4 ↦ x v.val)
  have hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ constantCoeff (x v.val)) := by
    simpa [x, firstJet] using hr
  have hz (j : Fin 5 × Bool)
      (hb : equation d n f (fun v ↦ b (Fin.insertNth j.1 j.2 v)) = 0)
      (k : ℕ) (hk : k < 1) : coeff k (equation d n (PowerSeries.C.comp f)
        (fun v ↦ x (Fin.insertNth j.1 j.2 v))) = 0 := by
    have hk' : k = 0 := by omega
    subst k
    simpa [coeff_zero_eq_constantCoeff, constant_equation, Function.comp_def, x, firstJet]
      using hb
  have h0 := completed_prefix d n f 1 x hx
    (fun i ↦ hz (i, false) (hl i)) (hz (0, true) hu)
  have hyb : PowerSeries.constantCoeff ∘ y = b := by
    funext v
    simpa [x, y, firstJet, coeff_zero_eq_constantCoeff] using (h0 v 0 (by decide)).symm
  have hF (j : Fin 5 × Bool) :
      equation d n (PowerSeries.C.comp f) (fun v ↦ y (Fin.insertNth j.1 j.2 v)) = 0 :=
    completion d n f hc _ hx j.1 j.2
  refine ⟨coeff 1 ∘ y, ?_, ?_⟩
  swap
  · funext j
    have he := coeff_one_face d n f y j
    rw [hyb] at he
    exact he.symm.trans ((congrArg (coeff 1) (hF j)).trans (map_zero _))
  · intro v
    simp [y, completed_initial, x, u, v.property]

/-- The six regular solving equations force uniqueness of every tangent completion.
No source-consistency assumption is required for this at-most-one assertion. -/
theorem tangent_unique (b u v : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun i : Cube.InitialVertex 4 ↦ b i.val))
    (hl : ∀ i, equation d n f (fun j ↦ b (Fin.insertNth i false j)) = 0)
    (hu : equation d n f (fun j ↦ b (Fin.insertNth 0 true j)) = 0)
    (hi : ∀ i : Cube.InitialVertex 4, u i.val = v i.val)
    (hU : jacobian d n f b *ᵥ u = 0) (hV : jacobian d n f b *ᵥ v = 0) : u = v := by
  have he : (fun i : Cube.InitialVertex 4 ↦ firstJet b u i.val) =
      (fun i : Cube.InitialVertex 4 ↦ firstJet b v i.val) :=
    funext fun i ↦ by simp only [firstJet, hi i]
  exact funext fun i ↦ (tangent_prefix d n f b u hr hl hu hU i).trans
    ((congrArg (fun a ↦ coeff 1 (completed d n f a i)) he).trans
      (tangent_prefix d n f b v hr hl hu hV i).symm)

/-- Every initial variation has exactly one extension satisfying all ten original
linearized face equations on the full source chart. -/
theorem tangent_completion (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (b : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun i : Cube.InitialVertex 4 ↦ b i.val))
    (hl : ∀ i, equation d n f (fun j ↦ b (Fin.insertNth i false j)) = 0)
    (hu : equation d n f (fun j ↦ b (Fin.insertNth 0 true j)) = 0)
    (a : Cube.InitialVertex 4 → K) :
    ∃! w : Cube.Vertex 5 → K,
      (∀ i : Cube.InitialVertex 4, w i.val = a i) ∧ jacobian d n f b *ᵥ w = 0 := by
  obtain ⟨w, hi, hw⟩ := tangent_exists d n f hc b hr hl hu a
  exact ⟨w, ⟨hi, hw⟩, fun v hv ↦ tangent_unique d n f b v w hr hl hu
    (fun i ↦ (hv.1 i).trans (hi i).symm) hv.2 hw⟩

/-- Restrict an actual tangent vector to the 26 prescribed sites. -/
def initialRestriction (b : Cube.Vertex 5 → K) :
    (LinearMap.ker (jacobian d n f b).mulVecLin) →ₗ[K] (Cube.InitialVertex 4 → K) where
  toFun w i := w.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tangent restriction map is an isomorphism, derived from source consistency. -/
theorem initialRestriction_bijective
    (hc : ForwardConsistent d n (FractionRing (PowerSeries K))) (b : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun i : Cube.InitialVertex 4 ↦ b i.val))
    (hl : ∀ i, equation d n f (fun j ↦ b (Fin.insertNth i false j)) = 0)
    (hu : equation d n f (fun j ↦ b (Fin.insertNth 0 true j)) = 0) :
    Function.Bijective (initialRestriction d n f b) := by
  constructor
  · intro u v he
    apply Subtype.ext
    exact tangent_unique d n f b u.val v.val hr hl hu (fun i ↦ congrFun he i)
      u.property v.property
  · intro a
    obtain ⟨w, hi, hw⟩ := tangent_exists d n f hc b hr hl hu a
    exact ⟨⟨w, hw⟩, funext hi⟩

/-- The actual five-cube initial layer has 26 vertices. -/
theorem card_initial : Fintype.card (Cube.InitialVertex 4) = 26 := by decide

/-- The actual five-cube has 32 vertices. -/
theorem card_vertices : Fintype.card (Cube.Vertex 5) = 32 := by decide

/-- The ten coordinate four-faces of the five-cube. -/
theorem card_faces : Fintype.card (Fin 5 × Bool) = 10 := by decide

/-- The tangent space has exactly the 26 initial degrees of freedom. -/
theorem tangent_finrank (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (b : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun i : Cube.InitialVertex 4 ↦ b i.val))
    (hl : ∀ i, equation d n f (fun j ↦ b (Fin.insertNth i false j)) = 0)
    (hu : equation d n f (fun j ↦ b (Fin.insertNth 0 true j)) = 0) :
    Module.finrank K (LinearMap.ker (jacobian d n f b).mulVecLin) = 26 := by
  have he := (LinearEquiv.ofBijective (initialRestriction d n f b)
    (initialRestriction_bijective d n f hc b hr hl hu)).finrank_eq
  simpa only [Module.finrank_pi, card_initial] using he

/-- The actual source Jacobian has rank exactly six, forced by discrete consistency. -/
theorem jacobian_rank (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (b : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun i : Cube.InitialVertex 4 ↦ b i.val))
    (hl : ∀ i, equation d n f (fun j ↦ b (Fin.insertNth i false j)) = 0)
    (hu : equation d n f (fun j ↦ b (Fin.insertNth 0 true j)) = 0) :
    (jacobian d n f b).rank = 6 := by
  have he := (jacobian d n f b).mulVecLin.finrank_range_add_finrank_ker
  change (jacobian d n f b).rank +
    Module.finrank K (LinearMap.ker (jacobian d n f b).mulVecLin) = _ at he
  rw [tangent_finrank d n f hc b hr hl hu, Module.finrank_pi, card_vertices] at he
  omega

/-- Exactly four independent source Jacobian row relations exist at every regular background.
This is a source statement before degeneration, not a rank assertion for a continuum symbol. -/
theorem relation_finrank (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (b : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun i : Cube.InitialVertex 4 ↦ b i.val))
    (hl : ∀ i, equation d n f (fun j ↦ b (Fin.insertNth i false j)) = 0)
    (hu : equation d n f (fun j ↦ b (Fin.insertNth 0 true j)) = 0) :
    Module.finrank K (LinearMap.ker (jacobian d n f b)ᵀ.mulVecLin) = 4 := by
  have he := (jacobian d n f b)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  change (jacobian d n f b)ᵀ.rank +
    Module.finrank K (LinearMap.ker (jacobian d n f b)ᵀ.mulVecLin) = _ at he
  rw [Matrix.rank_transpose, jacobian_rank d n f hc b hr hl hu,
    Module.finrank_pi, card_faces] at he
  omega

/-- The transpose kernel is precisely the weighted-Jacobian condition used by source samples. -/
theorem relation_iff (b : Cube.Vertex 5 → K) (w : Fin 5 × Bool → K) :
    w ∈ LinearMap.ker (jacobian d n f b)ᵀ.mulVecLin ↔
      ∀ v, ∑ j, w j * eval b (pderiv v (facePolynomial d n f j)) = 0 := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacobian, mul_comm]

/-- A basis of all four source row relations, obtained from the proved dimension.
The basis is an existence construction; no coefficient formula or limit is asserted. -/
def relationBasis (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (b : Cube.Vertex 5 → K)
    (hr : ForwardRegular4 (equation d n f) (fun i : Cube.InitialVertex 4 ↦ b i.val))
    (hl : ∀ i, equation d n f (fun j ↦ b (Fin.insertNth i false j)) = 0)
    (hu : equation d n f (fun j ↦ b (Fin.insertNth 0 true j)) = 0) :
    Module.Basis (Fin 4) K (LinearMap.ker (jacobian d n f b)ᵀ.mulVecLin) :=
  Module.finBasisOfFinrankEq K _ (relation_finrank d n f hc b hr hl hu)

/-- Every regular approximate five-cube carries four independent next-defect relations,
and their weight vectors form a basis of every background Jacobian row relation. -/
theorem four_defect_relations (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (N : ℕ) (hN : 0 < N) (x : Cube.Vertex 5 → PowerSeries K)
    (hr : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ constantCoeff (x v.val)))
    (hl : ∀ i k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth i false v))) = 0)
    (hu : ∀ k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth 0 true v))) = 0) :
    ∃ B : Module.Basis (Fin 4) K
        (LinearMap.ker (jacobian d n f (PowerSeries.constantCoeff ∘ x))ᵀ.mulVecLin),
      ∀ i, ∑ j, (B i).val j * coeff N (equation d n (PowerSeries.C.comp f)
        (fun v ↦ x (Fin.insertNth j.1 j.2 v))) = 0 := by
  have hl0 (i : Fin 5) : equation d n f
      (fun v ↦ constantCoeff (x (Fin.insertNth i false v))) = 0 := by
    simpa only [coeff_zero_eq_constantCoeff, constant_equation, Function.comp_def]
      using hl i 0 hN
  have hu0 : equation d n f
      (fun v ↦ constantCoeff (x (Fin.insertNth 0 true v))) = 0 := by
    simpa only [coeff_zero_eq_constantCoeff, constant_equation, Function.comp_def]
      using hu 0 hN
  let B := relationBasis d n f hc (PowerSeries.constantCoeff ∘ x) hr hl0 hu0
  exact ⟨B, fun i ↦ weighted_defect d n f hc N hN x hr hl hu (B i).val
    ((relation_iff d n f _ _).mp (B i).property)⟩

end IntegrableSystems.BHCC.AffineSource
