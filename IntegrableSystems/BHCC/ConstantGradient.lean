module

public import IntegrableSystems.BHCC.PolynomialSource
public import IntegrableSystems.BHCC.ConstantLayer
public import IntegrableSystems.BHCC.LinearAugmentedGeneric4

/-!
# A regular constant solution has a consistent rank-one gradient

Original nonlinear five-cube consistency gives tangent completions after the
checked extension-field bridge. At a constant solution every face has the same
gradient, hence this gradient defines a consistent linear sixteen-vertex rule.
The existing linear classification then supplies its Segre factorization.
No irreducibility, nonzero non-top derivative, or nonlinear extension is assumed.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstantGradient

open Cube MvPolynomial Function PolynomialSource ConstantLayer Matrix

variable {K : Type*} [Field K]

/-- The actual gradient at a constant configuration. -/
noncomputable def gradient (P : MvPolynomial (Vertex 4) K) (t : K) : Vertex 4 → K :=
  fun v ↦ eval (fun _ ↦ t) (pderiv v P)

/-- At a multiaffine top, its solving slope is the corresponding gradient component. -/
theorem slope_eq_gradient {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V ≤ 1) (t : K) :
    slope4 (polyFn P) (fun _ ↦ t) = gradient P t top4V := by
  rw [slope4, polyFn, polyFn, eval_update_of_degreeOf_le_one hP _ 1,
    eval_update_of_degreeOf_le_one hP _ 0]
  simp [gradient]

/-- The actual source Jacobian at a constant background is the repeated gradient face rule. -/
theorem jacobian_action {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V ≤ 1) (t : K) (w : Vertex 5 → K) (j : Fin 5 × Bool) :
    (AffineSource.jacobian (denominator P) (numerator P) (RingHom.id K)
      (fun _ ↦ t) *ᵥ w) j =
      LinearAugmentedPair.residual 0 (gradient P t)
        (fun v ↦ w (Fin.insertNth j.1 j.2 v)) := by
  let x := AffineSource.firstJet (fun _ ↦ t) w
  have hx : PowerSeries.coeff 1 ∘ x = w := by
    funext v
    exact AffineSource.coeff_one_firstJet _ _ v
  have h := AffineSource.coeff_one_face (denominator P) (numerator P)
    (RingHom.id K) x j
  rw [show PowerSeries.constantCoeff ∘ x = (fun _ ↦ t) from
    AffineSource.constant_firstJet _ _, hx] at h
  rw [← h, equation_eq hP]
  have he := FormalCoefficientComparison.coeff_one_eval P
    (fun v ↦ x (Fin.insertNth j.1 j.2 v))
  simpa [x, AffineSource.firstJet, Function.comp_def, gradient,
    LinearAugmentedPair.residual] using he

/-- Every initial tangent vector extends to all ten faces of the constant gradient rule. -/
theorem tangent_exists [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) {t : K}
    (hroot : polyFn P (fun _ ↦ t) = 0) (hreg : slope4 (polyFn P) (fun _ ↦ t) ≠ 0)
    (a : InitialData 4 K) :
    ∃ w : Vertex 5 → K, (∀ v : InitialVertex 4, w v.val = a v) ∧
      ∀ (i : Fin 5) (b : Bool),
        LinearAugmentedPair.residual 0 (gradient P t) (fun v ↦ w (Fin.insertNth i b v)) = 0 := by
  have hr : ForwardRegular4
      (AffineSource.equation (denominator P) (numerator P) (RingHom.id K))
      (fun _ ↦ t : InitialData 4 K) := by
    rw [equation_id (hP top4V)]
    exact forwardRegular4_const (multiAffine4_polyFn hP) hroot hreg
  have hf (j : Fin 5 × Bool) :
      AffineSource.equation (denominator P) (numerator P) (RingHom.id K)
        (fun _ : Vertex 4 ↦ t) = 0 := by
    rw [equation_id (hP top4V)]
    exact hroot
  obtain ⟨w, hw, hJ⟩ := AffineSource.tangent_exists (denominator P) (numerator P)
    (RingHom.id K) (forwardConsistent hP hc) (fun _ ↦ t) hr
    (fun i ↦ hf (i, false)) (hf (0, true)) a
  refine ⟨w, hw, fun i b ↦ ?_⟩
  rw [← jacobian_action (hP top4V) t w (i, b), hJ]
  rfl

/-- The gradient of a consistent rule at a regular constant root is itself consistent. -/
theorem consistent5_gradient [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) {t : K}
    (hroot : polyFn P (fun _ ↦ t) = 0) (hreg : slope4 (polyFn P) (fun _ ↦ t) ≠ 0) :
    Consistent5 (LinearAugmentedPair.residual 0 (gradient P t)) := by
  let g := gradient P t
  have hg : g (OppositeVertex4.vertex 15) ≠ 0 := by
    rw [← top4V_eq_vertex]
    change gradient P t top4V ≠ 0
    rwa [← slope_eq_gradient (hP top4V) t]
  have hr (a : InitialData 4 K) :
      ForwardRegular4 (LinearAugmentedPair.residual 0 g) a := by
    apply (forwardRegular4_linearAugmented_iff 0 g a).mpr
    simpa only [zero_mul, zero_add] using And.intro hg (fun _ : Fin 5 ↦ hg)
  apply consistent5_of_genericAgree4 (multiAffine4_linearAugmented 0 g)
  refine ⟨1, one_ne_zero, fun a _ ↦ ⟨hr a, ?_⟩⟩
  obtain ⟨w, hw, hf⟩ := tangent_exists hP hc hroot hreg a
  exact (agree4_of_satisfiesFaces (p := fun _ ↦ ())
    (multiAffine4_linearAugmented 0 g) (hr a) hw hf).1

/-- The nonlinear first-jet constraint: the actual gradient lies on the normalized Segre cone.
Zero values of the four free ratios are allowed. This classifies the first jet only. -/
theorem gradient_segre [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) {t : K}
    (hroot : polyFn P (fun _ ↦ t) = 0) (hreg : slope4 (polyFn P) (fun _ ↦ t) ≠ 0)
    (v : Vertex 4) :
    gradient P t v = gradient P t top4V *
      ∏ i : Fin 4, if v i then 1 else gradient P t (lagW3 i) / gradient P t top4V := by
  have ht : gradient P t (OppositeVertex4.vertex 15) ≠ 0 := by
    rw [← top4V_eq_vertex]
    rwa [← slope_eq_gradient (hP top4V) t]
  have h := (consistent5_linearAugmented_linear_iff (gradient P t) ht).mp
    (consistent5_gradient hP hc hroot hreg) v
  simpa only [top4V_eq_vertex] using h

end IntegrableSystems.BHCC.ConstantGradient
