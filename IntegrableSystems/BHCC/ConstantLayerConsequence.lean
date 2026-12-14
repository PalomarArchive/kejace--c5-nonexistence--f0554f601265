module

public import IntegrableSystems.BHCC.ConstantLayer
public import IntegrableSystems.BHCC.Consistent5Cross

/-!
# The fifth-face consequence of the regular constant-layer bridge

The fifth upper face need not have a nonzero solving slope. A regular pivot on
one of the other four upper faces, together with the polynomial cross identities,
still forces its equation to vanish on the completed layer cube.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstantLayer

open Function MvPolynomial CubeType

variable {K : Type*} [Field K] {Q : (Cube.Vertex 4 → K) → K}

/-- Every upper equation vanishes at a regular pivot's value, including upper faces
whose own solving slope is zero. -/
theorem upper_eq_zero_of_cross (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K}
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) {k : Fin 5}
    (hk : slope4 Q (upper4 Q a k) ≠ 0) (i : Fin 5)
    (hC : crossPoly4 Q i k = 0) :
    Q (update (upper4 Q a i) top4V (top4 Q a k)) = 0 := by
  have hAk : eval a (upperA4 Q k) ≠ 0 := by
    rw [eval_upperA4 hQ a hlow]
    exact mul_ne_zero (upperScale4_ne_zero hQ a hlow k) hk
  have hti : top4 Q a k * eval a (upperA4 Q k) = -eval a (upperB4 Q k) := by
    rw [top4_eq_cert hQ a hlow, div_mul_cancel₀ _ hAk]
  have hx := congrArg (MvPolynomial.eval a) hC
  simp only [crossPoly4, map_sub, map_mul, map_zero] at hx
  have hz : eval a (upperB4 Q i) + top4 Q a k * eval a (upperA4 Q i) = 0 := by
    apply mul_left_cancel₀ hAk
    linear_combination hx + eval a (upperA4 Q i) * hti
  exact (mul_eq_zero.mp ((upperScale4_mul_upper_update hQ a hlow i _).trans hz)).resolve_left
    (upperScale4_ne_zero hQ a hlow i)

/-- The full four-cube completion of an O2 initial datum, using the first upper face
for its top. The definition makes no agreement assumption. -/
def cubeCompletion (R : (Fin 8 → K) → K) (v : Initial K) : Cube.Vertex 4 → K :=
  fun w ↦ match w 0, w 1, w 2, w 3 with
  | true, true, true, false => v.x₁₂₃ R
  | true, true, false, true => v.x₁₂₄ R
  | true, false, true, true => v.x₁₃₄ R
  | false, true, true, true => v.x₂₃₄ R
  | true, true, true, true => v.top₁ R
  | _, _, _, _ => initVal v w

/-- The four computed lower vertices of the layer datum are the four O2 values. -/
theorem lowerVal4_layerData_cast (t : K) (v : Initial K) (k : Fin 4) :
    lowerVal4 Q (layerData t v) k.castSucc = solve (layer t Q) (v.lowerFace k.rev) := by
  rw [lowerVal4, lower4_layerData, solve4_layerFace]

/-- The fifth upper face, filled with the first O2 top, is the ordinary O2 completion. -/
theorem fifth_face_completion (t : K) (v : Initial K) :
    update (upper4 Q (layerData t v) 4) top4V (v.top₁ (layer t Q)) =
      cubeCompletion (layer t Q) v := by
  funext w
  refine vertex4_forall (P := fun w ↦
    update (upper4 Q (layerData t v) 4) top4V (v.top₁ (layer t Q)) w =
      cubeCompletion (layer t Q) v w) ?_ w
  intro b₀ b₁ b₂ b₃
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> first | rfl | skip
  all_goals first
    | exact lowerVal4_layerData_cast t v 0
    | exact lowerVal4_layerData_cast t v 1
    | exact lowerVal4_layerData_cast t v 2
    | exact lowerVal4_layerData_cast t v 3
    | (rw [show (![true, true, true, true] : Cube.Vertex 4) = top4V by decide,
        update_self]; rfl)

/-- The first four upper faces of the layered five-cube are the O2 upper faces. -/
theorem upper4_layerData_cast (hQ : MultiAffine4 Q) {t : K}
    (hroot : Q (fun _ ↦ t) = 0) (hreg : slope4 Q (fun _ ↦ t) ≠ 0)
    (v : Initial K) (k : Fin 4) :
    upper4 Q (layerData t v) k.castSucc = layerFace t (v.upperFace (layer t Q) k) := by
  have hL4 : lowerVal4 Q (layerData t v) 4 = t := by
    rw [lowerVal4, lower4_layerData_last, solve4_update_top, solve4_const hQ hroot hreg]
  have e : upperWith v (lowerVal4 Q (layerData t v)) k = v.upperFace (layer t Q) k := by
    have h0 := lowerVal4_layerData_cast (Q := Q) t v 0
    have h1 := lowerVal4_layerData_cast (Q := Q) t v 1
    have h2 := lowerVal4_layerData_cast (Q := Q) t v 2
    have h3 := lowerVal4_layerData_cast (Q := Q) t v 3
    fin_cases k <;>
      simp_all [upperWith, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂,
        Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
        Initial.x₂₃₄, Initial.lowerFace]
  rw [← e]
  exact upper_layerData t v (lowerVal4 Q (layerData t v)) hL4 k

/-- **Fifth-face consequence.** A multiaffine five-cube consistent equation vanishes on
all regular four-cube completions of its constant layer at a regular diagonal root.
The fifth upper face may have zero slope: no regularity of that face is assumed. -/
theorem equation_cubeCompletion [Infinite K] (hQ : MultiAffine4 Q) (hc : Consistent5 Q)
    {t : K} (hroot : Q (fun _ ↦ t) = 0) (hreg : slope4 Q (fun _ ↦ t) ≠ 0)
    {v : Initial K} (hv : v.EightSlopeRegular (layer t Q)) :
    Q (cubeCompletion (layer t Q) v) = 0 := by
  have hlow : ∀ j, slope4 Q (lower4 (layerData t v) j) ≠ 0 := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [show (Fin.last 4) = 4 from rfl, lower4_layerData_last, slope4_update_top]
      exact hreg
    | cast k =>
      rw [lower4_layerData, slope4_layerFace]
      exact ((eightSlopeRegular_iff v).mp hv).1 _
  have hu0 : slope4 Q (upper4 Q (layerData t v) 0) ≠ 0 := by
    rw [show (0 : Fin 5) = (0 : Fin 4).castSucc by rfl,
      upper4_layerData_cast hQ hroot hreg, slope4_layerFace]
    exact ((eightSlopeRegular_iff v).mp hv).2 0
  have ht : top4 Q (layerData t v) 0 = v.top₁ (layer t Q) := by
    rw [top4, show (0 : Fin 5) = (0 : Fin 4).castSucc by rfl,
      upper4_layerData_cast hQ hroot hreg, solve4_layerFace]
    rfl
  simpa only [ht, fifth_face_completion] using
    (upper_eq_zero_of_cross hQ hlow hu0 4 (crossPoly4_eq_zero_of_consistent5 hQ hc 4 0))

end IntegrableSystems.BHCC.ConstantLayer
