module

public import IntegrableSystems.BHCC.Certificates4Converse

/-!
# The constant-layer bridge from O1 to O2

For a multiaffine 16-vertex function `Q` and `t ∈ K`, the constant layer is the eight-vertex
function `R_t(y) = Q(t on the facet x₄ = 0; y on x₄ = 1)` (`layer`, with the O2 local order
`∅, 1, 2, 3, 12, 13, 23, 123` on the upper facet, `idx3`).

* `forwardRegular4_const`, `genericAgree4_of_consistent5_of_regularRoot`: if `t` is a regular
  root of the diagonal (`Q(t, …, t) = 0`, top slope `A(t, …, t) ≠ 0`), the constant 5-cube datum
  is forward regular, so `Consistent5 Q` upgrades to `GenericAgree4 Q`.
* `layerData`, `lower4_layerData`, `upper_layerData`: with `t` on the facet `x₅ = 0` of the
  5-cube and an O2 datum on `x₅ = 1`, the lower faces `x_j = 0` and upper faces `x_j = 1`
  (`j = 1, …, 4`) of the 5-cube restrict to `R_t` on the faces of the O2 test.
* `agree_layer`, `genericAgree_layer` (**constant-layer theorem**): over an infinite field,
  `MultiAffine4 Q`, `Consistent5 Q` and a regular root `t` give `GenericAgree (layer t Q)`.
  No regularity hypothesis on `R_t` is needed: the constant O2 datum is eight-slope regular
  for `R_t` exactly when `A(t, …, t) ≠ 0` (`eightSlopeRegular_layer_const`).

The proof does not specialize `Consistent5` to the constant layer (that locus can lie outside
the generic set of `Consistent5`); it passes through the polynomial identities
`crossPoly4 Q i 0 = 0`, which hold everywhere.

Scope: a bridge theorem with exactly these hypotheses. It says nothing when the diagonal has
no regular root, and it does not use the fifth upper face `x₅ = 1` (the condition that `Q`
vanish on the 4-cube solutions of `R_t`). Not a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstantLayer

open Function MvPolynomial CubeType

variable {K : Type*} [Field K]

/-- The O2 local index of a vertex of the 3-cube (order `∅, 1, 2, 3, 12, 13, 23, 123`). -/
def idx3 (w : Cube.Vertex 3) : Fin 8 :=
  match w 0, w 1, w 2 with
  | false, false, false => 0
  | true, false, false => 1
  | false, true, false => 2
  | false, false, true => 3
  | true, true, false => 4
  | true, false, true => 5
  | false, true, true => 6
  | true, true, true => 7

/-- The 16-vertex configuration with value `t` on the facet `x₄ = 0` and `y` on `x₄ = 1`. -/
def layerFace (t : K) (y : Fin 8 → K) : Cube.Vertex 4 → K :=
  fun v ↦ if v 3 = true then y (idx3 (Fin.init v)) else t

/-- The constant layer `R_t(y) = Q(t on x₄ = 0; y on x₄ = 1)`. -/
def layer (t : K) (Q : (Cube.Vertex 4 → K) → K) : (Fin 8 → K) → K :=
  fun y ↦ Q (layerFace t y)

/-- The O2 initial value at a vertex of weight at most two of the 4-cube. -/
def initVal (v : Initial K) (w : Cube.Vertex 4) : K :=
  match w 0, w 1, w 2, w 3 with
  | false, false, false, false => v.x
  | true, false, false, false => v.x₁
  | false, true, false, false => v.x₂
  | false, false, true, false => v.x₃
  | false, false, false, true => v.x₄
  | true, true, false, false => v.x₁₂
  | true, false, true, false => v.x₁₃
  | true, false, false, true => v.x₁₄
  | false, true, true, false => v.x₂₃
  | false, true, false, true => v.x₂₄
  | false, false, true, true => v.x₃₄
  | _, _, _, _ => 0

/-- The 5-cube initial datum: `t` on the facet `x₅ = 0`, the O2 datum `v` on `x₅ = 1`. -/
def layerData (t : K) (v : Initial K) : Cube.InitialData 4 K :=
  fun w ↦ if w.val 4 = true then initVal v (Fin.init w.val) else t

theorem vertex4_forall {P : Cube.Vertex 4 → Prop}
    (h : ∀ b₀ b₁ b₂ b₃ : Bool, P ![b₀, b₁, b₂, b₃]) (v : Cube.Vertex 4) : P v := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    funext i; fin_cases i <;> rfl
  rw [hv]; exact h _ _ _ _

/-- The vertex of the facet `x₄ = 1` with O2 local index `i`. -/
def vtx (i : Fin 8) : Cube.Vertex 4 :=
  ![![false, false, false, true], ![true, false, false, true], ![false, true, false, true],
    ![false, false, true, true], ![true, true, false, true], ![true, false, true, true],
    ![false, true, true, true], ![true, true, true, true]] i

theorem vtx_seven : vtx 7 = top4V := by decide

omit [Field K] in
theorem layerFace_update (t : K) (y : Fin 8 → K) (i : Fin 8) (s : K) :
    layerFace t (update y i s) = update (layerFace t y) (vtx i) s := by
  funext w
  refine vertex4_forall (P := fun w ↦ layerFace t (update y i s) w =
    update (layerFace t y) (vtx i) s w) ?_ w
  intro b₀ b₁ b₂ b₃
  fin_cases i <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

omit [Field K] in
theorem layerFace_update_top (t : K) (y : Fin 8 → K) (s : K) :
    update (layerFace t y) top4V s = layerFace t (update y 7 s) := by
  rw [layerFace_update, vtx_seven]

/-- The constant layer of a multiaffine 16-vertex function is multiaffine. -/
theorem multiAffine_layer {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q) (t : K) :
    MultiAffine (layer t Q) := by
  intro y i s
  simp only [layer, layerFace_update]
  exact hQ _ _ _

theorem slope4_layerFace (Q : (Cube.Vertex 4 → K) → K) (t : K) (y : Fin 8 → K) :
    slope4 Q (layerFace t y) = slope (layer t Q) y := by
  simp only [slope4, slope, layer, layerFace_update_top]

theorem solve4_layerFace (Q : (Cube.Vertex 4 → K) → K) (t : K) (y : Fin 8 → K) :
    solve4 Q (layerFace t y) = solve (layer t Q) y := by
  simp only [solve4, solve, layer, layerFace_update_top, slope4_layerFace]

/-! ## The faces of the layer datum -/

theorem lower4_layerData (t : K) (v : Initial K) (j : Fin 4) :
    lower4 (layerData t v) j.castSucc = layerFace t (v.lowerFace j.rev) := by
  funext w
  refine vertex4_forall (P := fun w ↦ lower4 (layerData t v) j.castSucc w =
    layerFace t (v.lowerFace j.rev) w) ?_ w
  intro b₀ b₁ b₂ b₃
  fin_cases j <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

theorem lower4_layerData_last (t : K) (v : Initial K) :
    lower4 (layerData t v) 4 = update (fun _ ↦ t) top4V 0 := by
  funext w
  refine vertex4_forall (P := fun w ↦ lower4 (layerData t v) 4 w =
    update (fun _ ↦ t) top4V 0 w) ?_ w
  intro b₀ b₁ b₂ b₃
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> first | rfl |
    (rw [show (![true, true, true, true] : Cube.Vertex 4) = top4V by decide, update_self]; rfl)

/-- `ext1` with an arbitrary vector `L` of weight-four values. -/
def ext1L (L : Fin 5 → K) (a : Cube.InitialData 4 K) (x : Cube.Vertex 5) : K :=
  if h : Cube.weight x < 4 then a ⟨x, h⟩ else if Cube.weight x = 4 then L (missCoord x) else 0

/-- The four upper O2 faces with the computed weight-three values replaced by `L`
(`L 3, L 2, L 1, L 0` stand for `x₁₂₃, x₁₂₄, x₁₃₄, x₂₃₄`). -/
def upperWith (v : Initial K) (L : Fin 5 → K) : Fin 4 → Fin 8 → K :=
  ![face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (L 3) (L 2) (L 1), face v.x₂ v.x₁₂ v.x₂₃ v.x₂₄ (L 3) (L 2) (L 0),
    face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (L 3) (L 1) (L 0), face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (L 2) (L 1) (L 0)]

theorem upper_layerData (t : K) (v : Initial K) (L : Fin 5 → K) (hL : L 4 = t) (i : Fin 4) :
    (fun w ↦ ext1L L (layerData t v) (Fin.insertNth i.castSucc true w)) =
      layerFace t (upperWith v L i) := by
  funext w
  refine vertex4_forall (P := fun w ↦ ext1L L (layerData t v) (Fin.insertNth i.castSucc true w) =
    layerFace t (upperWith v L i) w) ?_ w
  intro b₀ b₁ b₂ b₃
  fin_cases i <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> first | rfl | exact hL


/-! ## The constant datum -/

variable {Q : (Cube.Vertex 4 → K) → K}

theorem solve4_update_top (f : Cube.Vertex 4 → K) (s : K) :
    solve4 Q (update f top4V s) = solve4 Q f := by
  simp [solve4, slope4, update_idem]

/-- At a regular root, the constant configuration solves to its own value. -/
theorem solve4_const (hQ : MultiAffine4 Q) {t : K} (hroot : Q (fun _ ↦ t) = 0)
    (hreg : slope4 Q (fun _ ↦ t) ≠ 0) : solve4 Q (fun _ ↦ t) = t := by
  refine ((solve4_spec hQ _ hreg t).1 ?_).symm
  rwa [update_eq_self_iff.mpr rfl]

theorem lower4_const (t : K) (j : Fin 5) :
    lower4 (fun _ ↦ t : Cube.InitialData 4 K) j = update (fun _ ↦ t) top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [lower4, ext0, weight_insertNth_false_top]
  · rw [update_of_ne hv]
    simp [lower4, ext0, lower4_of_ne_top j hv]

theorem lowerVal4_const (hQ : MultiAffine4 Q) {t : K} (hroot : Q (fun _ ↦ t) = 0)
    (hreg : slope4 Q (fun _ ↦ t) ≠ 0) (j : Fin 5) :
    lowerVal4 Q (fun _ ↦ t) j = t := by
  rw [lowerVal4, lower4_const, solve4_update_top, solve4_const hQ hroot hreg]

theorem upper4_const (hQ : MultiAffine4 Q) {t : K} (hroot : Q (fun _ ↦ t) = 0)
    (hreg : slope4 Q (fun _ ↦ t) ≠ 0) (i : Fin 5) :
    upper4 Q (fun _ ↦ t) i = update (fun _ ↦ t) top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp only [upper4, insertNth_true_top4, ext1_top5, update_self]
  · rw [update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upper4, ext1, h3]
    · simp [upper4, ext1, h4, lowerVal4_const hQ hroot hreg]
    · exact absurd h5 hx

/-- **The constant datum is forward regular** at a regular root. -/
theorem forwardRegular4_const (hQ : MultiAffine4 Q) {t : K} (hroot : Q (fun _ ↦ t) = 0)
    (hreg : slope4 Q (fun _ ↦ t) ≠ 0) : ForwardRegular4 Q (fun _ ↦ t) :=
  ⟨fun j ↦ by rwa [lower4_const, slope4_update_top],
    fun i ↦ by rwa [upper4_const hQ hroot hreg, slope4_update_top]⟩

/-- **A regular root upgrades `Consistent5` to `GenericAgree4`.** -/
theorem genericAgree4_of_consistent5_of_regularRoot (hQ : MultiAffine4 Q) (hc : Consistent5 Q)
    {t : K} (hroot : Q (fun _ ↦ t) = 0) (hreg : slope4 Q (fun _ ↦ t) ≠ 0) :
    GenericAgree4 Q := by
  refine genericAgree4_of_consistent5_of_regPoly4_ne_zero hQ hc fun h ↦ ?_
  have := (eval_regPoly4_ne_zero_iff hQ _).mpr (forwardRegular4_const hQ hroot hreg)
  rw [h, map_zero] at this
  exact this rfl

/-- Two tops with nonzero slopes agree when their cross polynomial vanishes. -/
theorem top4_eq_of_crossPoly4 (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K}
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) {i : Fin 5} (hi : slope4 Q (upper4 Q a i) ≠ 0)
    (h0 : slope4 Q (upper4 Q a 0) ≠ 0) (hC : crossPoly4 Q i 0 = 0) :
    top4 Q a i = top4 Q a 0 := by
  have hAi : eval a (upperA4 Q i) ≠ 0 := by
    rw [eval_upperA4 hQ a hlow]; exact mul_ne_zero (upperScale4_ne_zero hQ a hlow i) hi
  have hA0 : eval a (upperA4 Q 0) ≠ 0 := by
    rw [eval_upperA4 hQ a hlow]; exact mul_ne_zero (upperScale4_ne_zero hQ a hlow 0) h0
  have hx := congrArg (MvPolynomial.eval a) hC
  simp only [crossPoly4, map_sub, map_mul, map_zero] at hx
  rw [top4_eq_cert hQ a hlow, top4_eq_cert hQ a hlow, neg_div, neg_div, neg_inj,
    div_eq_div_iff hAi hA0]
  linear_combination hx

/-! ## The layer at a regular point -/

theorem layerFace_const (t : K) :
    layerFace t (face t t t t t t t) = update (fun _ ↦ t) top4V 0 := by
  funext w
  refine vertex4_forall (P := fun w ↦ layerFace t (face t t t t t t t) w =
    update (fun _ ↦ t) top4V 0 w) ?_ w
  intro b₀ b₁ b₂ b₃
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> first | rfl |
    (rw [show (![true, true, true, true] : Cube.Vertex 4) = top4V by decide, update_self]; rfl)

theorem slope_layer_const {t : K} :
    slope (layer t Q) (face t t t t t t t) = slope4 Q (fun _ ↦ t) := by
  rw [← slope4_layerFace, layerFace_const, slope4_update_top]

theorem solve_layer_const (hQ : MultiAffine4 Q) {t : K} (hroot : Q (fun _ ↦ t) = 0)
    (hreg : slope4 Q (fun _ ↦ t) ≠ 0) : solve (layer t Q) (face t t t t t t t) = t := by
  rw [← solve4_layerFace, layerFace_const, solve4_update_top, solve4_const hQ hroot hreg]

/-- At a regular root the constant O2 datum is eight-slope regular for the layer. -/
theorem eightSlopeRegular_layer_const (hQ : MultiAffine4 Q) {t : K} (hroot : Q (fun _ ↦ t) = 0)
    (hreg : slope4 Q (fun _ ↦ t) ≠ 0) :
    (initialOfCoords (fun _ ↦ t)).EightSlopeRegular (layer t Q) := by
  have hs := solve_layer_const hQ hroot hreg
  have h1 : slope (layer t Q) (face t t t t t t t) ≠ 0 := by rwa [slope_layer_const]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
      initialOfCoords, hs] using h1

/-- **Pointwise transfer**: at a regular root, if `GenericAgree4 Q` holds and the O2 datum `v` is
eight-slope regular for the layer, the four tops of the layer agree. -/
theorem agree_layer [Infinite K] (hQ : MultiAffine4 Q) (hg : GenericAgree4 Q) {t : K}
    (hroot : Q (fun _ ↦ t) = 0) (hreg : slope4 Q (fun _ ↦ t) ≠ 0) {v : Initial K}
    (hv : v.EightSlopeRegular (layer t Q)) : v.Agree (layer t Q) := by
  set R := layer t Q
  set a := layerData t v
  obtain ⟨hl, hu⟩ := (eightSlopeRegular_iff v).mp hv
  have hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0 := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [show (Fin.last 4) = 4 from rfl, lower4_layerData_last, slope4_update_top]
              exact hreg
    | cast k => rw [lower4_layerData, slope4_layerFace]; exact hl _
  have hL4 : lowerVal4 Q a 4 = t := by
    rw [lowerVal4, lower4_layerData_last, solve4_update_top, solve4_const hQ hroot hreg]
  have hLk : ∀ k : Fin 4, lowerVal4 Q a k.castSucc = solve R (v.lowerFace k.rev) := fun k ↦ by
    rw [lowerVal4, lower4_layerData, solve4_layerFace]
  have hup : ∀ k : Fin 4, upper4 Q a k.castSucc = layerFace t (v.upperFace R k) := by
    intro k
    have e : upperWith v (lowerVal4 Q a) k = v.upperFace R k := by
      have h0 := hLk 0; have h1 := hLk 1; have h2 := hLk 2; have h3 := hLk 3
      fin_cases k <;>
        simp_all [upperWith, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂,
          Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
          Initial.x₂₃₄, Initial.lowerFace, R]
    rw [← e]
    exact upper_layerData t v (lowerVal4 Q a) hL4 k
  have hus : ∀ k : Fin 4, slope4 Q (upper4 Q a k.castSucc) ≠ 0 := fun k ↦ by
    rw [hup, slope4_layerFace]; exact hu k
  have htop : ∀ k : Fin 4, top4 Q a k.castSucc = solve R (v.upperFace R k) := fun k ↦ by
    rw [top4, hup, solve4_layerFace]
  have hC := ((genericAgree4_iff hQ).mp hg).2
  have heq : ∀ k : Fin 4, top4 Q a k.castSucc = top4 Q a 0 := fun k ↦
    top4_eq_of_crossPoly4 hQ hlow (hus k) (hus 0) (hC _)
  have hk : ∀ k : Fin 4, solve R (v.upperFace R k) = solve R (v.upperFace R 0) := fun k ↦ by
    rw [← htop, ← htop, heq k]; rfl
  exact ⟨(hk 1).symm, (hk 2).symm, (hk 3).symm⟩

/-! ## The constant-layer theorem -/

/-- **Constant-layer theorem.** Over an infinite field, let `Q` be a multiaffine 16-vertex
function satisfying `Consistent5 Q`, and let `t` be a regular root of the diagonal,
`Q(t, …, t) = 0` with top slope `A(t, …, t) ≠ 0`. Then the constant layer
`R_t(y) = Q(t on x₄ = 0; y on x₄ = 1)` satisfies the O2 predicate `GenericAgree`.
No further regularity hypothesis is needed: the constant datum is regular for `R_t`. -/
theorem genericAgree_layer [Infinite K] (hQ : MultiAffine4 Q) (hc : Consistent5 Q) {t : K}
    (hroot : Q (fun _ ↦ t) = 0) (hreg : slope4 Q (fun _ ↦ t) ≠ 0) :
    GenericAgree (layer t Q) := by
  have hg := genericAgree4_of_consistent5_of_regularRoot hQ hc hroot hreg
  have hR := multiAffine_layer hQ t
  refine ⟨regPoly (layer t Q), fun h ↦ ?_, fun z hz ↦ ?_⟩
  · have := (eval_regPoly_ne_zero_iff hR (fun _ ↦ t)).mpr
      (eightSlopeRegular_layer_const hQ hroot hreg)
    rw [h, map_zero] at this
    exact this rfl
  · have hv := (eval_regPoly_ne_zero_iff hR z).mp hz
    exact ⟨hv, agree_layer hQ hg hroot hreg hv⟩

end IntegrableSystems.BHCC.ConstantLayer
