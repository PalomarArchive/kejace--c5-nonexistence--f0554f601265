module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectTransport
public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectMoments
public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectFaceKernel
public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1CubicFinish
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg3Engine

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial LayeredDerivatives
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

variable {K : Type*} [Field K]

/-- Undo Segre normalization and return to Boolean-function variables. -/
noncomputable def denormalize (r : Fin 4 → K) (F : MvPolynomial CubeVertex K) :
    MvPolynomial (Vertex 4) K :=
  diagScale (fun v ↦ segreWeight r (vertexEquivCube v)) (rename vertexEquivCube.symm F)

theorem eval_denormalize (r : Fin 4 → K) (F : MvPolynomial CubeVertex K)
    (x : Vertex 4 → K) :
    eval x (denormalize r F) = eval
      (fun s ↦ segreWeight r s * x (vertexEquivCube.symm s)) F := by
  simp [denormalize, eval_diagScale, eval_rename, Function.comp_def]

theorem denormalize_homogeneous {d : ℕ} {r : Fin 4 → K}
    {F : MvPolynomial CubeVertex K} (hF : HomogeneousSquarefreeOn d F) :
    homogSqPart d (denormalize r F) = denormalize r F := by
  exact homogSqPart_diagScale d _
    ((homogeneous_iff d _).mp (hF.highDeg_rename_equiv vertexEquivCube.symm))

theorem normalize_denormalize [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (F : MvPolynomial CubeVertex K) : normalize r (denormalize r F) = F := by
  apply MvPolynomial.funext
  intro x
  simp [eval_normalize, eval_denormalize, div_eq_mul_inv, mul_left_comm,
    segreWeight_ne_zero hr]

theorem coeff_diagScale_squarefree {d : ℕ} {F : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart d F = F) (w : Vertex 4 → K) (S : Finset (Vertex 4))
    (hS : S.card = d) :
    (diagScale w F).coeff (sqExp S) = (∏ v ∈ S, w v) * F.coeff (sqExp S) := by
  classical
  conv_lhs => rw [← hF, diagScale_homogSqPart]
  rw [coeff_sum, Finset.sum_eq_single S]
  · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
  · intro T _ hne
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
      ite_eq_right (fun h ↦ hne (sqExp_injective h)), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)).elim

theorem mapDomain_sqExp (S : Finset (Vertex 4)) :
    (sqExp S).mapDomain vertexEquivCube = squarefreeExponent (S.image vertexEquivCube) := by
  ext s
  simp [Finsupp.mapDomain_equiv_apply, sqExp_apply, squarefreeExponent_apply,
    ← Equiv.eq_symm_apply]

theorem coeff_normalize_pair {d : ℕ} {r : Fin 4 → K}
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F)
    {u v : Vertex 4} (huv : u ≠ v) (hd : d = 2) :
    (normalize r F).coeff (squarefreeExponent {vertexEquivCube u, vertexEquivCube v}) =
      F.coeff (sqExp {u, v}) /
        (segreWeight r (vertexEquivCube u) * segreWeight r (vertexEquivCube v)) := by
  subst d
  have hm := mapDomain_sqExp {u, v}
  simp only [Finset.image_insert, Finset.image_singleton] at hm
  rw [normalize, ← hm, coeff_rename_mapDomain vertexEquivCube vertexEquivCube.injective,
    coeff_diagScale_squarefree hF _ _ (Finset.card_pair huv)]
  simp [Finset.prod_pair huv, div_eq_mul_inv, mul_comm, mul_assoc]

theorem homogeneous_eval_zero {d : ℕ} (hd : d ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) : eval 0 F = 0 := by
  have hc := congrArg (fun P : MvPolynomial (Vertex 4) K ↦ P.coeff (sqExp ∅)) hF
  rw [coeff_homogSqPart_sqExp] at hc
  rw [eval_zero_eq_coeff_zero]
  simpa [sqExp, hd, Ne.symm hd] using hc.symm

theorem homogeneous_pderiv_eval_zero {d : ℕ} (hd : d ≠ 1)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) (v : Vertex 4) :
    eval 0 (pderiv v F) = 0 := by
  rw [eval_zero_pderiv_eq_coeff_single]
  have hc := congrArg (fun P : MvPolynomial (Vertex 4) K ↦ P.coeff (sqExp {v})) hF
  rw [coeff_homogSqPart_sqExp] at hc
  simpa [hd, Ne.symm hd] using hc.symm

theorem compatibleSlices_of_all_faces {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (A B C D : Slice K)
    (hx : ∀ j b, rawFace r (sliceAssignment r k A B C D) j b = 0) :
    CompatibleSlices r k A B C D := by
  have hAB : sigma A + sigma B = 0 := by
    rw [← rawFace_lower_castSucc hr k A B C D]
    exact hx _ _
  have hAC : sigma A + sigma C = 0 := by
    rw [← rawFace_lower_succ hr k A B C D]
    exact hx _ _
  refine ⟨hAB, hAC, ?_, ?_⟩
  · have he := hx k.castSucc true
    rw [rawFace_upper_castSucc hr] at he
    have hz := (mul_eq_zero.mp he).resolve_left (hr k)
    linear_combination hAC - hz
  · intro j
    have he := hx (k.castSucc.succAbove (k.succAbove j)) true
    rw [rawFace_upper_moment hr] at he
    exact (mul_eq_zero.mp he).resolve_left (div_ne_zero (hr _) (hr _))

theorem normalizedPairKernel_of_pairConsecDefect {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} (hd : 1 ≤ d) {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart d F = F) (hG : homogSqPart d G = G)
    (hdef : ∀ e k, pairConsecDefect r F G e k = 0) :
    NormalizedPairKernel r d (normalize r F) (normalize r G) := by
  refine ⟨normalize_homogeneous hF, normalize_homogeneous hG, ?_⟩
  intro k A B C D hc
  exact normalizedEquation_of_assignment hr hd hG hdef k A B C D
    (sliceAssignment_all_faces hr k hc)

theorem pairConsecDefect_of_normalizedPairKernel {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {d : ℕ} (hd : 1 ≤ d) {F G : MvPolynomial (Vertex 4) K}
    (hG : homogSqPart d G = G)
    (hN : NormalizedPairKernel r d (normalize r F) (normalize r G)) :
    ∀ e k, pairConsecDefect r F G e k = 0 := by
  intro e k
  let x : Vertex 5 → K := fun v ↦ linSolTorus r e (vtx5Bit v)
  let S := slicesOfAssignment r k x
  have hx (j : Fin 5) (b : Bool) : rawFace r x j b = 0 :=
    linSolTorus_all_faces r e j b
  have hi : sliceAssignment r k (S 0) (S 1) (S 2) (S 3) = x :=
    sliceAssignment_slicesOfAssignment hr k x
  have hc := compatibleSlices_of_all_faces hr k (S 0) (S 1) (S 2) (S 3)
    (fun j b ↦ by rw [hi]; exact hx j b)
  have hn := hN.equation k (S 0) (S 1) (S 2) (S 3) hc
  have hz : rawPairDefect r F G x k = 0 := by
    rw [← hi, rawPairDefect_sliceAssignment hr hd F hG, hn, sub_self, mul_zero]
  change rawPairDefect r F G (fun v ↦ linSolTorus r e (vtx5Bit v)) k = 0 at hz
  rw [rawPairDefect_linSolTorus] at hz
  exact hz

theorem homog2_mobius_linear_add (r : Fin 4 → K) (a : Vertex 4 → K)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 2 F = F) :
    homogSqPart 2 (mobiusLevel a (linPolySegre r + F)) =
      F + homogSqPart 2 (mobiusLevel a (linPolySegre r)) := by
  have h0 : eval 0 (linPolySegre r + F) = 0 := by
    rw [map_add, eval_zero_linPolySegre, homogeneous_eval_zero (by decide : 2 ≠ 0) hF,
      zero_add]
  have hc (S : Finset (Vertex 4)) (hS : S.card = 2) :
      (mobiusLevel a (linPolySegre r + F)).coeff (sqExp S) =
        (F + mobiusLevel a (linPolySegre r)).coeff (sqExp S) := by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
    rw [coeff_mobiusLevel_pair a h0 huv]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [coeff_mobiusLevel_pair a (eval_zero_linPolySegre r) huv]
    simp only [← eval_zero_pderiv_eq_coeff_single,
      homogeneous_pderiv_eval_zero (by decide : 2 ≠ 1) hF, add_zero]
    ring
  have he : homogSqPart 2 (mobiusLevel a (linPolySegre r + F)) =
      homogSqPart 2 (F + mobiusLevel a (linPolySegre r)) := by
    unfold homogSqPart
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hc S (Finset.mem_powersetCard.mp hS).2]
  rw [he, homogSqPart_add, hF]

theorem mobiusLinear_homog2_pairKernel [CharZero K] (r : Fin 4 → K) (c : Fin 6 → K) :
    ∀ e k, pairConsecDefect r
      (homogSqPart 2 (mobiusLevel (levelLo c) (linPolySegre r)))
      (homogSqPart 2 (mobiusLevel (levelUp c) (linPolySegre r))) e k = 0 := by
  have hMA := degreeOf_linPolySegre_le_one r
  have h0 := eval_zero_linPolySegre r
  have hgrad := eval_zero_pderiv_linPolySegre r
  have hcomp := pairHasFormalCompletion_mobiusLevel6 c hMA hMA
    (pairHasFormalCompletion_linPolySegre r)
  apply pairConsecDefect_eq_zero_of_low_zero r
    (degreeOf_mobiusLevel_le_one _ _) (degreeOf_mobiusLevel_le_one _ _)
    (by rw [eval_zero_mobiusLevel _ hMA, h0])
    (by rw [eval_zero_mobiusLevel _ hMA, h0])
    (fun v ↦ by rw [eval_zero_pderiv_mobiusLevel _ h0, hgrad])
    (fun v ↦ by rw [eval_zero_pderiv_mobiusLevel _ h0, hgrad]) hcomp le_rfl
  intro k hk hlt
  omega

theorem segreGrad_eq_segreWeight (r : Fin 4 → K) (v : Vertex 4) :
    segreGrad r (vtxBit v) = segreWeight r (vertexEquivCube v) := by
  simp [segreWeight_eq_prod, segreGrad, vtx_vtxBit]

omit [Field K] in
theorem levelLo_eq_layerIndex (c : Fin 6 → K) (v : Vertex 4) :
    levelLo c v = c (layerIndex (vertexEquivCube v)).castSucc := by
  rfl

theorem exists_quadratic_gaugeFixed [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 2 F = F) (hG : homogSqPart 2 G = G) :
    ∃ c : Fin 6 → K, PairDeg2GaugeFixed
      (F + homogSqPart 2 (mobiusLevel (levelLo c) (linPolySegre r)))
      (G + homogSqPart 2 (mobiusLevel (levelUp c) (linPolySegre r))) := by
  simpa only [homog2_mobius_linear_add r _ hF, homog2_mobius_linear_add r _ hG] using
    (exists_mobiusLevel6_gaugeFixed hr
      (Plo := linPolySegre r + F) (Pup := linPolySegre r + G)
      (by simp only [map_add, eval_zero_linPolySegre,
        homogeneous_eval_zero (by decide : 2 ≠ 0) hF, zero_add])
      (by simp only [map_add, eval_zero_linPolySegre,
        homogeneous_eval_zero (by decide : 2 ≠ 0) hG, zero_add])
      (fun v ↦ by simp only [map_add, eval_zero_pderiv_linPolySegre,
        homogeneous_pderiv_eval_zero (by decide : 2 ≠ 1) hF, add_zero])
      (fun v ↦ by simp only [map_add, eval_zero_pderiv_linPolySegre,
        homogeneous_pderiv_eval_zero (by decide : 2 ≠ 1) hG, add_zero]))

theorem pairConsecDefect_add (r : Fin 4 → K)
    (F G F' G' : MvPolynomial (Vertex 4) K) (e : Fin 26 → K) (k : Fin 4) :
    pairConsecDefect r (F + F') (G + G') e k =
      pairConsecDefect r F G e k + pairConsecDefect r F' G' e k := by
  simp only [pairConsecDefect, map_add]
  ring

theorem exists_quadratic_mobiusLinear_zero [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1))
    {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 2 F = F) (hG : homogSqPart 2 G = G)
    (hdef : ∀ e k, pairConsecDefect r F G e k = 0) :
    ∃ c : Fin 6 → K,
      F + homogSqPart 2 (mobiusLevel (levelLo c) (linPolySegre r)) = 0 ∧
      G + homogSqPart 2 (mobiusLevel (levelUp c) (linPolySegre r)) = 0 := by
  obtain ⟨c, hgf⟩ := exists_quadratic_gaugeFixed hr hF hG
  refine ⟨c, ?_⟩
  have hrvec : r = ![r 0, r 1, r 2, 1] := by
    funext i
    fin_cases i <;> simp [hr3]
  refine pair_deg2_eq_zero_of_ne_diag (hr 0) (hr 1) (hr 2) hne ?_ ?_ hgf ?_
  · rw [homogSqPart_add, hF, homogSqPart_homogSqPart]
  · rw [homogSqPart_add, hG, homogSqPart_homogSqPart]
  · intro e k
    rw [← hrvec, pairConsecDefect_add, hdef e k,
      mobiusLinear_homog2_pairKernel r c e k, zero_add]

theorem coeff_mobiusLinear_homog2 (r : Fin 4 → K) (a : Vertex 4 → K)
    {u v : Vertex 4} (huv : u ≠ v) :
    (homogSqPart 2 (mobiusLevel a (linPolySegre r))).coeff (sqExp {u, v}) =
      a v * segreGrad r (vtxBit u) + a u * segreGrad r (vtxBit v) := by
  have hz : (linPolySegre r).coeff (sqExp {u, v}) = 0 := by
    have hh := congrArg (fun P : MvPolynomial (Vertex 4) K ↦ P.coeff (sqExp {u, v}))
      (homogSqPart_linPolySegre_eq_zero r (by decide : 2 ≠ 1))
    rw [coeff_homogSqPart_sqExp, ite_eq_left (Finset.card_pair huv)] at hh
    simpa using hh
  rw [coeff_homogSqPart_sqExp, ite_eq_left (Finset.card_pair huv),
    coeff_mobiusLevel_pair _ (eval_zero_linPolySegre r) huv, hz, zero_add]
  simp only [← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPolySegre]

theorem quadraticKernelClassification [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1)) : QuadraticKernelClassification r := by
  intro F G h
  let f := denormalize r F
  let g := denormalize r G
  have hf : homogSqPart 2 f = f := denormalize_homogeneous h.lower
  have hg : homogSqPart 2 g = g := denormalize_homogeneous h.upper
  have hker : NormalizedPairKernel r 2 (normalize r f) (normalize r g) := by
    simpa only [f, g, normalize_denormalize hr] using h
  have hdef := pairConsecDefect_of_normalizedPairKernel hr (by decide : 1 ≤ 2) hg hker
  obtain ⟨c, hlo, -⟩ := exists_quadratic_mobiusLinear_zero hr hr3 hne hf hg hdef
  refine ⟨fun i ↦ -c i.castSucc, ?_⟩
  intro v w hvw
  let u := vertexEquivCube.symm v
  let t := vertexEquivCube.symm w
  have hut : u ≠ t := vertexEquivCube.symm.injective.ne hvw
  have he := congrArg (fun P : MvPolynomial (Vertex 4) K ↦ P.coeff (sqExp {u, t})) hlo
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_mobiusLinear_homog2 r (levelLo c) hut, AddMonoidAlgebra.coeff_zero,
    levelLo_eq_layerIndex, segreGrad_eq_segreWeight, u, t,
    Equiv.apply_symm_apply] at he
  simp at he
  have hn := coeff_normalize_pair (r := r) hf hut rfl
  simp only [f, normalize_denormalize hr, u, t, Equiv.apply_symm_apply] at hn
  rw [hn]
  change f.coeff (sqExp {u, t}) / (segreWeight r v * segreWeight r w) =
    -c (layerIndex v).castSucc / segreWeight r v + -c (layerIndex w).castSucc / segreWeight r w
  linear_combination (norm := (field_simp [segreWeight_ne_zero hr v, segreWeight_ne_zero hr w]; ring))
    (1 / (segreWeight r v * segreWeight r w)) * he

theorem offdiag_normalized_cubic [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1))
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    ∃ c : K, F = C c * esymm CubeVertex K 3 ∧ G = C c * esymm CubeVertex K 3 ∧
      ∀ i : Fin 4, (r i ^ 2 - 1) * c = 0 := by
  have hi : ¬ ((r 0)⁻¹ = 1 ∧ (r 1)⁻¹ = 1 ∧ (r 2)⁻¹ = 1) := by
    simpa only [inv_eq_one] using hne
  exact offdiag_cubic_eq_e3 hr hr3 (quadraticKernelClassification hr hr3 hne)
    (quadraticKernelClassification (fun i ↦ inv_ne_zero (hr i)) (by simp [hr3]) hi) h

theorem offdiag_normalized_ge4 [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1))
    {d : ℕ} (hd : 4 ≤ d) {F G : MvPolynomial CubeVertex K}
    (h : NormalizedPairKernel r d F G) : F = 0 ∧ G = 0 := by
  have hi : ¬ ((r 0)⁻¹ = 1 ∧ (r 1)⁻¹ = 1 ∧ (r 2)⁻¹ = 1) := by
    simpa only [inv_eq_one] using hne
  refine pair_deg_ge_four_zero hr ?_ ?_ hd h
  · intro A B hAB
    obtain ⟨c, hc, -⟩ := offdiag_normalized_cubic hr hr3 hne hAB
    exact ⟨c, 0, by simpa using hc⟩
  · intro A B hAB
    obtain ⟨c, hc, -⟩ := offdiag_normalized_cubic (fun i ↦ inv_ne_zero (hr i))
      (by simp [hr3]) hi hAB
    exact ⟨c, 0, by simpa using hc⟩

theorem pair_ge4_injective_of_ne_diag [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1))
    {d : ℕ} (hd : 4 ≤ d) {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart d F = F) (hG : homogSqPart d G = G)
    (hdef : ∀ e k, pairConsecDefect r F G e k = 0) : F = 0 ∧ G = 0 := by
  have hN := normalizedPairKernel_of_pairConsecDefect hr (by omega : 1 ≤ d) hF hG hdef
  obtain ⟨hf, hg⟩ := offdiag_normalized_ge4 hr hr3 hne hd hN
  exact ⟨(normalize_eq_zero_iff hr F).mp hf, (normalize_eq_zero_iff hr G).mp hg⟩

theorem normalized_cubic_zero_of_open [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hopen : ¬ (∀ i : Fin 4, r i = 1 ∨ r i = -1))
    {F G : MvPolynomial CubeVertex K} (h : NormalizedPairKernel r 3 F G) :
    F = 0 ∧ G = 0 := by
  have hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1) := by
    rintro ⟨h0, h1, h2⟩
    apply hopen
    intro i
    fin_cases i
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inl hr3
  obtain ⟨c, hF, hG, hc⟩ := offdiag_normalized_cubic hr hr3 hne h
  have hc0 : c = 0 := by
    by_contra hn
    apply hopen
    intro i
    have hi : r i ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (hc i)).resolve_right hn)
    exact sq_eq_one_iff.mp hi
  exact ⟨by simpa [hc0] using hF, by simpa [hc0] using hG⟩

theorem pair_deg3_eq_zero_of_open_torus [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0)
    (hopen : ¬ (∀ i : Fin 4, r i = r 3 ∨ r i = -r 3))
    {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 3 F = F) (hG : homogSqPart 3 G = G)
    (hdef : ∀ e k, pairConsecDefect r F G e k = 0) : F = 0 ∧ G = 0 := by
  let r' : Fin 4 → K := fun i ↦ (r 3)⁻¹ * r i
  have hr' : ∀ i, r' i ≠ 0 := fun i ↦ mul_ne_zero (inv_ne_zero (hr 3)) (hr i)
  have hr3' : r' 3 = 1 := inv_mul_cancel₀ (hr 3)
  have hopen' : ¬ (∀ i : Fin 4, r' i = 1 ∨ r' i = -1) := by
    intro h
    apply hopen
    intro i
    rcases h i with hi | hi
    · left
      simpa only [r', ← mul_assoc, mul_inv_cancel₀ (hr 3), one_mul, mul_one] using
        congrArg (fun z : K ↦ r 3 * z) hi
    · right
      simpa only [r', ← mul_assoc, mul_inv_cancel₀ (hr 3), one_mul, mul_neg_one] using
        congrArg (fun z : K ↦ r 3 * z) hi
  obtain ⟨hF', hG', hdef', hbackF, hbackG⟩ :=
    pairConsecDefect_scale (c := (r 3)⁻¹) (inv_ne_zero (hr 3)) (by decide : 1 ≤ 3) hF hG hdef
  have hN := normalizedPairKernel_of_pairConsecDefect hr' (by decide : 1 ≤ 3) hF' hG' hdef'
  obtain ⟨hf, hg⟩ := normalized_cubic_zero_of_open hr' hr3' hopen' hN
  exact ⟨hbackF ((normalize_eq_zero_iff hr' _).mp hf),
    hbackG ((normalize_eq_zero_iff hr' _).mp hg)⟩

theorem denormalize_normalize [CharZero K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (F : MvPolynomial (Vertex 4) K) : denormalize r (normalize r F) = F := by
  apply MvPolynomial.funext
  intro x
  simp [eval_denormalize, eval_normalize, segreWeight_ne_zero hr]

theorem e3Segre_eq_denormalize_esymm (r : Fin 4 → K) :
    e3Segre r = denormalize r (esymm CubeVertex K 3) := by
  rw [denormalize, rename_esymm CubeVertex K 3 vertexEquivCube.symm]
  unfold e3Segre diagScale esymm
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  conv_rhs => rw [map_prod]
  simp only [aeval_X, Finset.prod_mul_distrib, ← map_prod,
    segreGrad_eq_segreWeight]

theorem denormalize_C_mul (r : Fin 4 → K) (c : K) (F : MvPolynomial CubeVertex K) :
    denormalize r (C c * F) = C c * denormalize r F := by
  simp [denormalize, diagScale, map_mul]

theorem pair_cubic_eq_e3_of_ne_diag [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1))
    {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 3 F = F) (hG : homogSqPart 3 G = G)
    (hdef : ∀ e k, pairConsecDefect r F G e k = 0) :
    ∃ c : K, F = C c * e3Segre r ∧ G = C c * e3Segre r := by
  have hN := normalizedPairKernel_of_pairConsecDefect hr (by decide : 1 ≤ 3) hF hG hdef
  obtain ⟨c, hf, hg, -⟩ := offdiag_normalized_cubic hr hr3 hne hN
  refine ⟨c, ?_, ?_⟩
  · have he := congrArg (denormalize r) hf
    rw [denormalize_normalize hr, denormalize_C_mul, ← e3Segre_eq_denormalize_esymm] at he
    exact he
  · have he := congrArg (denormalize r) hg
    rw [denormalize_normalize hr, denormalize_C_mul, ← e3Segre_eq_denormalize_esymm] at he
    exact he

theorem pair_cubic_zero_of_col559 [CharZero K] {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1))
    {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 3 F = F) (hG : homogSqPart 3 G = G)
    (h559 : yLo3 r F 559 = 0) (hdef : ∀ e k, pairConsecDefect r F G e k = 0) :
    F = 0 ∧ G = 0 := by
  obtain ⟨c, hf, hg⟩ := pair_cubic_eq_e3_of_ne_diag hr hr3 hne hF hG hdef
  have hz : yLo3 r (F - C c * e3Segre r) 559 = 0 := by
    rw [hf, sub_self]
    simp [yLo3]
  have hy := yLo3_sub_e3Segre hr F c (by decide : 559 < 560)
  rw [hz, h559, zero_sub] at hy
  have hc : c = 0 := neg_eq_zero.mp hy.symm
  exact ⟨by simpa [hc] using hf, by simpa [hc] using hg⟩

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
