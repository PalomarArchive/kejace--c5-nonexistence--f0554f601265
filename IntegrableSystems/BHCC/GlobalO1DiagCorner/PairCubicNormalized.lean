module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCubicKernel

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.ConstBgAllDeg
open IntegrableSystems.BHCC.QuadricCert
open GlobalO1Branch1.DirectBridge GlobalO1Branch1.LayeredDerivatives

variable {K : Type*} [Field K] [CharZero K]

theorem normalize_one (F : MvPolynomial (Vertex 4) K) :
    GlobalO1Branch1.DirectBridge.normalize (fun _ ↦ 1) F = rename vertexEquivCube F := by
  apply MvPolynomial.funext
  intro x
  simp [eval_normalize, eval_rename, segreWeight, Function.comp_def]

theorem majority_image (S : Finset (Vertex 4)) :
    (majority (S.image vertexEquivCube)).card = majWeightSet S := by
  simp [majority, majWeightSet, Finset.filter_image,
    Finset.card_image_of_injective _ vertexEquivCube.injective]

theorem normalize_maj2Lo : GlobalO1Branch1.DirectBridge.normalize (fun _ ↦ 1)
    (maj2Lo (R := K)) = majCubic 5 := by
  have hma : homogSqPart 3 (maj2Lo (R := K)) = maj2Lo := by
    unfold homogSqPart
    conv_rhs => unfold maj2Lo
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [coeff_maj2Lo_sqExp, ite_eq_left (Finset.mem_powersetCard.mp hS).2]
  rw [normalize_one]
  have h1 : HomogeneousSquarefreeOn 3 (rename vertexEquivCube (maj2Lo (R := K))) := by
    rw [← normalize_one]
    exact normalize_homogeneous hma
  have h2 := homogeneousSquarefreeOn_majCubic (5 : K)
  have hc (S : Finset (Vertex 4)) (hS : S.card = 3) :
      (rename vertexEquivCube (maj2Lo (R := K))).coeff
          (squarefreeExponent (S.image vertexEquivCube)) =
        (majCubic (5 : K)).coeff (squarefreeExponent (S.image vertexEquivCube)) := by
    rw [← mapDomain_sqExp S, coeff_rename_mapDomain vertexEquivCube vertexEquivCube.injective,
      coeff_maj2Lo_sqExp, ite_eq_left hS]
    rw [mapDomain_sqExp S, coeff_majCubic 5 _
      (by rw [Finset.card_image_of_injective _ vertexEquivCube.injective, hS]), majority_image]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hs : (T.image vertexEquivCube.symm).image vertexEquivCube = T := by
    simp [Finset.image_image, Function.comp_def]
  have he := hc (T.image vertexEquivCube.symm)
    (by rw [Finset.card_image_of_injective _ vertexEquivCube.symm.injective];
        exact (Finset.mem_powersetCard.mp hT).2)
  rw [hs] at he
  rw [he]

theorem pairDefectPlus_of_torus {F G : MvPolynomial (Vertex 4) K}
    (h : ∀ e k, GlobalO1Branch1.pairConsecDefect (fun _ ↦ 1) F G e k = 0) :
    ∀ z i, pairDefectPlus F G z i = 0 := by
  intro z
  apply (pairDefectPlus_zero_iff_consec F G z).mpr
  intro k
  have hg (u : Fin 16) : segreGrad (fun _ ↦ (1 : K)) u = 1 := by simp [segreGrad]
  have hx (j : Fin 5) (b : Bool) : rawFace (fun _ ↦ 1) (linSolPlus z) j b = 0 := by
    simp only [rawFace, hg, one_mul]
    have hbij := Fintype.sum_bijective vtx vtxEquiv.bijective
      (fun u : Fin 16 ↦ linSolPlus z (Fin.insertNth j b (vtx u)))
      (fun v : Vertex 4 ↦ linSolPlus z (Fin.insertNth j b v)) (fun _ ↦ rfl)
    rw [hbij, linSolPlus_face]
  have he := pairConsecDefect_on_assignment h (linSolPlus z) hx k
  change (eval (fun v ↦ linSolPlus z (Fin.insertNth k.castSucc false v)) F -
      eval (fun v ↦ linSolPlus z (Fin.insertNth k.succ false v)) F) +
    (eval (fun v ↦ linSolPlus z (Fin.insertNth k.castSucc true v)) G -
      eval (fun v ↦ linSolPlus z (Fin.insertNth k.succ true v)) G) = 0
  linear_combination he

theorem diagonal_normalized_cubic_span (F G : MvPolynomial CubeVertex K)
    (h : NormalizedPairKernel (fun _ ↦ 1) 3 F G) :
    ∃ a b : K, F = C a * esymm CubeVertex K 3 + C b * majCubic 5 := by
  let f := denormalize (fun _ ↦ 1) F
  let g := denormalize (fun _ ↦ 1) G
  have hr : ∀ _ : Fin 4, (1 : K) ≠ 0 := fun _ ↦ one_ne_zero
  have hf : homogSqPart 3 f = f := denormalize_homogeneous h.lower
  have hg : homogSqPart 3 g = g := denormalize_homogeneous h.upper
  have hN : NormalizedPairKernel (fun _ ↦ 1) 3
      (GlobalO1Branch1.DirectBridge.normalize (fun _ ↦ 1) f)
      (GlobalO1Branch1.DirectBridge.normalize (fun _ ↦ 1) g) := by
    simpa only [f, g, normalize_denormalize hr] using h
  have hd := pairConsecDefect_of_normalizedPairKernel hr (by decide : 1 ≤ 3) hg hN
  obtain ⟨a, b, he⟩ := pair_cubic_span hf hg (pairDefectPlus_of_torus hd)
  have hn := congrArg (GlobalO1Branch1.DirectBridge.normalize (fun _ ↦ (1 : K))) he
  simp only [f, normalize_denormalize hr] at hn
  have hm : rename vertexEquivCube (maj2Lo (R := K)) = majCubic 5 := by
    rw [← normalize_one]
    exact normalize_maj2Lo
  have hs : rename vertexEquivCube (elemSym 3 : MvPolynomial (Vertex 4) K) =
      esymm CubeVertex K 3 := rename_esymm (Vertex 4) K 3 vertexEquivCube
  exact ⟨a, b, by simpa only [normalize_one, map_add, map_mul, rename_C, hs, hm] using hn⟩

end IntegrableSystems.BHCC.GlobalO1DiagCorner
