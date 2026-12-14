module

public import IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify
public import IntegrableSystems.BHCC.SignCornersAllDeg.JetBridge
public import IntegrableSystems.BHCC.SignCornersAllDeg.HighDegBridge
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.Deg2
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D3_PP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D3_PM
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D3_MP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D3_MM
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D4_PP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D4_PM
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D4_MP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.E.D4_MM
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.Deg2
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PM
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_MP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_MM

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify

/-! ## Orbit `E` (`sMask = 6`) -/

def s_E : Fin 4 → Bool := maskToSign 6

private theorem sMixed_E : sMixed s_E := by
  exact ⟨1, by decide⟩

private theorem sRev_E : sRev s_E = s_E := by
  funext k; fin_cases k <;> decide

private theorem sProd_E {K : Type*} [CommRing K] : sProd (R := K) s_E = 1 := by
  unfold sProd s_E; rw [Fin.prod_univ_four]
  have h0 : maskToSign 6 0 = false := rfl
  have h1 : maskToSign 6 1 = true := rfl
  have h2 : maskToSign 6 2 = true := rfl
  have h3 : maskToSign 6 3 = false := rfl
  simp [h0, h1, h2, h3]

theorem ker_defectSign_E_deg2 {K : Type*} [Field K] [CharZero K]
    (H : MvPolynomial (Vertex 4) K)
    (hH : homogSqPart 2 H = H)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_E H z m = 0) :
    ∃ t : K, H = C t * mobQuadSign s_E := by
  refine ker_defectSign_deg2_of_cert 6 0 (by decide) ?_
    Certs.E.Deg2.deg2Sign_injective H hH hdef
  have hpair : allPairs16.getD 0 (0, 0) = (0, 1) := rfl
  rw [hpair]
  have hg1 : signGrad (R := K) (maskToSign 6) (maskToV4 0) = 1 := by
    have h := signGrad_map (Int.castRingHom K) (maskToSign 6) (maskToV4 0)
    have hz : signGrad (R := ℤ) (maskToSign 6) (maskToV4 0) = 1 := by decide
    rw [hz] at h; simpa using h.symm
  have hg2 : signGrad (R := K) (maskToSign 6) (maskToV4 1) = 1 := by
    have h := signGrad_map (Int.castRingHom K) (maskToSign 6) (maskToV4 1)
    have hz : signGrad (R := ℤ) (maskToSign 6) (maskToV4 1) = 1 := by decide
    rw [hz] at h; simpa using h.symm
  dsimp only; rw [hg1, hg2]; norm_num

set_option maxRecDepth 20000 in
private theorem deg3_ker_delta_E_injective {K : Type*} [Field K] [CharZero K]
    (f : V 3 K) (hf : f ∈ LinearMap.ker (deltaStep 2 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_E (toMvPoly 3 f) z m = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_four_blocks (by omega) (defectSignLinearMap K s_E 3)
    (defectSignLinearMap_actRev4 sRev_E 3) (defectSignLinearMap_actAnti4 s_E 3)
    (fun k : Fin Certs.E.D3_PP.N ↦ symBasisVec 3 false false (Certs.E.D3_PP.basis.getD k.val []))
    (fun k : Fin Certs.E.D3_PM.N ↦ symBasisVec 3 false true (Certs.E.D3_PM.basis.getD k.val []))
    (fun k : Fin Certs.E.D3_MP.N ↦ symBasisVec 3 true false (Certs.E.D3_MP.basis.getD k.val []))
    (fun k : Fin Certs.E.D3_MM.N ↦ symBasisVec 3 true true (Certs.E.D3_MM.basis.getD k.val []))
    (sym_ker_all_sign rfl Certs.E.D3_PP.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.E.D3_PM.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.E.D3_MP.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.E.D3_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 false false (Certs.E.D3_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 false false (Certs.E.D3_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 false true (Certs.E.D3_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 false true (Certs.E.D3_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 true false (Certs.E.D3_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 true false (Certs.E.D3_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 3 true true (Certs.E.D3_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 3 true true (Certs.E.D3_MM.basis.getD k.val []))
    (block_sign4_injective_to_linear rfl Certs.E.D3_PP.basis_nodup_ok Certs.E.D3_PP.block_injective)
    (block_sign4_injective_to_linear rfl Certs.E.D3_PM.basis_nodup_ok Certs.E.D3_PM.block_injective)
    (block_sign4_injective_to_linear rfl Certs.E.D3_MP.basis_nodup_ok Certs.E.D3_MP.block_injective)
    (block_sign4_injective_to_linear rfl Certs.E.D3_MM.basis_nodup_ok Certs.E.D3_MM.block_injective)
    (by decide)
    f hf (by ext z m; exact hdef z m)

theorem ker_defectSign_E_deg3 {K : Type*} [Field K] [CharZero K]
    (C3 : MvPolynomial (Vertex 4) K)
    (hC3 : homogSqPart 3 C3 = C3)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_E C3 z m = 0) :
    ∃ κ : K, C3 = C κ * elemSymSign s_E 3 := by
  have hinf : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hdelta_def : ∀ (z : InitialData 4 K) (m : Fin 4),
      defectSign s_E (toMvPoly 2 (deltaStep 2 (ofMvPoly 3 C3))) z m = 0 := by
    intro z m
    rw [toMvPoly_deltaStep, toMvPoly_ofMvPoly, hC3]
    exact defectSign_delta_of_zero sMixed_E hdef z m
  obtain ⟨t, ht⟩ := ker_defectSign_E_deg2 (toMvPoly 2 (deltaStep 2 (ofMvPoly 3 C3)))
    (by rw [← toMvPoly_ofMvPoly, ofMvPoly_toMvPoly]) hdelta_def
  let κ : K := -t
  let f : V 3 K := ofMvPoly 3 C3 - κ • ofMvPoly 3 (elemSymSign s_E 3)
  have hf_ker : f ∈ LinearMap.ker (deltaStep 2 (R := K)) := by
    rw [LinearMap.mem_ker]; simp only [f, map_sub, map_smul, deltaStep_elemSymSign_three sMixed_E]
    have hof := congrArg (ofMvPoly 2) ht
    rw [ofMvPoly_toMvPoly, ← smul_eq_C_mul, map_smul] at hof
    rw [hof]; simp [κ]
  have hf_def : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_E (toMvPoly 3 f) z m = 0 := by
    intro z m
    simp only [f, map_sub, map_smul, toMvPoly_ofMvPoly, hC3, homogSqPart_elemSymSign, ite_true,
      defectSign_sub, defectSign_smul, hdef z m, defectSign_elemSymSign_three s_E z m, mul_zero, sub_self]
  have hf0 : f = 0 := deg3_ker_delta_E_injective f hf_ker hf_def
  refine ⟨κ, ?_⟩
  have hsub0 : ofMvPoly 3 C3 = κ • ofMvPoly 3 (elemSymSign s_E 3) := sub_eq_zero.mp hf0
  have hmv := congrArg (toMvPoly 3) hsub0
  simpa [toMvPoly_ofMvPoly, hC3, homogSqPart_elemSymSign, smul_eq_C_mul] using hmv

set_option maxRecDepth 20000 in
private theorem deg4_E_injective {K : Type*} [Field K] [CharZero K]
    (f : V 4 K)
    (hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s_E 3)})
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_E (toMvPoly 4 f) z m = 0) :
    f = 0 :=
  deg4_eq_zero_of_four_blocks_sign sMixed_E sRev_E sProd_E
    (defectSignLinearMap K s_E 4)
    (defectSignLinearMap_actRev4 sRev_E 4) (defectSignLinearMap_actAnti4 s_E 4)
    (fun k : Fin Certs.E.D4_PP.N0 ↦ symBasisVec 4 false false (Certs.E.D4_PP.basis.getD k.val []))
    (fun k : Fin Certs.E.D4_PM.N ↦ symBasisVec 4 false true (Certs.E.D4_PM.basis.getD k.val []))
    (fun k : Fin Certs.E.D4_MP.N ↦ symBasisVec 4 true false (Certs.E.D4_MP.basis.getD k.val []))
    (fun k : Fin Certs.E.D4_MM.N ↦ symBasisVec 4 true true (Certs.E.D4_MM.basis.getD k.val []))
    (sym_ker_all_sign rfl Certs.E.D4_PP.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.E.D4_PM.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.E.D4_MP.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.E.D4_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false false (Certs.E.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false false (Certs.E.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false true (Certs.E.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false true (Certs.E.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true false (Certs.E.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true false (Certs.E.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true true (Certs.E.D4_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true true (Certs.E.D4_MM.basis.getD k.val []))
    (block_sign4_withF0_injective_to_linear rfl Certs.E.D4_PP.basis_nodup_ok Certs.E.D4_PP.block_injective)
    (block_sign4_injective_to_linear rfl Certs.E.D4_PM.basis_nodup_ok Certs.E.D4_PM.block_injective)
    (block_sign4_injective_to_linear rfl Certs.E.D4_MP.basis_nodup_ok Certs.E.D4_MP.block_injective)
    (block_sign4_injective_to_linear rfl Certs.E.D4_MM.basis_nodup_ok Certs.E.D4_MM.block_injective)
    (by decide)
    f hspan (by ext z m; exact hdef z m)

theorem defectSign_E_injective_of_ge_four {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 4 ≤ d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_E F z m = 0) :
    F = 0 := by
  by_cases hd4 : d = 4
  · subst hd4
    have hf_eq : toMvPoly 4 (ofMvPoly 4 F) = F := by rw [toMvPoly_ofMvPoly, hF]
    set f : V 4 K := ofMvPoly 4 F
    have hf : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_E (toMvPoly 4 f) z m = 0 := by
      simpa [hf_eq] using hdef
    have hdelta_def : ∀ (z : InitialData 4 K) (k : Fin 4),
        defectSign s_E (toMvPoly 3 (deltaStep 3 f)) z k = 0 := by
      intro z k; rw [toMvPoly_deltaStep]
      have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
      exact defectSign_delta_of_zero sMixed_E hf z k
    have hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s_E 3)} := by
      obtain ⟨κ, hκ⟩ := ker_defectSign_E_deg3 (toMvPoly 3 (deltaStep 3 f))
        (by rw [← toMvPoly_ofMvPoly, ofMvPoly_toMvPoly]) hdelta_def
      rw [Submodule.mem_span_singleton]; refine ⟨κ, ?_⟩
      have hof := congrArg (ofMvPoly 3) hκ
      rw [ofMvPoly_toMvPoly, ← smul_eq_C_mul, map_smul] at hof; exact hof.symm
    have hf0 : f = 0 := deg4_E_injective f hspan hf
    rw [← hf_eq, hf0, map_zero]
  · exact defectSign_injective_of_ge_five s_E (by omega) F hF hdef

theorem classification_E {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s_E v) :
    ∃ t κ : K, P = mobiusTransform t (QSign s_E κ) :=
  signCorner_classification_of_kernel_and_inj s_E
    ker_defectSign_E_deg2 ker_defectSign_E_deg3
    defectSign_E_injective_of_ge_four P hP hc5 h0 hg

/-! ## Orbit `Ep` (`sMask = 9`) -/

def s_Ep : Fin 4 → Bool := maskToSign 9

private theorem sMixed_Ep : sMixed s_Ep := by
  exact ⟨0, by decide⟩

private theorem sRev_Ep : sRev s_Ep = s_Ep := by
  funext k; fin_cases k <;> decide

private theorem sProd_Ep {K : Type*} [CommRing K] : sProd (R := K) s_Ep = 1 := by
  unfold sProd s_Ep; rw [Fin.prod_univ_four]
  have h0 : maskToSign 9 0 = true := rfl
  have h1 : maskToSign 9 1 = false := rfl
  have h2 : maskToSign 9 2 = false := rfl
  have h3 : maskToSign 9 3 = true := rfl
  simp [h0, h1, h2, h3]

private theorem s_Ep_eq_sNeg : s_Ep = sNeg s_E := by
  funext k; fin_cases k <;> decide

theorem ker_defectSign_Ep_deg2 {K : Type*} [Field K] [CharZero K]
    (H : MvPolynomial (Vertex 4) K)
    (hH : homogSqPart 2 H = H)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_Ep H z m = 0) :
    ∃ t : K, H = C t * mobQuadSign s_Ep := by
  refine ker_defectSign_deg2_of_cert 9 1 (by decide) ?_
    Certs.Ep.Deg2.deg2Sign_injective H hH hdef
  have hpair : allPairs16.getD 1 (0, 0) = (0, 2) := rfl
  rw [hpair]
  have hg1 : signGrad (R := K) (maskToSign 9) (maskToV4 0) = 1 := by
    have h := signGrad_map (Int.castRingHom K) (maskToSign 9) (maskToV4 0)
    have hz : signGrad (R := ℤ) (maskToSign 9) (maskToV4 0) = 1 := by decide
    rw [hz] at h; simpa using h.symm
  have hg2 : signGrad (R := K) (maskToSign 9) (maskToV4 2) = 1 := by
    have h := signGrad_map (Int.castRingHom K) (maskToSign 9) (maskToV4 2)
    have hz : signGrad (R := ℤ) (maskToSign 9) (maskToV4 2) = 1 := by decide
    rw [hz] at h; simpa using h.symm
  dsimp only; rw [hg1, hg2]; norm_num

theorem ker_defectSign_Ep_deg3 {K : Type*} [Field K] [CharZero K]
    (C3 : MvPolynomial (Vertex 4) K)
    (hC3 : homogSqPart 3 C3 = C3)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_Ep C3 z m = 0) :
    ∃ κ : K, C3 = C κ * elemSymSign s_Ep 3 := by
  rw [s_Ep_eq_sNeg] at hdef ⊢
  exact ker_defectSign_sNeg_deg3 s_E ker_defectSign_E_deg3 C3 hC3 hdef

set_option maxRecDepth 20000 in
private theorem deg4_Ep_injective {K : Type*} [Field K] [CharZero K]
    (f : V 4 K)
    (hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s_Ep 3)})
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_Ep (toMvPoly 4 f) z m = 0) :
    f = 0 :=
  deg4_eq_zero_of_four_blocks_sign sMixed_Ep sRev_Ep sProd_Ep
    (defectSignLinearMap K s_Ep 4)
    (defectSignLinearMap_actRev4 sRev_Ep 4) (defectSignLinearMap_actAnti4 s_Ep 4)
    (fun k : Fin Certs.Ep.D4_PP.N0 ↦ symBasisVec 4 false false (Certs.Ep.D4_PP.basis.getD k.val []))
    (fun k : Fin Certs.Ep.D4_PM.N ↦ symBasisVec 4 false true (Certs.Ep.D4_PM.basis.getD k.val []))
    (fun k : Fin Certs.Ep.D4_MP.N ↦ symBasisVec 4 true false (Certs.Ep.D4_MP.basis.getD k.val []))
    (fun k : Fin Certs.Ep.D4_MM.N ↦ symBasisVec 4 true true (Certs.Ep.D4_MM.basis.getD k.val []))
    (sym_ker_all_sign rfl Certs.Ep.D4_PP.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.Ep.D4_PM.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.Ep.D4_MP.basis_nodup_ok)
    (sym_ker_all_sign rfl Certs.Ep.D4_MM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false false (Certs.Ep.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false false (Certs.Ep.D4_PP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 false true (Certs.Ep.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 false true (Certs.Ep.D4_PM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true false (Certs.Ep.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true false (Certs.Ep.D4_MP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actRev4_symBasisVec (K := K) 4 true true (Certs.Ep.D4_MM.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_symBasisVec (K := K) 4 true true (Certs.Ep.D4_MM.basis.getD k.val []))
    (block_sign4_withF0_injective_to_linear rfl Certs.Ep.D4_PP.basis_nodup_ok Certs.Ep.D4_PP.block_injective)
    (block_sign4_injective_to_linear rfl Certs.Ep.D4_PM.basis_nodup_ok Certs.Ep.D4_PM.block_injective)
    (block_sign4_injective_to_linear rfl Certs.Ep.D4_MP.basis_nodup_ok Certs.Ep.D4_MP.block_injective)
    (block_sign4_injective_to_linear rfl Certs.Ep.D4_MM.basis_nodup_ok Certs.Ep.D4_MM.block_injective)
    (by decide)
    f hspan (by ext z m; exact hdef z m)

theorem defectSign_Ep_injective_of_ge_four {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 4 ≤ d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_Ep F z m = 0) :
    F = 0 := by
  by_cases hd4 : d = 4
  · subst hd4
    have hf_eq : toMvPoly 4 (ofMvPoly 4 F) = F := by rw [toMvPoly_ofMvPoly, hF]
    set f : V 4 K := ofMvPoly 4 F
    have hf : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_Ep (toMvPoly 4 f) z m = 0 := by
      simpa [hf_eq] using hdef
    have hdelta_def : ∀ (z : InitialData 4 K) (k : Fin 4),
        defectSign s_Ep (toMvPoly 3 (deltaStep 3 f)) z k = 0 := by
      intro z k; rw [toMvPoly_deltaStep]
      have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
      exact defectSign_delta_of_zero sMixed_Ep hf z k
    have hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s_Ep 3)} := by
      obtain ⟨κ, hκ⟩ := ker_defectSign_Ep_deg3 (toMvPoly 3 (deltaStep 3 f))
        (by rw [← toMvPoly_ofMvPoly, ofMvPoly_toMvPoly]) hdelta_def
      rw [Submodule.mem_span_singleton]; refine ⟨κ, ?_⟩
      have hof := congrArg (ofMvPoly 3) hκ
      rw [ofMvPoly_toMvPoly, ← smul_eq_C_mul, map_smul] at hof; exact hof.symm
    have hf0 : f = 0 := deg4_Ep_injective f hspan hf
    rw [← hf_eq, hf0, map_zero]
  · exact defectSign_injective_of_ge_five s_Ep (by omega) F hF hdef

theorem classification_Ep {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s_Ep v) :
    ∃ t κ : K, P = mobiusTransform t (QSign s_Ep κ) :=
  signCorner_classification_of_kernel_and_inj s_Ep
    ker_defectSign_Ep_deg2 ker_defectSign_Ep_deg3
    defectSign_Ep_injective_of_ge_four P hP hc5 h0 hg

end IntegrableSystems.BHCC.SignCornersAllDeg
