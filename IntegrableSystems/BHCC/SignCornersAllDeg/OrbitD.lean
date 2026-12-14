module

public import IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify
public import IntegrableSystems.BHCC.SignCornersAllDeg.JetBridge
public import IntegrableSystems.BHCC.SignCornersAllDeg.HighDegBridge
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.D.Deg2
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.D.D3_AP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.D.D3_AM
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.D.D4_AP
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.D.D4_AM

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllMinusAllDeg.FaceBridge
open IntegrableSystems.BHCC.AllMinusAllDeg.Deg23Verify
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify

/-! ## Orbit `D` (`sMask = 10`) -/

def s_D : Fin 4 → Bool := maskToSign 10

private theorem sMixed_D : sMixed s_D := by
  exact ⟨1, by decide⟩

private theorem sProd_D {K : Type*} [CommRing K] : sProd (R := K) s_D = 1 := by
  unfold sProd s_D; rw [Fin.prod_univ_four]
  have h0 : maskToSign 10 0 = false := rfl
  have h1 : maskToSign 10 1 = true := rfl
  have h2 : maskToSign 10 2 = false := rfl
  have h3 : maskToSign 10 3 = true := rfl
  simp [h0, h1, h2, h3]

theorem ker_defectSign_D_deg2 {K : Type*} [Field K] [CharZero K]
    (H : MvPolynomial (Vertex 4) K)
    (hH : homogSqPart 2 H = H)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_D H z m = 0) :
    ∃ t : K, H = C t * mobQuadSign s_D := by
  refine ker_defectSign_deg2_of_cert 10 0 (by decide) ?_
    Certs.D.Deg2.deg2Sign_injective H hH hdef
  have hpair : allPairs16.getD 0 (0, 0) = (0, 1) := rfl
  rw [hpair]
  have hg1 : signGrad (R := K) (maskToSign 10) (maskToV4 0) = 1 := by
    have h := signGrad_map (Int.castRingHom K) (maskToSign 10) (maskToV4 0)
    have hz : signGrad (R := ℤ) (maskToSign 10) (maskToV4 0) = 1 := by decide
    rw [hz] at h; simpa using h.symm
  have hg2 : signGrad (R := K) (maskToSign 10) (maskToV4 1) = 1 := by
    have h := signGrad_map (Int.castRingHom K) (maskToSign 10) (maskToV4 1)
    have hz : signGrad (R := ℤ) (maskToSign 10) (maskToV4 1) = 1 := by decide
    rw [hz] at h; simpa using h.symm
  dsimp only; rw [hg1, hg2]; norm_num

set_option maxRecDepth 20000 in
private theorem deg3_ker_delta_D_injective {K : Type*} [Field K] [CharZero K]
    (f : V 3 K) (hf : f ∈ LinearMap.ker (deltaStep 2 (R := K)))
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_D (toMvPoly 3 f) z m = 0) :
    f = 0 :=
  ker_delta_eq_zero_of_two_blocks (by omega) (defectSignLinearMap K s_D 3)
    (defectSignLinearMap_actAnti4 s_D 3)
    (fun k : Fin Certs.D.D3_AP.N ↦ antiBasisVec 3 false (Certs.D.D3_AP.basis.getD k.val []))
    (fun k : Fin Certs.D.D3_AM.N ↦ antiBasisVec 3 true (Certs.D.D3_AM.basis.getD k.val []))
    (anti_ker_all rfl Certs.D.D3_AP.basis_nodup_ok)
    (anti_ker_all rfl Certs.D.D3_AM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actAnti4_antiBasisVec (K := K) 3 false (Certs.D.D3_AP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_antiBasisVec (K := K) 3 true (Certs.D.D3_AM.basis.getD k.val []))
    (block_sign2_injective_to_linear rfl Certs.D.D3_AP.basis_nodup_ok Certs.D.D3_AP.block_injective)
    (block_sign2_injective_to_linear rfl Certs.D.D3_AM.basis_nodup_ok Certs.D.D3_AM.block_injective)
    (by decide)
    f hf (by ext z m; exact hdef z m)

theorem ker_defectSign_D_deg3 {K : Type*} [Field K] [CharZero K]
    (C3 : MvPolynomial (Vertex 4) K)
    (hC3 : homogSqPart 3 C3 = C3)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_D C3 z m = 0) :
    ∃ κ : K, C3 = C κ * elemSymSign s_D 3 := by
  have hinf : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hdelta_def : ∀ (z : InitialData 4 K) (m : Fin 4),
      defectSign s_D (toMvPoly 2 (deltaStep 2 (ofMvPoly 3 C3))) z m = 0 := by
    intro z m
    rw [toMvPoly_deltaStep, toMvPoly_ofMvPoly, hC3]
    exact defectSign_delta_of_zero sMixed_D hdef z m
  obtain ⟨t, ht⟩ := ker_defectSign_D_deg2 (toMvPoly 2 (deltaStep 2 (ofMvPoly 3 C3)))
    (by rw [← toMvPoly_ofMvPoly, ofMvPoly_toMvPoly]) hdelta_def
  let κ : K := -t
  let f : V 3 K := ofMvPoly 3 C3 - κ • ofMvPoly 3 (elemSymSign s_D 3)
  have hf_ker : f ∈ LinearMap.ker (deltaStep 2 (R := K)) := by
    rw [LinearMap.mem_ker]; simp only [f, map_sub, map_smul, deltaStep_elemSymSign_three sMixed_D]
    have hof := congrArg (ofMvPoly 2) ht
    rw [ofMvPoly_toMvPoly, ← smul_eq_C_mul, map_smul] at hof
    rw [hof]; simp [κ]
  have hf_def : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_D (toMvPoly 3 f) z m = 0 := by
    intro z m
    simp only [f, map_sub, map_smul, toMvPoly_ofMvPoly, hC3, homogSqPart_elemSymSign, ite_true,
      defectSign_sub, defectSign_smul, hdef z m, defectSign_elemSymSign_three s_D z m, mul_zero, sub_self]
  have hf0 : f = 0 := deg3_ker_delta_D_injective f hf_ker hf_def
  refine ⟨κ, ?_⟩
  have hsub0 : ofMvPoly 3 C3 = κ • ofMvPoly 3 (elemSymSign s_D 3) := sub_eq_zero.mp hf0
  have hmv := congrArg (toMvPoly 3) hsub0
  simpa [toMvPoly_ofMvPoly, hC3, homogSqPart_elemSymSign, smul_eq_C_mul] using hmv

set_option maxRecDepth 20000 in
private theorem deg4_D_injective {K : Type*} [Field K] [CharZero K]
    (f : V 4 K)
    (hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s_D 3)})
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_D (toMvPoly 4 f) z m = 0) :
    f = 0 :=
  deg4_eq_zero_of_two_blocks_pos sMixed_D sProd_D
    (defectSignLinearMap K s_D 4)
    (defectSignLinearMap_actAnti4 s_D 4)
    (fun k : Fin Certs.D.D4_AP.N0 ↦ antiBasisVec 4 false (Certs.D.D4_AP.basis.getD k.val []))
    (fun k : Fin Certs.D.D4_AM.N ↦ antiBasisVec 4 true (Certs.D.D4_AM.basis.getD k.val []))
    (anti_ker_all rfl Certs.D.D4_AP.basis_nodup_ok)
    (anti_ker_all rfl Certs.D.D4_AM.basis_nodup_ok)
    (fun k ↦ by simpa [signInt] using actAnti4_antiBasisVec (K := K) 4 false (Certs.D.D4_AP.basis.getD k.val []))
    (fun k ↦ by simpa [signInt] using actAnti4_antiBasisVec (K := K) 4 true (Certs.D.D4_AM.basis.getD k.val []))
    (block_sign2_withF0_injective_to_linear rfl Certs.D.D4_AP.basis_nodup_ok Certs.D.D4_AP.block_injective)
    (block_sign2_injective_to_linear rfl Certs.D.D4_AM.basis_nodup_ok Certs.D.D4_AM.block_injective)
    (by decide)
    f hspan (by ext z m; exact hdef z m)

theorem defectSign_D_injective_of_ge_four {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 4 ≤ d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_D F z m = 0) :
    F = 0 := by
  by_cases hd4 : d = 4
  · subst hd4
    have hf_eq : toMvPoly 4 (ofMvPoly 4 F) = F := by rw [toMvPoly_ofMvPoly, hF]
    set f : V 4 K := ofMvPoly 4 F
    have hf : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s_D (toMvPoly 4 f) z m = 0 := by
      simpa [hf_eq] using hdef
    have hdelta_def : ∀ (z : InitialData 4 K) (k : Fin 4),
        defectSign s_D (toMvPoly 3 (deltaStep 3 f)) z k = 0 := by
      intro z k; rw [toMvPoly_deltaStep]
      have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
      exact defectSign_delta_of_zero sMixed_D hf z k
    have hspan : deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s_D 3)} := by
      obtain ⟨κ, hκ⟩ := ker_defectSign_D_deg3 (toMvPoly 3 (deltaStep 3 f))
        (by rw [← toMvPoly_ofMvPoly, ofMvPoly_toMvPoly]) hdelta_def
      rw [Submodule.mem_span_singleton]; refine ⟨κ, ?_⟩
      have hof := congrArg (ofMvPoly 3) hκ
      rw [ofMvPoly_toMvPoly, ← smul_eq_C_mul, map_smul] at hof; exact hof.symm
    have hf0 : f = 0 := deg4_D_injective f hspan hf
    rw [← hf_eq, hf0, map_zero]
  · exact defectSign_injective_of_ge_five s_D (by omega) F hF hdef

theorem classification_D {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s_D v) :
    ∃ t κ : K, P = mobiusTransform t (QSign s_D κ) :=
  signCorner_classification_of_kernel_and_inj s_D
    ker_defectSign_D_deg2 ker_defectSign_D_deg3
    defectSign_D_injective_of_ge_four P hP hc5 h0 hg

end IntegrableSystems.BHCC.SignCornersAllDeg
