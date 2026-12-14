module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectOffdiag
public import IntegrableSystems.BHCC.SignCornersAllDeg.Defs

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.SignCornersAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus

private theorem yLo3_559_eq {K : Type*} [Field K] (r : Fin 4 → K) (F : MvPolynomial (Vertex 4) K) :
    yLo3 r F 559 =
      (segreGrad r 13 * segreGrad r 14 * segreGrad r 15)⁻¹ *
        F.coeff (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) := by
  have h559 : tripleIdx3 13 14 15 = 559 := by decide +kernel
  rw [← h559]
  exact yLo3_tripleIdx3 F (by decide) (by decide) (by decide)

private theorem signGrad_eq_segreGrad {K : Type*} [CommRing K] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := K) s v = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := by
  unfold signGrad segreGrad
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [vtx_vtxBit]; cases v i <;> simp

private theorem elemSymSign_three_eq_e3Segre {K : Type*} [CommRing K] (s : Fin 4 → Bool) :
    elemSymSign (R := K) s 3 = e3Segre (fun i ↦ signVal (s i)) := by
  classical
  unfold elemSymSign e3Segre
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1; apply congrArg C
  exact Finset.prod_congr rfl fun v _ ↦ signGrad_eq_segreGrad s v

/-- At any sign corner `s : Fin 4 → Bool`, `(e3Segre r_s, e3Segre r_s)` lies in `ker (pairConsecDefect r_s)`! -/
private theorem pairConsecDefect_e3Segre_signCorner {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (e : Fin 26 → K) (face : Fin 4) :
    pairConsecDefect (fun i ↦ signVal (s i))
      (e3Segre (fun i ↦ signVal (s i))) (e3Segre (fun i ↦ signVal (s i))) e face = 0 := by
  have hQ1 : PairHasFormalCompletion (QSign (R := K) s 1) (QSign (R := K) s 1) :=
    pairHasFormalCompletion_of_same (fun a ha ↦ exists_series_completion_QSign s 1 a ha)
  have hG : ∀ v : Vertex 4, eval 0 (pderiv v (QSign (R := K) s 1)) =
      segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_QSign, signGrad_eq_segreGrad]
  have hdef := pairConsecDefect_eq_zero_of_low_zero (fun i ↦ signVal (s i))
    (degreeOf_QSign_le_one s 1) (degreeOf_QSign_le_one s 1)
    (eval_zero_QSign s 1) (eval_zero_QSign s 1) hG hG hQ1 (by omega : 2 ≤ 3)
    (fun k hk2 hk3 ↦ by
      have hk : k = 2 := by omega
      subst hk; exact ⟨homogSqPart_QSign_two s 1, homogSqPart_QSign_two s 1⟩) e face
  rwa [homogSqPart_QSign_three, map_one, one_mul, elemSymSign_three_eq_e3Segre] at hdef

private theorem pairConsecDefect_sub_smul_e3 {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (α : K) {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ e face, pairConsecDefect (fun i ↦ signVal (s i)) Flo Fup e face = 0)
    (e : Fin 26 → K) (face : Fin 4) :
    pairConsecDefect (fun i ↦ signVal (s i))
      (Flo - C α * e3Segre (fun i ↦ signVal (s i)))
      (Fup - C α * e3Segre (fun i ↦ signVal (s i))) e face = 0 := by
  have h0 := hdef e face
  have h1 := pairConsecDefect_e3Segre_signCorner (K := K) s e face
  unfold pairConsecDefect at h0 h1 ⊢
  dsimp only at h0 h1 ⊢
  simp only [map_sub, map_mul, eval_C]
  linear_combination h0 - α * h1

private theorem deg3_mixed_of_neg_scale {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (h559 : yLo3 (fun i ↦ signVal (s i)) Flo 559 = 0)
    (hdef : ∀ e face, pairConsecDefect (fun i ↦ signVal (s i)) Flo Fup e face = 0)
    (hchart : ∀ {Flo' Fup' : MvPolynomial (Vertex 4) K},
      homogSqPart 3 Flo' = Flo' → homogSqPart 3 Fup' = Fup' →
      yLo3 (fun i ↦ signVal (sNeg s i)) Flo' 559 = 0 →
      (∀ e face, pairConsecDefect (fun i ↦ signVal (sNeg s i)) Flo' Fup' e face = 0) →
      Flo' = 0 ∧ Fup' = 0) :
    Flo = 0 ∧ Fup = 0 := by
  obtain ⟨hLo', hUp', hdef', hbackL, hbackU⟩ :=
    pairConsecDefect_scale (c := (-1 : K)) (by norm_num) (by omega : 1 ≤ 3) hLo hUp hdef
  have hfn : (fun i : Fin 4 ↦ (-1 : K) * signVal (s i)) = fun i ↦ signVal (sNeg s i) := by
    funext i; simp [sNeg, signVal_not]
  rw [hfn] at hdef'
  have h559' : yLo3 (fun i ↦ signVal (sNeg s i)) (diagScale (fun v ↦ ((-1 : K)⁻¹) ^ weight v) Flo) 559 = 0 := by
    rw [yLo3_559_eq] at h559 ⊢
    have hcoeff : (diagScale (fun v ↦ ((-1 : K)⁻¹) ^ weight v) Flo).coeff
        (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) =
        (∏ v ∈ ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4)), ((-1 : K)⁻¹) ^ weight v) *
          Flo.coeff (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) := by
      have h1 := diagScale_homogSqPart 3 (fun v ↦ ((-1 : K)⁻¹) ^ weight v) Flo
      rw [hLo] at h1
      rw [h1, coeff_sum, Finset.sum_eq_single ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))]
      · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
      · intro T _ hne; rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hne (sqExp_injective h)), mul_zero]
      · intro hnot; exfalso; apply hnot
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [vtx_injective.ne (by decide : (13 : Fin 16) ≠ 14),
            vtx_injective.ne (by decide : (13 : Fin 16) ≠ 15)]),
          Finset.card_pair (vtx_injective.ne (by decide : (14 : Fin 16) ≠ 15))]
    have hr : ∀ i : Fin 4, signVal (R := K) (s i) ≠ 0 := fun i ↦ by cases s i <;> norm_num
    have hne : (segreGrad (fun i ↦ signVal (R := K) (s i)) 13 * segreGrad (fun i ↦ signVal (R := K) (s i)) 14 *
        segreGrad (fun i ↦ signVal (R := K) (s i)) 15)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (mul_ne_zero (pSegreGrad_ne_zero hr 13) (pSegreGrad_ne_zero hr 14))
        (pSegreGrad_ne_zero hr 15))
    have hc0 : Flo.coeff (sqExp ({vtx 13, vtx 14, vtx 15} : Finset (Vertex 4))) = 0 :=
      (mul_eq_zero.mp h559).resolve_left hne
    rw [hcoeff, hc0, mul_zero, mul_zero]
  obtain ⟨h0, h1⟩ := hchart hLo' hUp' h559' hdef'
  exact ⟨hbackL h0, hbackU h1⟩

private theorem sign_corner_zero {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (hs3 : s 3 = false) (hmix : ∃ i : Fin 4, s i = true)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (h559 : yLo3 (fun i ↦ signVal (s i)) Flo 559 = 0)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect (fun i ↦ signVal (s i)) Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have hr : ∀ i : Fin 4, signVal (R := K) (s i) ≠ 0 := fun i ↦ by
    cases s i <;> simp [signVal]
  have hr3 : signVal (R := K) (s 3) = 1 := by simp [hs3, signVal]
  have hne : ¬ (signVal (R := K) (s 0) = 1 ∧ signVal (R := K) (s 1) = 1 ∧
      signVal (R := K) (s 2) = 1) := by
    rintro ⟨h0, h1, h2⟩
    obtain ⟨i, hi⟩ := hmix
    fin_cases i <;> dsimp only at hi
    · norm_num [signVal] at h0
      exact Bool.false_ne_true (h0.symm.trans hi)
    · norm_num [signVal] at h1
      exact Bool.false_ne_true (h1.symm.trans hi)
    · norm_num [signVal] at h2
      exact Bool.false_ne_true (h2.symm.trans hi)
    · simp [hs3] at hi
  exact DirectBridge.pair_cubic_zero_of_col559 hr hr3 hne hLo hUp h559 hdef

theorem pair_cubic_eq_e3_of_mixed_sign_corner {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (hmixed : ¬ (∀ i, s i = s 3))
    {F G : MvPolynomial (Vertex 4) K}
    (hF : homogSqPart 3 F = F) (hG : homogSqPart 3 G = G)
    (hdef : ∀ e k, pairConsecDefect (fun i ↦ signVal (s i)) F G e k = 0) :
    ∃ c : K, F = C c * e3Segre (fun i ↦ signVal (s i)) ∧
      G = C c * e3Segre (fun i ↦ signVal (s i)) := by
  classical
  have hr : ∀ i : Fin 4, signVal (R := K) (s i) ≠ 0 := fun i ↦ by cases s i <;> norm_num
  let c := yLo3 (fun i ↦ signVal (s i)) F 559
  let A := F - C c * e3Segre (fun i ↦ signVal (s i))
  let B := G - C c * e3Segre (fun i ↦ signVal (s i))
  have hA : homogSqPart 3 A = A := by
    dsimp only [A]
    rw [homogSqPart_sub, hF, homogSqPart_C_mul, homogSqPart_three_e3Segre]
  have hB : homogSqPart 3 B = B := by
    dsimp only [B]
    rw [homogSqPart_sub, hG, homogSqPart_C_mul, homogSqPart_three_e3Segre]
  have h559 : yLo3 (fun i ↦ signVal (s i)) A 559 = 0 := by
    dsimp only [A]
    rw [yLo3_sub_e3Segre hr F c (by decide : 559 < 560)]
    exact sub_self _
  have hd := pairConsecDefect_sub_smul_e3 s c hdef
  have hz : A = 0 ∧ B = 0 := by
    cases hs3 : s 3 with
    | false =>
      have hm : ∃ i, s i = true := by
        by_contra hn
        push Not at hn
        apply hmixed
        intro i
        cases hv : s i with
        | false => exact hs3.symm
        | true => exact (hn i hv).elim
      exact sign_corner_zero s hs3 hm hA hB h559 hd
    | true =>
      apply deg3_mixed_of_neg_scale s hA hB h559 hd
      intro F' G' hF' hG' h559' hdef'
      have hm : ∃ i, sNeg s i = true := by
        by_contra hn
        push Not at hn
        apply hmixed
        intro i
        cases hv : s i with
        | false =>
          have hi := hn i
          simp [sNeg, hv] at hi
        | true => exact hs3.symm
      exact sign_corner_zero (sNeg s) (by simp [sNeg, hs3]) hm hF' hG' h559' hdef'
  exact ⟨c, sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
