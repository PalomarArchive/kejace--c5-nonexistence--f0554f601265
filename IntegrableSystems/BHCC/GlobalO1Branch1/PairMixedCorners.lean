module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectBridge
public import IntegrableSystems.BHCC.SignCornersAllDeg.Defs

/-! Direct cubic classification and all-degree exclusion at mixed sign corners. -/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.SignCornersAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus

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

theorem pair_deg3_eq_zero_of_mixed_sign_corner {K : Type*} [Field K] [CharZero K]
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

theorem not_projSegrePair_of_mixed_sign_corner {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ProjSegrePairData K)
    (hsign : ∀ i : Fin 4, d.r i = 1 ∨ d.r i = -1)
    (hne_diag : ¬ (∀ i : Fin 4, d.r i = 1)) :
    False := by
  classical
  let s : Fin 4 → Bool := fun i ↦ decide (d.r i = -1)
  have hr_eq : d.r = fun i ↦ signVal (s i) := by
    funext i; rcases hsign i with h | h
    · have hne : d.r i ≠ -1 := by rw [h]; norm_num
      dsimp only [s, signVal]; rw [decide_eq_false hne]; simpa using h
    · dsimp only [s, signVal]; rw [decide_eq_true h]; simpa using h
  have hs3 : s 3 = false := by
    simp [s, d.hr3]; norm_num
  have hmix : ∃ i : Fin 4, s i = true := by
    by_contra hall; push Not at hall; apply hne_diag; intro i
    rcases hsign i with h | h
    · exact h
    · exfalso; have := hall i; simp [s, h] at this
  have hne3 : ¬ (d.r 0 = 1 ∧ d.r 1 = 1 ∧ d.r 2 = 1) := by
    intro ⟨h0, h1, h2⟩; apply hne_diag; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact d.hr3
  obtain ⟨c, h2lo, h2up⟩ := exists_mobiusLevel6_homog2_zero d.hr d.hr3 hne3
    d.hLoMA d.hUpMA d.hLo0 d.hUp0 d.hLoGrad d.hUpGrad d.hComp
  let Plo' := mobiusLevel (levelLo c) d.Plo
  let Pup' := mobiusLevel (levelUp c) d.Pup
  have hLoMA' : ∀ v, Plo'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hUpMA' : ∀ v, Pup'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hLo0' : eval 0 Plo' = 0 := by rw [eval_zero_mobiusLevel _ d.hLoMA, d.hLo0]
  have hUp0' : eval 0 Pup' = 0 := by rw [eval_zero_mobiusLevel _ d.hUpMA, d.hUp0]
  have hLoG' : ∀ v, eval 0 (pderiv v Plo') = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hLo0, d.hLoGrad, hr_eq]
  have hUpG' : ∀ v, eval 0 (pderiv v Pup') = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hUp0, d.hUpGrad, hr_eq]
  have hComp' : PairHasFormalCompletion Plo' Pup' :=
    pairHasFormalCompletion_mobiusLevel6 c d.hLoMA d.hUpMA d.hComp
  -- Match col 559 with `QSign s κ`!
  let κ : K := yLo3 (fun i ↦ signVal (s i)) (homogSqPart 3 Plo') 559
  let Q := QSign (R := K) s κ
  have hQMA : ∀ v, Q.degreeOf v ≤ 1 := degreeOf_QSign_le_one s κ
  have hQ0 : eval 0 Q = 0 := eval_zero_QSign s κ
  have hQG : ∀ v, eval 0 (pderiv v Q) = segreGrad (fun i ↦ signVal (s i)) (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_QSign, signGrad_eq_segreGrad]
  have hQComp : PairHasFormalCompletion Q Q :=
    pairHasFormalCompletion_of_same (fun a ha ↦ exists_series_completion_QSign s κ a ha)
  have hr_s : ∀ i : Fin 4, signVal (R := K) (s i) ≠ 0 := fun i ↦ by cases s i <;> norm_num
  -- Agreement in degrees 0, 1, 2:
  have hagree_lt3 : ∀ k < 3, homogSqPart k Plo' = homogSqPart k Q ∧ homogSqPart k Pup' = homogSqPart k Q := by
    intro k hk
    interval_cases k
    · rw [homogSqPart_QSign_zero, homogSqPart_zero_deg, homogSqPart_zero_deg, hLo0', hUp0', map_zero]
      exact ⟨rfl, rfl⟩
    · simp only [homogSqPart_one_deg, hLoG', hUpG', hQG, and_self]
    · rw [h2lo, h2up, homogSqPart_QSign_two]; exact ⟨rfl, rfl⟩
  -- Degree 3 vanishes via `pair_deg3_eq_zero_of_mixed_sign_corner`!
  have h3_def := first_diff_pairConsecDefect_zero (fun i ↦ signVal (s i))
    hLoMA' hUpMA' hQMA hQMA hLo0' hUp0' hQ0 hQ0 hLoG' hUpG' hQG hQG hComp' hQComp (by omega : 2 ≤ 3) hagree_lt3
  have h559_diff : yLo3 (fun i ↦ signVal (s i)) (homogSqPart 3 (Plo' - Q)) 559 = 0 := by
    rw [homogSqPart_sub, homogSqPart_QSign_three, elemSymSign_three_eq_e3Segre,
      yLo3_sub_e3Segre hr_s _ κ (by omega : 559 < 560)]
    exact sub_self _
  obtain ⟨h3lo_sub, h3up_sub⟩ := pair_deg3_eq_zero_of_mixed_sign_corner s hs3 hmix
    (homogSqPart_homogSqPart 3 _) (homogSqPart_homogSqPart 3 _) h559_diff h3_def
  have h3_eq : homogSqPart 3 Plo' = homogSqPart 3 Q ∧ homogSqPart 3 Pup' = homogSqPart 3 Q := by
    rw [homogSqPart_sub] at h3lo_sub h3up_sub
    exact ⟨sub_eq_zero.mp h3lo_sub, sub_eq_zero.mp h3up_sub⟩
  -- Strong induction for ALL degrees `k`:
  have hall_eq : ∀ k : ℕ, homogSqPart k Plo' = homogSqPart k Q ∧ homogSqPart k Pup' = homogSqPart k Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk3 : k < 3
      · exact hagree_lt3 k hk3
      · by_cases hk3' : k = 3
        · subst hk3'; exact h3_eq
        · have hk4 : 4 ≤ k := by omega
          have hdef_k := first_diff_pairConsecDefect_zero (fun i ↦ signVal (s i))
            hLoMA' hUpMA' hQMA hQMA hLo0' hUp0' hQ0 hQ0 hLoG' hUpG' hQG hQG hComp' hQComp
            (by omega : 2 ≤ k) (fun m hmk ↦ ih m hmk)
          obtain ⟨hL0, hU0⟩ := DirectBridge.pair_ge4_injective_of_ne_diag hr_s
            (by simpa only [hr_eq] using d.hr3) (by simpa only [hr_eq] using hne3) hk4 (homogSqPart_homogSqPart k _) (homogSqPart_homogSqPart k _) hdef_k
          rw [homogSqPart_sub] at hL0 hU0
          exact ⟨sub_eq_zero.mp hL0, sub_eq_zero.mp hU0⟩
  -- Therefore `Plo' = Q = QSign s κ`!
  have hPlo'_eq : Plo' = Q := by
    rw [← sum_homogSqPart_of_multiaffine hLoMA', ← sum_homogSqPart_of_multiaffine hQMA]
    exact Finset.sum_congr rfl fun k _ ↦ (hall_eq k).1
  have hQne : Q ≠ 0 := by
    intro h0
    have h1 := eval_zero_pderiv_QSign (R := K) s κ top4V
    rw [show QSign (R := K) s κ = 0 from h0, map_zero, map_zero] at h1
    have htop : signGrad (R := K) s top4V = 1 := by
      unfold signGrad; exact Finset.prod_eq_one fun i _ ↦ by simp [top4V]
    rw [htop] at h1; exact zero_ne_one h1
  exact not_e1Edge_of_mobiusLevel_edgeSectionMinorsZero (levelLo c)
    d.hLoIrr d.hLoMA d.hLoFS d.hLoE1 hQne hQMA hPlo'_eq ⟨0, edgeSectionMinorsZero_QSign s κ⟩

end IntegrableSystems.BHCC.GlobalO1Branch1
