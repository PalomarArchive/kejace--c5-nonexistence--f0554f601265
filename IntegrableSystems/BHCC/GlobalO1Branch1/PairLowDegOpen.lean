module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectBridge

/-! Direct cubic and higher-degree exclusion on the open projective torus. -/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus

theorem pair_deg3_eq_zero_of_open_torus {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hopen : ¬ (∀ i : Fin 4, r i = r 3 ∨ r i = -r 3))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 :=
  DirectBridge.pair_deg3_eq_zero_of_open_torus hr hopen hLo hUp hdef

theorem not_projSegrePair_of_open_torus {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ProjSegrePairData K)
    (hopen : ¬ (∀ i : Fin 4, d.r i = 1 ∨ d.r i = -1)) :
    False := by
  have hne_diag : ¬ (d.r 0 = 1 ∧ d.r 1 = 1 ∧ d.r 2 = 1) := by
    intro ⟨h0, h1, h2⟩; apply hopen; intro i; fin_cases i
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inl d.hr3
  obtain ⟨c, h2lo, h2up⟩ := exists_mobiusLevel6_homog2_zero d.hr d.hr3 hne_diag
    d.hLoMA d.hUpMA d.hLo0 d.hUp0 d.hLoGrad d.hUpGrad d.hComp
  let Plo' := mobiusLevel (levelLo c) d.Plo
  let Pup' := mobiusLevel (levelUp c) d.Pup
  have hLoMA' : ∀ v, Plo'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hUpMA' : ∀ v, Pup'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hLo0' : eval 0 Plo' = 0 := by rw [eval_zero_mobiusLevel _ d.hLoMA, d.hLo0]
  have hUp0' : eval 0 Pup' = 0 := by rw [eval_zero_mobiusLevel _ d.hUpMA, d.hUp0]
  have hLoG' : ∀ v, eval 0 (pderiv v Plo') = segreGrad d.r (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hLo0, d.hLoGrad]
  have hUpG' : ∀ v, eval 0 (pderiv v Pup') = segreGrad d.r (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hUp0, d.hUpGrad]
  have hComp' : PairHasFormalCompletion Plo' Pup' :=
    pairHasFormalCompletion_mobiusLevel6 c d.hLoMA d.hUpMA d.hComp
  have hopen_r3 : ¬ (∀ i : Fin 4, d.r i = d.r 3 ∨ d.r i = -d.r 3) := by
    simpa only [d.hr3] using hopen
  -- Degree 3 vanishes!
  have h3_def := pairConsecDefect_eq_zero_of_low_zero d.r hLoMA' hUpMA' hLo0' hUp0' hLoG' hUpG' hComp'
    (by omega : 2 ≤ 3) (fun k hk2 hk3 ↦ by
      have hk : k = 2 := by omega
      rw [hk]; exact ⟨h2lo, h2up⟩)
  obtain ⟨h3lo, h3up⟩ := pair_deg3_eq_zero_of_open_torus d.hr hopen_r3
    (homogSqPart_homogSqPart 3 Plo') (homogSqPart_homogSqPart 3 Pup') h3_def
  -- Strong induction: ALL degrees `k ≥ 2` vanish!
  have hall_ge2 : ∀ k : ℕ, 2 ≤ k → homogSqPart k Plo' = 0 ∧ homogSqPart k Pup' = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk2
      by_cases hk2' : k = 2
      · rw [hk2']; exact ⟨h2lo, h2up⟩
      · by_cases hk3' : k = 3
        · rw [hk3']; exact ⟨h3lo, h3up⟩
        · have hk4 : 4 ≤ k := by omega
          have hdef_k := pairConsecDefect_eq_zero_of_low_zero d.r hLoMA' hUpMA' hLo0' hUp0' hLoG' hUpG' hComp'
            hk2 (fun m hm2 hmk ↦ ih m hmk hm2)
          exact DirectBridge.pair_ge4_injective_of_ne_diag d.hr d.hr3 hne_diag hk4 (homogSqPart_homogSqPart k Plo') (homogSqPart_homogSqPart k Pup') hdef_k
  -- Therefore `Plo' = linPolySegre d.r`!
  have hPlo'_eq : Plo' = linPolySegre d.r := by
    rw [← sum_homogSqPart_of_multiaffine hLoMA', Finset.sum_eq_single 1]
    · rw [homogSqPart_one_deg]; unfold linPolySegre
      refine Finset.sum_congr rfl fun v _ ↦ by rw [hLoG' v]
    · intro k _ hk1
      rcases k with _ | _ | k
      · rw [homogSqPart_zero_deg, hLo0', map_zero]
      · exact absurd rfl hk1
      · exact (hall_ge2 (k + 2) (Nat.le_add_left 2 k)).1
    · intro hnot; exact absurd (Finset.mem_range.mpr (by decide)) hnot
  exact not_e1Edge_of_mobiusLevel_linPolySegre (levelLo c) d.r
    d.hLoIrr d.hLoMA d.hLoFS d.hLoE1 hPlo'_eq

end IntegrableSystems.BHCC.GlobalO1Branch1
