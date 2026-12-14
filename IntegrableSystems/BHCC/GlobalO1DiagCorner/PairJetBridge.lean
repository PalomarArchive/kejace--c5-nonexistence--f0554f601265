module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairDefs
public import IntegrableSystems.BHCC.AllDegConstBg.PlusJetBridge
public import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge

/-!
# Formal Pair Jet Bridge, Order-3 Joint Defect, and Zero-Matrix Order-5 `MAJ` Kill

Provides the complete formal power-series jet machinery for consistent pairs `(Plo, Pup)` at
`r = (1, 1, 1, 1)`:
1. `first_diff_pairDefectPlus_zero`: if `(Plo, Pup)` and `(Qlo, Qup)` agree below degree `d ≥ 2`,
   then `(homogSqPart d (Plo - Qlo), homogSqPart d (Pup - Qup))` lies in `ker(pairDefectPlus)`.
2. `deg2_pairDefectPlus_zero`, `deg3_pairDefectPlus_zero_of_deg2_zero`,
   `deg4_pairDefectPlus_zero_of_deg2_zero`.
3. `deg3_pair_joint_defect_zero`: exact quadratic order-3 consistency relation
   `pairDefectPlus (homogSqPart 3 Plo) (homogSqPart 3 Pup) z i + pairDeg3Forcing Hlo Hup z i = 0`,
   plus antipodal symmetrization when `Hup = -antiPoly Hlo`.
4. `maj_coeff_eq_zero_of_deg2_deg4_zero`: **ZERO-MATRIX** order-5 kill of the majority-weight
   cubic cocycle `MAJ_2` using the single 8-vertex linear solution
   `[(8,1),(9,-1),(10,-1),(11,1),(20,1),(21,-1),(22,-1),(23,1)]`, where every face of
   `(L_1, L_2, U_1, U_2)` has only 4 nonzero entries and the exact integer forcing is `-48 b^2 = 0`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC PolynomialJetTower
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg

/-! ## 1. Pair jet comparison (`first_diff_pairDefectPlus_zero`) -/

section PairJetComparison

variable {K : Type*} [Field K]

/-- The all-plus linear pair `(linPolyPlus, linPolyPlus)` has formal completions over every field. -/
theorem hasFormalCompletionPair_linPolyPlus :
    HasFormalCompletionPair (linPolyPlus (R := K)) (linPolyPlus (R := K)) := by
  intro a ha
  obtain ⟨x, hi, hc, hf⟩ := hasFormalCompletion_linPolyPlus a ha
  exact ⟨x, hi, hc, fun i ↦ hf i false, fun i ↦ hf i true⟩

private theorem linSolPlus_zero' (x : Vertex 5) : linSolPlus (0 : InitialData 4 K) x = 0 := by
  unfold linSolPlus
  have h0 : (fun v : InitialVertex 4 ↦ g5 v.val * (0 : InitialData 4 K) v) = 0 := by
    funext v; simp
  rw [h0, linSol_zero, mul_zero]

/-- For a multiaffine pair `(Plo, Pup)` with `Plo(0) = Pup(0) = 0` and `∇Plo(0) = ∇Pup(0) = 1`,
the first jet of any formal completion of `a_z v = C (z v) * X` is `linSolPlus z`. -/
theorem pair_coeff_one_eq_linSolPlus {Plo Pup : MvPolynomial (Vertex 4) K}
    (hlo : ∀ v, Plo.degreeOf v ≤ 1) (hup : ∀ v, Pup.degreeOf v ≤ 1)
    (hlo0 : eval 0 Plo = 0) (hup0 : eval 0 Pup = 0)
    (hlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    {z : InitialData 4 K} {x : Vertex 5 → PowerSeries K}
    (hinit : ∀ v : InitialVertex 4, x v.val = PowerSeries.C (z v) * PowerSeries.X)
    (hconst : ∀ v, PowerSeries.constantCoeff (x v) = 0)
    (hflo : ∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i false v)) Plo = 0)
    (hfup : ∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i true v)) Pup = 0) :
    (fun v ↦ PowerSeries.coeff 1 (x v)) = linSolPlus z := by
  have hforc_one : ∀ (P : MvPolynomial (Vertex 4) K), (∀ v, P.degreeOf v ≤ 1) → eval 0 P = 0 →
      ∀ (i : Fin 5) (b : Bool), faceJetForcing P 1 x i b = 0 := by
    intro P hP hP0 i b
    unfold faceJetForcing
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | _ | k
    · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
    · exact coeff_eval₂_homogSqPart_one_prefix _ le_rfl
    · refine coeff_eval₂_homogSqPart_of_lt (fun v ↦ ?_) (by omega)
      have := congrFun (constant_prefix (N := 1) (by omega) (fun w ↦ x (Fin.insertNth i b w))) v
      simpa [Function.comp_apply, hconst] using this
  have hlo_grad : ConstantGradient.gradient Plo 0 = fun _ ↦ 1 := funext hlog
  have hup_grad : ConstantGradient.gradient Pup 0 = fun _ ↦ 1 := funext hupg
  refine linSolPlus_unique (fun v ↦ ?_) (fun j ↦ ?_) ?_
  · rw [hinit v, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one]
  · have hrec := face_jet_recurrence hconst j false (hflo j) 1 (by omega)
    rw [hforc_one Plo hlo hlo0 j false, zero_add, hlo_grad] at hrec
    simpa only [one_mul] using hrec
  · have hrec := face_jet_recurrence hconst 0 true (hfup 0) 1 (by omega)
    rw [hforc_one Pup hup hup0 0 true, zero_add, hup_grad] at hrec
    simpa only [one_mul] using hrec

/-- **Core pair jet comparison theorem:** if two multiaffine pairs `(Plo, Pup)` and `(Qlo, Qup)`
with vanishing constant terms, all-ones gradients, and formal completions agree below degree `d ≥ 2`,
then `(homogSqPart d (Plo - Qlo), homogSqPart d (Pup - Qup))` lies in `ker(pairDefectPlus)`. -/
theorem first_diff_pairDefectPlus_zero {Plo Pup Qlo Qup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hQlo : ∀ v, Qlo.degreeOf v ≤ 1) (hQup : ∀ v, Qup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hQlo0 : eval 0 Qlo = 0) (hQup0 : eval 0 Qup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hQlog : ∀ v, eval 0 (pderiv v Qlo) = 1) (hQupg : ∀ v, eval 0 (pderiv v Qup) = 1)
    (hcP : HasFormalCompletionPair Plo Pup) (hcQ : HasFormalCompletionPair Qlo Qup)
    {d : ℕ} (hd : 2 ≤ d)
    (hagreeLo : ∀ k < d, homogSqPart k Plo = homogSqPart k Qlo)
    (hagreeUp : ∀ k < d, homogSqPart k Pup = homogSqPart k Qup)
    (z : InitialData 4 K) (i : Fin 5) :
    pairDefectPlus (homogSqPart d (Plo - Qlo)) (homogSqPart d (Pup - Qup)) z i = 0 := by
  have _ := And.intro hQlo0 hQup0
  let a : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨xP, hxPi, hxPc, hxPlo, hxPup⟩ := hcP a ha0
  obtain ⟨xQ, hxQi, hxQc, hxQlo, hxQup⟩ := hcQ a ha0
  have hx1P : (fun v ↦ PowerSeries.coeff 1 (xP v)) = linSolPlus z :=
    pair_coeff_one_eq_linSolPlus hPlo hPup hPlo0 hPup0 hPlog hPupg hxPi hxPc hxPlo hxPup
  have hPlog' : ConstantGradient.gradient Plo 0 = fun _ ↦ 1 := funext hPlog
  have hPupg' : ConstantGradient.gradient Pup 0 = fun _ ↦ 1 := funext hPupg
  have hQlog' : ConstantGradient.gradient Qlo 0 = fun _ ↦ 1 := funext hQlog
  have hQupg' : ConstantGradient.gradient Qup 0 = fun _ ↦ 1 := funext hQupg
  -- Strong induction: `xP` and `xQ` agree through order `d - 1`.
  have hcoeff_eq : ∀ N < d, ∀ v : Vertex 5,
      PowerSeries.coeff N (xP v) = PowerSeries.coeff N (xQ v) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hNd
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · intro v; rw [PowerSeries.coeff_zero_eq_constantCoeff, hxPc v, hxQc v]
      · have hpref (j : Fin 5) (b : Bool) :
            jetPrefix N (fun v ↦ xP (Fin.insertNth j b v)) =
              jetPrefix N (fun v ↦ xQ (Fin.insertNth j b v)) := by
          funext v; ext m; rw [coeff_prefix, coeff_prefix]
          split_ifs with hm
          · exact ih m hm (hm.trans hNd) _
          · rfl
        have hforc (P Q : MvPolynomial (Vertex 4) K)
            (hP : ∀ v, P.degreeOf v ≤ 1) (hQ : ∀ v, Q.degreeOf v ≤ 1)
            (hag : ∀ k < d, homogSqPart k P = homogSqPart k Q) (j : Fin 5) (b : Bool) :
            faceJetForcing P N xP j b = faceJetForcing Q N xQ j b := by
          unfold faceJetForcing
          rw [hpref j b, ← sum_homogSqPart_of_multiaffine hP, ← sum_homogSqPart_of_multiaffine hQ]
          simp only [eval₂_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkN : k ≤ N
          · rw [hag k (Nat.lt_of_le_of_lt hkN hNd)]
          · have hconstPref : ∀ v,
                PowerSeries.constantCoeff (jetPrefix N (fun w ↦ xQ (Fin.insertNth j b w)) v) = 0 := by
              intro v
              have := congrFun (constant_prefix hNpos (fun w ↦ xQ (Fin.insertNth j b w))) v
              simpa [Function.comp_apply, hxQc] using this
            rw [coeff_eval₂_homogSqPart_of_lt hconstPref (by omega),
                coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)]
        let δ : Vertex 5 → K := fun v ↦ PowerSeries.coeff N (xP v) - PowerSeries.coeff N (xQ v)
        have hδ0 : δ = linSolPlus (0 : InitialData 4 K) := by
          refine linSolPlus_unique (fun v ↦ by simp [δ, hxPi v, hxQi v]) (fun j ↦ ?_) ?_
          · have h1 := face_jet_recurrence hxPc j false (hxPlo j) N hNpos
            have h2 := face_jet_recurrence hxQc j false (hxQlo j) N hNpos
            rw [hPlog'] at h1
            rw [hQlog', ← hforc Plo Qlo hPlo hQlo hagreeLo j false] at h2
            simp only [one_mul] at h1 h2
            have hsub : ∑ v : Vertex 4, δ (Fin.insertNth j false v) =
                (faceJetForcing Plo N xP j false +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xP (Fin.insertNth j false v))) -
                (faceJetForcing Plo N xP j false +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xQ (Fin.insertNth j false v))) := by
              simp only [δ, Finset.sum_sub_distrib]; ring
            rw [hsub, h1, h2, sub_self]
          · have h1 := face_jet_recurrence hxPc 0 true (hxPup 0) N hNpos
            have h2 := face_jet_recurrence hxQc 0 true (hxQup 0) N hNpos
            rw [hPupg'] at h1
            rw [hQupg', ← hforc Pup Qup hPup hQup hagreeUp 0 true] at h2
            simp only [one_mul] at h1 h2
            have hsub : ∑ v : Vertex 4, δ (Fin.insertNth 0 true v) =
                (faceJetForcing Pup N xP 0 true +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xP (Fin.insertNth 0 true v))) -
                (faceJetForcing Pup N xP 0 true +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xQ (Fin.insertNth 0 true v))) := by
              simp only [δ, Finset.sum_sub_distrib]; ring
            rw [hsub, h1, h2, sub_self]
        intro v
        have hv : δ v = 0 := by rw [congrFun hδ0 v, linSolPlus_zero']
        exact sub_eq_zero.mp hv
  have hpref_d (j : Fin 5) (b : Bool) :
      jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)) =
        jetPrefix d (fun v ↦ xQ (Fin.insertNth j b v)) := by
    funext v; ext m; rw [coeff_prefix, coeff_prefix]
    split_ifs with hm
    · exact hcoeff_eq m hm _
    · rfl
  have hd_pos : 0 < d := by omega
  have hforc_diff (P Q : MvPolynomial (Vertex 4) K)
      (hP : ∀ v, P.degreeOf v ≤ 1) (hQ : ∀ v, Q.degreeOf v ≤ 1)
      (hag : ∀ k < d, homogSqPart k P = homogSqPart k Q) (j : Fin 5) (b : Bool) :
      faceJetForcing P d xP j b - faceJetForcing Q d xQ j b =
        eval (fun v ↦ linSolPlus z (Fin.insertNth j b v)) (homogSqPart d (P - Q)) := by
    unfold faceJetForcing
    rw [← hpref_d j b]
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP, ← sum_homogSqPart_of_multiaffine hQ]
    simp only [eval₂_sum, map_sum, ← Finset.sum_sub_distrib]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix hd_pos (fun w ↦ xP (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxPc] using this
    have hcoeff1Pref : (fun v ↦
        PowerSeries.coeff 1 (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w)) v)) =
        fun v ↦ linSolPlus z (Fin.insertNth j b v) := by
      funext v; rw [coeff_prefix, ite_eq_left (by omega)]
      exact congrFun hx1P (Fin.insertNth j b v)
    by_cases hd_mem : d ∈ Finset.range (Fintype.card (Vertex 4) + 1)
    · rw [Finset.sum_eq_single d]
      · rw [coeff_eval₂_homogSqPart_self hconstPref d, coeff_eval₂_homogSqPart_self hconstPref d,
          hcoeff1Pref, homogSqPart_sub, map_sub]
      · intro k _ hkd
        rcases Nat.lt_or_gt_of_ne hkd with hlt | hgt
        · rw [hag k hlt, sub_self]
        · rw [coeff_eval₂_homogSqPart_of_lt hconstPref hgt,
              coeff_eval₂_homogSqPart_of_lt hconstPref hgt, sub_self]
      · intro hnot; exact absurd hd_mem hnot
    · have hd_gt : Fintype.card (Vertex 4) < d := by simp only [Finset.mem_range] at hd_mem; omega
      have hzero_lhs : ∑ k ∈ Finset.range (Fintype.card (Vertex 4) + 1),
          (PowerSeries.coeff d (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)))
              (homogSqPart k P)) -
           PowerSeries.coeff d (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)))
              (homogSqPart k Q))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hag k (by simp only [Finset.mem_range] at hk; omega), sub_self]
      have hzero_rhs : homogSqPart d (P - Q) = 0 := by
        unfold homogSqPart
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hle := Finset.card_le_univ S
        have hcard := (Finset.mem_powersetCard.mp hS).2
        omega
      rw [hzero_lhs, hzero_rhs, map_zero]
  let δ : Vertex 5 → K := fun v ↦ PowerSeries.coeff d (xP v) - PowerSeries.coeff d (xQ v)
  have hδ_init : ∀ v : InitialVertex 4, δ v.val = 0 := fun v ↦ by simp [δ, hxPi v, hxQi v]
  have hδ_low (j : Fin 5) :
      δ (Fin.insertNth j false top4V) =
        -eval (linLowerPlus z j) (homogSqPart d (Plo - Qlo)) := by
    have h1 := face_jet_recurrence hxPc j false (hxPlo j) d hd_pos
    have h2 := face_jet_recurrence hxQc j false (hxQlo j) d hd_pos
    rw [hPlog'] at h1; rw [hQlog'] at h2
    simp only [one_mul] at h1 h2
    have hdiff := hforc_diff Plo Qlo hPlo hQlo hagreeLo j false
    have hsum : ∑ v : Vertex 4, δ (Fin.insertNth j false v) =
        (∑ v : Vertex 4, PowerSeries.coeff d (xP (Fin.insertNth j false v))) -
        (∑ v : Vertex 4, PowerSeries.coeff d (xQ (Fin.insertNth j false v))) := by
      simp only [δ, Finset.sum_sub_distrib]
    rw [sum_lowerPlus_of_initial_zero hδ_init j] at hsum
    have : eval (linLowerPlus z j) (homogSqPart d (Plo - Qlo)) +
        δ (Fin.insertNth j false top4V) = 0 := by
      change eval (fun v ↦ linSolPlus z (Fin.insertNth j false v)) _ + _ = 0
      rw [← hdiff, hsum]
      linear_combination h1 - h2
    exact eq_neg_of_add_eq_zero_right this
  have hδ_up (k : Fin 5) :
      eval (linUpperPlus z k) (homogSqPart d (Pup - Qup)) +
        (δ top5V + ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          δ (Fin.insertNth j false top4V)) = 0 := by
    have h1 := face_jet_recurrence hxPc k true (hxPup k) d hd_pos
    have h2 := face_jet_recurrence hxQc k true (hxQup k) d hd_pos
    rw [hPupg'] at h1; rw [hQupg'] at h2
    simp only [one_mul] at h1 h2
    have hdiff := hforc_diff Pup Qup hPup hQup hagreeUp k true
    have hsum : ∑ v : Vertex 4, δ (Fin.insertNth k true v) =
        (∑ v : Vertex 4, PowerSeries.coeff d (xP (Fin.insertNth k true v))) -
        (∑ v : Vertex 4, PowerSeries.coeff d (xQ (Fin.insertNth k true v))) := by
      simp only [δ, Finset.sum_sub_distrib]
    rw [sum_upperPlus_of_initial_zero hδ_init k] at hsum
    change eval (fun v ↦ linSolPlus z (Fin.insertNth k true v)) _ + _ = 0
    rw [← hdiff, hsum]
    linear_combination h1 - h2
  have htot (k : Fin 5) :
      δ top5V =
        ∑ j : Fin 5, eval (linLowerPlus z j) (homogSqPart d (Plo - Qlo)) -
          eval (linLowerPlus z k) (homogSqPart d (Plo - Qlo)) -
          eval (linUpperPlus z k) (homogSqPart d (Pup - Qup)) := by
    have hu := hδ_up k
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k, δ (Fin.insertNth j false top4V) =
        -(∑ j : Fin 5, eval (linLowerPlus z j) (homogSqPart d (Plo - Qlo))) +
          eval (linLowerPlus z k) (homogSqPart d (Plo - Qlo)) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hδ_low j, Finset.sum_neg_distrib]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ eval (linLowerPlus z j) (homogSqPart d (Plo - Qlo))) (Finset.mem_univ k)
      linear_combination -hsplit
    rw [hsum] at hu
    linear_combination hu
  have h0 := htot 0
  have hi := htot i
  unfold pairDefectPlus
  linear_combination hi - h0

/-- Degree-2 part of any normalized consistent pair lies in `ker(pairDefectPlus)`. -/
theorem deg2_pairDefectPlus_zero {Plo Pup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hcP : HasFormalCompletionPair Plo Pup) (z : InitialData 4 K) (i : Fin 5) :
    pairDefectPlus (homogSqPart 2 Plo) (homogSqPart 2 Pup) z i = 0 := by
  have hlin2 : homogSqPart 2 (linPolyPlus (R := K)) = 0 := by
    have := homogSqPart_elemSym (R := K) 2 1
    simpa [elemSym, linPolyPlus, Finset.powersetCard_one] using this
  have hdiff := first_diff_pairDefectPlus_zero hPlo hPup
    degreeOf_linPolyPlus_le_one degreeOf_linPolyPlus_le_one
    hPlo0 hPup0 eval_zero_linPolyPlus eval_zero_linPolyPlus
    hPlog hPupg eval_zero_pderiv_linPolyPlus eval_zero_pderiv_linPolyPlus
    hcP hasFormalCompletionPair_linPolyPlus (d := 2) le_rfl
    (fun k hk ↦ by
      rcases k with _ | _ | k
      · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, hPlo0, eval_zero_linPolyPlus]
      · rw [homogSqPart_one_deg, homogSqPart_one_deg]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hPlog v, eval_zero_pderiv_linPolyPlus v]
      · omega)
    (fun k hk ↦ by
      rcases k with _ | _ | k
      · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, hPup0, eval_zero_linPolyPlus]
      · rw [homogSqPart_one_deg, homogSqPart_one_deg]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hPupg v, eval_zero_pderiv_linPolyPlus v]
      · omega) z i
  rwa [homogSqPart_sub, homogSqPart_sub, hlin2, sub_zero, sub_zero] at hdiff

/-- Degree-3 part of a normalized consistent pair with vanishing degree-2 part lies in
`ker(pairDefectPlus)`. -/
theorem deg3_pairDefectPlus_zero_of_deg2_zero {Plo Pup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hPlo2 : homogSqPart 2 Plo = 0) (hPup2 : homogSqPart 2 Pup = 0)
    (hcP : HasFormalCompletionPair Plo Pup) (z : InitialData 4 K) (i : Fin 5) :
    pairDefectPlus (homogSqPart 3 Plo) (homogSqPart 3 Pup) z i = 0 := by
  have hlin_gt (k : ℕ) (hk : 2 ≤ k) : homogSqPart k (linPolyPlus (R := K)) = 0 := by
    have := homogSqPart_elemSym (R := K) k 1
    rw [ite_eq_right (by omega)] at this
    simpa [elemSym, linPolyPlus, Finset.powersetCard_one] using this
  have hdiff := first_diff_pairDefectPlus_zero hPlo hPup
    degreeOf_linPolyPlus_le_one degreeOf_linPolyPlus_le_one
    hPlo0 hPup0 eval_zero_linPolyPlus eval_zero_linPolyPlus
    hPlog hPupg eval_zero_pderiv_linPolyPlus eval_zero_pderiv_linPolyPlus
    hcP hasFormalCompletionPair_linPolyPlus (d := 3) (by omega)
    (fun k hk ↦ by
      rcases k with _ | _ | _ | k
      · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, hPlo0, eval_zero_linPolyPlus]
      · rw [homogSqPart_one_deg, homogSqPart_one_deg]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hPlog v, eval_zero_pderiv_linPolyPlus v]
      · rw [hPlo2, hlin_gt 2 le_rfl]
      · omega)
    (fun k hk ↦ by
      rcases k with _ | _ | _ | k
      · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, hPup0, eval_zero_linPolyPlus]
      · rw [homogSqPart_one_deg, homogSqPart_one_deg]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hPupg v, eval_zero_pderiv_linPolyPlus v]
      · rw [hPup2, hlin_gt 2 le_rfl]
      · omega) z i
  rwa [homogSqPart_sub, homogSqPart_sub, hlin_gt 3 (by omega), sub_zero, sub_zero] at hdiff

end PairJetComparison

/-! ## 2. Order-3 pair nonlinear forcing (`deg3_pair_joint_defect_zero`) -/

section PairDeg3Forcing

variable {R : Type*} [CommRing R]

/-- Second-jet lower-face top value driven by `Hlo`. -/
def pairLow2 (Hlo : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 5) : R :=
  -eval (linLowerPlus z j) Hlo

/-- Second-jet values off `top5V` driven by `Hlo`. -/
def pairExt2 (Hlo : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (x : Vertex 5) : R :=
  if weight x = 4 then pairLow2 Hlo z (missCoord x) else 0

/-- Second-jet upper face `i` driven by `(Hlo, Hup)`. -/
def pairUp2Face (Hlo Hup : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    Vertex 4 → R :=
  Function.update (fun v ↦ pairExt2 Hlo z (Fin.insertNth i true v)) top4V
    (-∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        pairExt2 Hlo z (Fin.insertNth i true v) - eval (linUpperPlus z i) Hup)

/-- Bilinearized third-jet lower-face forcing `Hlo₁(L_j, x₂(Hlo₂))`. -/
def pairLow3Bilin (Hlo₁ Hlo₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 5) : R :=
  bilinH Hlo₁ (linLowerPlus z j) (Function.update 0 top4V (pairLow2 Hlo₂ z j))

/-- Bilinearized third-jet upper-face forcing `Hup₁(U_i, x₂(Hlo₂, Hup₂))`. -/
def pairUp3Bilin (Hlo₁ Hup₁ Hlo₂ Hup₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  let _ := Hlo₁; bilinH Hup₁ (linUpperPlus z i) (pairUp2Face Hlo₂ Hup₂ z i)

/-- Bilinearized order-3 pair compatibility forcing. -/
def pairDeg3ForcingBilin (Hlo₁ Hup₁ Hlo₂ Hup₂ : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) : R :=
  (pairLow3Bilin Hlo₁ Hlo₂ z i - pairLow3Bilin Hlo₁ Hlo₂ z 0) +
    (pairUp3Bilin Hlo₁ Hup₁ Hlo₂ Hup₂ z i - pairUp3Bilin Hlo₁ Hup₁ Hlo₂ Hup₂ z 0)

/-- **Order-3 pair joint defect theorem:** for any normalized multiaffine pair `(Plo, Pup)` with
formal completions,
`pairDefectPlus (homogSqPart 3 Plo) (homogSqPart 3 Pup) z i + pairDeg3ForcingBilin Hlo Hup Hlo Hup z i = 0`. -/
theorem deg3_pair_joint_defect_zero {K : Type*} [Field K]
    {Plo Pup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hc : HasFormalCompletionPair Plo Pup) (z : InitialData 4 K) (i : Fin 5) :
    pairDefectPlus (homogSqPart 3 Plo) (homogSqPart 3 Pup) z i +
      pairDeg3ForcingBilin (homogSqPart 2 Plo) (homogSqPart 2 Pup)
        (homogSqPart 2 Plo) (homogSqPart 2 Pup) z i = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨x, hxi, hxc, hxlo, hxup⟩ := hc a ha0
  have hx1 : (fun v ↦ PowerSeries.coeff 1 (x v)) = linSolPlus z :=
    pair_coeff_one_eq_linSolPlus hPlo hPup hPlo0 hPup0 hPlog hPupg hxi hxc hxlo hxup
  have hPlog' : ConstantGradient.gradient Plo 0 = fun _ ↦ 1 := funext hPlog
  have hPupg' : ConstantGradient.gradient Pup 0 = fun _ ↦ 1 := funext hPupg
  let Hlo := homogSqPart 2 Plo
  let Hup := homogSqPart 2 Pup
  let Clo := homogSqPart 3 Plo
  let Cup := homogSqPart 3 Pup
  let x₂ : Vertex 5 → K := fun v ↦ PowerSeries.coeff 2 (x v)
  let x₃ : Vertex 5 → K := fun v ↦ PowerSeries.coeff 3 (x v)
  have hx₂_init : ∀ v : InitialVertex 4, x₂ v.val = 0 := fun v ↦ by simp [x₂, hxi v, a]
  have hx₃_init : ∀ v : InitialVertex 4, x₃ v.val = 0 := fun v ↦ by simp [x₃, hxi v, a]
  have hforc2 (P : MvPolynomial (Vertex 4) K) (hP : ∀ v, P.degreeOf v ≤ 1) (hP0 : eval 0 P = 0)
      (j : Fin 5) (b : Bool) :
      faceJetForcing P 2 x j b = eval (fun v ↦ linSolPlus z (Fin.insertNth j b v)) (homogSqPart 2 P) := by
    unfold faceJetForcing
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix 2 (fun w ↦ x (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix (N := 2) (by omega) (fun w ↦ x (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxc] using this
    rw [Finset.sum_eq_single 2]
    · have hc1 : (fun v ↦ PowerSeries.coeff 1 (jetPrefix 2 (fun w ↦ x (Fin.insertNth j b w)) v)) =
          fun v ↦ linSolPlus z (Fin.insertNth j b v) := by
        funext v; rw [coeff_prefix, ite_eq_left (by omega)]
        exact congrFun hx1 (Fin.insertNth j b v)
      rw [coeff_eval₂_homogSqPart_self hconstPref 2, hc1]
    · intro k _ hk2
      rcases k with _ | _ | _ | k
      · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
      · exact absurd rfl hk2
      · exact coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)
    · intro hnot
      have hcard : Fintype.card (Vertex 4) = 16 := by decide
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hx₂_lowTop (j : Fin 5) : x₂ (Fin.insertNth j false top4V) = pairLow2 Hlo z j := by
    have hrec := face_jet_recurrence hxc j false (hxlo j) 2 (by omega)
    rw [hPlog', hforc2 Plo hPlo hPlo0 j false] at hrec
    simp only [one_mul] at hrec
    rw [sum_lowerPlus_of_initial_zero hx₂_init j] at hrec
    exact eq_neg_of_add_eq_zero_right hrec
  have hx₂_off (v : Vertex 5) (hv : v ≠ top5V) : x₂ v = pairExt2 Hlo z v := by
    rcases weight_cases v with hlt | heq4 | htop
    · rw [hx₂_init ⟨v, hlt⟩]; simp [pairExt2, show weight v ≠ 4 by omega]
    · rw [eq_insertNth_missCoord v heq4, hx₂_lowTop]
      simp [pairExt2, weight_insertNth_false_top, missCoord_insertNth_false_top]
    · exact absurd htop hv
  have hx₂_lowFace (j : Fin 5) :
      (fun v ↦ x₂ (Fin.insertNth j false v)) = Function.update (0 : Vertex 4 → K) top4V (pairLow2 Hlo z j) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [hx₂_lowTop j]
    · rw [Function.update_of_ne hv, Pi.zero_apply]
      exact hx₂_init ⟨_, lower4_of_ne_top j hv⟩
  have hx₂_upFace (k : Fin 5) :
      (fun v ↦ x₂ (Fin.insertNth k true v)) = pairUp2Face Hlo Hup z k := by
    have hrec := face_jet_recurrence hxc k true (hxup k) 2 (by omega)
    rw [hPupg', hforc2 Pup hPup hPup0 k true] at hrec
    simp only [one_mul] at hrec
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at hrec
    have hsum : ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, x₂ (Fin.insertNth k true v) =
        ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, pairExt2 Hlo z (Fin.insertNth k true v) := by
      refine Finset.sum_congr rfl fun v hv ↦ hx₂_off _ ?_
      intro htop
      have := congrFun htop
      apply Finset.ne_of_mem_erase hv
      funext m
      have hm := this (k.succAbove m)
      simpa [top5V, top4V] using hm
    rw [hsum] at hrec
    have htop_val : x₂ (Fin.insertNth k true top4V) =
        -∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, pairExt2 Hlo z (Fin.insertNth k true v) -
          eval (linUpperPlus z k) Hup := by
      change eval (linUpperPlus z k) Hup + _ = 0 at hrec
      linear_combination hrec
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [pairUp2Face, htop_val]
    · simp only [pairUp2Face, Function.update_of_ne hv]
      exact hx₂_off _ fun htop ↦ hv (by
        funext m; have hm := congrFun htop (k.succAbove m); simpa [top5V, top4V] using hm)
  -- Order 3 forcing = `bilinH (homogSqPart 2 P) x₁ x₂ + eval x₁ (homogSqPart 3 P)`.
  have hforc3 (P : MvPolynomial (Vertex 4) K) (hP : ∀ v, P.degreeOf v ≤ 1) (hP0 : eval 0 P = 0)
      (j : Fin 5) (b : Bool) :
      faceJetForcing P 3 x j b =
        bilinH (homogSqPart 2 P) (fun v ↦ linSolPlus z (Fin.insertNth j b v))
          (fun v ↦ x₂ (Fin.insertNth j b v)) +
        eval (fun v ↦ linSolPlus z (Fin.insertNth j b v)) (homogSqPart 3 P) := by
    unfold faceJetForcing
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix (N := 3) (by omega) (fun w ↦ x (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxc] using this
    have hc1 : (fun v ↦ PowerSeries.coeff 1 (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v)) =
        fun v ↦ linSolPlus z (Fin.insertNth j b v) := by
      funext v; rw [coeff_prefix, ite_eq_left (by omega)]
      exact congrFun hx1 (Fin.insertNth j b v)
    have hc2 : (fun v ↦ PowerSeries.coeff 2 (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v)) =
        fun v ↦ x₂ (Fin.insertNth j b v) := by
      funext v; rw [coeff_prefix, ite_eq_left (by omega)]
    have h23 : ∑ k ∈ Finset.range (Fintype.card (Vertex 4) + 1),
        PowerSeries.coeff 3 (eval₂ PowerSeries.C (jetPrefix 3 (fun v ↦ x (Fin.insertNth j b v)))
          (homogSqPart k P)) =
        PowerSeries.coeff 3 (eval₂ PowerSeries.C (jetPrefix 3 (fun v ↦ x (Fin.insertNth j b v)))
          (homogSqPart 2 P)) +
        PowerSeries.coeff 3 (eval₂ PowerSeries.C (jetPrefix 3 (fun v ↦ x (Fin.insertNth j b v)))
          (homogSqPart 3 P)) := by
      have hcard : Fintype.card (Vertex 4) = 16 := by decide
      rw [← Finset.sum_subset (s₁ := {2, 3}) (by intro k hk; simp [hcard] at hk ⊢; omega)]
      · rw [Finset.sum_pair (by decide)]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rcases k with _ | _ | _ | _ | k
        · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
        · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
        · exact absurd rfl hk.1
        · exact absurd rfl hk.2
        · exact coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)
    rw [h23, coeff_three_eval₂_homogSqPart_two hconstPref, coeff_eval₂_homogSqPart_self hconstPref 3]
    rw [show (fun v ↦ PowerSeries.coeff 1 (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v)) =
          fun v ↦ linSolPlus z (Fin.insertNth j b v) from hc1,
        show (fun v ↦ PowerSeries.coeff 2 (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v)) =
          fun v ↦ x₂ (Fin.insertNth j b v) from hc2]
  have hx₃_low (j : Fin 5) :
      x₃ (Fin.insertNth j false top4V) =
        -pairLow3Bilin Hlo Hlo z j - eval (linLowerPlus z j) Clo := by
    have hrec := face_jet_recurrence hxc j false (hxlo j) 3 (by omega)
    rw [hPlog', hforc3 Plo hPlo hPlo0 j false, hx₂_lowFace j] at hrec
    simp only [one_mul] at hrec
    rw [sum_lowerPlus_of_initial_zero hx₃_init j] at hrec
    change pairLow3Bilin Hlo Hlo z j + eval (linLowerPlus z j) Clo + _ = 0 at hrec
    linear_combination hrec
  have hx₃_top (k : Fin 5) :
      x₃ top5V =
        (∑ j : Fin 5, (pairLow3Bilin Hlo Hlo z j + eval (linLowerPlus z j) Clo)) -
          pairLow3Bilin Hlo Hlo z k - eval (linLowerPlus z k) Clo -
          pairUp3Bilin Hlo Hup Hlo Hup z k - eval (linUpperPlus z k) Cup := by
    have hrec := face_jet_recurrence hxc k true (hxup k) 3 (by omega)
    rw [hPupg', hforc3 Pup hPup hPup0 k true, hx₂_upFace k] at hrec
    simp only [one_mul] at hrec
    rw [sum_upperPlus_of_initial_zero hx₃_init k] at hrec
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k, x₃ (Fin.insertNth j false top4V) =
        -(∑ j : Fin 5, (pairLow3Bilin Hlo Hlo z j + eval (linLowerPlus z j) Clo)) +
          (pairLow3Bilin Hlo Hlo z k + eval (linLowerPlus z k) Clo) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hx₃_low j]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ pairLow3Bilin Hlo Hlo z j + eval (linLowerPlus z j) Clo) (Finset.mem_univ k)
      have hneg : ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
            (-pairLow3Bilin Hlo Hlo z j - eval (linLowerPlus z j) Clo) =
          -∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
            (pairLow3Bilin Hlo Hlo z j + eval (linLowerPlus z j) Clo) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hneg]
      linear_combination -hsplit
    rw [hsum] at hrec
    change pairUp3Bilin Hlo Hup Hlo Hup z k + eval (linUpperPlus z k) Cup + _ = 0 at hrec
    linear_combination hrec
  have h0 := hx₃_top 0
  have hi := hx₃_top i
  unfold pairDefectPlus pairDeg3ForcingBilin
  linear_combination hi - h0

end PairDeg3Forcing

/-! ## 3. Order-4 vanishing & ZERO-MATRIX Order-5 `MAJ_2` kill -/

section Order4AndOrder5Maj

variable {K : Type*} [Field K]

/-- When `homogSqPart 2 = 0` on both `Plo` and `Pup`, the second jet `x₂ = 0`, so at order 4
the cubic part contributes zero forcing (`3 + 1` needs `x₂`), hence `homogSqPart 4` lies in
`ker(pairDefectPlus)`! -/
theorem deg4_pairDefectPlus_zero_of_deg2_zero {Plo Pup : MvPolynomial (Vertex 4) K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hPlo2 : homogSqPart 2 Plo = 0) (hPup2 : homogSqPart 2 Pup = 0)
    (hc : HasFormalCompletionPair Plo Pup) (z : InitialData 4 K) (i : Fin 5) :
    pairDefectPlus (homogSqPart 4 Plo) (homogSqPart 4 Pup) z i = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨x, hxi, hxc, hxlo, hxup⟩ := hc a ha0
  have hx1 : (fun v ↦ PowerSeries.coeff 1 (x v)) = linSolPlus z :=
    pair_coeff_one_eq_linSolPlus hPlo hPup hPlo0 hPup0 hPlog hPupg hxi hxc hxlo hxup
  have hPlog' : ConstantGradient.gradient Plo 0 = fun _ ↦ 1 := funext hPlog
  have hPupg' : ConstantGradient.gradient Pup 0 = fun _ ↦ 1 := funext hPupg
  -- Step 1: `x₂ = 0` everywhere!
  have hx2_zero : ∀ w : Vertex 5, PowerSeries.coeff 2 (x w) = 0 := by
    have hforc2 (P : MvPolynomial (Vertex 4) K) (hP : ∀ v, P.degreeOf v ≤ 1) (hP0 : eval 0 P = 0)
        (hP2 : homogSqPart 2 P = 0) (j : Fin 5) (b : Bool) : faceJetForcing P 2 x j b = 0 := by
      unfold faceJetForcing
      rw [← sum_homogSqPart_of_multiaffine hP]
      simp only [eval₂_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with _ | _ | _ | k
      · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
      · rw [hP2, eval₂_zero, map_zero]
      · refine coeff_eval₂_homogSqPart_of_lt (fun v ↦ ?_) (by omega)
        have := congrFun (constant_prefix (N := 2) (by omega) (fun w ↦ x (Fin.insertNth j b w))) v
        simpa [Function.comp_apply, hxc] using this
    have hx2_eq : (fun w ↦ PowerSeries.coeff 2 (x w)) = linSolPlus (0 : InitialData 4 K) := by
      refine linSolPlus_unique (fun v ↦ by simp [hxi v, a]) (fun j ↦ ?_) ?_
      · have hrec := face_jet_recurrence hxc j false (hxlo j) 2 (by omega)
        rw [hPlog', hforc2 Plo hPlo hPlo0 hPlo2 j false, zero_add] at hrec
        simpa only [one_mul] using hrec
      · have hrec := face_jet_recurrence hxc 0 true (hxup 0) 2 (by omega)
        rw [hPupg', hforc2 Pup hPup hPup0 hPup2 0 true, zero_add] at hrec
        simpa only [one_mul] using hrec
    intro w; rw [congrFun hx2_eq w, linSolPlus_zero']
  -- Step 2: Coefficient of `T^4` in `prod_{v ∈ S} f_v` vanishes for `|S| = 3` when `f_v` has
  -- `coeff 0 = 0` and `coeff 2 = 0`!
  have hcoeff4_deg3 : ∀ (f : Vertex 4 → PowerSeries K),
      (∀ v, PowerSeries.constantCoeff (f v) = 0) →
      (∀ v, PowerSeries.coeff 2 (f v) = 0) →
      ∀ (P : MvPolynomial (Vertex 4) K),
        PowerSeries.coeff 4 (eval₂ PowerSeries.C f (homogSqPart 3 P)) = 0 := by
    intro f hf0 hf2 P
    unfold homogSqPart
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X, map_sum, PowerSeries.coeff_C_mul]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [Finset.prod_insert (by simp [huv, huw]), Finset.prod_insert (by simp [hvw]),
        Finset.prod_singleton]
    have hprod0 : PowerSeries.coeff 4 (f u * (f v * f w)) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp4 : p.1 + p.2 = 4 := Finset.mem_antidiagonal.mp hp
      have hfu0 : PowerSeries.coeff 0 (f u) = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hf0 u
      have hfv0 : PowerSeries.coeff 0 (f v) = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hf0 v
      have hfw0 : PowerSeries.coeff 0 (f w) = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hf0 w
      rcases p with ⟨p1, p2⟩
      dsimp only at hp4 ⊢
      have hp1_le : p1 ≤ 4 := by omega
      interval_cases p1
      · rw [hfu0, zero_mul]
      · -- `p1 = 1, p2 = 3`: `coeff 3 (f v * f w)` sums over `(0,3), (1,2), (2,1), (3,0)`, all 0!
        rw [show p2 = 3 by omega, PowerSeries.coeff_mul]
        have h3 : ∑ q ∈ Finset.antidiagonal 3, PowerSeries.coeff q.1 (f v) * PowerSeries.coeff q.2 (f w) = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hq3 : q.1 + q.2 = 3 := Finset.mem_antidiagonal.mp hq
          rcases q with ⟨q1, q2⟩; dsimp only at hq3 ⊢
          have hq1_le : q1 ≤ 3 := by omega
          interval_cases q1
          · rw [hfv0, zero_mul]
          · rw [show q2 = 2 by omega, hf2 w, mul_zero]
          · rw [hf2 v, zero_mul]
          · rw [show q2 = 0 by omega, hfw0, mul_zero]
        rw [h3, mul_zero]
      · rw [hf2 u, zero_mul]
      · -- `p1 = 3, p2 = 1`: `coeff 1 (f v * f w) = c0*c1 + c1*c0 = 0`!
        rw [show p2 = 1 by omega, PowerSeries.coeff_mul]
        have h1 : ∑ q ∈ Finset.antidiagonal 1, PowerSeries.coeff q.1 (f v) * PowerSeries.coeff q.2 (f w) = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hq1 : q.1 + q.2 = 1 := Finset.mem_antidiagonal.mp hq
          rcases q with ⟨q1, q2⟩; dsimp only at hq1 ⊢
          have hq1_le : q1 ≤ 1 := by omega
          interval_cases q1
          · rw [hfv0, zero_mul]
          · rw [show q2 = 0 by omega, hfw0, mul_zero]
        rw [h1, mul_zero]
      · -- `p1 = 4, p2 = 0`: `coeff 0 (f v * f w) = 0`!
        rw [show p2 = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hf0 v, zero_mul, mul_zero]
    rw [hprod0, mul_zero]
  -- Step 3: Order 4 forcing = `eval (linFace) (homogSqPart 4 P)`!
  have hforc4 (P : MvPolynomial (Vertex 4) K) (hP : ∀ v, P.degreeOf v ≤ 1) (hP0 : eval 0 P = 0)
      (hP2 : homogSqPart 2 P = 0) (j : Fin 5) (b : Bool) :
      faceJetForcing P 4 x j b = eval (fun v ↦ linSolPlus z (Fin.insertNth j b v)) (homogSqPart 4 P) := by
    unfold faceJetForcing
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix 4 (fun w ↦ x (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix (N := 4) (by omega) (fun w ↦ x (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxc] using this
    have hc2Pref : ∀ v,
        PowerSeries.coeff 2 (jetPrefix 4 (fun w ↦ x (Fin.insertNth j b w)) v) = 0 := by
      intro v; rw [coeff_prefix, ite_eq_left (by omega)]; exact hx2_zero _
    rw [Finset.sum_eq_single 4]
    · have hc1 : (fun v ↦ PowerSeries.coeff 1 (jetPrefix 4 (fun w ↦ x (Fin.insertNth j b w)) v)) =
          fun v ↦ linSolPlus z (Fin.insertNth j b v) := by
        funext v; rw [coeff_prefix, ite_eq_left (by omega)]
        exact congrFun hx1 (Fin.insertNth j b v)
      rw [coeff_eval₂_homogSqPart_self hconstPref 4, hc1]
    · intro k _ hk4
      rcases k with _ | _ | _ | _ | _ | k
      · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
      · rw [hP2, eval₂_zero, map_zero]
      · exact hcoeff4_deg3 _ hconstPref hc2Pref P
      · exact absurd rfl hk4
      · exact coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)
    · intro hnot
      have hcard : Fintype.card (Vertex 4) = 16 := by decide
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  let x₄ : Vertex 5 → K := fun v ↦ PowerSeries.coeff 4 (x v)
  have hx₄_init : ∀ v : InitialVertex 4, x₄ v.val = 0 := fun v ↦ by simp [x₄, hxi v, a]
  have hx₄_low (j : Fin 5) : x₄ (Fin.insertNth j false top4V) = -eval (linLowerPlus z j) (homogSqPart 4 Plo) := by
    have hrec := face_jet_recurrence hxc j false (hxlo j) 4 (by omega)
    rw [hPlog', hforc4 Plo hPlo hPlo0 hPlo2 j false] at hrec
    simp only [one_mul] at hrec
    rw [sum_lowerPlus_of_initial_zero hx₄_init j] at hrec
    exact eq_neg_of_add_eq_zero_right hrec
  have hx₄_top (k : Fin 5) :
      x₄ top5V =
        (∑ j : Fin 5, eval (linLowerPlus z j) (homogSqPart 4 Plo)) -
          eval (linLowerPlus z k) (homogSqPart 4 Plo) -
          eval (linUpperPlus z k) (homogSqPart 4 Pup) := by
    have hrec := face_jet_recurrence hxc k true (hxup k) 4 (by omega)
    rw [hPupg', hforc4 Pup hPup hPup0 hPup2 k true] at hrec
    simp only [one_mul] at hrec
    rw [sum_upperPlus_of_initial_zero hx₄_init k] at hrec
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k, x₄ (Fin.insertNth j false top4V) =
        -(∑ j : Fin 5, eval (linLowerPlus z j) (homogSqPart 4 Plo)) +
          eval (linLowerPlus z k) (homogSqPart 4 Plo) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hx₄_low j, Finset.sum_neg_distrib]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ eval (linLowerPlus z j) (homogSqPart 4 Plo)) (Finset.mem_univ k)
      linear_combination -hsplit
    rw [hsum] at hrec
    change eval (linUpperPlus z k) (homogSqPart 4 Pup) + _ = 0 at hrec
    linear_combination hrec
  have h0 := hx₄_top 0
  have hi := hx₄_top i
  unfold pairDefectPlus
  linear_combination hi - h0

/-! ### Majority-weight cubic cocycle `MAJ_2` and its ZERO-MATRIX Order-5 kill -/

/-- Majority weight of a triple of 4-cube vertices: number of coordinates where ≥ 2 vertices have bit `true`. -/
def majWeightV (a b c : Vertex 4) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 ↦
    ((if a i then 1 else 0) + (if b i then 1 else 0) + (if c i then 1 else 0)) ≥ 2).card

/-- Majority weight of a 3-element `Finset (Vertex 4)`: number of coordinates with ≥ 2 `true` bits in `S`. -/
def majWeightSet (S : Finset (Vertex 4)) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ (S.filter fun v ↦ v i = true).card).card

/-- Lower component of the antisymmetric cubic cocycle `MAJ_2`: coeff `5 - 2 * |maj(S)|` on `|S| = 3`. -/
noncomputable def maj2Lo {R : Type*} [CommRing R] : MvPolynomial (Vertex 4) R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
    C ((5 : R) - 2 * (majWeightSet S : R)) * ∏ v ∈ S, X v

/-- Upper component of the antisymmetric cubic cocycle `MAJ_2`: coeff `3 - 2 * |maj(S)|` on `|S| = 3`. -/
noncomputable def maj2Up {R : Type*} [CommRing R] : MvPolynomial (Vertex 4) R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
    C ((3 : R) - 2 * (majWeightSet S : R)) * ∏ v ∈ S, X v

theorem coeff_maj2Lo_sqExp {R : Type*} [CommRing R] (U : Finset (Vertex 4)) :
    (maj2Lo (R := R)).coeff (sqExp U) =
      if U.card = 3 then (5 : R) - 2 * (majWeightSet U : R) else 0 := by
  classical
  unfold maj2Lo
  rw [coeff_sum]
  by_cases hU : U.card = 3
  · rw [ite_eq_left hU, Finset.sum_eq_single U]
    · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro S _ hSU
      rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hSU (sqExp_injective h)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hnot
  · rw [ite_eq_right hU]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    have hne : sqExp S ≠ sqExp U := fun h ↦ hU (by rw [← sqExp_injective h, hcard])
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right hne, mul_zero]

theorem coeff_maj2Up_sqExp {R : Type*} [CommRing R] (U : Finset (Vertex 4)) :
    (maj2Up (R := R)).coeff (sqExp U) =
      if U.card = 3 then (3 : R) - 2 * (majWeightSet U : R) else 0 := by
  classical
  unfold maj2Up
  rw [coeff_sum]
  by_cases hU : U.card = 3
  · rw [ite_eq_left hU, Finset.sum_eq_single U]
    · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro S _ hSU
      rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hSU (sqExp_injective h)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hnot
  · rw [ite_eq_right hU]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    have hne : sqExp S ≠ sqExp U := fun h ↦ hU (by rw [← sqExp_injective h, hcard])
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right hne, mul_zero]

theorem antiPoly_maj2Lo {R : Type*} [CommRing R] :
    antiPoly (maj2Lo (R := R)) = -maj2Up := by
  classical
  have h1 : ∀ v, (antiPoly (maj2Lo (R := R))).degreeOf v ≤ 1 :=
    degreeOf_antiPoly_le_one (fun v ↦ (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦
      (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v)))
  have h2 : ∀ v, (-maj2Up (R := R)).degreeOf v ≤ 1 := fun v ↦ by
    rw [degreeOf_neg]
    exact (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦
      (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v))
  rw [eq_sum_sqExp_of_multiaffine h1, eq_sum_sqExp_of_multiaffine h2]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hc : (antiPoly (maj2Lo (R := R))).coeff (sqExp S) = (-maj2Up (R := R)).coeff (sqExp S) := by
    have hma_lo : ∀ v, (maj2Lo (R := R)).degreeOf v ≤ 1 := fun v ↦
      (degreeOf_sum_le v _ _).trans (Finset.sup_le fun T _ ↦
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one T v))
    rw [coeff_antiPoly_sqExp hma_lo,
        coeff_maj2Lo_sqExp, coeff_neg, coeff_maj2Up_sqExp,
        Finset.card_image_of_injective _ anti4V_bijective.1]
    by_cases hS : S.card = 3
    · rw [ite_eq_left hS, ite_eq_left hS]
      have hmaj : majWeightSet (S.image anti4V) + majWeightSet S = 4 := by
        unfold majWeightSet
        have hcomp : (Finset.univ.filter fun i : Fin 4 ↦
            2 ≤ ((S.image anti4V).filter fun v ↦ v i = true).card) =
          (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ (S.filter fun v ↦ v i = true).card)ᶜ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
          have himg : ((S.image anti4V).filter fun v ↦ v i = true).card =
              (S.filter fun v ↦ v i = false).card := by
            have heq : (S.image anti4V).filter (fun v ↦ v i = true) =
                (S.filter fun v ↦ v i = false).image anti4V := by
              ext v; simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨u, hu, rfl⟩, hvi⟩; exact ⟨u, ⟨hu, by simpa [anti4V] using hvi⟩, rfl⟩
              · rintro ⟨u, ⟨hu, hui⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, by simp [anti4V, hui]⟩
            rw [heq, Finset.card_image_of_injective _ anti4V_bijective.1]
          have hpart : (S.filter fun v ↦ v i = true).card + (S.filter fun v ↦ v i = false).card = 3 := by
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.mpr fun _ _ ht hf ↦ by simp [ht] at hf)]
            have hun : (S.filter fun v ↦ v i = true) ∪ (S.filter fun v ↦ v i = false) = S := by
              ext v; simp only [Finset.mem_union, Finset.mem_filter]; cases v i <;> simp
            rw [hun, hS]
          rw [himg]; omega
        rw [hcomp, Finset.card_compl, Fintype.card_fin]
        have hle : (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ (S.filter fun v ↦ v i = true).card).card ≤ 4 :=
          (Finset.card_le_univ _).trans (by decide)
        omega
      have hcast : (majWeightSet (S.image anti4V) : R) + (majWeightSet S : R) = 4 := by
        rw [← Nat.cast_add, hmaj]; norm_num
      linear_combination -2 * hcast
    · rw [ite_eq_right hS, ite_eq_right hS, neg_zero]
  rw [hc]

/-- Exact directional derivative of a homogeneous degree-3 squarefree polynomial `C3`:
`trilinC C3 f g = ∑_{|S|=3} coeff(S) * ∑_{v ∈ S} g(v) * ∏_{u ∈ S.erase v} f(u)`. -/
noncomputable def trilinC {R : Type*} [CommRing R] (C3 : MvPolynomial (Vertex 4) R)
    (f g : Vertex 4 → R) : R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
    C3.coeff (sqExp S) * ∑ v ∈ S, g v * ∏ u ∈ S.erase v, f u

/-- Exact coefficient of `T^5` in `eval₂ C (f) (homogSqPart 3 P)` when `coeff 0 = coeff 2 = coeff 4 = 0`. -/
private theorem coeff_five_eval₂_homogSqPart_three
    {f : Vertex 4 → PowerSeries K}
    (hf0 : ∀ v, PowerSeries.constantCoeff (f v) = 0)
    (hf2 : ∀ v, PowerSeries.coeff 2 (f v) = 0)
    (P : MvPolynomial (Vertex 4) K) :
    PowerSeries.coeff 5 (eval₂ PowerSeries.C f (homogSqPart 3 P)) =
      trilinC (homogSqPart 3 P) (fun v ↦ PowerSeries.coeff 1 (f v)) (fun v ↦ PowerSeries.coeff 3 (f v)) := by
  classical
  unfold trilinC
  conv_lhs => unfold homogSqPart
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X, map_sum, PowerSeries.coeff_C_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
  rw [coeff_homogSqPart_sqExp, ite_eq_left hcard]
  congr 1
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
  have hfu0 : PowerSeries.coeff 0 (f u) = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hf0 u
  have hfv0 : PowerSeries.coeff 0 (f v) = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hf0 v
  have hfw0 : PowerSeries.coeff 0 (f w) = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hf0 w
  rw [Finset.prod_insert (by simp [huv, huw]), Finset.prod_insert (by simp [hvw]), Finset.prod_singleton]
  rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
  have heu : ({u, v, w} : Finset (Vertex 4)).erase u = {v, w} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1,
           fun h ↦ ⟨by rcases h with rfl | rfl; exact huv.symm; exact huw.symm, Or.inr h⟩⟩
  have hev : ({u, v, w} : Finset (Vertex 4)).erase v = {u, w} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr (h.resolve_left h1)),
           fun h ↦ ⟨by rcases h with rfl | rfl; exact huv; exact hvw.symm,
                    h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h'))⟩⟩
  have hew : ({u, v, w} : Finset (Vertex 4)).erase w = {u, v} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr (h.resolve_right h1)),
           fun h ↦ ⟨by rcases h with rfl | rfl; exact huw; exact hvw,
                    h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h'))⟩⟩
  rw [heu, hev, hew, Finset.prod_pair hvw, Finset.prod_pair huw, Finset.prod_pair huv]
  -- Expand `coeff 5 (f u * (f v * f w))` directly via `coeff_mul`!
  rw [PowerSeries.coeff_mul]
  have h5_expand : ∑ p ∈ Finset.antidiagonal 5,
      PowerSeries.coeff p.1 (f u) * PowerSeries.coeff p.2 (f v * f w) =
      PowerSeries.coeff 1 (f u) * PowerSeries.coeff 4 (f v * f w) +
      PowerSeries.coeff 3 (f u) * PowerSeries.coeff 2 (f v * f w) := by
    have hsub : ({(1, 4), (3, 2)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal 5 := by decide
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide)]
    · intro p hp hnot
      have hp5 : p.1 + p.2 = 5 := Finset.mem_antidiagonal.mp hp
      rcases p with ⟨p1, p2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
      dsimp only at hp5 ⊢
      have hp1_le : p1 ≤ 5 := by omega
      interval_cases p1
      · rw [hfu0, zero_mul]
      · exact absurd ⟨rfl, by omega⟩ hnot.1
      · rw [hf2 u, zero_mul]
      · exact absurd ⟨rfl, by omega⟩ hnot.2
      · -- `p1 = 4, p2 = 1`: `coeff 1 (f v * f w) = 0`!
        rw [show p2 = 1 by omega, PowerSeries.coeff_mul]
        have h1 : ∑ q ∈ Finset.antidiagonal 1, PowerSeries.coeff q.1 (f v) * PowerSeries.coeff q.2 (f w) = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hq1 : q.1 + q.2 = 1 := Finset.mem_antidiagonal.mp hq
          rcases q with ⟨q1, q2⟩; dsimp only at hq1 ⊢
          have hq1_le : q1 ≤ 1 := by omega
          interval_cases q1
          · rw [hfv0, zero_mul]
          · rw [show q2 = 0 by omega, hfw0, mul_zero]
        rw [h1, mul_zero]
      · rw [show p2 = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hf0 v, zero_mul, mul_zero]
  rw [h5_expand]
  have h4_vw : PowerSeries.coeff 4 (f v * f w) =
      PowerSeries.coeff 1 (f v) * PowerSeries.coeff 3 (f w) +
      PowerSeries.coeff 3 (f v) * PowerSeries.coeff 1 (f w) := by
    rw [PowerSeries.coeff_mul]
    have hsub : ({(1, 3), (3, 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal 4 := by decide
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide)]
    · intro q hq hnot
      have hq4 : q.1 + q.2 = 4 := Finset.mem_antidiagonal.mp hq
      rcases q with ⟨q1, q2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
      dsimp only at hq4 ⊢
      have hq1_le : q1 ≤ 4 := by omega
      interval_cases q1
      · rw [hfv0, zero_mul]
      · exact absurd ⟨rfl, by omega⟩ hnot.1
      · rw [hf2 v, zero_mul]
      · exact absurd ⟨rfl, by omega⟩ hnot.2
      · rw [show q2 = 0 by omega, hfw0, mul_zero]
  have h2_vw : PowerSeries.coeff 2 (f v * f w) =
      PowerSeries.coeff 1 (f v) * PowerSeries.coeff 1 (f w) := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (1, 1)]
    · intro q hq hne
      have hq2 : q.1 + q.2 = 2 := Finset.mem_antidiagonal.mp hq
      rcases q with ⟨q1, q2⟩; dsimp only at hq2 ⊢
      have hq1_le : q1 ≤ 2 := by omega
      interval_cases q1
      · rw [hfv0, zero_mul]
      · have hq2' : q2 = 1 := by omega
        subst hq2'; exact absurd rfl hne
      · rw [show q2 = 0 by omega, hfw0, mul_zero]
    · intro h; exact absurd (by decide) h
  rw [h4_vw, h2_vw]
  ring

/-- The 8-vertex exact integer 5-cube linear solution killing `MAJ_2` at order 5!
Nonzero entries: `8 ↦ 1, 9 ↦ -1, 10 ↦ -1, 11 ↦ 1, 20 ↦ 1, 21 ↦ -1, 22 ↦ -1, 23 ↦ 1`. -/
def majWitVecZ (w : Fin 32) : ℤ :=
  match w.val with
  | 8  =>  1 | 9  => -1 | 10 => -1 | 11 =>  1
  | 20 =>  1 | 21 => -1 | 22 => -1 | 23 =>  1
  | _  =>  0

/-- Integer bit index of a 5-cube vertex `w : Vertex 5` in `Fin 32`. -/
def v5ToBit (w : Vertex 5) : Fin 32 :=
  ⟨(if w 0 then 1 else 0) + (if w 1 then 2 else 0) + (if w 2 then 4 else 0) +
   (if w 3 then 8 else 0) + (if w 4 then 16 else 0), by split_ifs <;> omega⟩

/-- Bit index of a 4-cube vertex `v : Vertex 4` in `Fin 16`. -/
def v4ToBit (v : Vertex 4) : Fin 16 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) +
   (if v 3 then 8 else 0), by split_ifs <;> omega⟩

/-- Convert a `Fin 16` bit index back to `Vertex 4`. -/
def bitToV4 (m : Fin 16) : Vertex 4 := fun i ↦ m.val.testBit i.val

/-- Convert a `Fin 32` bit index back to `Vertex 5`. -/
def bitToV5 (m : Fin 32) : Vertex 5 := fun i ↦ m.val.testBit i.val

theorem v5ToBit_bitToV5 (m : Fin 32) : v5ToBit (bitToV5 m) = m := by
  revert m; decide +kernel

theorem bitToV5_v5ToBit (w : Vertex 5) : bitToV5 (v5ToBit w) = w := by
  have hall : ∀ (b0 b1 b2 b3 b4 : Bool) (i : Fin 5),
      bitToV5 (v5ToBit ![b0, b1, b2, b3, b4]) i = ![b0, b1, b2, b3, b4] i := by decide +kernel
  funext i
  have hw : w = ![w 0, w 1, w 2, w 3, w 4] := by
    funext j; fin_cases j <;> rfl
  rw [hw]; exact hall (w 0) (w 1) (w 2) (w 3) (w 4) i

theorem v4ToBit_bitToV4 (m : Fin 16) : v4ToBit (bitToV4 m) = m := by
  revert m; decide +kernel

theorem bitToV4_v4ToBit (v : Vertex 4) : bitToV4 (v4ToBit v) = v := by
  have hall : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 4),
      bitToV4 (v4ToBit ![b0, b1, b2, b3]) i = ![b0, b1, b2, b3] i := by decide +kernel
  funext i
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    funext j; fin_cases j <;> rfl
  rw [hv]; exact hall (v 0) (v 1) (v 2) (v 3) i

/-- Helper: integer `insertBit` on `Fin 16` → `Fin 32`. -/
def insBit (v : Fin 16) (i : Fin 5) (b : Bool) : Fin 32 :=
  v5ToBit (Fin.insertNth i b (bitToV4 v))

/-- Initial data of the 8-vertex witness in any ring `R`. -/
def zMajWit (R : Type*) [CommRing R] : InitialData 4 R :=
  fun v ↦ (majWitVecZ (v5ToBit v.val) : R)

private theorem majWitVecZ_face_sum :
    ∀ (i : Fin 5) (b : Bool), ∑ v : Fin 16, majWitVecZ (insBit v i b) = 0 := by
  decide +kernel

/-- The all-plus linear completion of `zMajWit K` is literally `majWitVecZ` cast to `K`! -/
theorem linSolPlus_zMajWit :
    linSolPlus (zMajWit K) = fun w ↦ (majWitVecZ (v5ToBit w) : K) := by
  symm
  refine linSolPlus_unique (fun _ ↦ rfl) (fun j ↦ ?_) ?_
  · have hbij : ∑ v : Vertex 4, (majWitVecZ (v5ToBit (Fin.insertNth j false v)) : K) =
        ∑ m : Fin 16, (majWitVecZ (insBit m j false) : K) := by
      refine Fintype.sum_bijective v4ToBit ⟨fun a b h ↦ by rw [← bitToV4_v4ToBit a, ← bitToV4_v4ToBit b, h],
        fun m ↦ ⟨bitToV4 m, v4ToBit_bitToV4 m⟩⟩ _ _ fun v ↦ ?_
      simp [insBit, bitToV4_v4ToBit]
    rw [hbij, ← Int.cast_sum, majWitVecZ_face_sum j false, Int.cast_zero]
  · have hbij : ∑ v : Vertex 4, (majWitVecZ (v5ToBit (Fin.insertNth 0 true v)) : K) =
        ∑ m : Fin 16, (majWitVecZ (insBit m 0 true) : K) := by
      refine Fintype.sum_bijective v4ToBit ⟨fun a b h ↦ by rw [← bitToV4_v4ToBit a, ← bitToV4_v4ToBit b, h],
        fun m ↦ ⟨bitToV4 m, v4ToBit_bitToV4 m⟩⟩ _ _ fun v ↦ ?_
      simp [insBit, bitToV4_v4ToBit]
    rw [hbij, ← Int.cast_sum, majWitVecZ_face_sum 0 true, Int.cast_zero]

/-- On all 4 faces `(L_1, L_2, U_1, U_2)`, `majWitVecZ` has at most 4 nonzero vertices! -/
private theorem majWitVecZ_support_le_four :
    ∀ (j : Fin 5) (b : Bool), (j = 1 ∨ j = 2) →
      ((Finset.univ : Finset (Fin 16)).filter fun v ↦ majWitVecZ (insBit v j b) ≠ 0).card ≤ 4 := by
  decide +kernel

/-- Therefore EVERY homogeneous degree-5 squarefree polynomial vanishes identically on
`L_1, L_2, U_1, U_2` of `linSolPlus (zMajWit K)`! -/
private theorem eval_homogSqPart5_zMajWit_zero (E : MvPolynomial (Vertex 4) K)
    (j : Fin 5) (b : Bool) (hj : j = 1 ∨ j = 2) :
    eval (fun v ↦ linSolPlus (zMajWit K) (Fin.insertNth j b v)) (homogSqPart 5 E) = 0 := by
  classical
  unfold homogSqPart
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = 5 := (Finset.mem_powersetCard.mp hS).2
  -- By Pigeonhole, `S` (size 5) cannot fit in the ≤ 4 nonzero vertices of face `(j, b)`!
  have hex : ∃ v ∈ S, majWitVecZ (v5ToBit (Fin.insertNth j b v)) = 0 := by
    by_contra hall
    push Not at hall
    have hsub : S.image v4ToBit ⊆
        (Finset.univ : Finset (Fin 16)).filter fun m ↦ majWitVecZ (insBit m j b) ≠ 0 := by
      intro m hm
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [insBit, bitToV4_v4ToBit] using hall v hvS
    have hle := (Finset.card_le_card hsub).trans (majWitVecZ_support_le_four j b hj)
    have hinj : Function.Injective v4ToBit := fun a b h ↦ by
      rw [← bitToV4_v4ToBit a, ← bitToV4_v4ToBit b, h]
    rw [Finset.card_image_of_injective _ hinj, hcard] at hle
    omega
  obtain ⟨v, hvS, hv0⟩ := hex
  have hprod0 : ∏ u ∈ S, linSolPlus (zMajWit K) (Fin.insertNth j b u) = 0 := by
    refine Finset.prod_eq_zero hvS ?_
    rw [linSolPlus_zMajWit]; dsimp only; rw [hv0, Int.cast_zero]
  rw [hprod0, mul_zero]

/-! #### Exact integer evaluation of the order-5 `MAJ_2` forcing at `zMajWit` -/

def majWeight3Nat (a b c : Fin 16) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 ↦
    2 ≤ (if a.val.testBit i.val then 1 else 0) +
        (if b.val.testBit i.val then 1 else 0) +
        (if c.val.testBit i.val then 1 else 0)).card

private def evalCubicZ (cFn : Fin 16 → Fin 16 → Fin 16 → ℤ) (fv : Fin 16 → ℤ) : ℤ :=
  ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
    if a < b ∧ b < c then cFn a b c * fv a * fv b * fv c else 0

private def evalTrilinZ (cFn : Fin 16 → Fin 16 → Fin 16 → ℤ) (fv gv : Fin 16 → ℤ) : ℤ :=
  ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
    if a < b ∧ b < c then
      cFn a b c * (gv a * fv b * fv c + fv a * gv b * fv c + fv a * fv b * gv c)
    else 0

private def cE3Z (_ _ _ : Fin 16) : ℤ := 1
private def cMajLoZ (a b c : Fin 16) : ℤ := 5 - 2 * (majWeight3Nat a b c : ℤ)
private def cMajUpZ (a b c : Fin 16) : ℤ := 3 - 2 * (majWeight3Nat a b c : ℤ)

private def majWitF5BilinZ
    (c1Lo c1Up c2Lo c2Up : Fin 16 → Fin 16 → Fin 16 → ℤ) : ℤ :=
  let face1 (j : Fin 5) (b : Bool) (v : Fin 16) : ℤ := majWitVecZ (insBit v j b)
  let x3Lo (j : Fin 5) : ℤ := -evalCubicZ c2Lo (face1 j false)
  let x3Top : ℤ := -(∑ j : Fin 5, if j ≠ 0 then x3Lo j else 0) - evalCubicZ c2Up (face1 0 true)
  let x3FaceLo (j : Fin 5) (v : Fin 16) : ℤ := if v = 15 then x3Lo j else 0
  let x3FaceUp (k : Fin 5) (v : Fin 16) : ℤ :=
    if v = 15 then x3Top
    else if weight (bitToV5 (insBit v k true)) = 4 then
      x3Lo (missCoord (bitToV5 (insBit v k true)))
    else 0
  let dlo1 := evalTrilinZ c1Lo (face1 1 false) (x3FaceLo 1)
  let dlo2 := evalTrilinZ c1Lo (face1 2 false) (x3FaceLo 2)
  let dup1 := evalTrilinZ c1Up (face1 1 true) (x3FaceUp 1)
  let dup2 := evalTrilinZ c1Up (face1 2 true) (x3FaceUp 2)
  (dlo1 - dlo2) + (dup1 - dup2)

private theorem majWitF5_EE_zero : majWitF5BilinZ cE3Z cE3Z cE3Z cE3Z = 0 := by decide +kernel
private theorem majWitF5_EM_zero :
    majWitF5BilinZ cE3Z cE3Z cMajLoZ cMajUpZ + majWitF5BilinZ cMajLoZ cMajUpZ cE3Z cE3Z = 0 := by
  decide +kernel
private theorem majWitF5_MM_eq : majWitF5BilinZ cMajLoZ cMajUpZ cMajLoZ cMajUpZ = -48 := by
  decide +kernel

private theorem eval_cubic_eq_evalCubicZ (C3 : MvPolynomial (Vertex 4) K)
    (cFn : Fin 16 → Fin 16 → Fin 16 → ℤ)
    (hC3 : ∀ S : Finset (Vertex 4), S.card = 3 →
      ∀ a b c : Fin 16, a < b → b < c → S = {bitToV4 a, bitToV4 b, bitToV4 c} →
        C3.coeff (sqExp S) = (cFn a b c : K))
    (hdeg3 : homogSqPart 3 C3 = C3)
    (fv : Fin 16 → ℤ) :
    eval (fun v ↦ (fv (v4ToBit v) : K)) C3 = (evalCubicZ cFn fv : K) := by
  classical
  rw [← hdeg3]
  unfold homogSqPart evalCubicZ
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, Int.cast_sum]
  -- Biject 3-element Finsets `S` with ordered triples `(a, b, c)` (`a < b < c`).
  let T3 : Finset (Fin 16 × Fin 16 × Fin 16) :=
    Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
  have hrhs : ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
        ((if a < b ∧ b < c then cFn a b c * fv a * fv b * fv c else 0 : ℤ) : K) =
      ∑ t ∈ T3, ((cFn t.1 t.2.1 t.2.2 : K) * (fv t.1 : K) * (fv t.2.1 : K) * (fv t.2.2 : K)) := by
    rw [Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun t _ ↦ ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)))
    ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h12, h23⟩ := (Finset.mem_filter.mp ht).2
    have hne12 : bitToV4 t.1 ≠ bitToV4 t.2.1 := fun h ↦ ne_of_lt h12 (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.1, h])
    have hne13 : bitToV4 t.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt (lt_trans h12 h23) (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.2, h])
    have hne23 : bitToV4 t.2.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt h23 (by rw [← v4ToBit_bitToV4 t.2.1, ← v4ToBit_bitToV4 t.2.2, h])
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  · intro t1 ht1 t2 ht2 heq
    obtain ⟨h12, h23⟩ := (Finset.mem_filter.mp ht1).2
    obtain ⟨g12, g23⟩ := (Finset.mem_filter.mp ht2).2
    have hmem : ∀ m : Fin 16, (m = t1.1 ∨ m = t1.2.1 ∨ m = t1.2.2) ↔
        (m = t2.1 ∨ m = t2.2.1 ∨ m = t2.2.2) := by
      intro m
      have := congrArg (bitToV4 m ∈ ·) heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have hinj : ∀ x y : Fin 16, bitToV4 x = bitToV4 y ↔ x = y := fun x y ↦
        ⟨fun h ↦ by rw [← v4ToBit_bitToV4 x, ← v4ToBit_bitToV4 y, h], fun h ↦ h ▸ rfl⟩
      simpa only [hinj] using this.to_iff
    have ha1 := (hmem t1.1).mp (Or.inl rfl)
    have hb1 := (hmem t1.2.1).mp (Or.inr (Or.inl rfl))
    have hc1 := (hmem t1.2.2).mp (Or.inr (Or.inr rfl))
    have ha2 := (hmem t2.1).mpr (Or.inl rfl)
    have hb2 := (hmem t2.2.1).mpr (Or.inr (Or.inl rfl))
    have hc2 := (hmem t2.2.2).mpr (Or.inr (Or.inr rfl))
    ext <;> omega
  · intro S hS
    have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    set a := v4ToBit u; set b := v4ToBit v; set c := v4ToBit w
    have ha' : bitToV4 a = u := bitToV4_v4ToBit u
    have hb' : bitToV4 b = v := bitToV4_v4ToBit v
    have hc' : bitToV4 c = w := bitToV4_v4ToBit w
    have hab : a ≠ b := fun h ↦ huv (by rw [← ha', ← hb', h])
    have hac : a ≠ c := fun h ↦ huw (by rw [← ha', ← hc', h])
    have hbc : b ≠ c := fun h ↦ hvw (by rw [← hb', ← hc', h])
    have hmk : ∀ (x y z : Fin 16), x < y → y < z →
        ({bitToV4 x, bitToV4 y, bitToV4 z} : Finset (Vertex 4)) = {u, v, w} →
        ∃ t, ∃ (_ : t ∈ T3), ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)) = {u, v, w} :=
      fun x y z hxy hyz heq ↦ ⟨(x, y, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz⟩, heq⟩
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact hmk a b c h1 h3 (by rw [ha', hb', hc'])
    · exact hmk a c b h2 h3 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
    · exact hmk c a b h2 h1 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact hmk b a c h1 h2 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
    · exact hmk b c a h3 h2 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact hmk c b a h3 h1 (by rw [ha', hb', hc']; ext x; simp; tauto)
  · intro t ht
    obtain ⟨h12, h23⟩ := (Finset.mem_filter.mp ht).2
    have hne12 : bitToV4 t.1 ≠ bitToV4 t.2.1 := fun h ↦ ne_of_lt h12 (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.1, h])
    have hne13 : bitToV4 t.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt (lt_trans h12 h23) (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.2, h])
    have hne23 : bitToV4 t.2.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt h23 (by rw [← v4ToBit_bitToV4 t.2.1, ← v4ToBit_bitToV4 t.2.2, h])
    have hcard : ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
    rw [hC3 _ hcard t.1 t.2.1 t.2.2 h12 h23 rfl,
        Finset.prod_insert (by simp [hne12, hne13]), Finset.prod_pair hne23,
        v4ToBit_bitToV4, v4ToBit_bitToV4, v4ToBit_bitToV4]
    ring

private theorem trilinC_eq_evalTrilinZ (C3 : MvPolynomial (Vertex 4) K)
    (cFn : Fin 16 → Fin 16 → Fin 16 → ℤ)
    (hC3 : ∀ S : Finset (Vertex 4), S.card = 3 →
      ∀ a b c : Fin 16, a < b → b < c → S = {bitToV4 a, bitToV4 b, bitToV4 c} →
        C3.coeff (sqExp S) = (cFn a b c : K))
    (fv gv : Fin 16 → ℤ) :
    trilinC C3 (fun v ↦ (fv (v4ToBit v) : K)) (fun v ↦ (gv (v4ToBit v) : K)) =
      (evalTrilinZ cFn fv gv : K) := by
  classical
  unfold trilinC evalTrilinZ
  simp only [Int.cast_sum]
  let T3 : Finset (Fin 16 × Fin 16 × Fin 16) :=
    Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
  have hrhs : ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
        ((if a < b ∧ b < c then
          cFn a b c * (gv a * fv b * fv c + fv a * gv b * fv c + fv a * fv b * gv c) else 0 : ℤ) : K) =
      ∑ t ∈ T3, ((cFn t.1 t.2.1 t.2.2 : K) *
        ((gv t.1 : K) * (fv t.2.1 : K) * (fv t.2.2 : K) +
         (fv t.1 : K) * (gv t.2.1 : K) * (fv t.2.2 : K) +
         (fv t.1 : K) * (fv t.2.1 : K) * (gv t.2.2 : K))) := by
    rw [Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun t _ ↦ ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)))
    ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h12, h23⟩ := (Finset.mem_filter.mp ht).2
    have hne12 : bitToV4 t.1 ≠ bitToV4 t.2.1 := fun h ↦ ne_of_lt h12 (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.1, h])
    have hne13 : bitToV4 t.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt (lt_trans h12 h23) (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.2, h])
    have hne23 : bitToV4 t.2.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt h23 (by rw [← v4ToBit_bitToV4 t.2.1, ← v4ToBit_bitToV4 t.2.2, h])
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  · intro t1 ht1 t2 ht2 heq
    obtain ⟨h12, h23⟩ := (Finset.mem_filter.mp ht1).2
    obtain ⟨g12, g23⟩ := (Finset.mem_filter.mp ht2).2
    have hmem : ∀ m : Fin 16, (m = t1.1 ∨ m = t1.2.1 ∨ m = t1.2.2) ↔
        (m = t2.1 ∨ m = t2.2.1 ∨ m = t2.2.2) := by
      intro m
      have := congrArg (bitToV4 m ∈ ·) heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have hinj : ∀ x y : Fin 16, bitToV4 x = bitToV4 y ↔ x = y := fun x y ↦
        ⟨fun h ↦ by rw [← v4ToBit_bitToV4 x, ← v4ToBit_bitToV4 y, h], fun h ↦ h ▸ rfl⟩
      simpa only [hinj] using this.to_iff
    have ha1 := (hmem t1.1).mp (Or.inl rfl)
    have hb1 := (hmem t1.2.1).mp (Or.inr (Or.inl rfl))
    have hc1 := (hmem t1.2.2).mp (Or.inr (Or.inr rfl))
    have ha2 := (hmem t2.1).mpr (Or.inl rfl)
    have hb2 := (hmem t2.2.1).mpr (Or.inr (Or.inl rfl))
    have hc2 := (hmem t2.2.2).mpr (Or.inr (Or.inr rfl))
    ext <;> omega
  · intro S hS
    have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    set a := v4ToBit u; set b := v4ToBit v; set c := v4ToBit w
    have ha' : bitToV4 a = u := bitToV4_v4ToBit u
    have hb' : bitToV4 b = v := bitToV4_v4ToBit v
    have hc' : bitToV4 c = w := bitToV4_v4ToBit w
    have hab : a ≠ b := fun h ↦ huv (by rw [← ha', ← hb', h])
    have hac : a ≠ c := fun h ↦ huw (by rw [← ha', ← hc', h])
    have hbc : b ≠ c := fun h ↦ hvw (by rw [← hb', ← hc', h])
    have hmk : ∀ (x y z : Fin 16), x < y → y < z →
        ({bitToV4 x, bitToV4 y, bitToV4 z} : Finset (Vertex 4)) = {u, v, w} →
        ∃ t, ∃ (_ : t ∈ T3), ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)) = {u, v, w} :=
      fun x y z hxy hyz heq ↦ ⟨(x, y, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz⟩, heq⟩
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact hmk a b c h1 h3 (by rw [ha', hb', hc'])
    · exact hmk a c b h2 h3 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
    · exact hmk c a b h2 h1 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact hmk b a c h1 h2 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
    · exact hmk b c a h3 h2 (by rw [ha', hb', hc']; ext x; simp; tauto)
    · exact hmk c b a h3 h1 (by rw [ha', hb', hc']; ext x; simp; tauto)
  · intro t ht
    obtain ⟨h12, h23⟩ := (Finset.mem_filter.mp ht).2
    have hne12 : bitToV4 t.1 ≠ bitToV4 t.2.1 := fun h ↦ ne_of_lt h12 (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.1, h])
    have hne13 : bitToV4 t.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt (lt_trans h12 h23) (by rw [← v4ToBit_bitToV4 t.1, ← v4ToBit_bitToV4 t.2.2, h])
    have hne23 : bitToV4 t.2.1 ≠ bitToV4 t.2.2 := fun h ↦ ne_of_lt h23 (by rw [← v4ToBit_bitToV4 t.2.1, ← v4ToBit_bitToV4 t.2.2, h])
    have hcard : ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
    rw [hC3 _ hcard t.1 t.2.1 t.2.2 h12 h23 rfl]
    congr 1
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    have he1 : ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)).erase (bitToV4 t.1) =
        {bitToV4 t.2.1, bitToV4 t.2.2} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨by rcases h with rfl | rfl; exact hne12.symm; exact hne13.symm, Or.inr h⟩⟩
    have he2 : ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)).erase (bitToV4 t.2.1) =
        {bitToV4 t.1, bitToV4 t.2.2} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr (h.resolve_left h1)),
             fun h ↦ ⟨by rcases h with rfl | rfl; exact hne12; exact hne23.symm, h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h'))⟩⟩
    have he3 : ({bitToV4 t.1, bitToV4 t.2.1, bitToV4 t.2.2} : Finset (Vertex 4)).erase (bitToV4 t.2.2) =
        {bitToV4 t.1, bitToV4 t.2.1} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr (h.resolve_right h1)),
             fun h ↦ ⟨by rcases h with rfl | rfl; exact hne13; exact hne23, h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h'))⟩⟩
    rw [he1, he2, he3, Finset.prod_pair hne23, Finset.prod_pair hne13, Finset.prod_pair hne12,
        v4ToBit_bitToV4, v4ToBit_bitToV4, v4ToBit_bitToV4]
    ring

theorem majWeightSet_eq_majWeight3Nat {a b c : Fin 16} (hab : a < b) (hbc : b < c) :
    majWeightSet ({bitToV4 a, bitToV4 b, bitToV4 c} : Finset (Vertex 4)) = majWeight3Nat a b c := by
  have hne12 : bitToV4 a ≠ bitToV4 b := fun h ↦ ne_of_lt hab (by rw [← v4ToBit_bitToV4 a, ← v4ToBit_bitToV4 b, h])
  have hne13 : bitToV4 a ≠ bitToV4 c := fun h ↦ ne_of_lt (lt_trans hab hbc) (by rw [← v4ToBit_bitToV4 a, ← v4ToBit_bitToV4 c, h])
  have hne23 : bitToV4 b ≠ bitToV4 c := fun h ↦ ne_of_lt hbc (by rw [← v4ToBit_bitToV4 b, ← v4ToBit_bitToV4 c, h])
  unfold majWeightSet majWeight3Nat
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcnt : (({bitToV4 a, bitToV4 b, bitToV4 c} : Finset (Vertex 4)).filter fun v ↦ v i = true).card =
      (if a.val.testBit i.val then 1 else 0) + (if b.val.testBit i.val then 1 else 0) +
      (if c.val.testBit i.val then 1 else 0) := by
    rw [Finset.card_filter, Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    simp only [bitToV4]
    exact (Nat.add_assoc _ _ _).symm
  rw [hcnt]

/-- **ZERO-MATRIX Order-5 `MAJ_2` Kill:**
If a normalized multiaffine pair `(Plo, Pup)` with formal completions has vanishing degree-2 and
degree-4 parts and cubic part `(a * e_3 + b * maj2Lo, a * e_3 + b * maj2Up)`, then **`b = 0`**! -/
theorem maj_coeff_eq_zero_of_deg2_deg4_zero [CharZero K]
    {Plo Pup : MvPolynomial (Vertex 4) K} {a b : K}
    (hPlo : ∀ v, Plo.degreeOf v ≤ 1) (hPup : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPlog : ∀ v, eval 0 (pderiv v Plo) = 1) (hPupg : ∀ v, eval 0 (pderiv v Pup) = 1)
    (hPlo2 : homogSqPart 2 Plo = 0) (hPup2 : homogSqPart 2 Pup = 0)
    (hPlo3 : homogSqPart 3 Plo = C a * elemSym 3 + C b * maj2Lo)
    (hPup3 : homogSqPart 3 Pup = C a * elemSym 3 + C b * maj2Up)
    (hPlo4 : homogSqPart 4 Plo = 0) (hPup4 : homogSqPart 4 Pup = 0)
    (hc : HasFormalCompletionPair Plo Pup) :
    b = 0 := by
  set z := zMajWit K
  let aSer : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (aSer v) = 0 := fun v ↦ by simp [aSer]
  obtain ⟨x, hxi, hxc, hxlo, hxup⟩ := hc aSer ha0
  have hx1 : (fun v ↦ PowerSeries.coeff 1 (x v)) = linSolPlus z :=
    pair_coeff_one_eq_linSolPlus hPlo hPup hPlo0 hPup0 hPlog hPupg hxi hxc hxlo hxup
  have hPlog' : ConstantGradient.gradient Plo 0 = fun _ ↦ 1 := funext hPlog
  have hPupg' : ConstantGradient.gradient Pup 0 = fun _ ↦ 1 := funext hPupg
  -- Step 1: `x₂ = 0` everywhere!
  have hx2_zero : ∀ w : Vertex 5, PowerSeries.coeff 2 (x w) = 0 := by
    have hforc2 (P : MvPolynomial (Vertex 4) K) (hP : ∀ v, P.degreeOf v ≤ 1) (hP0 : eval 0 P = 0)
        (hP2 : homogSqPart 2 P = 0) (j : Fin 5) (side : Bool) : faceJetForcing P 2 x j side = 0 := by
      unfold faceJetForcing
      rw [← sum_homogSqPart_of_multiaffine hP]; simp only [eval₂_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with _ | _ | _ | k
      · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
      · rw [hP2, eval₂_zero, map_zero]
      · refine coeff_eval₂_homogSqPart_of_lt (fun v ↦ ?_) (by omega)
        have := congrFun (constant_prefix (N := 2) (by omega) (fun w ↦ x (Fin.insertNth j side w))) v
        simpa [Function.comp_apply, hxc] using this
    have hx2_eq : (fun w ↦ PowerSeries.coeff 2 (x w)) = linSolPlus (0 : InitialData 4 K) := by
      refine linSolPlus_unique (fun v ↦ by simp [hxi v, aSer]) (fun j ↦ ?_) ?_
      · have hrec := face_jet_recurrence hxc j false (hxlo j) 2 (by omega)
        rw [hPlog', hforc2 Plo hPlo hPlo0 hPlo2 j false, zero_add] at hrec
        simpa only [one_mul] using hrec
      · have hrec := face_jet_recurrence hxc 0 true (hxup 0) 2 (by omega)
        rw [hPupg', hforc2 Pup hPup hPup0 hPup2 0 true, zero_add] at hrec
        simpa only [one_mul] using hrec
    intro w; rw [congrFun hx2_eq w, linSolPlus_zero']
  -- Step 2: Compute `x₃` explicitly!
  let x₃ : Vertex 5 → K := fun w ↦ PowerSeries.coeff 3 (x w)
  have hx₃_init : ∀ v : InitialVertex 4, x₃ v.val = 0 := fun v ↦ by simp [x₃, hxi v, aSer]
  have hforc3 (P : MvPolynomial (Vertex 4) K) (hP : ∀ v, P.degreeOf v ≤ 1) (hP0 : eval 0 P = 0)
      (hP2 : homogSqPart 2 P = 0) (j : Fin 5) (side : Bool) :
      faceJetForcing P 3 x j side = eval (fun v ↦ linSolPlus z (Fin.insertNth j side v)) (homogSqPart 3 P) := by
    unfold faceJetForcing
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix 3 (fun w ↦ x (Fin.insertNth j side w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix (N := 3) (by omega) (fun w ↦ x (Fin.insertNth j side w))) v
      simpa [Function.comp_apply, hxc] using this
    rw [Finset.sum_eq_single 3]
    · have hc1 : (fun v ↦ PowerSeries.coeff 1 (jetPrefix 3 (fun w ↦ x (Fin.insertNth j side w)) v)) =
          fun v ↦ linSolPlus z (Fin.insertNth j side v) := by
        funext v; rw [coeff_prefix, ite_eq_left (by omega)]
        exact congrFun hx1 (Fin.insertNth j side v)
      rw [coeff_eval₂_homogSqPart_self hconstPref 3, hc1]
    · intro k _ hk3
      rcases k with _ | _ | _ | _ | k
      · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
      · rw [hP2, eval₂_zero, map_zero]
      · exact absurd rfl hk3
      · exact coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)
    · intro hnot; have hcard : Fintype.card (Vertex 4) = 16 := by decide
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hx₃_lowTop (j : Fin 5) : x₃ (Fin.insertNth j false top4V) = -eval (linLowerPlus z j) (homogSqPart 3 Plo) := by
    have hrec := face_jet_recurrence hxc j false (hxlo j) 3 (by omega)
    rw [hPlog', hforc3 Plo hPlo hPlo0 hPlo2 j false] at hrec
    simp only [one_mul] at hrec
    rw [sum_lowerPlus_of_initial_zero hx₃_init j] at hrec
    exact eq_neg_of_add_eq_zero_right hrec
  have hx₃_top5 : x₃ top5V =
      -(∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 0, x₃ (Fin.insertNth j false top4V)) -
        eval (linUpperPlus z 0) (homogSqPart 3 Pup) := by
    have hrec := face_jet_recurrence hxc 0 true (hxup 0) 3 (by omega)
    rw [hPupg', hforc3 Pup hPup hPup0 hPup2 0 true] at hrec
    simp only [one_mul] at hrec
    rw [sum_upperPlus_of_initial_zero hx₃_init 0] at hrec
    change eval (linUpperPlus z 0) (homogSqPart 3 Pup) + _ = 0 at hrec
    linear_combination hrec
  -- Step 3: Order-5 forcing on `(L_1, L_2, U_1, U_2)`: `homogSqPart 5` vanishes identically!
  have hforc5 (P : MvPolynomial (Vertex 4) K) (hP : ∀ v, P.degreeOf v ≤ 1) (hP0 : eval 0 P = 0)
      (hP2 : homogSqPart 2 P = 0) (hP4 : homogSqPart 4 P = 0) (j : Fin 5) (side : Bool) :
      faceJetForcing P 5 x j side =
        trilinC (homogSqPart 3 P) (fun v ↦ linSolPlus z (Fin.insertNth j side v))
          (fun v ↦ x₃ (Fin.insertNth j side v)) +
        eval (fun v ↦ linSolPlus z (Fin.insertNth j side v)) (homogSqPart 5 P) := by
    unfold faceJetForcing
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix 5 (fun w ↦ x (Fin.insertNth j side w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix (N := 5) (by omega) (fun w ↦ x (Fin.insertNth j side w))) v
      simpa [Function.comp_apply, hxc] using this
    have hc2Pref : ∀ v,
        PowerSeries.coeff 2 (jetPrefix 5 (fun w ↦ x (Fin.insertNth j side w)) v) = 0 := by
      intro v; rw [coeff_prefix, ite_eq_left (by omega)]; exact hx2_zero _
    have hc1Pref : (fun v ↦ PowerSeries.coeff 1 (jetPrefix 5 (fun w ↦ x (Fin.insertNth j side w)) v)) =
        fun v ↦ linSolPlus z (Fin.insertNth j side v) := by
      funext v; rw [coeff_prefix, ite_eq_left (by omega)]
      exact congrFun hx1 (Fin.insertNth j side v)
    have hc3Pref : (fun v ↦ PowerSeries.coeff 3 (jetPrefix 5 (fun w ↦ x (Fin.insertNth j side w)) v)) =
        fun v ↦ x₃ (Fin.insertNth j side v) := by
      funext v; rw [coeff_prefix, ite_eq_left (by omega)]
    have hcard : Fintype.card (Vertex 4) = 16 := by decide
    have h35 : ∑ k ∈ Finset.range (Fintype.card (Vertex 4) + 1),
        PowerSeries.coeff 5 (eval₂ PowerSeries.C (jetPrefix 5 (fun v ↦ x (Fin.insertNth j side v)))
          (homogSqPart k P)) =
        PowerSeries.coeff 5 (eval₂ PowerSeries.C (jetPrefix 5 (fun v ↦ x (Fin.insertNth j side v)))
          (homogSqPart 3 P)) +
        PowerSeries.coeff 5 (eval₂ PowerSeries.C (jetPrefix 5 (fun v ↦ x (Fin.insertNth j side v)))
          (homogSqPart 5 P)) := by
      rw [← Finset.sum_subset (s₁ := {3, 5}) (by intro k hk; simp [hcard] at hk ⊢; omega)]
      · rw [Finset.sum_pair (by decide)]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rcases k with _ | _ | _ | _ | _ | _ | k
        · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
        · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
        · rw [hP2, eval₂_zero, map_zero]
        · exact absurd rfl hk.1
        · rw [hP4, eval₂_zero, map_zero]
        · exact absurd rfl hk.2
        · exact coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)
    rw [h35, coeff_five_eval₂_homogSqPart_three hconstPref hc2Pref P,
        coeff_eval₂_homogSqPart_self hconstPref 5]
    rw [show (fun v ↦ PowerSeries.coeff 1 (jetPrefix 5 (fun w ↦ x (Fin.insertNth j side w)) v)) =
          fun v ↦ linSolPlus z (Fin.insertNth j side v) from hc1Pref,
        show (fun v ↦ PowerSeries.coeff 3 (jetPrefix 5 (fun w ↦ x (Fin.insertNth j side w)) v)) =
          fun v ↦ x₃ (Fin.insertNth j side v) from hc3Pref]
  -- Step 4: Difference of order-5 upper equations for face 1 and face 2 kills `x₅` AND `E₅`!
  let x₅ : Vertex 5 → K := fun w ↦ PowerSeries.coeff 5 (x w)
  have hx₅_init : ∀ v : InitialVertex 4, x₅ v.val = 0 := fun v ↦ by simp [x₅, hxi v, aSer]
  have hx₅_low (j : Fin 5) (hj : j = 1 ∨ j = 2) :
      x₅ (Fin.insertNth j false top4V) =
        -trilinC (homogSqPart 3 Plo) (linLowerPlus z j) (fun v ↦ x₃ (Fin.insertNth j false v)) := by
    have hrec := face_jet_recurrence hxc j false (hxlo j) 5 (by omega)
    rw [hPlog', hforc5 Plo hPlo hPlo0 hPlo2 hPlo4 j false,
        eval_homogSqPart5_zMajWit_zero Plo j false hj, add_zero] at hrec
    simp only [one_mul] at hrec
    rw [sum_lowerPlus_of_initial_zero hx₅_init j] at hrec
    exact eq_neg_of_add_eq_zero_right hrec
  have hx₅_up (k : Fin 5) (hk : k = 1 ∨ k = 2) :
      trilinC (homogSqPart 3 Pup) (linUpperPlus z k) (fun v ↦ x₃ (Fin.insertNth k true v)) +
        (x₅ top5V + ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          x₅ (Fin.insertNth j false top4V)) = 0 := by
    have hrec := face_jet_recurrence hxc k true (hxup k) 5 (by omega)
    rw [hPupg', hforc5 Pup hPup hPup0 hPup2 hPup4 k true,
        eval_homogSqPart5_zMajWit_zero Pup k true hk, add_zero] at hrec
    simp only [one_mul] at hrec
    rw [sum_upperPlus_of_initial_zero hx₅_init k] at hrec
    exact hrec
  have h5_eq :
      (trilinC (homogSqPart 3 Plo) (linLowerPlus z 1) (fun v ↦ x₃ (Fin.insertNth 1 false v)) -
       trilinC (homogSqPart 3 Plo) (linLowerPlus z 2) (fun v ↦ x₃ (Fin.insertNth 2 false v))) +
      (trilinC (homogSqPart 3 Pup) (linUpperPlus z 1) (fun v ↦ x₃ (Fin.insertNth 1 true v)) -
       trilinC (homogSqPart 3 Pup) (linUpperPlus z 2) (fun v ↦ x₃ (Fin.insertNth 2 true v))) = 0 := by
    have hu1 := hx₅_up 1 (Or.inl rfl)
    have hu2 := hx₅_up 2 (Or.inr rfl)
    have hsum_diff :
        (∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 1, x₅ (Fin.insertNth j false top4V)) -
        (∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 2, x₅ (Fin.insertNth j false top4V)) =
        x₅ (Fin.insertNth 2 false top4V) - x₅ (Fin.insertNth 1 false top4V) := by
      have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ x₅ (Fin.insertNth j false top4V)) (Finset.mem_univ (1 : Fin 5))
      have hs2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ x₅ (Fin.insertNth j false top4V)) (Finset.mem_univ (2 : Fin 5))
      linear_combination hs1 - hs2
    have hl1 := hx₅_low 1 (Or.inl rfl)
    have hl2 := hx₅_low 2 (Or.inr rfl)
    linear_combination hu1 - hu2 - hsum_diff - hl2 + hl1
  -- Step 5: Expand `h5_eq` as a quadratic form in `(a, b)` using the exact integer witness!
  let face1Z (j : Fin 5) (side : Bool) (v : Fin 16) : ℤ := majWitVecZ (insBit v j side)
  have hface1_eq (j : Fin 5) (side : Bool) :
      (fun v : Vertex 4 ↦ linSolPlus z (Fin.insertNth j side v)) =
        fun v ↦ (face1Z j side (v4ToBit v) : K) := by
    funext v
    rw [linSolPlus_zMajWit]
    simp [face1Z, insBit, bitToV4_v4ToBit]
  have hE3_c : ∀ S : Finset (Vertex 4), S.card = 3 →
      ∀ u1 u2 u3 : Fin 16, u1 < u2 → u2 < u3 → S = {bitToV4 u1, bitToV4 u2, bitToV4 u3} →
        (elemSym (n := 4) (R := K) 3).coeff (sqExp S) = (cE3Z u1 u2 u3 : K) := by
    intro S hS _ _ _ _ _ _; rw [coeff_elemSym_sqExp, ite_eq_left hS]; simp [cE3Z]
  have hMajLo_c : ∀ S : Finset (Vertex 4), S.card = 3 →
      ∀ u1 u2 u3 : Fin 16, u1 < u2 → u2 < u3 → S = {bitToV4 u1, bitToV4 u2, bitToV4 u3} →
        (maj2Lo (R := K)).coeff (sqExp S) = (cMajLoZ u1 u2 u3 : K) := by
    intro S hS u1 u2 u3 h12 h23 hSeq
    rw [coeff_maj2Lo_sqExp, ite_eq_left hS, hSeq, majWeightSet_eq_majWeight3Nat h12 h23]
    simp [cMajLoZ]
  have hMajUp_c : ∀ S : Finset (Vertex 4), S.card = 3 →
      ∀ u1 u2 u3 : Fin 16, u1 < u2 → u2 < u3 → S = {bitToV4 u1, bitToV4 u2, bitToV4 u3} →
        (maj2Up (R := K)).coeff (sqExp S) = (cMajUpZ u1 u2 u3 : K) := by
    intro S hS u1 u2 u3 h12 h23 hSeq
    rw [coeff_maj2Up_sqExp, ite_eq_left hS, hSeq, majWeightSet_eq_majWeight3Nat h12 h23]
    simp [cMajUpZ]
  have hdeg3_E3 : homogSqPart 3 (elemSym (n := 4) (R := K) 3) = elemSym 3 := by
    rw [homogSqPart_elemSym, ite_eq_left rfl]
  have hdeg3_ML : homogSqPart 3 (maj2Lo (R := K)) = maj2Lo := by
    conv_rhs => unfold maj2Lo
    unfold homogSqPart
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [coeff_maj2Lo_sqExp, ite_eq_left (Finset.mem_powersetCard.mp hS).2]
  have hdeg3_MU : homogSqPart 3 (maj2Up (R := K)) = maj2Up := by
    conv_rhs => unfold maj2Up
    unfold homogSqPart
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [coeff_maj2Up_sqExp, ite_eq_left (Finset.mem_powersetCard.mp hS).2]
  -- Split `x₃` into `a * x₃E + b * x₃M`!
  let x3LoEZ (j : Fin 5) : ℤ := -evalCubicZ cE3Z (face1Z j false)
  let x3LoMZ (j : Fin 5) : ℤ := -evalCubicZ cMajLoZ (face1Z j false)
  let x3TopEZ : ℤ := -(∑ j : Fin 5, if j ≠ 0 then x3LoEZ j else 0) - evalCubicZ cE3Z (face1Z 0 true)
  let x3TopMZ : ℤ := -(∑ j : Fin 5, if j ≠ 0 then x3LoMZ j else 0) - evalCubicZ cMajUpZ (face1Z 0 true)
  let x3FaceLoEZ (j : Fin 5) (v : Fin 16) : ℤ := if v = 15 then x3LoEZ j else 0
  let x3FaceLoMZ (j : Fin 5) (v : Fin 16) : ℤ := if v = 15 then x3LoMZ j else 0
  let x3FaceUpEZ (k : Fin 5) (v : Fin 16) : ℤ :=
    if v = 15 then x3TopEZ
    else if weight (bitToV5 (insBit v k true)) = 4 then x3LoEZ (missCoord (bitToV5 (insBit v k true)))
    else 0
  let x3FaceUpMZ (k : Fin 5) (v : Fin 16) : ℤ :=
    if v = 15 then x3TopMZ
    else if weight (bitToV5 (insBit v k true)) = 4 then x3LoMZ (missCoord (bitToV5 (insBit v k true)))
    else 0
  have hx3_low_split (j : Fin 5) :
      x₃ (Fin.insertNth j false top4V) = a * (x3LoEZ j : K) + b * (x3LoMZ j : K) := by
    rw [hx₃_lowTop j, hPlo3]
    change -(eval (fun v ↦ linSolPlus z (Fin.insertNth j false v)) (C a * elemSym 3 + C b * maj2Lo)) = _
    rw [hface1_eq j false, map_add, map_mul, map_mul, eval_C, eval_C,
        eval_cubic_eq_evalCubicZ _ cE3Z hE3_c hdeg3_E3,
        eval_cubic_eq_evalCubicZ _ cMajLoZ hMajLo_c hdeg3_ML]
    simp only [x3LoEZ, x3LoMZ, Int.cast_neg]; ring
  have hx3_top_split : x₃ top5V = a * (x3TopEZ : K) + b * (x3TopMZ : K) := by
    rw [hx₃_top5, hPup3]
    change -(∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 0, x₃ (Fin.insertNth j false top4V)) -
      eval (fun v ↦ linSolPlus z (Fin.insertNth 0 true v)) (C a * elemSym 3 + C b * maj2Up) = _
    rw [hface1_eq 0 true, map_add, map_mul, map_mul, eval_C, eval_C,
        eval_cubic_eq_evalCubicZ _ cE3Z hE3_c hdeg3_E3,
        eval_cubic_eq_evalCubicZ _ cMajUpZ hMajUp_c hdeg3_MU]
    have hsum_er : ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 0, x₃ (Fin.insertNth j false top4V) =
        a * ((∑ j : Fin 5, if j ≠ 0 then x3LoEZ j else 0 : ℤ) : K) +
        b * ((∑ j : Fin 5, if j ≠ 0 then x3LoMZ j else 0 : ℤ) : K) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hx3_low_split j, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have hconv (f : Fin 5 → ℤ) :
          ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 0, (f j : K) =
          ((∑ j : Fin 5, if j ≠ 0 then f j else 0 : ℤ) : K) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Int.cast_sum]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp [Finset.mem_erase]
      rw [hconv x3LoEZ, hconv x3LoMZ]
    rw [hsum_er]
    simp only [x3TopEZ, x3TopMZ, Int.cast_sub, Int.cast_neg]; ring
  have hv4_top : ∀ v : Vertex 4, v = top4V ↔ v4ToBit v = 15 := by
    intro v; constructor
    · rintro rfl; decide
    · intro h; rw [← bitToV4_v4ToBit v, h]; funext i; fin_cases i <;> decide
  have hx3_faceLo_split (j : Fin 5) (v : Vertex 4) :
      x₃ (Fin.insertNth j false v) =
        a * (x3FaceLoEZ j (v4ToBit v) : K) + b * (x3FaceLoMZ j (v4ToBit v) : K) := by
    by_cases hv : v = top4V
    · subst hv; rw [hx3_low_split j]
      simp [x3FaceLoEZ, x3FaceLoMZ, (hv4_top top4V).mp rfl]
    · have hne : v4ToBit v ≠ 15 := fun h ↦ hv ((hv4_top v).mpr h)
      simp only [x3FaceLoEZ, x3FaceLoMZ, ite_eq_right hne, Int.cast_zero, mul_zero, add_zero]
      exact hx₃_init ⟨_, lower4_of_ne_top j hv⟩
  have hx3_faceUp_split (k : Fin 5) (v : Vertex 4) :
      x₃ (Fin.insertNth k true v) =
        a * (x3FaceUpEZ k (v4ToBit v) : K) + b * (x3FaceUpMZ k (v4ToBit v) : K) := by
    by_cases hv : v = top4V
    · subst hv
      have htop : Fin.insertNth k true top4V = top5V := by
        funext m; by_cases hm : m = k
        · subst hm; simp [top5V]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm; simp [top5V, top4V]
      rw [htop, hx3_top_split]
      simp [x3FaceUpEZ, x3FaceUpMZ, (hv4_top top4V).mp rfl]
    · have hne : v4ToBit v ≠ 15 := fun h ↦ hv ((hv4_top v).mpr h)
      have hbit : bitToV5 (insBit (v4ToBit v) k true) = Fin.insertNth k true v := by
        simp [insBit, bitToV4_v4ToBit, bitToV5_v5ToBit]
      simp only [x3FaceUpEZ, x3FaceUpMZ, ite_eq_right hne, hbit]
      rcases weight_cases (Fin.insertNth k true v) with hlt | heq4 | htop
      · simp only [show weight (Fin.insertNth k true v) ≠ 4 by omega, ite_false,
          Int.cast_zero, mul_zero, add_zero]
        exact hx₃_init ⟨_, hlt⟩
      · simp only [heq4, ite_true]
        conv_lhs => rw [eq_insertNth_missCoord _ heq4]
        exact hx3_low_split (missCoord (Fin.insertNth k true v))
      · exfalso; apply hv; funext m
        have hm := congrFun htop (k.succAbove m); simpa [top5V, top4V] using hm
  -- Bilinearity helper for `trilinC`:
  have htrilin_expand (C₁ C₂ : MvPolynomial (Vertex 4) K) (f g₁ g₂ : Vertex 4 → K) :
      trilinC (C a * C₁ + C b * C₂) f (fun v ↦ a * g₁ v + b * g₂ v) =
        a ^ 2 * trilinC C₁ f g₁ + a * b * (trilinC C₁ f g₂ + trilinC C₂ f g₁) +
        b ^ 2 * trilinC C₂ f g₂ := by
    unfold trilinC
    have hterm (S : Finset (Vertex 4)) :
        (C a * C₁ + C b * C₂).coeff (sqExp S) *
          ∑ v ∈ S, (a * g₁ v + b * g₂ v) * ∏ u ∈ S.erase v, f u =
        a ^ 2 * (C₁.coeff (sqExp S) * ∑ v ∈ S, g₁ v * ∏ u ∈ S.erase v, f u) +
        a * b * (C₁.coeff (sqExp S) * ∑ v ∈ S, g₂ v * ∏ u ∈ S.erase v, f u +
                 C₂.coeff (sqExp S) * ∑ v ∈ S, g₁ v * ∏ u ∈ S.erase v, f u) +
        b ^ 2 * (C₂.coeff (sqExp S) * ∑ v ∈ S, g₂ v * ∏ u ∈ S.erase v, f u) := by
      have hc : (C a * C₁ + C b * C₂).coeff (sqExp S) =
          a * C₁.coeff (sqExp S) + b * C₂.coeff (sqExp S) := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul]
      have hs : ∑ v ∈ S, (a * g₁ v + b * g₂ v) * ∏ u ∈ S.erase v, f u =
          a * (∑ v ∈ S, g₁ v * ∏ u ∈ S.erase v, f u) +
          b * (∑ v ∈ S, g₂ v * ∏ u ∈ S.erase v, f u) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hc, hs]; ring
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Apply `htrilin_expand` to all 4 terms of `h5_eq`!
  rw [hPlo3, hPup3] at h5_eq
  change (trilinC _ (fun v ↦ linSolPlus z (Fin.insertNth 1 false v)) _ -
          trilinC _ (fun v ↦ linSolPlus z (Fin.insertNth 2 false v)) _) +
         (trilinC _ (fun v ↦ linSolPlus z (Fin.insertNth 1 true v)) _ -
          trilinC _ (fun v ↦ linSolPlus z (Fin.insertNth 2 true v)) _) = 0 at h5_eq
  rw [show (fun v ↦ x₃ (Fin.insertNth 1 false v)) =
        fun v ↦ a * (x3FaceLoEZ 1 (v4ToBit v) : K) + b * (x3FaceLoMZ 1 (v4ToBit v) : K) from
        funext (hx3_faceLo_split 1),
      show (fun v ↦ x₃ (Fin.insertNth 2 false v)) =
        fun v ↦ a * (x3FaceLoEZ 2 (v4ToBit v) : K) + b * (x3FaceLoMZ 2 (v4ToBit v) : K) from
        funext (hx3_faceLo_split 2),
      show (fun v ↦ x₃ (Fin.insertNth 1 true v)) =
        fun v ↦ a * (x3FaceUpEZ 1 (v4ToBit v) : K) + b * (x3FaceUpMZ 1 (v4ToBit v) : K) from
        funext (hx3_faceUp_split 1),
      show (fun v ↦ x₃ (Fin.insertNth 2 true v)) =
        fun v ↦ a * (x3FaceUpEZ 2 (v4ToBit v) : K) + b * (x3FaceUpMZ 2 (v4ToBit v) : K) from
        funext (hx3_faceUp_split 2),
      hface1_eq 1 false, hface1_eq 2 false, hface1_eq 1 true, hface1_eq 2 true,
      htrilin_expand, htrilin_expand, htrilin_expand, htrilin_expand] at h5_eq
  simp only [trilinC_eq_evalTrilinZ _ cE3Z hE3_c,
             trilinC_eq_evalTrilinZ _ cMajLoZ hMajLo_c,
             trilinC_eq_evalTrilinZ _ cMajUpZ hMajUp_c] at h5_eq
  have hcollect :
      a ^ 2 * (majWitF5BilinZ cE3Z cE3Z cE3Z cE3Z : K) +
      a * b * ((majWitF5BilinZ cE3Z cE3Z cMajLoZ cMajUpZ +
                majWitF5BilinZ cMajLoZ cMajUpZ cE3Z cE3Z : ℤ) : K) +
      b ^ 2 * (majWitF5BilinZ cMajLoZ cMajUpZ cMajLoZ cMajUpZ : K) = 0 := by
    dsimp only [majWitF5BilinZ]
    push_cast
    linear_combination h5_eq
  rw [majWitF5_EE_zero, majWitF5_EM_zero, majWitF5_MM_eq] at hcollect
  simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_neg, Int.cast_ofNat] at hcollect
  have hb2 : b ^ 2 = 0 := by
    have hne : (-48 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp (by linear_combination hcollect : (-48 : K) * b ^ 2 = 0)).resolve_left hne
  exact sq_eq_zero_iff.mp hb2

end Order4AndOrder5Maj

end IntegrableSystems.BHCC.GlobalO1DiagCorner
