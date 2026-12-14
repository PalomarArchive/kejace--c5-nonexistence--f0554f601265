module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusLinearFacesBase
public import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge
public import IntegrableSystems.BHCC.PolynomialJetTower
public import IntegrableSystems.BHCC.PolynomialSeriesCompletion

/-!
# Formal jet bridge for the all-degree all-plus (`r = (1, 1, 1, 1)`) background

Connects `Consistent5 (polyFn P)` (via `HasFormalCompletion`) to `defectPlus`:
- `hasFormalCompletionPlus_of_consistent5`: original consistency supplies formal power-series
  completions around `0` when `P(0) = 0` and `∇P(0) = 1`.
- `hasFormalCompletion_linPolyPlus`: `linPolyPlus` has formal completions over every field.
- `first_diff_defectPlus_zero`: if two multiaffine equations with `P(0) = Q(0) = 0`,
  `∇P(0) = ∇Q(0) = 1`, and formal completions agree below degree `d ≥ 2`, then
  `homogSqPart d (P - Q)` lies in `ker(defectPlus)`.
- `deg2_defectPlus_zero` and `deg3_defectPlus_zero_of_deg2_zero`: immediate corollaries.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC PolynomialJetTower
open IntegrableSystems.BHCC.AllMinusAllDeg

section PlusJetComparison

variable {K : Type*} [Field K]

/-- Original 5-cube consistency supplies `HasFormalCompletion P` whenever `P(0) = 0` and
`∇P(0) = 1`. -/
theorem hasFormalCompletionPlus_of_consistent5 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1) :
    HasFormalCompletion P := by
  intro a ha
  have hroot : polyFn P (fun _ ↦ 0) = 0 := h0
  have hreg : slope4 (polyFn P) (fun _ ↦ 0) ≠ 0 := by
    rw [ConstantGradient.slope_eq_gradient (hP top4V) 0]
    change eval 0 (pderiv top4V P) ≠ 0
    rw [hg top4V]
    exact one_ne_zero
  exact PolynomialSource.exists_series_completion hP hc hroot hreg a ha

/-- The all-plus linear polynomial `linPolyPlus` has formal completions over every field. -/
theorem hasFormalCompletion_linPolyPlus : HasFormalCompletion (linPolyPlus (R := K)) := by
  intro a ha
  refine ⟨linSolPlus a, fun v ↦ linSolPlus_initial a v, fun x ↦ ?_, fun i b ↦ ?_⟩
  · unfold linSolPlus
    rw [map_mul, ← linSol_map (PowerSeries.constantCoeff (R := K))]
    have ha0 : (fun v ↦ PowerSeries.constantCoeff (g5 v.val * a v)) = (0 : InitialData 4 K) := by
      funext v; simp [ha v]
    rw [ha0, linSol_zero, mul_zero]
  · simp only [linPolyPlus, eval₂_sum, eval₂_X]
    exact linSolPlus_face a i b

private theorem linSolPlus_zero (x : Vertex 5) : linSolPlus (0 : InitialData 4 K) x = 0 := by
  unfold linSolPlus
  have h0 : (fun v : InitialVertex 4 ↦ g5 v.val * (0 : InitialData 4 K) v) = 0 := by
    funext v; simp
  rw [h0, linSol_zero, mul_zero]

private theorem coeff_one_eq_linSolPlus {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (h0 : eval 0 P = 0) (hg : ∀ v, eval 0 (pderiv v P) = 1)
    {z : InitialData 4 K} {x : Vertex 5 → PowerSeries K}
    (hinit : ∀ v : InitialVertex 4, x v.val = PowerSeries.C (z v) * PowerSeries.X)
    (hconst : ∀ v, PowerSeries.constantCoeff (x v) = 0)
    (hface : ∀ (i : Fin 5) (b : Bool),
      eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0) :
    (fun v ↦ PowerSeries.coeff 1 (x v)) = linSolPlus z := by
  have hgrad : ConstantGradient.gradient P 0 = fun _ ↦ 1 := funext hg
  have hforcing (i : Fin 5) (b : Bool) : faceJetForcing P 1 x i b = 0 := by
    unfold faceJetForcing
    rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | _ | k
    · rw [homogSqPart_zero_deg, h0, map_zero, eval₂_zero, map_zero]
    · exact coeff_eval₂_homogSqPart_one_prefix _ le_rfl
    · refine coeff_eval₂_homogSqPart_of_lt (fun v ↦ ?_) (by omega)
      have := congrFun (constant_prefix (N := 1) (by omega) (fun w ↦ x (Fin.insertNth i b w))) v
      simpa [Function.comp_apply, hconst] using this
  have hlin (i : Fin 5) (b : Bool) :
      ∑ v : Vertex 4, PowerSeries.coeff 1 (x (Fin.insertNth i b v)) = 0 := by
    have hrec := face_jet_recurrence hconst i b (hface i b) 1 (by omega)
    rw [hforcing i b, zero_add, hgrad] at hrec
    simpa only [one_mul] using hrec
  refine linSolPlus_unique (fun v ↦ ?_) (fun j ↦ hlin j false) (hlin 0 true)
  rw [hinit v, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one]

/-- **Core all-plus jet comparison theorem:** if two multiaffine equations with
`P(0) = Q(0) = 0`, `∇P(0) = ∇Q(0) = 1`, and formal completions agree below degree `d ≥ 2`,
then `homogSqPart d (P - Q)` lies in `ker(defectPlus)`. -/
theorem first_diff_defectPlus_zero {P Q : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hQ : ∀ v, Q.degreeOf v ≤ 1)
    (hP0 : eval 0 P = 0) (_hQ0 : eval 0 Q = 0)
    (hPg : ∀ v, eval 0 (pderiv v P) = 1) (hQg : ∀ v, eval 0 (pderiv v Q) = 1)
    (hcP : HasFormalCompletion P) (hcQ : HasFormalCompletion Q)
    {d : ℕ} (hd : 2 ≤ d) (hagree : ∀ k < d, homogSqPart k P = homogSqPart k Q)
    (z : InitialData 4 K) (i : Fin 5) :
    defectPlus (homogSqPart d (P - Q)) z i = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨xP, hxPi, hxPc, hxPf⟩ := hcP a ha0
  obtain ⟨xQ, hxQi, hxQc, hxQf⟩ := hcQ a ha0
  have hx1P : (fun v ↦ PowerSeries.coeff 1 (xP v)) = linSolPlus z :=
    coeff_one_eq_linSolPlus hP hP0 hPg hxPi hxPc hxPf
  have hPgrad : ConstantGradient.gradient P 0 = fun _ ↦ 1 := funext hPg
  have hQgrad : ConstantGradient.gradient Q 0 = fun _ ↦ 1 := funext hQg
  have hcoeff_eq : ∀ N < d, ∀ v : Vertex 5,
      PowerSeries.coeff N (xP v) = PowerSeries.coeff N (xQ v) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hNd
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · intro v
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hxPc v, hxQc v]
      · have hpref (j : Fin 5) (b : Bool) :
            jetPrefix N (fun v ↦ xP (Fin.insertNth j b v)) =
              jetPrefix N (fun v ↦ xQ (Fin.insertNth j b v)) := by
          funext v
          ext m
          rw [coeff_prefix, coeff_prefix]
          split_ifs with hm
          · exact ih m hm (hm.trans hNd) _
          · rfl
        have hforc (j : Fin 5) (b : Bool) :
            faceJetForcing P N xP j b = faceJetForcing Q N xQ j b := by
          unfold faceJetForcing
          rw [hpref j b, ← sum_homogSqPart_of_multiaffine hP, ← sum_homogSqPart_of_multiaffine hQ]
          simp only [eval₂_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkN : k ≤ N
          · rw [hagree k (Nat.lt_of_le_of_lt hkN hNd)]
          · have hNk : N < k := by omega
            have hconstPref : ∀ v,
                PowerSeries.constantCoeff (jetPrefix N (fun w ↦ xQ (Fin.insertNth j b w)) v) = 0 := by
              intro v
              have := congrFun (constant_prefix hNpos (fun w ↦ xQ (Fin.insertNth j b w))) v
              simpa [Function.comp_apply, hxQc] using this
            rw [coeff_eval₂_homogSqPart_of_lt hconstPref hNk,
              coeff_eval₂_homogSqPart_of_lt hconstPref hNk]
        let δ : Vertex 5 → K := fun v ↦ PowerSeries.coeff N (xP v) - PowerSeries.coeff N (xQ v)
        have hδ0 : δ = linSolPlus (0 : InitialData 4 K) := by
          refine linSolPlus_unique (fun v ↦ ?_) (fun j ↦ ?_) ?_
          · simp [δ, hxPi v, hxQi v]
          · have h1 := face_jet_recurrence hxPc j false (hxPf j false) N hNpos
            have h2 := face_jet_recurrence hxQc j false (hxQf j false) N hNpos
            rw [hPgrad] at h1
            rw [hQgrad, ← hforc j false] at h2
            simp only [one_mul] at h1 h2
            have hsub : ∑ v : Vertex 4, δ (Fin.insertNth j false v) =
                (faceJetForcing P N xP j false +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xP (Fin.insertNth j false v))) -
                (faceJetForcing P N xP j false +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xQ (Fin.insertNth j false v))) := by
              simp only [δ, Finset.sum_sub_distrib]; ring
            rw [hsub, h1, h2, sub_self]
          · have h1 := face_jet_recurrence hxPc 0 true (hxPf 0 true) N hNpos
            have h2 := face_jet_recurrence hxQc 0 true (hxQf 0 true) N hNpos
            rw [hPgrad] at h1
            rw [hQgrad, ← hforc 0 true] at h2
            simp only [one_mul] at h1 h2
            have hsub : ∑ v : Vertex 4, δ (Fin.insertNth 0 true v) =
                (faceJetForcing P N xP 0 true +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xP (Fin.insertNth 0 true v))) -
                (faceJetForcing P N xP 0 true +
                  ∑ v : Vertex 4, PowerSeries.coeff N (xQ (Fin.insertNth 0 true v))) := by
              simp only [δ, Finset.sum_sub_distrib]; ring
            rw [hsub, h1, h2, sub_self]
        intro v
        have hv : δ v = 0 := by rw [congrFun hδ0 v, linSolPlus_zero]
        exact sub_eq_zero.mp hv
  have hpref_d (j : Fin 5) (b : Bool) :
      jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)) =
        jetPrefix d (fun v ↦ xQ (Fin.insertNth j b v)) := by
    funext v
    ext m
    rw [coeff_prefix, coeff_prefix]
    split_ifs with hm
    · exact hcoeff_eq m hm _
    · rfl
  have hd_pos : 0 < d := by omega
  have hforc_diff (j : Fin 5) (b : Bool) :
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
      funext v
      rw [coeff_prefix, ite_eq_left (by omega)]
      exact congrFun hx1P (Fin.insertNth j b v)
    by_cases hd_mem : d ∈ Finset.range (Fintype.card (Vertex 4) + 1)
    · rw [Finset.sum_eq_single d]
      · rw [coeff_eval₂_homogSqPart_self hconstPref d, coeff_eval₂_homogSqPart_self hconstPref d,
          hcoeff1Pref, homogSqPart_sub, map_sub]
      · intro k _ hkd
        rcases Nat.lt_or_gt_of_ne hkd with hlt | hgt
        · rw [hagree k hlt, sub_self]
        · rw [coeff_eval₂_homogSqPart_of_lt hconstPref hgt,
            coeff_eval₂_homogSqPart_of_lt hconstPref hgt, sub_self]
      · intro hnot; exact absurd hd_mem hnot
    · have hd_gt : Fintype.card (Vertex 4) < d := by
        simp only [Finset.mem_range] at hd_mem; omega
      have hzero_lhs : ∑ k ∈ Finset.range (Fintype.card (Vertex 4) + 1),
          (PowerSeries.coeff d
              (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)))
                (homogSqPart k P)) -
           PowerSeries.coeff d
              (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)))
                (homogSqPart k Q))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkd : k < d := by simp only [Finset.mem_range] at hk; omega
        rw [hagree k hkd, sub_self]
      have hzero_rhs : homogSqPart d (P - Q) = 0 := by
        unfold homogSqPart
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hle := Finset.card_le_univ S
        have hcard := (Finset.mem_powersetCard.mp hS).2
        omega
      rw [hzero_lhs, hzero_rhs, map_zero]
  let δ : Vertex 5 → K := fun v ↦ PowerSeries.coeff d (xP v) - PowerSeries.coeff d (xQ v)
  have hδ_init : ∀ v : InitialVertex 4, δ v.val = 0 := fun v ↦ by
    simp [δ, hxPi v, hxQi v]
  have hδ_face (j : Fin 5) (b : Bool) :
      eval (fun v ↦ linSolPlus z (Fin.insertNth j b v)) (homogSqPart d (P - Q)) +
        ∑ v : Vertex 4, δ (Fin.insertNth j b v) = 0 := by
    have hP_f := face_jet_recurrence hxPc j b (hxPf j b) d hd_pos
    have hQ_f := face_jet_recurrence hxQc j b (hxQf j b) d hd_pos
    rw [hPgrad] at hP_f
    rw [hQgrad] at hQ_f
    simp only [one_mul] at hP_f hQ_f
    rw [← hforc_diff j b]
    have hsum : ∑ v : Vertex 4, δ (Fin.insertNth j b v) =
        (∑ v : Vertex 4, PowerSeries.coeff d (xP (Fin.insertNth j b v))) -
        (∑ v : Vertex 4, PowerSeries.coeff d (xQ (Fin.insertNth j b v))) := by
      simp only [δ, Finset.sum_sub_distrib]
    rw [hsum]
    linear_combination hP_f - hQ_f
  have hδ_low (j : Fin 5) :
      δ (Fin.insertNth j false top4V) = -eval (linLowerPlus z j) (homogSqPart d (P - Q)) := by
    have h := hδ_face j false
    rw [sum_lowerPlus_of_initial_zero hδ_init j] at h
    exact eq_neg_of_add_eq_zero_right h
  have hδ_up (k : Fin 5) :
      eval (linUpperPlus z k) (homogSqPart d (P - Q)) + δ top5V -
        ((∑ j : Fin 5, eval (linLowerPlus z j) (homogSqPart d (P - Q))) -
          eval (linLowerPlus z k) (homogSqPart d (P - Q))) = 0 := by
    have h := hδ_face k true
    rw [sum_upperPlus_of_initial_zero hδ_init k] at h
    have hsum :
        ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k, δ (Fin.insertNth j false top4V) =
          -((∑ j : Fin 5, eval (linLowerPlus z j) (homogSqPart d (P - Q))) -
            eval (linLowerPlus z k) (homogSqPart d (P - Q))) := by
      have hcongr :
          ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k, δ (Fin.insertNth j false top4V) =
            -∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
              eval (linLowerPlus z j) (homogSqPart d (P - Q)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ hδ_low j
      rw [hcongr]
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ eval (linLowerPlus z j) (homogSqPart d (P - Q))) (Finset.mem_univ k)
      linear_combination -htot
    rw [hsum] at h
    unfold linUpperPlus
    linear_combination h
  have hi := hδ_up i
  have h0 := hδ_up 0
  unfold defectPlus
  linear_combination hi - h0

/-- **Degree-2 all-plus defect corollary:** `homogSqPart 2 P` lies in `ker(defectPlus)`. -/
theorem deg2_defectPlus_zero {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1)
    (hc : HasFormalCompletion P)
    (z : InitialData 4 K) (i : Fin 5) :
    defectPlus (homogSqPart 2 P) z i = 0 := by
  have hagree : ∀ k < 2, homogSqPart k P = homogSqPart k (linPolyPlus (R := K)) := by
    intro k hk
    rcases k with _ | _ | k
    · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, h0, eval_zero_linPolyPlus]
    · rw [homogSqPart_one_deg, homogSqPart_one_deg]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [hg v, eval_zero_pderiv_linPolyPlus v]
    · omega
  have h := first_diff_defectPlus_zero hP degreeOf_linPolyPlus_le_one h0 eval_zero_linPolyPlus
    hg eval_zero_pderiv_linPolyPlus hc hasFormalCompletion_linPolyPlus (d := 2) le_rfl hagree z i
  rwa [homogSqPart_sub, homogSqPart_linPolyPlus_of_ge_two le_rfl, sub_zero] at h

/-- **Degree-3 all-plus defect corollary** once the quadratic part has been normalized to zero. -/
theorem deg3_defectPlus_zero_of_deg2_zero {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1)
    (h2 : homogSqPart 2 P = 0)
    (hc : HasFormalCompletion P)
    (z : InitialData 4 K) (i : Fin 5) :
    defectPlus (homogSqPart 3 P) z i = 0 := by
  have hagree : ∀ k < 3, homogSqPart k P = homogSqPart k (linPolyPlus (R := K)) := by
    intro k hk
    rcases k with _ | _ | _ | k
    · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, h0, eval_zero_linPolyPlus]
    · rw [homogSqPart_one_deg, homogSqPart_one_deg]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [hg v, eval_zero_pderiv_linPolyPlus v]
    · rw [h2, homogSqPart_linPolyPlus_of_ge_two le_rfl]
    · omega
  have h := first_diff_defectPlus_zero hP degreeOf_linPolyPlus_le_one h0 eval_zero_linPolyPlus
    hg eval_zero_pderiv_linPolyPlus hc hasFormalCompletion_linPolyPlus (d := 3) (by omega) hagree z i
  rwa [homogSqPart_sub, homogSqPart_linPolyPlus_of_ge_two (by omega), sub_zero] at h

end PlusJetComparison

end IntegrableSystems.BHCC.AllDegConstBg
