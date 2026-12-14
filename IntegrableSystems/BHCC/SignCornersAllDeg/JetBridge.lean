module

public import IntegrableSystems.BHCC.SignCornersAllDeg.LinearFaces
public import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge
public import IntegrableSystems.BHCC.PolynomialJetTower
public import IntegrableSystems.BHCC.PolynomialSeriesCompletion

/-!
# Formal jet bridge and unified classification assembly for all 16 sign corners

For any sign corner `s : Fin 4 → Bool`:
1. `hasFormalCompletionSign_of_consistent5`: 5-cube consistency supplies formal power-series
   completions around `0` when `P(0) = 0` and `∇P(0) = signGrad s`.
2. `hasFormalCompletion_linPolySign`: `linPolySign s` has formal completions over every field.
3. `first_diff_defectSign_zero`: if two multiaffine equations with `P(0) = Q(0) = 0`,
   `∇P(0) = ∇Q(0) = signGrad s`, and formal completions agree below degree `d ≥ 2`, then
   `homogSqPart d (P - Q)` lies in `ker (defectSign s)`.
4. `deg2_defectSign_zero`, `deg3_defectSign_zero_of_deg2_zero`, `defectSign_mobQuadSign`,
   and `defectSign_elemSymSign_three`.
5. `signCorner_classification_of_kernel_and_inj`: once `ker (defectSign s)` is proved to be
   spanned by `mobQuadSign s` (degree 2), `elemSymSign s 3` (degree 3), and `0` (all `d ≥ 4`),
   every `Consistent5` multiaffine `P` with `P(0) = 0` and `∇P(0) = signGrad s` equals
   `mobiusTransform t (QSign s κ)` for some `t, κ : K`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC PolynomialJetTower
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg

section SignJetComparison

variable {K : Type*} [Field K]

/-- 5-cube consistency supplies `HasFormalCompletion P` whenever `P(0) = 0` and
`∇P(0) = signGrad s`. -/
theorem hasFormalCompletionSign_of_consistent5 [Infinite K] (s : Fin 4 → Bool)
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v) :
    HasFormalCompletion P := by
  intro a ha
  have hroot : polyFn P (fun _ ↦ 0) = 0 := h0
  have hreg : slope4 (polyFn P) (fun _ ↦ 0) ≠ 0 := by
    rw [ConstantGradient.slope_eq_gradient (hP top4V) 0]
    change eval 0 (pderiv top4V P) ≠ 0
    rw [hg top4V, signGrad_top4V]
    exact one_ne_zero
  exact PolynomialSource.exists_series_completion hP hc hroot hreg a ha

/-- The linear polynomial `linPolySign s` has formal completions over every field. -/
theorem hasFormalCompletion_linPolySign (s : Fin 4 → Bool) :
    HasFormalCompletion (linPolySign (R := K) s) := by
  intro a ha
  refine ⟨linSolS s a, fun v ↦ linSolS_initial s a v, fun x ↦ ?_, fun i b ↦ ?_⟩
  · rw [linSolS_map (PowerSeries.constantCoeff (R := K))]
    have ha0 : (fun v ↦ PowerSeries.constantCoeff (a v)) = (0 : InitialData 4 K) := funext ha
    rw [ha0, linSolS_zero]
  · simp only [linPolySign, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
    have h := linSolS_face s a i b
    simpa only [signGrad_map (PowerSeries.C (R := K))] using h

private theorem coeff_one_eq_linSolS (s : Fin 4 → Bool) {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v)
    {z : InitialData 4 K} {x : Vertex 5 → PowerSeries K}
    (hinit : ∀ v : InitialVertex 4, x v.val = PowerSeries.C (z v) * PowerSeries.X)
    (hconst : ∀ v, PowerSeries.constantCoeff (x v) = 0)
    (hface : ∀ (i : Fin 5) (b : Bool),
      eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0) :
    (fun v ↦ PowerSeries.coeff 1 (x v)) = linSolS s z := by
  have hgrad : ConstantGradient.gradient P 0 = signGrad s := funext hg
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
      ∑ v : Vertex 4, signGrad s v * PowerSeries.coeff 1 (x (Fin.insertNth i b v)) = 0 := by
    have hrec := face_jet_recurrence hconst i b (hface i b) 1 (by omega)
    rw [hforcing i b, zero_add, hgrad] at hrec
    exact hrec
  refine linSolS_unique (fun v ↦ ?_) (fun j ↦ hlin j false) (hlin 0 true)
  rw [hinit v, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one]

/-- **Core sign-corner jet comparison theorem:** if two multiaffine equations with
`P(0) = Q(0) = 0`, `∇P(0) = ∇Q(0) = signGrad s`, and formal completions agree below degree `d ≥ 2`,
then `homogSqPart d (P - Q)` lies in `ker (defectSign s)`. -/
theorem first_diff_defectSign_zero (s : Fin 4 → Bool) {P Q : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hQ : ∀ v, Q.degreeOf v ≤ 1)
    (hP0 : eval 0 P = 0) (_hQ0 : eval 0 Q = 0)
    (hPg : ∀ v, eval 0 (pderiv v P) = signGrad s v)
    (hQg : ∀ v, eval 0 (pderiv v Q) = signGrad s v)
    (hcP : HasFormalCompletion P) (hcQ : HasFormalCompletion Q)
    {d : ℕ} (hd : 2 ≤ d) (hagree : ∀ k < d, homogSqPart k P = homogSqPart k Q)
    (z : InitialData 4 K) (m : Fin 4) :
    defectSign s (homogSqPart d (P - Q)) z m = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨xP, hxPi, hxPc, hxPf⟩ := hcP a ha0
  obtain ⟨xQ, hxQi, hxQc, hxQf⟩ := hcQ a ha0
  have hx1P : (fun v ↦ PowerSeries.coeff 1 (xP v)) = linSolS s z :=
    coeff_one_eq_linSolS s hP hP0 hPg hxPi hxPc hxPf
  have hPgrad : ConstantGradient.gradient P 0 = signGrad s := funext hPg
  have hQgrad : ConstantGradient.gradient Q 0 = signGrad s := funext hQg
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
          funext v; ext k; rw [coeff_prefix, coeff_prefix]
          split_ifs with hk
          · exact ih k hk (hk.trans hNd) _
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
        have hδ0 : δ = linSolS s (0 : InitialData 4 K) := by
          refine linSolS_unique (fun v ↦ by simp [δ, hxPi v, hxQi v]) (fun j ↦ ?_) ?_
          · have h1 := face_jet_recurrence hxPc j false (hxPf j false) N hNpos
            have h2 := face_jet_recurrence hxQc j false (hxQf j false) N hNpos
            rw [hPgrad] at h1; rw [hQgrad, ← hforc j false] at h2
            have hsub : ∑ v : Vertex 4, signGrad s v * δ (Fin.insertNth j false v) =
                (faceJetForcing P N xP j false +
                  ∑ v : Vertex 4, signGrad s v * PowerSeries.coeff N (xP (Fin.insertNth j false v))) -
                (faceJetForcing P N xP j false +
                  ∑ v : Vertex 4, signGrad s v * PowerSeries.coeff N (xQ (Fin.insertNth j false v))) := by
              simp only [δ, mul_sub, Finset.sum_sub_distrib]; ring
            rw [hsub, h1, h2, sub_self]
          · have h1 := face_jet_recurrence hxPc 0 true (hxPf 0 true) N hNpos
            have h2 := face_jet_recurrence hxQc 0 true (hxQf 0 true) N hNpos
            rw [hPgrad] at h1; rw [hQgrad, ← hforc 0 true] at h2
            have hsub : ∑ v : Vertex 4, signGrad s v * δ (Fin.insertNth 0 true v) =
                (faceJetForcing P N xP 0 true +
                  ∑ v : Vertex 4, signGrad s v * PowerSeries.coeff N (xP (Fin.insertNth 0 true v))) -
                (faceJetForcing P N xP 0 true +
                  ∑ v : Vertex 4, signGrad s v * PowerSeries.coeff N (xQ (Fin.insertNth 0 true v))) := by
              simp only [δ, mul_sub, Finset.sum_sub_distrib]; ring
            rw [hsub, h1, h2, sub_self]
        intro v
        have hv : δ v = 0 := by rw [congrFun hδ0 v, linSolS_zero]
        exact sub_eq_zero.mp hv
  have hpref_d (j : Fin 5) (b : Bool) :
      jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)) =
        jetPrefix d (fun v ↦ xQ (Fin.insertNth j b v)) := by
    funext v; ext k; rw [coeff_prefix, coeff_prefix]
    split_ifs with hk
    · exact hcoeff_eq k hk _
    · rfl
  have hd_pos : 0 < d := by omega
  have hforc_diff (j : Fin 5) (b : Bool) :
      faceJetForcing P d xP j b - faceJetForcing Q d xQ j b =
        eval (fun v ↦ linSolS s z (Fin.insertNth j b v)) (homogSqPart d (P - Q)) := by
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
        fun v ↦ linSolS s z (Fin.insertNth j b v) := by
      funext v; rw [coeff_prefix, ite_eq_left (by omega)]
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
    · have hd_gt : Fintype.card (Vertex 4) < d := by simp only [Finset.mem_range] at hd_mem; omega
      have hzero_lhs : ∑ k ∈ Finset.range (Fintype.card (Vertex 4) + 1),
          (PowerSeries.coeff d
              (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v))) (homogSqPart k P)) -
           PowerSeries.coeff d
              (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v))) (homogSqPart k Q))) = 0 := by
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
  have hδ_init : ∀ v : InitialVertex 4, δ v.val = 0 := fun v ↦ by simp [δ, hxPi v, hxQi v]
  have hδ_face (j : Fin 5) (b : Bool) :
      eval (fun v ↦ linSolS s z (Fin.insertNth j b v)) (homogSqPart d (P - Q)) +
        ∑ v : Vertex 4, signGrad s v * δ (Fin.insertNth j b v) = 0 := by
    have hP_f := face_jet_recurrence hxPc j b (hxPf j b) d hd_pos
    have hQ_f := face_jet_recurrence hxQc j b (hxQf j b) d hd_pos
    rw [hPgrad] at hP_f; rw [hQgrad] at hQ_f
    rw [← hforc_diff j b]
    have hsum : ∑ v : Vertex 4, signGrad s v * δ (Fin.insertNth j b v) =
        (∑ v : Vertex 4, signGrad s v * PowerSeries.coeff d (xP (Fin.insertNth j b v))) -
        (∑ v : Vertex 4, signGrad s v * PowerSeries.coeff d (xQ (Fin.insertNth j b v))) := by
      simp only [δ, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]; linear_combination hP_f - hQ_f
  have hδ_low (j : Fin 5) :
      δ (Fin.insertNth j false top4V) = -eval (linLowerS s z j) (homogSqPart d (P - Q)) := by
    have h := hδ_face j false
    rw [sum_lowerS_of_initial_zero s hδ_init j] at h
    exact eq_neg_of_add_eq_zero_right h
  have hδ_up (i : Fin 5) :
      eval (linUpperS s z i) (homogSqPart d (P - Q)) + δ top5V -
        ∑ k : Fin 4, signVal (s k) * eval (linLowerS s z (i.succAbove k)) (homogSqPart d (P - Q)) = 0 := by
    have h := hδ_face i true
    rw [sum_upperS_of_initial_zero s hδ_init i] at h
    have hsum : ∑ k : Fin 4, signVal (s k) * δ (Fin.insertNth (i.succAbove k) false top4V) =
        -∑ k : Fin 4, signVal (s k) * eval (linLowerS s z (i.succAbove k)) (homogSqPart d (P - Q)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hδ_low, mul_neg]
    rw [hsum] at h
    unfold linUpperS
    linear_combination h
  have h0 := hδ_up m.castSucc
  have h1 := hδ_up m.succ
  have hdiff_sum :
      (∑ k : Fin 4, signVal (s k) * eval (linLowerS s z (m.castSucc.succAbove k)) (homogSqPart d (P - Q))) -
      (∑ k : Fin 4, signVal (s k) * eval (linLowerS s z (m.succ.succAbove k)) (homogSqPart d (P - Q))) =
      signVal (s m) * (eval (linLowerS s z m.succ) (homogSqPart d (P - Q)) -
        eval (linLowerS s z m.castSucc) (homogSqPart d (P - Q))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
    · have hcm : m.castSucc.succAbove m = m.succ := by simp [Fin.succAbove]
      have hsm : m.succ.succAbove m = m.castSucc := by simp [Fin.succAbove]
      rw [hcm, hsm]; ring
    · intro k _ hkm
      have hsame : ∀ (m' k' : Fin 4), k' ≠ m' → m'.succ.succAbove k' = m'.castSucc.succAbove k' := by decide
      rw [hsame m k hkm, sub_self]
    · intro h; exact absurd (Finset.mem_univ m) h
  unfold defectSign
  linear_combination h0 - h1 + hdiff_sum

theorem deg2_defectSign_zero (s : Fin 4 → Bool) {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v)
    (hc : HasFormalCompletion P)
    (z : InitialData 4 K) (m : Fin 4) :
    defectSign s (homogSqPart 2 P) z m = 0 := by
  have hagree : ∀ k < 2, homogSqPart k P = homogSqPart k (linPolySign (R := K) s) := by
    intro k hk
    rcases k with _ | _ | k
    · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, h0, eval_zero_linPolySign]
    · rw [homogSqPart_one_deg, homogSqPart_one_deg]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [hg v, eval_zero_pderiv_linPolySign s v]
    · omega
  have h := first_diff_defectSign_zero s hP (degreeOf_linPolySign_le_one s) h0
    (eval_zero_linPolySign s) hg (eval_zero_pderiv_linPolySign s)
    hc (hasFormalCompletion_linPolySign s) (d := 2) le_rfl hagree z m
  rwa [homogSqPart_sub, homogSqPart_linPolySign_of_ge_two s le_rfl, sub_zero] at h

theorem deg3_defectSign_zero_of_deg2_zero (s : Fin 4 → Bool) {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v)
    (h2 : homogSqPart 2 P = 0)
    (hc : HasFormalCompletion P)
    (z : InitialData 4 K) (m : Fin 4) :
    defectSign s (homogSqPart 3 P) z m = 0 := by
  have hagree : ∀ k < 3, homogSqPart k P = homogSqPart k (linPolySign (R := K) s) := by
    intro k hk
    rcases k with _ | _ | _ | k
    · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, h0, eval_zero_linPolySign]
    · rw [homogSqPart_one_deg, homogSqPart_one_deg]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [hg v, eval_zero_pderiv_linPolySign s v]
    · rw [h2, homogSqPart_linPolySign_of_ge_two s le_rfl]
    · omega
  have h := first_diff_defectSign_zero s hP (degreeOf_linPolySign_le_one s) h0
    (eval_zero_linPolySign s) hg (eval_zero_pderiv_linPolySign s)
    hc (hasFormalCompletion_linPolySign s) (d := 3) (by omega) hagree z m
  rwa [homogSqPart_sub, homogSqPart_linPolySign_of_ge_two s (by omega), sub_zero] at h

/-- `mobQuadSign s` lies in `ker (defectSign s)` identically over every field `K`. -/
theorem defectSign_mobQuadSign (s : Fin 4 → Bool) (z : InitialData 4 K) (m : Fin 4) :
    defectSign s (mobQuadSign (R := K) s) z m = 0 := by
  have hma : ∀ v, (mobiusTransform (1 : K) (linPolySign (R := K) s)).degreeOf v ≤ 1 :=
    degreeOf_mobiusTransform_le_one 1 (linPolySign s)
  have hfc : HasFormalCompletion (mobiusTransform (1 : K) (linPolySign (R := K) s)) :=
    fun b hb ↦ exists_series_completion_mobius (degreeOf_linPolySign_le_one s) 1
      (hasFormalCompletion_linPolySign s) b hb
  have hc0 : (linPolySign (R := K) s).coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero,
      eval_zero_linPolySign]
  have hc1 : ∀ v : Vertex 4, (linPolySign (R := K) s).coeff (sqExp ({v} : Finset (Vertex 4))) =
      signGrad s v := fun v ↦ by
    rw [← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPolySign]
  have h0 : eval 0 (mobiusTransform (1 : K) (linPolySign (R := K) s)) = 0 := by
    rw [eval_zero_eq_coeff_zero, show (0 : Vertex 4 →₀ ℕ) = sqExp ∅ by simp [sqExp],
      coeff_mobiusTransform_sqExp]; simp [hc0]
  have hg : ∀ v, eval 0 (pderiv v (mobiusTransform (1 : K) (linPolySign (R := K) s))) =
      signGrad s v := by
    intro v
    rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
    have hpow : ({v} : Finset (Vertex 4)).powerset = {∅, {v}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty v).symm, hc0, hc1 v]; simp
  have h2 := deg2_defectSign_zero s hma h0 hg hfc z m
  rwa [homogSqPart_two_mobiusTransform_linPolySign, map_one, one_mul] at h2

/-- `elemSymSign s 3` lies in `ker (defectSign s)` identically over every characteristic-zero field. -/
theorem defectSign_elemSymSign_three [CharZero K] (s : Fin 4 → Bool)
    (z : InitialData 4 K) (m : Fin 4) :
    defectSign s (elemSymSign (R := K) s 3) z m = 0 := by
  have hfc : HasFormalCompletion (QSign (R := K) s 1) :=
    fun a ha ↦ exists_series_completion_QSign s 1 a ha
  have h3 := deg3_defectSign_zero_of_deg2_zero s (degreeOf_QSign_le_one s 1)
    (eval_zero_QSign s 1) (eval_zero_pderiv_QSign s 1) (homogSqPart_QSign_two s 1) hfc z m
  rwa [homogSqPart_QSign_three, map_one, one_mul] at h3

/-! ## Unified all-degree classification assembly at any sign corner `s` -/

/-- **Unified sign-corner classification assembly:** once `ker (defectSign s)` is known in
degrees `2`, `3`, and `≥ 4`, every `Consistent5` multiaffine `P` with `P(0) = 0` and
`∇P(0) = signGrad s` is `mobiusTransform t (QSign s κ)`. -/
theorem signCorner_classification_of_kernel_and_inj [CharZero K] (s : Fin 4 → Bool)
    (hker2 : ∀ H : MvPolynomial (Vertex 4) K, homogSqPart 2 H = H →
      (∀ z m, defectSign s H z m = 0) → ∃ t : K, H = C t * mobQuadSign s)
    (hker3 : ∀ C3 : MvPolynomial (Vertex 4) K, homogSqPart 3 C3 = C3 →
      (∀ z m, defectSign s C3 z m = 0) → ∃ κ : K, C3 = C κ * elemSymSign s 3)
    (hinj4 : ∀ {d : ℕ}, 4 ≤ d → ∀ F : MvPolynomial (Vertex 4) K, homogSqPart d F = F →
      (∀ z m, defectSign s F z m = 0) → F = 0)
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v) :
    ∃ t κ : K, P = mobiusTransform t (QSign s κ) := by
  have hfcP : HasFormalCompletion P := hasFormalCompletionSign_of_consistent5 s hP hc5 h0 hg
  obtain ⟨t, h2⟩ := hker2 (homogSqPart 2 P) (homogSqPart_homogSqPart 2 P)
    (deg2_defectSign_zero s hP h0 hg hfcP)
  have hlow := mobiusTransform_sign_low_degrees s t h0 hg h2
  have hP'_ma : ∀ v, (mobiusTransform (-t) P).degreeOf v ≤ 1 := degreeOf_mobiusTransform_le_one (-t) P
  have hfcP' : HasFormalCompletion (mobiusTransform (-t) P) :=
    fun b hb ↦ exists_series_completion_mobius hP (-t) hfcP b hb
  obtain ⟨κ, h3⟩ := hker3 (homogSqPart 3 (mobiusTransform (-t) P))
    (homogSqPart_homogSqPart 3 _)
    (deg3_defectSign_zero_of_deg2_zero s hP'_ma hlow.1 hlow.2.1 hlow.2.2 hfcP')
  have hfcQ : HasFormalCompletion (QSign s κ) :=
    fun a ha ↦ exists_series_completion_QSign s κ a ha
  have hagree_all : ∀ d : ℕ, homogSqPart d (mobiusTransform (-t) P) = homogSqPart d (QSign s κ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | _ | _ | d
      · rw [homogSqPart_zero_deg, hlow.1, map_zero, homogSqPart_QSign_zero]
      · rw [homogSqPart_one_deg, homogSqPart_QSign_one]
        unfold linPolySign
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hlow.2.1 v]
      · rw [hlow.2.2, homogSqPart_QSign_two]
      · rw [h3, homogSqPart_QSign_three]
      · have hdef : ∀ (z : InitialData 4 K) (m : Fin 4),
            defectSign s (homogSqPart (d + 4) (mobiusTransform (-t) P - QSign s κ)) z m = 0 :=
          first_diff_defectSign_zero s hP'_ma (degreeOf_QSign_le_one s κ)
            hlow.1 (eval_zero_QSign s κ) hlow.2.1 (eval_zero_pderiv_QSign s κ)
            hfcP' hfcQ (by omega) (fun k hk ↦ ih k hk)
        have hzero : homogSqPart (d + 4) (mobiusTransform (-t) P - QSign s κ) = 0 :=
          hinj4 (by omega) _ (homogSqPart_homogSqPart _ _) hdef
        rw [homogSqPart_sub] at hzero
        exact sub_eq_zero.mp hzero
  have hP'_eq : mobiusTransform (-t) P = QSign s κ := by
    rw [← sum_homogSqPart_of_multiaffine hP'_ma,
      ← sum_homogSqPart_of_multiaffine (degreeOf_QSign_le_one s κ)]
    exact Finset.sum_congr rfl fun d _ ↦ hagree_all d
  refine ⟨t, κ, ?_⟩
  have hcomp := mobiusTransform_comp t (-t) P
  rw [add_neg_cancel, mobiusTransform_zero hP] at hcomp
  rw [← hcomp]
  exact congrArg (mobiusTransform t) hP'_eq

end SignJetComparison

end IntegrableSystems.BHCC.SignCornersAllDeg
