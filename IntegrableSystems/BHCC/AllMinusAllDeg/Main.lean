module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import IntegrableSystems.BHCC.AllMinusAllDeg.LinearFaces
public import IntegrableSystems.BHCC.AllMinusAllDeg.HarmonicSpace
public import IntegrableSystems.BHCC.AllMinusAllDeg.FormalConsistencyQ
public import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge
public import IntegrableSystems.BHCC.AllMinusAllDeg.ThirdJet
public import IntegrableSystems.BHCC.AllMinusAllDeg.HighDegInjectivity
public import IntegrableSystems.BHCC.AllMinusAllDeg.E1Exclusion

/-!
# All-degree alternating regular constant background classification and E1-edge exclusion

Final unconditional, kernel-checked assembly of O1 Tier 1b:
1. `allminus_all_degree_classification` (`thm:allminus-all-degree`):
   Over any field `K` of characteristic zero, if `P : MvPolynomial (Cube.Vertex 4) K` is
   multiaffine, satisfies `Consistent5 (polyFn P)`, `eval 0 P = 0`, and
   `∀ v, eval 0 (pderiv v P) = (-1)^|v|`, then there exist `t, κ : K` such that
   `P = mobiusTransform t (Qκ κ)`.
2. `not_isBHCCPoly_of_allminus_constantRoot` (`cor:allminus-e1`):
   Over an algebraically closed field `K` of characteristic zero, no `IsBHCCPoly P` has a
   constant root `c` whose gradient is a nonzero scalar multiple of `((-1)^|v|)_v`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC

/-! ## Low-degree homogeneous parts of `Qκ` -/

private theorem coeff_elemSymSigned_sqExp {K : Type*} [CommRing K] (j : ℕ) (U : Finset (Vertex 4)) :
    (elemSymSigned (n := 4) (R := K) j).coeff (sqExp U) =
      if U.card = j then ∏ v ∈ U, altSign K v else 0 := by
  classical
  unfold elemSymSigned
  rw [coeff_sum]
  by_cases hU : U.card = j
  · rw [ite_eq_left hU, Finset.sum_eq_single U]
    · rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
        ite_eq_left rfl, mul_one]
    · intro S _ hSU
      rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
        ite_eq_right (fun h ↦ hSU (sqExp_injective h)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hnot
  · rw [ite_eq_right hU]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    have hne : sqExp S ≠ sqExp U := fun h ↦ hU (by rw [← sqExp_injective h, hcard])
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
      ite_eq_right hne, mul_zero]

private theorem homogSqPart_elemSymSigned {K : Type*} [CommRing K] (d j : ℕ) :
    homogSqPart d (elemSymSigned (n := 4) (R := K) j) =
      if d = j then elemSymSigned j else 0 := by
  classical
  by_cases hdj : d = j
  · subst hdj
    rw [ite_eq_left rfl]
    unfold homogSqPart
    conv_rhs => unfold elemSymSigned
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [coeff_elemSymSigned_sqExp, ite_eq_left hcard, Finset.prod_mul_distrib, ← map_prod]
  · rw [ite_eq_right hdj]
    unfold homogSqPart
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [coeff_elemSymSigned_sqExp, ite_eq_right (by omega), map_zero, zero_mul]

private theorem homogSqPart_sum {σ R : Type*} [Fintype σ] [CommRing R] {ι : Type*}
    (s : Finset ι) (d : ℕ) (f : ι → MvPolynomial σ R) :
    homogSqPart d (∑ r ∈ s, f r) = ∑ r ∈ s, homogSqPart d (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogSqPart]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogSqPart_add, ih]

private theorem homogSqPart_Qκ_zero {K : Type*} [CommRing K] (κ : K) :
    homogSqPart 0 (Qκ κ) = 0 := by
  unfold Qκ
  rw [homogSqPart_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [homogSqPart_C_mul, homogSqPart_elemSymSigned, ite_eq_right (by omega), mul_zero]

private theorem homogSqPart_Qκ_one {K : Type*} [CommRing K] (κ : K) :
    homogSqPart 1 (Qκ κ) = linPoly4 := by
  unfold Qκ
  rw [homogSqPart_sum, Finset.sum_eq_single 0]
  · rw [homogSqPart_C_mul, homogSqPart_elemSymSigned, ite_eq_left (by omega)]
    simp only [pow_zero, map_one, one_mul, Nat.mul_zero, Nat.zero_add]
    unfold elemSymSigned linPoly4
    rw [Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [g4]
  · intro r _ hr
    rw [homogSqPart_C_mul, homogSqPart_elemSymSigned, ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (by simp) h

private theorem homogSqPart_Qκ_two {K : Type*} [CommRing K] (κ : K) :
    homogSqPart 2 (Qκ κ) = 0 := by
  unfold Qκ
  rw [homogSqPart_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [homogSqPart_C_mul, homogSqPart_elemSymSigned, ite_eq_right (by omega), mul_zero]

private theorem homogSqPart_Qκ_three {K : Type*} [CommRing K] (κ : K) :
    homogSqPart 3 (Qκ κ) = C κ * elemSymSigned 3 := by
  unfold Qκ
  rw [homogSqPart_sum, Finset.sum_eq_single 1]
  · rw [homogSqPart_C_mul, homogSqPart_elemSymSigned, ite_eq_left (by omega)]
    simp
  · intro r _ hr
    rw [homogSqPart_C_mul, homogSqPart_elemSymSigned, ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (by simp) h

private theorem eval_zero_Qκ {K : Type*} [CommRing K] (κ : K) :
    eval (0 : Vertex 4 → K) (Qκ κ) = 0 := by
  have h0 := homogSqPart_Qκ_zero κ
  rw [homogSqPart_zero_deg] at h0
  exact MvPolynomial.C_injective (Vertex 4) K (h0.trans (map_zero C).symm)

private theorem eval_zero_pderiv_Qκ {K : Type*} [CommRing K] (κ : K) (v : Vertex 4) :
    eval (0 : Vertex 4 → K) (pderiv v (Qκ κ)) = g4 v := by
  have h1 := homogSqPart_Qκ_one κ
  have hcoeff := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (sqExp ({v} : Finset (Vertex 4)))) h1
  rw [coeff_homogSqPart_sqExp, ite_eq_left (Finset.card_singleton v), ← eval_zero_pderiv_eq_coeff_single] at hcoeff
  rw [hcoeff, ← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPoly4]

/-! ## Main Theorem 1: All-degree alternating regular constant background classification -/

private theorem eq_Qκ_of_low_degrees {K : Type*} [Field K] [CharZero K]
    (κ : K) (P' : MvPolynomial (Vertex 4) K)
    (hP'_ma : ∀ v, P'.degreeOf v ≤ 1)
    (hP'0 : eval 0 P' = 0)
    (hP'g : ∀ v, eval 0 (pderiv v P') = g4 v)
    (hP'2 : homogSqPart 2 P' = 0)
    (hP'3 : homogSqPart 3 P' = C κ * elemSymSigned 3)
    (hfcP' : HasFormalCompletion P') :
    P' = Qκ κ := by
  have hfcQ : HasFormalCompletion (Qκ κ) :=
    fun a ha ↦ exists_series_completion_Qκ κ a ha
  have hagree_all : ∀ d : ℕ, homogSqPart d P' = homogSqPart d (Qκ κ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | _ | _ | d
      · rw [homogSqPart_zero_deg, hP'0, map_zero, homogSqPart_Qκ_zero]
      · rw [homogSqPart_one_deg, homogSqPart_Qκ_one]
        unfold linPoly4
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hP'g v]
      · rw [hP'2, homogSqPart_Qκ_two]
      · rw [hP'3, homogSqPart_Qκ_three]
      · have hdef : ∀ (z : InitialData 4 K) (i : Fin 5),
            defectEval (homogSqPart (d + 4) (P' - Qκ κ)) z i = 0 :=
          first_diff_defectEval_zero hP'_ma (degreeOf_Qκ_le_one κ)
            hP'0 (eval_zero_Qκ κ) hP'g (eval_zero_pderiv_Qκ κ)
            hfcP' hfcQ (by omega) (fun k hk ↦ ih k hk)
        have hzero : homogSqPart (d + 4) (P' - Qκ κ) = 0 :=
          defectEval_injective_of_ge_four (by omega) _ (homogSqPart_homogSqPart _ _) hdef
        rw [homogSqPart_sub] at hzero
        exact sub_eq_zero.mp hzero
  rw [← sum_homogSqPart_of_multiaffine hP'_ma, ← sum_homogSqPart_of_multiaffine (degreeOf_Qκ_le_one κ)]
  exact Finset.sum_congr rfl fun d _ ↦ hagree_all d

/-- **All-degree alternating regular constant background classification (`thm:allminus-all-degree`):**
Over any characteristic-zero field `K`, every multiaffine polynomial `P : MvPolynomial (Vertex 4) K`
satisfying `Consistent5 (polyFn P)`, `P(0) = 0`, and `∂_v P(0) = (-1)^|v|` for all `v` is a
common Möbius transform `mobiusTransform t (Qκ κ)` of `Q_κ`. -/
theorem allminus_all_degree_classification {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = g4 v) :
    ∃ t κ : K, P = mobiusTransform t (Qκ κ) := by
  have hfcP : HasFormalCompletion P := hasFormalCompletion_of_consistent5 hP hc5 h0 hg
  obtain ⟨t, κ, h2, h3⟩ := allminus_third_jet_normal_form hP h0 hg hfcP
  have hlow := mobiusTransform_low_degrees t κ h0 hg h2 h3
  have hP'_eq : mobiusTransform (-t) P = Qκ κ :=
    eq_Qκ_of_low_degrees κ (mobiusTransform (-t) P)
      (degreeOf_mobiusTransform_le_one (-t) P)
      hlow.1 hlow.2.1 hlow.2.2.1 hlow.2.2.2
      (fun b hb ↦ exists_series_completion_mobius hP (-t) hfcP b hb)
  refine ⟨t, κ, ?_⟩
  have hcomp := mobiusTransform_comp t (-t) P
  rw [add_neg_cancel, mobiusTransform_zero hP] at hcomp
  rw [← hcomp]
  exact congrArg (mobiusTransform t) hP'_eq

/-! ## Main Theorem 2: BHCC E1-edge exclusion (`cor:allminus-e1`) -/

/-- **BHCC E1-edge exclusion (`cor:allminus-e1`):**
Over an algebraically closed characteristic-zero field `K`, no `IsBHCCPoly P` has a constant root
`c` whose gradient is a nonzero scalar multiple of `((-1)^|v|)_v`. -/
theorem not_isBHCCPoly_of_allminus_constantRoot {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (c l : K) (hl : l ≠ 0)
    (hbhcc : IsBHCCPoly P)
    (hroot : polyFn P (fun _ ↦ c) = 0)
    (hgrad : ∀ v, eval (fun _ ↦ c) (pderiv v P) = l * g4 v) :
    False :=
  not_isBHCCPoly_of_allminus_constantRoot_of_classification
    (fun P hP hc5 h0 hg ↦ allminus_all_degree_classification P hP hc5 h0 hg)
    P c l hl hbhcc hroot hgrad

end IntegrableSystems.BHCC.AllMinusAllDeg
