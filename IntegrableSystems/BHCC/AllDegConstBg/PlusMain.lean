module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusDefs
public import IntegrableSystems.BHCC.AllDegConstBg.PlusLinearFaces
public import IntegrableSystems.BHCC.AllDegConstBg.PlusJetBridge
public import IntegrableSystems.BHCC.AllDegConstBg.PlusHighDeg
public import IntegrableSystems.BHCC.AllDegConstBg.PlusE1Exclusion

/-!
# All-degree all-plus (`r = (1, 1, 1, 1)`) regular constant background classification and E1 exclusion

Final unconditional, kernel-checked assembly of O1 Tier 2 Target A:
1. `allplus_all_degree_classification`:
   Over any field `K` of characteristic zero, if `P : MvPolynomial (Cube.Vertex 4) K` is
   multiaffine, satisfies `Consistent5 (polyFn P)`, `eval 0 P = 0`, and
   `∀ v, eval 0 (pderiv v P) = 1`, then there exist `t, κ : K` such that
   `P = mobiusTransform t (QPlus κ)`.
2. `not_isBHCCPoly_of_allplus_constantRoot`:
   Over an algebraically closed field `K` of characteristic zero, no `IsBHCCPoly P` has a
   constant root `c` whose gradient is a constant nonzero scalar `l`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg

private theorem eq_QPlus_of_low_degrees {K : Type*} [Field K] [CharZero K]
    (κ : K) (P' : MvPolynomial (Vertex 4) K)
    (hP'_ma : ∀ v, P'.degreeOf v ≤ 1)
    (hP'0 : eval 0 P' = 0)
    (hP'g : ∀ v, eval 0 (pderiv v P') = 1)
    (hP'2 : homogSqPart 2 P' = 0)
    (hP'3 : homogSqPart 3 P' = C κ * elemSym 3)
    (hfcP' : HasFormalCompletion P') :
    P' = QPlus κ := by
  have hfcQ : HasFormalCompletion (QPlus κ) :=
    fun a ha ↦ exists_series_completion_QPlus κ a ha
  have hagree_all : ∀ d : ℕ, homogSqPart d P' = homogSqPart d (QPlus κ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | _ | _ | d
      · rw [homogSqPart_zero_deg, hP'0, map_zero, homogSqPart_QPlus_zero]
      · rw [homogSqPart_one_deg, homogSqPart_QPlus_one]
        unfold linPolyPlus
        refine Finset.sum_congr rfl fun v _ ↦ by rw [hP'g v, map_one, one_mul]
      · rw [hP'2, homogSqPart_QPlus_two]
      · rw [hP'3, homogSqPart_QPlus_three]
      · have hdef : ∀ (z : InitialData 4 K) (i : Fin 5),
            defectPlus (homogSqPart (d + 4) (P' - QPlus κ)) z i = 0 :=
          first_diff_defectPlus_zero hP'_ma (degreeOf_QPlus_le_one κ)
            hP'0 (eval_zero_QPlus κ) hP'g (eval_zero_pderiv_QPlus κ)
            hfcP' hfcQ (by omega) (fun k hk ↦ ih k hk)
        have hzero : homogSqPart (d + 4) (P' - QPlus κ) = 0 :=
          defectPlus_injective_of_ge_four (by omega) _ (homogSqPart_homogSqPart _ _) hdef
        rw [homogSqPart_sub] at hzero
        exact sub_eq_zero.mp hzero
  rw [← sum_homogSqPart_of_multiaffine hP'_ma, ← sum_homogSqPart_of_multiaffine (degreeOf_QPlus_le_one κ)]
  exact Finset.sum_congr rfl fun d _ ↦ hagree_all d

/-- **All-degree all-plus regular constant background classification:**
Over any characteristic-zero field `K`, every multiaffine polynomial `P : MvPolynomial (Vertex 4) K`
satisfying `Consistent5 (polyFn P)`, `P(0) = 0`, and `∂_v P(0) = 1` for all `v` is a common
Möbius transform `mobiusTransform t (QPlus κ)` of `Q⁺_κ`. -/
theorem allplus_all_degree_classification {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1) :
    ∃ t κ : K, P = mobiusTransform t (QPlus κ) := by
  have hfcP : HasFormalCompletion P := hasFormalCompletionPlus_of_consistent5 hP hc5 h0 hg
  obtain ⟨t, h2⟩ := ker_defectPlus_deg2 (homogSqPart 2 P) (homogSqPart_homogSqPart 2 P)
    (deg2_defectPlus_zero hP h0 hg hfcP)
  have hlow := mobiusTransform_plus_low_degrees t h0 hg h2
  have hP'_ma : ∀ v, (mobiusTransform (-t) P).degreeOf v ≤ 1 := degreeOf_mobiusTransform_le_one (-t) P
  have hfcP' : HasFormalCompletion (mobiusTransform (-t) P) :=
    fun b hb ↦ exists_series_completion_mobius hP (-t) hfcP b hb
  obtain ⟨κ, h3⟩ := ker_defectPlus_deg3 (homogSqPart 3 (mobiusTransform (-t) P))
    (homogSqPart_homogSqPart 3 _)
    (deg3_defectPlus_zero_of_deg2_zero hP'_ma hlow.1 hlow.2.1 hlow.2.2 hfcP')
  have hP'_eq : mobiusTransform (-t) P = QPlus κ :=
    eq_QPlus_of_low_degrees κ (mobiusTransform (-t) P) hP'_ma hlow.1 hlow.2.1 hlow.2.2 h3 hfcP'
  refine ⟨t, κ, ?_⟩
  have hcomp := mobiusTransform_comp t (-t) P
  rw [add_neg_cancel, mobiusTransform_zero hP] at hcomp
  rw [← hcomp]
  exact congrArg (mobiusTransform t) hP'_eq

/-- **BHCC E1-edge exclusion at the all-plus constant background:**
Over an algebraically closed characteristic-zero field `K`, no `IsBHCCPoly P` has a constant root
`c` whose gradient is a constant nonzero scalar `l`. -/
theorem not_isBHCCPoly_of_allplus_constantRoot {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (c l : K) (hl : l ≠ 0)
    (hbhcc : IsBHCCPoly P)
    (hroot : polyFn P (fun _ ↦ c) = 0)
    (hgrad : ∀ v, eval (fun _ ↦ c) (pderiv v P) = l) :
    False :=
  not_isBHCCPoly_of_allplus_constantRoot_of_classification
    (fun P hP hc5 h0 hg ↦ allplus_all_degree_classification P hP hc5 h0 hg)
    P c l hl hbhcc hroot hgrad

end IntegrableSystems.BHCC.AllDegConstBg
