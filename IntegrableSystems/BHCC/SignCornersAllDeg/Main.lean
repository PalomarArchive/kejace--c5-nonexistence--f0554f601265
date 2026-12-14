module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Main
public import IntegrableSystems.BHCC.AllDegConstBg.PlusMain
public import IntegrableSystems.BHCC.AllDegConstBg.SignCornerE1
public import IntegrableSystems.BHCC.SignCornersAllDeg.OrbitA
public import IntegrableSystems.BHCC.SignCornersAllDeg.OrbitB
public import IntegrableSystems.BHCC.SignCornersAllDeg.OrbitC
public import IntegrableSystems.BHCC.SignCornersAllDeg.OrbitD
public import IntegrableSystems.BHCC.SignCornersAllDeg.OrbitE

/-!
# Complete All-Degree Classification & BHCC E1-Edge Exclusion Across ALL 16 Sign Corners `r ∈ {±1}⁴`

Unconditional, pure-kernel Lean 4 assembly closing ALL 16 sign corners `s : Fin 4 → Bool`
(all-plus, all-minus, and all 14 mixed sign corners via 8 `Fin.rev`-orbits and 5 `(Fin.rev, signTwist)`
representative pairs):

1. `all_16_signCorners_all_degree_classification`:
   Over ANY field `K` of characteristic zero and ANY sign corner `s : Fin 4 → Bool`, every
   multiaffine `Consistent5` polynomial `P : MvPolynomial (Cube.Vertex 4) K` with `P(0) = 0`
   and `∇P(0) = signGrad s` equals `mobiusTransform t (QSign s κ)` for some `t, κ : K`.
2. `not_isBHCCPoly_of_any_signCorner_constantRoot`:
   Over ANY algebraically closed field `K` of characteristic zero and ANY sign corner
   `s : Fin 4 → Bool`, NO `IsBHCCPoly P` has a regular constant root `c` with gradient
   proportional to `signGrad s`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg

private def signToMask (s : Fin 4 → Bool) : Fin 16 :=
  ⟨(if s 0 then 1 else 0) + (if s 1 then 2 else 0) +
   (if s 2 then 4 else 0) + (if s 3 then 8 else 0), by
    cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> decide⟩

private theorem maskToSign_signToMask (s : Fin 4 → Bool) :
    BlockVerify.maskToSign (signToMask s).val = s := by
  funext k
  fin_cases k <;> cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2 <;> cases hs3 : s 3 <;>
    simp [BlockVerify.maskToSign, signToMask, hs0, hs1, hs2, hs3] <;> decide

/-- **All-16 Sign Corners All-Degree Classification:**
Over ANY field `K` of characteristic zero and ANY sign corner `s : Fin 4 → Bool`, every
multiaffine `Consistent5` polynomial `P : MvPolynomial (Cube.Vertex 4) K` with `eval 0 P = 0`
and `∀ v, eval 0 (pderiv v P) = signGrad s v` equals `mobiusTransform t (QSign s κ)` for some
`t, κ : K`. -/
theorem all_16_signCorners_all_degree_classification {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool)
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v) :
    ∃ t κ : K, P = mobiusTransform t (QSign s κ) := by
  have hs_eq : s = BlockVerify.maskToSign (signToMask s).val := (maskToSign_signToMask s).symm
  rw [hs_eq] at hg ⊢
  generalize signToMask s = m at hg ⊢
  fin_cases m
  · -- 0: (+,+,+,+) all-plus
    have hm0 : BlockVerify.maskToSign 0 = fun _ ↦ false := by funext k; fin_cases k <;> decide
    rw [hm0] at hg ⊢
    have hg1 : ∀ v, eval 0 (pderiv v P) = 1 := fun v ↦ by rw [hg v, signGrad_allFalse]
    obtain ⟨t, κ, hEq⟩ := allplus_all_degree_classification P hP hc5 h0 hg1
    exact ⟨t, κ, by rw [QSign_allFalse]; exact hEq⟩
  · -- 1: (-,+,+,+) = Ap
    exact classification_Ap P hP hc5 h0 hg
  · -- 2: (+,-,+,+) = Bp
    exact classification_Bp P hP hc5 h0 hg
  · -- 3: (-,-,+,+) = sRev C
    have hrev : sRev (BlockVerify.maskToSign 3) = s_C := by funext k; fin_cases k <;> decide
    exact signCorner_classification_of_rev (BlockVerify.maskToSign 3)
      (by rw [hrev]; exact classification_C) hP hc5 h0 hg
  · -- 4: (+,+,-,+) = sRev Bp
    have hrev : sRev (BlockVerify.maskToSign 4) = s_Bp := by funext k; fin_cases k <;> decide
    exact signCorner_classification_of_rev (BlockVerify.maskToSign 4)
      (by rw [hrev]; exact classification_Bp) hP hc5 h0 hg
  · -- 5: (-,+,-,+) = sRev D
    have hrev : sRev (BlockVerify.maskToSign 5) = s_D := by funext k; fin_cases k <;> decide
    exact signCorner_classification_of_rev (BlockVerify.maskToSign 5)
      (by rw [hrev]; exact classification_D) hP hc5 h0 hg
  · -- 6: (+,-,-,+) = E
    exact classification_E P hP hc5 h0 hg
  · -- 7: (-,-,-,+) = sRev A
    have hrev : sRev (BlockVerify.maskToSign 7) = s_A := by funext k; fin_cases k <;> decide
    exact signCorner_classification_of_rev (BlockVerify.maskToSign 7)
      (by rw [hrev]; exact classification_A) hP hc5 h0 hg
  · -- 8: (+,+,+,-) = sRev Ap
    have hrev : sRev (BlockVerify.maskToSign 8) = s_Ap := by funext k; fin_cases k <;> decide
    exact signCorner_classification_of_rev (BlockVerify.maskToSign 8)
      (by rw [hrev]; exact classification_Ap) hP hc5 h0 hg
  · -- 9: (-,+,+,-) = Ep
    exact classification_Ep P hP hc5 h0 hg
  · -- 10: (+,-,+,-) = D
    exact classification_D P hP hc5 h0 hg
  · -- 11: (-,-,+,-) = sRev B
    have hrev : sRev (BlockVerify.maskToSign 11) = s_B := by funext k; fin_cases k <;> decide
    exact signCorner_classification_of_rev (BlockVerify.maskToSign 11)
      (by rw [hrev]; exact classification_B) hP hc5 h0 hg
  · -- 12: (+,+,-,-) = C
    exact classification_C P hP hc5 h0 hg
  · -- 13: (-,+,-,-) = B
    exact classification_B P hP hc5 h0 hg
  · -- 14: (+,-,-,-) = A
    exact classification_A P hP hc5 h0 hg
  · -- 15: (-,-,-,-) all-minus
    have hm15 : BlockVerify.maskToSign 15 = fun _ ↦ true := by funext k; fin_cases k <;> decide
    rw [hm15] at hg ⊢
    have hg1 : ∀ v, eval 0 (pderiv v P) = g4 v := fun v ↦ by rw [hg v, signGrad_allTrue]
    obtain ⟨t, κ, hEq⟩ := allminus_all_degree_classification P hP hc5 h0 hg1
    exact ⟨t, κ, by rw [QSign_allTrue]; exact hEq⟩

/-- **Unconditional BHCC E1-Edge Exclusion at ALL 16 Sign Corners:**
Over ANY algebraically closed field `K` of characteristic zero and ANY sign corner
`s : Fin 4 → Bool`, NO `IsBHCCPoly P` has a regular constant root `c` with gradient
proportional to `signGrad s`. -/
theorem not_isBHCCPoly_of_any_signCorner_constantRoot
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (s : Fin 4 → Bool)
    (P : MvPolynomial (Vertex 4) K)
    (c l : K) (hl : l ≠ 0)
    (hbhcc : IsBHCCPoly P)
    (hroot : polyFn P (fun _ ↦ c) = 0)
    (hgrad : ∀ v, eval (fun _ ↦ c) (pderiv v P) = l * signGrad s v) :
    False :=
  not_isBHCCPoly_of_signCorner_constantRoot_of_classification s
    (fun P hP hc5 h0 hg ↦ all_16_signCorners_all_degree_classification s P hP hc5 h0 hg)
    P c l hl hbhcc hroot hgrad

end IntegrableSystems.BHCC.SignCornersAllDeg
