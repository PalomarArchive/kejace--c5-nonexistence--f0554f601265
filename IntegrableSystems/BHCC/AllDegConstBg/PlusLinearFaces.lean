module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusLinearFacesBase
import IntegrableSystems.BHCC.AllMinusAllDeg.ThirdJet
import IntegrableSystems.BHCC.AllMinusAllDeg.HighDegInjectivity

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Immediate ODD-degree corollaries from `AllMinusAllDeg` (zero certificates!) -/

/-- **Degree-3 all-plus kernel:** `ker(defectPlus)` on cubics is spanned by `elemSym 3`. -/
theorem ker_defectPlus_deg3 {K : Type*} [Field K] [CharZero K]
    (C3 : MvPolynomial (Vertex 4) K)
    (hC3 : homogSqPart 3 C3 = C3)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectPlus C3 z i = 0) :
    ∃ κ : K, C3 = C κ * elemSym 3 := by
  have hst : homogSqPart 3 (signTwist C3) = signTwist C3 := by
    rw [← signTwist_homogSqPart, hC3]
  have hdef' : ∀ (y : InitialData 4 K) (i : Fin 5), defectEval (signTwist C3) y i = 0 :=
    defectEval_signTwist_of_defectPlus_odd ⟨1, rfl⟩ hC3 hdef
  have hspan := ker_defectEval_deg3 (signTwist C3) hst hdef'
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨κ, hκ⟩ := hspan
  refine ⟨κ, ?_⟩
  have hmv := congrArg (toMvPoly 3) hκ
  rw [map_smul, toMvPoly_ofMvPoly, toMvPoly_ofMvPoly, hst, smul_eq_C_mul] at hmv
  have he3 : homogSqPart 3 (elemSymSigned (n := 4) (R := K) 3) = elemSymSigned 3 := by
    rw [← signTwist_elemSym, ← signTwist_homogSqPart, homogSqPart_elemSym, ite_eq_left rfl]
  rw [he3] at hmv
  apply signTwist_injective
  rw [map_mul, signTwist_C, signTwist_elemSym]
  exact hmv.symm

/-- **Odd higher-degree all-plus injectivity (`d = 5, 7, 9, 11, 13, 15`):**
direct corollary of `AllMinusAllDeg.defectEval_injective_of_ge_four`. -/
theorem defectPlus_injective_of_odd_ge_five {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 5 ≤ d) (hodd : Odd d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectPlus F z i = 0) :
    F = 0 := by
  have hst : homogSqPart d (signTwist F) = signTwist F := by
    rw [← signTwist_homogSqPart, hF]
  have hdef' : ∀ (y : InitialData 4 K) (i : Fin 5), defectEval (signTwist F) y i = 0 :=
    defectEval_signTwist_of_defectPlus_odd hodd hF hdef
  have h0 := defectEval_injective_of_ge_four (by omega) (signTwist F) hst hdef'
  exact signTwist_injective (by rw [h0, map_zero])

end IntegrableSystems.BHCC.AllDegConstBg
