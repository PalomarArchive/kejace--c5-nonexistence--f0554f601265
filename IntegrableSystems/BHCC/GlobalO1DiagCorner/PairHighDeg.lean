module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairHighDegBase
import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectBridge

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg

section BranchI

variable {K : Type*} [Field K] [CharZero K] {F G : MvPolynomial (Vertex 4) K}

omit [CharZero K] in
theorem diag_consec (h : ∀ z i, pairDefectPlus F G z i = 0) :
    ∀ e j, GlobalO1Branch1.pairConsecDefect (fun _ ↦ 1) F G e j = 0 :=
  fun e j ↦ by simpa only [GlobalO1Branch1.pairConsecDefect, one_mul]
    using! (add_comm _ _).trans (pairConsecDefect_torus h e j)

theorem diag_ge4 {d : ℕ} (hd : 4 ≤ d) (hf : homogSqPart d F = F)
    (hg : homogSqPart d G = G) (h : ∀ z i, pairDefectPlus F G z i = 0) :
    F = 0 ∧ G = 0 :=
  GlobalO1Branch1.DirectBridge.pair_ge4_injective (r := fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) hd hf hg (diag_consec h)

theorem diag4 (hf : homogSqPart 4 F = F) (hg : homogSqPart 4 G = G)
    (h : ∀ z i, pairDefectPlus F G z i = 0) : F = 0 ∧ G = 0 :=
  diag_ge4 (by decide) hf hg h

theorem diag5plus {d : ℕ} (hd : 5 ≤ d) (hf : homogSqPart d F = F)
    (hg : homogSqPart d G = G) (h : ∀ z i, pairDefectPlus F G z i = 0) : F = 0 ∧ G = 0 :=
  diag_ge4 (by omega) hf hg h

end BranchI

end IntegrableSystems.BHCC.GlobalO1DiagCorner
