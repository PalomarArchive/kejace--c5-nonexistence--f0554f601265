module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaDiag
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfE1
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfClose

/-!
# `hLevel` from Leaf `(β)` alone (`LeafHLevel`)

With `gapRegimeI1` (`JetProportional`) and `gapLeafAlphaC1Const`, `gapLeafAlphaC2` (`LeafAlphaDiag`)
kernel-checked, the `hLevel` input of O1, `∀ Q, IsBHCCPoly Q → layerPoly Q = 0 → False`, needs only
Leaf `(β)`:

* `not_layerPoly_eq_zero_of_isBHCCPoly_of_gapLeafBeta`: from `GapLeafBeta K`;
* `not_layerPoly_eq_zero_of_isBHCCPoly_of_gapLeafBetaE1`: from the weaker `GapLeafBetaE1 K`
  (`IsBHCCPoly` in place of `AllDegCandidate`).

`GapLeafBeta K` is open.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafHLevel

variable {K : Type*} [Field K]

/-- **`hLevel` from `GapLeafBetaE1 K`.** -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_gapLeafBetaE1 [IsAlgClosed K] [CharZero K]
    (gβ : GapLeafBetaE1 K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False :=
  not_layerPoly_eq_zero_of_isBHCCPoly_of_gapsE1 (gapRegimeI1E1_of_gapRegimeI1 gapRegimeI1)
    (gapLeafAlphaC1ConstE1_of_gapLeafAlphaC1Const gapLeafAlphaC1Const)
    (gapLeafAlphaC2E1_of_gapLeafAlphaC2 gapLeafAlphaC2) gβ

/-- **`hLevel` from `GapLeafBeta K`.** -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_gapLeafBeta [IsAlgClosed K] [CharZero K]
    (gβ : GapLeafBeta K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False :=
  not_layerPoly_eq_zero_of_isBHCCPoly_of_gapLeafBetaE1 (gapLeafBetaE1_of_gapLeafBeta gβ)

end LeafHLevel

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
