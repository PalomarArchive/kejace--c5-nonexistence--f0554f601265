module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Pair03
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Pair32
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Pair02
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Pair31

/-!
# World II, stratum `(1,1)`: the second-order residuals discharged (lane N11H)

`HypN11PiFacetDegAt K n₀ n₀'` is kernel-checked at the five pairs `(0,1)`, `(0,3)`, `(3,2)`,
`(0,2)`, `(3,1)` (`hypN11PiFacetDegAt_zero_one`, `hypN11PiFacetDegAt_0_3`,
`hypN11PiFacetDegAt_3_2`, `hypN11PiFacetDegAt_0_2`, `hypN11PiFacetDegAt_3_1`), so by
`hypWorldIIN11_of_pureLag12_of_deg` (lane N11F):

* **`hypWorldIIN11_of_pureLag12`**: `HypWorldIIN11 K` follows from `HypN11UpperPureLagAt K 1 2`
  alone.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2

/-- **Kernel-checked: `HypWorldIIN11` from `HypN11UpperPureLagAt K 1 2`.** -/
theorem hypWorldIIN11_of_pureLag12 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (h12 : HypN11UpperPureLagAt K 1 2) : HypWorldIIN11 K :=
  hypWorldIIN11_of_pureLag12_of_deg h12 hypN11PiFacetDegAt_zero_one hypN11PiFacetDegAt_0_3
    hypN11PiFacetDegAt_3_2 hypN11PiFacetDegAt_0_2 hypN11PiFacetDegAt_3_1

end IntegrableSystems.BHCC.GlobalO1Branch2W2
