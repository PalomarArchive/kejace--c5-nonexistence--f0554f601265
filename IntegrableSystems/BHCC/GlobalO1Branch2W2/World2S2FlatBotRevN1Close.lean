module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R2Setup

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevN1`: Complete Unconditional Closure (`World2S2FlatBotRevN1Close`)

Combines:
- **`two_le_globalMinOrderBT_of_revN1`** (`World2S2FlatBotRevN1R1N1`, excluding `r = 1` across all
  four `n₀ ∈ {0, 1, 2, 3}`), and
- **`false_of_revN1_r2`** (`World2S2FlatBotRevN1R2Setup` + `World2S2FlatBotRevN1R2Rigid`, excluding
  all `r ≥ 2` across all four `n₀ ∈ {0, 1, 2, 3}`)

to prove **`hypWorldIIS2FifthFlatPropBotPoleVanishRevN1 : HypWorldIIS2FifthFlatPropBotPoleVanishRevN1 K`**
unconditionally over any algebraically closed field `K` of characteristic `0`!

Consequently, `HypWorldIIS2FifthFlatPropBotPoleVanish K` now reduces unconditionally to ONLY
`HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K` (`hypWorldIIS2FifthFlatPropBotPoleVanish_of_revS2`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-- **100% Unconditional Closure of `HypWorldIIS2FifthFlatPropBotPoleVanishRevN1 K`** over any
algebraically closed field `K` of characteristic `0`! -/
theorem hypWorldIIS2FifthFlatPropBotPoleVanishRevN1 [IsAlgClosed K] [CharZero K] :
    HypWorldIIS2FifthFlatPropBotPoleVanishRevN1 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hregR ⟨n₀, hn₀, hother⟩ htopAB _hS2Z
  exact false_of_revN1_r2 hQ hα hΔ hW0R htopAB hregR hn₀ hother
    (two_le_globalMinOrderBT_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1 htopAB hregR hn₀ hother)

/-- `HypWorldIIS2FifthFlatPropBotPoleVanish K` reduces unconditionally to ONLY
`HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K`! -/
theorem hypWorldIIS2FifthFlatPropBotPoleVanish_of_revS2 [IsAlgClosed K] [CharZero K]
    (hRevS2 : HypWorldIIS2FifthFlatPropBotPoleVanishRevS2 K) :
    HypWorldIIS2FifthFlatPropBotPoleVanish K :=
  hypWorldIIS2FifthFlatPropBotPoleVanish_of_revSplit hRevS2
    hypWorldIIS2FifthFlatPropBotPoleVanishRevN1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
