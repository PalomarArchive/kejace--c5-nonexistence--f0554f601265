module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafWallZero

/-!
# Slot facts on `T₀` and `H₂₃` for every `AllDegCandidate` (`LeafPairFacts`)

Consequences of `tripleAlive_y0` (`y₀` alive on `T₀ = {u₁ = u₂ = u₃}`, `LeafWallZero`) and the lane-L8v
engines of `RegimeI1CruxY0`, now unconditional:

* `pairAlive_y0`: `y₀` is alive on `H₂₃ = {u₂ = u₃}` (inheritance, `pairAlive_of_tripleAlive`);
* `pairAlive_y1`: `y₁` is alive on `H₂₃` (`pairAlive_y1_of_pairAlive_y0`);
* `not_tripleDead_u0_y1_w23`: `u₀`, `y₁`, `w₂₃` are not all dead on `T₀` (`false_of_tripleAlive_y0`).

These are inputs for Leaf `(β)` (see `docs/conjectures/o1-level-inf-leaf.md`).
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

section LeafPairFacts

variable {K : Type*} [Field K]

/-- `y₀` is alive on `H₂₃ = {u₂ = u₃}` for every `AllDegCandidate`. -/
theorem pairAlive_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    PairAlive P (w3Sub 0) :=
  pairAlive_of_tripleAlive (tripleAlive_y0 h)

/-- `y₁` is alive on `H₂₃ = {u₂ = u₃}` for every `AllDegCandidate`. -/
theorem pairAlive_y1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    PairAlive P (w3Sub 1) :=
  pairAlive_y1_of_pairAlive_y0 h (pairAlive_y0 h)

/-- `u₀`, `y₁` and `w₂₃` are not all dead on `T₀`. -/
theorem not_tripleDead_u0_y1_w23 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hu0 : TripleDead P (w1Sub 0)) (hy1 : TripleDead P (w3Sub 1))
    (hw23 : TripleDead P (w2Sub 2 3 (by decide))) : False :=
  false_of_tripleAlive_y0 h (tripleAlive_y0 h) hu0 hy1 hw23

end LeafPairFacts

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
