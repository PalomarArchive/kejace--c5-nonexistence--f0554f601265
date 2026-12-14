module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaTripleNV

/-!
# The triple-locus statement `HypTripleNV`: exact narrower open statements (`TripleNVCrux`, lane L8s)

This module does **not** prove `HypTripleNV K`. It names the exact pieces that the analysis of lane L8s
(`docs/conjectures/o1-level-inf-l8s.md`) isolates on `T₀ = {u₁ = u₂ = u₃}`, and proves the elementary
relations between them.

* `TripleFreeSlot v`: no other vertex is collapsed onto `v` by `tripleCollapse` (the twelve slots
  `∅`, `u₀`, the six weight-2 vertices and the four weight-3 vertices).
* `TripleAllDead P`: `W_v(P)` vanishes on `T₀` for every free slot `v`. In words, `P` restricted to
  `T₀` is `h · (q(t) X_top - p(t))`, with `t` the common value of `u₁, u₂, u₃`.
* `HypTripleAliveT0 K` (**open**): no `AllDegCandidate` is all-dead on `T₀`.
* `HypTripleNV0 K`, `HypTripleNV1 K` (**open**): the two halves of `HypTripleNV K`
  (`hypTripleNV_iff`).
* `tripleAllDead_of_topA_eq_zero`: if `topASub P` vanishes on `T₀`, then `P` is all-dead on `T₀`.
  So `HypTripleAliveT0 K` contains the statement that `topASub P` does not vanish on `T₀`.
* `hypTripleAliveT0_of_hypTripleNV0`: `HypTripleNV0 K → HypTripleAliveT0 K`.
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

section TripleNVCrux

variable {K : Type*} [Field K]

/-- The slot `v` is free on `T₀`: `tripleCollapse` sends no other vertex to `v`. -/
def TripleFreeSlot (v : NonTop4) : Prop := ∀ w : NonTop4, tripleCollapse w = v ↔ w = v

/-- `P` is all-dead on `T₀`: `W_v(P)` vanishes on `T₀` for every free slot `v`. -/
def TripleAllDead (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ v : NonTop4, TripleFreeSlot v → rename tripleCollapse (wronskianSub P v) = 0

/-- **Open statement.** No `AllDegCandidate` is all-dead on `T₀`. -/
def HypTripleAliveT0 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → ¬ TripleAllDead P

/-- **Open statement.** First half of `HypTripleNV`: `W_{lagW3 0}` does not vanish on `T₀`. -/
def HypTripleNV0 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P →
    rename tripleCollapse (wronskianSub P (w3Sub 0)) ≠ 0

/-- **Open statement.** Second half of `HypTripleNV`: `W_{lagW3 1}` does not vanish on `T₀`. -/
def HypTripleNV1 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P →
    rename tripleCollapse (wronskianSub P (w3Sub 1)) ≠ 0

theorem hypTripleNV_iff : HypTripleNV K ↔ HypTripleNV0 K ∧ HypTripleNV1 K :=
  ⟨fun H ↦ ⟨fun P h ↦ (H P h).1, fun P h ↦ (H P h).2⟩, fun H P h ↦ ⟨H.1 P h, H.2 P h⟩⟩

/-- Every weight-3 slot is free on `T₀`. -/
theorem tripleFreeSlot_w3Sub (m : Fin 4) : TripleFreeSlot (w3Sub m) := by
  unfold TripleFreeSlot; revert m; decide

/-- If `W_{lagW3 m}(P)` does not vanish on `T₀` for some `m`, then `P` is not all-dead on `T₀`. -/
theorem not_tripleAllDead_of_w3 {P : MvPolynomial (Vertex 4) K} {m : Fin 4}
    (hm : rename tripleCollapse (wronskianSub P (w3Sub m)) ≠ 0) : ¬ TripleAllDead P :=
  fun hd ↦ hm (hd _ (tripleFreeSlot_w3Sub m))

theorem not_tripleAllDead_of_tripleNV {P : MvPolynomial (Vertex 4) K} (hT : TripleNV P) :
    ¬ TripleAllDead P :=
  not_tripleAllDead_of_w3 hT.1

theorem hypTripleAliveT0_of_hypTripleNV0 (H : HypTripleNV0 K) : HypTripleAliveT0 K :=
  fun P h ↦ not_tripleAllDead_of_w3 (H P h)

/-- If `topASub P` vanishes on `T₀`, then `P` is all-dead on `T₀`. -/
theorem tripleAllDead_of_topA_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA0 : rename tripleCollapse (topASub P) = 0) : TripleAllDead P :=
  fun _ hv ↦ rename_wronskianSub_eq_zero_of_topA hMA hv hA0

/-- `HypTripleAliveT0 K` implies that `topASub P` does not vanish on `T₀` for every `AllDegCandidate`. -/
theorem rename_tripleCollapse_topASub_ne_zero_of_hypTripleAliveT0 [Infinite K]
    (H : HypTripleAliveT0 K) {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename tripleCollapse (topASub P) ≠ 0 :=
  fun hA0 ↦ H P h (tripleAllDead_of_topA_eq_zero h.multiAffine hA0)

end TripleNVCrux

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
