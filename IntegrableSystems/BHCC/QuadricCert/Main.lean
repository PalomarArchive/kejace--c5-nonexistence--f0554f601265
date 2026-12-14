module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.QuadricCert.Torus.TorusMain
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.ZeroChartsMain
public import IntegrableSystems.BHCC.QuadricCert.ZeroExceptions.ZeroExceptionsMain
public import IntegrableSystems.BHCC.QuadricCert.TwoStep.TwoStepMain

/-!
# Complete pure-kernel certificate assembly for the quadratic O1 classification (`RQ` and `TWO`)

Exports both certificate-backed interfaces declared in `IntegrableSystems.BHCC.Quadric.QuadricDefs`:
* `quadricRegConstRootHyp_proved`: `QuadricRegConstRootHyp K` (`RQ`), combining:
  - `Torus.torus_quadric_h_eq_zero` (all-nonzero gradient: 4 torus Hessian charts + all-minus
    Hessian coverage via `AllMinusQuadrics` + Möbius third-jet via `SymmetricQuad`),
  - `ZeroCharts.all_zero_corner_false` (all-zero Segre corner, orders 2–4),
  - `ZeroCharts.proper_zero_chart_false` (all 26 closed proper-zero guarded charts + 14 bottom
    third-jet obstructions),
  - `ZeroExceptions.exceptional_lines_false` (both uniform exceptional lines `(0,-1,t,-1)` and
    `(-1,t,-1,0)` for `t ≠ 0, ±1` and both `t = 1` fixed points),
  - `ZeroExceptions.zero_minus_corners_false` (all 14 nonempty proper `{0,-1}` corners).
* `quadricTwoStepHyp_proved`: `QuadricTwoStepHyp K` (`TWO`), re-exported from
  `TwoStep.quadricTwoStepHyp_proved` (ordinary §§2–3 first-jet normal form + 6 exact second-jet
  realization certificates via `exists_jet_tower_at` and 4-point Vandermonde).

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms `[propext, Classical.choice,
Quot.sound]` only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert

open IntegrableSystems.BHCC.Quadric

/-- Strong form of `RQ` (requires only `[Field K] [CharZero K]`, without `[IsAlgClosed K]`):
every irreducible, full-support, consistent multiaffine quadric with a regular constant root is
affine (`totalDegree ≤ 1`). -/
theorem quadric_reg_const_root {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Cube.Vertex 4) K)
    (hP : QuadricCandidate P) (hroot : HasRegularConstantRoot P) :
    IsAffine P := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨t, ht0, htreg⟩ := hroot
  obtain ⟨r, h, hc, _, haff, hirr, hsupp, _⟩ :=
    exists_normalized_quadric hP.multiAffine hP.degLeTwo hP.consistent ht0 htreg
  have hirrQ : Irreducible (quadPoly r h) := hirr hP.irreducible
  have hsuppQ : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars := hsupp hP.fullSupport
  by_cases hhasZero : ∃ i : Fin 4, r i = 0
  · exfalso
    by_cases hhasNonZero : ∃ i : Fin 4, r i ≠ 0
    · by_cases hhasNonMinus : ∃ i : Fin 4, r i ≠ 0 ∧ r i ≠ -1
      · by_cases hL : r 0 = 0 ∧ r 1 = -1 ∧ r 3 = -1
        · have hr2 : r 2 ≠ 0 ∧ r 2 ≠ -1 := by
            obtain ⟨i, hi0, him⟩ := hhasNonMinus
            fin_cases i
            · exact absurd hL.1 hi0
            · exact absurd hL.2.1 him
            · exact ⟨hi0, him⟩
            · exact absurd hL.2.2 him
          exact ZeroExceptions.exceptional_lines_false
            (Or.inl ⟨hL.1, hL.2.1, hL.2.2, hr2.1, hr2.2⟩) hc hirrQ hsuppQ
        · by_cases hR : r 0 = -1 ∧ r 2 = -1 ∧ r 3 = 0
          · have hr1 : r 1 ≠ 0 ∧ r 1 ≠ -1 := by
              obtain ⟨i, hi0, him⟩ := hhasNonMinus
              fin_cases i
              · exact absurd hR.1 him
              · exact ⟨hi0, him⟩
              · exact absurd hR.2.1 him
              · exact absurd hR.2.2 hi0
            exact ZeroExceptions.exceptional_lines_false
              (Or.inr ⟨hR.1, hR.2.1, hR.2.2, hr1.1, hr1.2⟩) hc hirrQ hsuppQ
          · exact ZeroCharts.proper_zero_chart_false hhasZero hL hR hhasNonMinus hc hirrQ hsuppQ
      · push Not at hhasNonMinus
        have hcorner : ∀ i : Fin 4, r i = 0 ∨ r i = -1 := fun i ↦ by
          by_cases h0 : r i = 0
          · exact Or.inl h0
          · exact Or.inr (hhasNonMinus i h0)
        exact ZeroExceptions.zero_minus_corners_false hhasZero hhasNonZero hcorner hc hirrQ hsuppQ
    · push Not at hhasNonZero
      have hr0 : r = fun _ ↦ 0 := funext hhasNonZero
      subst hr0
      exact ZeroCharts.all_zero_corner_false hc hirrQ hsuppQ
  · push Not at hhasZero
    exact haff (Torus.torus_quadric_h_eq_zero hhasZero hc)

/-- **Certificate-backed interface `RQ` (`QuadricRegConstRootHyp K`)**, fully kernel-checked. -/
theorem quadricRegConstRootHyp_proved (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    QuadricRegConstRootHyp K :=
  fun P hP hroot ↦ quadric_reg_const_root P hP hroot

/-- **Certificate-backed interface `TWO` (`QuadricTwoStepHyp K`)**, fully kernel-checked. -/
theorem quadricTwoStepHyp_proved (K : Type*) [Field K] [CharZero K] :
    QuadricTwoStepHyp K :=
  TwoStep.quadricTwoStepHyp_proved K

end IntegrableSystems.BHCC.QuadricCert
