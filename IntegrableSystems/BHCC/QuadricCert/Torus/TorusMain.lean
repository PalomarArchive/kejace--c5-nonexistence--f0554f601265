module

public import IntegrableSystems.BHCC.QuadricCert.Torus.AllMinusCover
public import IntegrableSystems.BHCC.QuadricCert.Torus.Chart0
public import IntegrableSystems.BHCC.QuadricCert.Torus.Chart1
public import IntegrableSystems.BHCC.QuadricCert.Torus.Chart2
public import IntegrableSystems.BHCC.QuadricCert.Torus.Chart3
public import IntegrableSystems.BHCC.QuadricCert.Torus.MobiusThird

/-!
# Complete nonzero-gradient regular-constant-root O1 quadric exclusion (`TorusMain`)

Combines:
* `AllMinusCover.allMinus_quadric_h_eq_zero` at `r = (-1, -1, -1, -1)`;
* `Chart0`..`Chart3` on the four guarded torus charts `r i + 1 ≠ 0`;
* `MobiusThird.mobius_quadric_h_eq_zero` excluding the pure Möbius direction on the nonzero torus.

Together these prove that every `Consistent5` normalized multiaffine quadric `quadPoly r h`
with `∀ i : Fin 4, r i ≠ 0` has `h = 0` (hence total degree ≤ 1).
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.Torus

/-- **Complete Nonzero-Gradient Torus Quadric Exclusion Theorem**:
every `Consistent5` normalized quadric `quadPoly r h` over a characteristic-zero field `K`
with all four Segre parameters `r i` nonzero has vanishing Hessian `h = 0`. -/
theorem torus_quadric_h_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h))) :
    ∀ k : Fin 120, h k = 0 := by
  by_cases h0 : r 0 + 1 ≠ 0
  · obtain ⟨κ, hmob⟩ := chart0_exists_mobius hr h0 hc
    exact mobius_quadric_h_eq_zero hr hc κ hmob
  · by_cases h1 : r 1 + 1 ≠ 0
    · obtain ⟨κ, hmob⟩ := chart1_exists_mobius hr h1 hc
      exact mobius_quadric_h_eq_zero hr hc κ hmob
    · by_cases h2 : r 2 + 1 ≠ 0
      · obtain ⟨κ, hmob⟩ := chart2_exists_mobius hr h2 hc
        exact mobius_quadric_h_eq_zero hr hc κ hmob
      · by_cases h3 : r 3 + 1 ≠ 0
        · obtain ⟨κ, hmob⟩ := chart3_exists_mobius hr h3 hc
          exact mobius_quadric_h_eq_zero hr hc κ hmob
        · have hr_eq : r = fun _ ↦ (-1 : K) := by
            funext i
            fin_cases i
            · exact eq_neg_of_add_eq_zero_left (not_ne_iff.mp h0)
            · exact eq_neg_of_add_eq_zero_left (not_ne_iff.mp h1)
            · exact eq_neg_of_add_eq_zero_left (not_ne_iff.mp h2)
            · exact eq_neg_of_add_eq_zero_left (not_ne_iff.mp h3)
          rw [hr_eq] at hc
          exact allMinus_quadric_h_eq_zero hc

end IntegrableSystems.BHCC.QuadricCert.Torus
