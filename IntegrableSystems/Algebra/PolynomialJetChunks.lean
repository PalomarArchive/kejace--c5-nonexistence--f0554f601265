module

public import IntegrableSystems.Algebra.PolynomialJetReplay

/-!
# Split finite polynomial certificates into independently checked chunks

The whole polynomial can be large even when each summand is small. Check its
parts separately, then combine their already checked values in the truncation
quotient. This changes proof scheduling, not the polynomial or its hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.PolynomialJetReplay

open CubeType.TropicalCross CubeType.JetCert

variable {σ K : Type*} [CommRing K]

theorem polyOf_append (c : ℕ → K) (a b : Family σ) :
    polyOf c (a ++ b) = polyOf c a + polyOf c b := by
  induction a with
  | nil => simp [polyOf]
  | cons x a ih => simp [polyOf, ih, add_assoc]

theorem φ_seriesOf_append (N : ℕ) (c : ℕ → K) (x : σ → TS) (a b : Family σ) :
    φ N c (seriesOf N x (a ++ b)) =
      φ N c (seriesOf N x a) + φ N c (seriesOf N x b) := by
  simp only [φ_seriesOf, polyOf_append, MvPolynomial.eval₂_add, map_add]

/-- Coefficient checks through N give equality in the truncation quotient. -/
theorem φ_eq_of_checks {N : ℕ} {a b : TS}
    (h : ∀ k : Fin (N + 1), pbeq (a.getD k []) (b.getD k []) = true) (c : ℕ → K) :
    φ N c a = φ N c b := by
  apply π_eq_iff.mpr
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  rw [Polynomial.coeff_sub, TS.coeff_eval, TS.coeff_eval,
    eq_of_pbeq (h ⟨k, hk⟩), sub_self]

/-- Equality in the quotient gives each actual coefficient equality. -/
theorem coeff_eq_of_φ_eq {N : ℕ} {a b : TS} {c : ℕ → K}
    (h : φ N c a = φ N c b) (k : ℕ) (hk : k ≤ N) :
    FPoly.eval (a.getD k []) c = FPoly.eval (b.getD k []) c := by
  have hz := Polynomial.X_pow_dvd_iff.mp (π_eq_iff.mp h) k (by omega)
  simpa only [Polynomial.coeff_sub, TS.coeff_eval, sub_eq_zero] using hz

/-- The original sparse family is the concatenation of the independent parts. -/
def chunkTerms (parts : List (Family σ × TS)) : Family σ := (parts.map Prod.fst).flatten

/-- Sum only the already supplied finite results. -/
def chunkResult (parts : List (Family σ × TS)) : TS := (parts.map Prod.snd).foldr tadd []

/-- Assemble independently checked parts without recomputing the full expression. -/
theorem φ_seriesOf_chunks (N : ℕ) (c : ℕ → K) (x : σ → TS)
    (parts : List (Family σ × TS))
    (h : ∀ p ∈ parts, φ N c (seriesOf N x p.1) = φ N c p.2) :
    φ N c (seriesOf N x (chunkTerms parts)) = φ N c (chunkResult parts) := by
  induction parts with
  | nil => rfl
  | cons p parts ih =>
    change φ N c (seriesOf N x (p.1 ++ chunkTerms parts)) =
      φ N c (tadd p.2 (chunkResult parts))
    rw [φ_seriesOf_append, φ_tadd, h p (by simp), ih]
    intro q hq
    exact h q (by simp [hq])

end IntegrableSystems.PolynomialJetReplay
