module

public import IntegrableSystems.Algebra.PolynomialJetChunks
public import IntegrableSystems.BHCC.SparseJetCertificate

/-! Assemble finite six-face certificates from independent quotient identities. -/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

variable {K : Type*} [Field K] [Infinite K]

/-- The six-face bridge accepts independently assembled quotient identities.
No computation of the whole sparse polynomial is required in a single check. -/
theorem sparse_face_jet_eq_zero_const_quotient {terms : Family (Vertex 4)} {c : ℕ → K}
    (hP : ∀ v, (polyOf c terms).degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn (polyOf c terms)))
    (hroot : polyFn (polyOf c terms) (fun _ ↦ 0) = 0)
    (hreg : slope4 (polyFn (polyOf c terms)) (fun _ ↦ 0) ≠ 0)
    (N : ℕ) (hN : 0 < N) (packet : Vertex 5 → TS)
    (hz : ∀ v, pbeq ((packet v).getD 0 []) [] = true)
    (hl : ∀ i : Fin 5, φ N c
      (seriesOf N (fun v ↦ packet (Fin.insertNth i false v)) terms) = 0)
    (hu : φ N c (seriesOf N (fun v ↦ packet (Fin.insertNth 0 true v)) terms) = 0)
    (i : Fin 5) (b : Bool) :
    FPoly.eval ((seriesOf N (fun v ↦ packet (Fin.insertNth i b v)) terms).getD N []) c = 0 := by
  have hzcoeff {s : TS} (h : φ N c s = 0) (k : ℕ) (hk : k ≤ N) :
      FPoly.eval (s.getD k []) c = 0 := by
    have he : φ N c s = φ N c [] := by simpa [φ] using h
    simpa using coeff_eq_of_φ_eq he k hk
  have hf := face_coeff_eq_zero_of_six hP hc hroot hreg N hN
    (fun v ↦ (TS.eval c (packet v) : PowerSeries K))
    (fun v ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, TS.coeff_eval,
        eq_of_pbeq (hz v)]
      exact FPoly.eval_nil c)
    (fun j k hk ↦ by
      rw [coeff_seriesOf_powerSeries N k hk]
      exact hzcoeff (hl j) k hk)
    (fun k hk ↦ by
      rw [coeff_seriesOf_powerSeries N k hk]
      exact hzcoeff hu k hk) i b
  rwa [coeff_seriesOf_powerSeries N N le_rfl] at hf

end IntegrableSystems.BHCC
