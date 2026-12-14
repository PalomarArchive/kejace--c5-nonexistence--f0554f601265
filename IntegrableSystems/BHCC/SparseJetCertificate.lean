module

public import IntegrableSystems.Algebra.PolynomialJetReplay
public import IntegrableSystems.BHCC.PolynomialJetCertificate

/-!
# Sparse six-face packets give necessary O1 polynomial obstructions

The arithmetic checks are closed Boolean computations. Their semantic theorem
retains original consistency, multiaffinity and the actual background pivots.
It applies to nonconstant backgrounds as well as regular constant roots.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

variable {K : Type*} [Field K] [Infinite K]

/-- Kernel checking of six finite sparse residuals suffices to force any other jet. -/
theorem sparse_face_jet_eq_zero {terms : Family (Vertex 4)} {c : ℕ → K}
    (hP : ∀ v, (polyOf c terms).degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn (polyOf c terms))) (N : ℕ) (hN : 0 < N)
    (packet : Vertex 5 → TS)
    (hr : ForwardRegular4 (polyFn (polyOf c terms))
      (fun v : InitialVertex 4 ↦ PowerSeries.constantCoeff
        (TS.eval c (packet v.val) : PowerSeries K)))
    (hl : ∀ i : Fin 5, vanishesThrough N
      (seriesOf N (fun v ↦ packet (Fin.insertNth i false v)) terms) = true)
    (hu : vanishesThrough N
      (seriesOf N (fun v ↦ packet (Fin.insertNth 0 true v)) terms) = true)
    (i : Fin 5) (b : Bool) :
    FPoly.eval ((seriesOf N (fun v ↦ packet (Fin.insertNth i b v)) terms).getD N []) c = 0 := by
  have hf := face_coeff_eq_zero_of_six_at hP hc N hN
    (fun v ↦ (TS.eval c (packet v) : PowerSeries K)) hr
    (fun j k hk ↦ by
      rw [coeff_seriesOf_powerSeries N k hk]
      exact eval_eq_zero_of_vanishesThrough (hl j) c k hk)
    (fun k hk ↦ by
      rw [coeff_seriesOf_powerSeries N k hk]
      exact eval_eq_zero_of_vanishesThrough hu c k hk) i b
  rwa [coeff_seriesOf_powerSeries N N le_rfl] at hf

/-- A normalized zero-background packet only needs the ordinary top-slope guard. -/
theorem sparse_face_jet_eq_zero_const {terms : Family (Vertex 4)} {c : ℕ → K}
    (hP : ∀ v, (polyOf c terms).degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn (polyOf c terms)))
    (hroot : polyFn (polyOf c terms) (fun _ ↦ 0) = 0)
    (hreg : slope4 (polyFn (polyOf c terms)) (fun _ ↦ 0) ≠ 0)
    (N : ℕ) (hN : 0 < N) (packet : Vertex 5 → TS)
    (hz : ∀ v, pbeq ((packet v).getD 0 []) [] = true)
    (hl : ∀ i : Fin 5, vanishesThrough N
      (seriesOf N (fun v ↦ packet (Fin.insertNth i false v)) terms) = true)
    (hu : vanishesThrough N
      (seriesOf N (fun v ↦ packet (Fin.insertNth 0 true v)) terms) = true)
    (i : Fin 5) (b : Bool) :
    FPoly.eval ((seriesOf N (fun v ↦ packet (Fin.insertNth i b v)) terms).getD N []) c = 0 := by
  apply sparse_face_jet_eq_zero hP hc N hN packet ?_ hl hu i b
  have ht (v : Vertex 5) : PowerSeries.constantCoeff
      (TS.eval c (packet v) : PowerSeries K) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, TS.coeff_eval,
      eq_of_pbeq (hz v)]
    exact FPoly.eval_nil c
  simp only [ht]
  exact ConstantLayer.forwardRegular4_const (multiAffine4_polyFn hP) hroot hreg

end IntegrableSystems.BHCC
