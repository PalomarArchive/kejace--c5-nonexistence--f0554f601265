module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLayer
public import Mathlib.Algebra.Polynomial.Homogenize

/-! Dense-open graph evaluations give generic normal jets and fourth-power divisibility.

The open set is the nonvanishing locus of an explicit nonzero polynomial. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core

private def graphNumerator {R : Type*} [CommRing R] (f : Polynomial R) (p q : R) : R :=
  MvPolynomial.eval ![p, q] (f.homogenize f.natDegree)

private theorem map_graphNumerator {R F : Type*} [CommRing R] [Field F]
    (e : R →+* F) (f : Polynomial R) (p q : R) (hq : e q ≠ 0) :
    e (graphNumerator f p q) =
      (f.map e).eval (e p / e q) * e q ^ f.natDegree := by
  rw [graphNumerator, MvPolynomial.map_eval, ← Polynomial.homogenize_map]
  have hv : e ∘ ![p, q] = ![e p, e q] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact Polynomial.eval_homogenize Polynomial.natDegree_map_le _ hq

variable {K : Type*} [Field K] [CharZero K] {σ : Type*}

/-- Vanishing on an explicit nonempty polynomial open set of a rational graph
 implies vanishing at its generic root over the coefficient fraction field. -/
theorem generic_graph_root_of_open_evaluations
    (p q good : MvPolynomial σ K) (hq : q ≠ 0) (hg : good ≠ 0)
    (f : Polynomial (MvPolynomial σ K))
    (heval : ∀ x : σ → K, MvPolynomial.eval x good ≠ 0 → MvPolynomial.eval x q ≠ 0 →
      f.eval₂ (MvPolynomial.eval x)
        (MvPolynomial.eval x p / MvPolynomial.eval x q) = 0) :
    (f.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))).eval
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) q) = 0 := by
  let H := graphNumerator f p q
  have hprod : good * q * H = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, map_zero]
    by_cases hgood : MvPolynomial.eval x good = 0
    · simp [hgood]
    by_cases hq' : MvPolynomial.eval x q = 0
    · simp [hq']
    have hnum := map_graphNumerator (MvPolynomial.eval x) f p q hq'
    have hf := heval x hgood hq'
    rw [Polynomial.eval_map] at hnum
    rw [hf, zero_mul] at hnum
    simp only [H, hnum, mul_zero]
  have hH : H = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hg hq)
  let e := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have hqF : e q ≠ 0 := by
    intro hz
    apply hq
    exact (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
      (hz.trans (map_zero e).symm)
  have hf := map_graphNumerator e f p q hqF
  change e H = _ at hf
  rw [hH, map_zero] at hf
  exact (mul_eq_zero.mp hf.symm).resolve_right (pow_ne_zero _ hqF)

/-- Four normal derivatives vanishing on a polynomial open subset of a reduced
 rational graph give fourth-power divisibility in the actual polynomial ring. -/
theorem graph_fourth_power_of_dense_jets
    (p q good : MvPolynomial σ K) (hq : q ≠ 0) (hg : good ≠ 0)
    (hcop : IsRelPrime p q) (f : Polynomial (MvPolynomial σ K))
    (heval : ∀ x : σ → K, MvPolynomial.eval x good ≠ 0 → MvPolynomial.eval x q ≠ 0 →
      ∀ j : ℕ, j < 4 → (Polynomial.derivative^[j] f).eval₂ (MvPolynomial.eval x)
        (MvPolynomial.eval x p / MvPolynomial.eval x q) = 0) :
    (Polynomial.C q * Polynomial.X - Polynomial.C p)^4 ∣ f := by
  apply graph_fourth_power_of_normal_jets (F := FractionRing (MvPolynomial σ K))
    p q hq hcop f
  intro j hj
  rw [Polynomial.iterate_derivative_map]
  exact generic_graph_root_of_open_evaluations p q good hq hg _
    (fun x hx hqx ↦ heval x hx hqx j hj)

#print axioms generic_graph_root_of_open_evaluations
#print axioms graph_fourth_power_of_dense_jets
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
