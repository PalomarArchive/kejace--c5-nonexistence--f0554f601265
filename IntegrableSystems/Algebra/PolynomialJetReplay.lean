module

public import IntegrableSystems.Classification.CubeTypeJetCertificate
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sparse finite packets for original polynomial jet certificates

Reuse the checked sparse coefficient and truncated-series arithmetic from the
cube-type classification. The evaluation below works for arbitrary variable
types and ordinary polynomial expressions, so it also handles sixteen-vertex
O1 faces without a homogenized 65,536-term representation.
-/

@[expose] public section

namespace IntegrableSystems.PolynomialJetReplay

open CubeType.TropicalCross CubeType.JetCert

variable {σ K R : Type*} [CommRing K] [CommRing R]

/-- A sparse family: each term is a list of vertices and a parameter polynomial. -/
abbrev Family (σ : Type*) := List (List σ × FPoly)

/-- The ordinary product of the listed variables, retaining multiplicities. -/
noncomputable def monomialOf : List σ → MvPolynomial σ K
  | [] => 1
  | v :: vs => MvPolynomial.X v * monomialOf vs

/-- The multivariate polynomial represented by a sparse parameter family. -/
noncomputable def polyOf (c : ℕ → K) : Family σ → MvPolynomial σ K
  | [] => 0
  | (vs, a) :: terms => MvPolynomial.C (FPoly.eval a c) * monomialOf vs + polyOf c terms

/-- Evaluate a sparse family by checked truncated-series arithmetic. -/
def seriesOf (N : ℕ) (x : σ → TS) : Family σ → TS
  | [] => []
  | (vs, a) :: terms => tadd (tmul N [a] (fprod N (vs.map x))) (seriesOf N x terms)

/-- Repeated vertices are the only possible source of degree greater than one in a term. -/
theorem degreeOf_monomialOf_le_count [Nontrivial K] [DecidableEq σ]
    (v : σ) (vs : List σ) :
    (monomialOf (K := K) vs).degreeOf v ≤ vs.count v := by
  induction vs with
  | nil => simp [monomialOf]
  | cons a vs ih =>
    calc
      (monomialOf (K := K) (a :: vs)).degreeOf v ≤
          (MvPolynomial.X a : MvPolynomial σ K).degreeOf v +
            (monomialOf (K := K) vs).degreeOf v := MvPolynomial.degreeOf_mul_le _ _ _
      _ ≤ (if v = a then 1 else 0) + vs.count v := by
        rw [MvPolynomial.degreeOf_X]
        exact add_le_add le_rfl ih
      _ = (a :: vs).count v := by
        by_cases h : v = a <;> simp [h, eq_comm, Nat.add_comm]

/-- A sparse family of squarefree terms is multiaffine for every specialization. -/
theorem degreeOf_polyOf_le_one [Nontrivial K] (c : ℕ → K) (terms : Family σ)
    (h : ∀ t ∈ terms, t.1.Nodup) (v : σ) : (polyOf c terms).degreeOf v ≤ 1 := by
  classical
  induction terms with
  | nil => simp [polyOf]
  | cons t terms ih =>
    apply (MvPolynomial.degreeOf_add_le _ _ _).trans
    apply max_le
    · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
        ((degreeOf_monomialOf_le_count v t.1).trans
          (List.nodup_iff_count_le_one.mp (h t (by simp)) v))
    · exact ih (fun u hu ↦ h u (by simp [hu]))

theorem eval₂_monomialOf (f : K →+* R) (x : σ → R) (vs : List σ) :
    MvPolynomial.eval₂ f x (monomialOf (K := K) vs) = (vs.map x).prod := by
  induction vs with
  | nil => simp [monomialOf]
  | cons v vs ih => simp [monomialOf, ih]

theorem eval₂_polyOf (f : K →+* R) (x : σ → R) (c : ℕ → K) (terms : Family σ) :
    MvPolynomial.eval₂ f x (polyOf c terms) =
      (terms.map fun t ↦ f (FPoly.eval t.2 c) * (t.1.map x).prod).sum := by
  induction terms with
  | nil => simp [polyOf]
  | cons t terms ih => simp [polyOf, eval₂_monomialOf, ih]

theorem φ_seriesOf (N : ℕ) (c : ℕ → K) (x : σ → TS) (terms : Family σ) :
    φ N c (seriesOf N x terms) =
      π N (MvPolynomial.eval₂ Polynomial.C (fun v ↦ TS.eval c (x v)) (polyOf c terms)) := by
  induction terms with
  | nil => simp [seriesOf, polyOf, φ]
  | cons t terms ih =>
    simp only [seriesOf, φ_tadd, φ_tmul, φ_const, φ_fprod, ih, polyOf,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      eval₂_monomialOf, map_add, map_mul, map_list_prod, List.map_map]
    rfl

/-- The executable coefficient list agrees with actual polynomial substitution. -/
theorem coeff_seriesOf (N k : ℕ) (hk : k ≤ N) (c : ℕ → K) (x : σ → TS)
    (terms : Family σ) :
    FPoly.eval ((seriesOf N x terms).getD k []) c =
      (MvPolynomial.eval₂ Polynomial.C (fun v ↦ TS.eval c (x v))
        (polyOf c terms)).coeff k := by
  have hd := π_eq_iff.mp (φ_seriesOf N c x terms)
  have hz := Polynomial.X_pow_dvd_iff.mp hd k (by omega)
  simpa only [Polynomial.coeff_sub, TS.coeff_eval, sub_eq_zero] using hz

/-- Ordinary polynomial substitution commutes with inclusion into formal series. -/
theorem coe_eval₂ (p : MvPolynomial σ K) (x : σ → Polynomial K) :
    ((MvPolynomial.eval₂ Polynomial.C x p : Polynomial K) : PowerSeries K) =
      MvPolynomial.eval₂ PowerSeries.C (fun v ↦ (x v : PowerSeries K)) p := by
  have h : Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C =
      (PowerSeries.C : K →+* PowerSeries K) := by
    ext a
    simp
  simpa only [h, Polynomial.coeToPowerSeries.ringHom_apply, Function.comp_def] using
    MvPolynomial.eval₂_comp_left Polynomial.coeToPowerSeries.ringHom Polynomial.C x p

/-- The same checked coefficient is the coefficient of the original formal equation. -/
theorem coeff_seriesOf_powerSeries (N k : ℕ) (hk : k ≤ N) (c : ℕ → K) (x : σ → TS)
    (terms : Family σ) :
    PowerSeries.coeff k (MvPolynomial.eval₂ PowerSeries.C
      (fun v ↦ (TS.eval c (x v) : PowerSeries K)) (polyOf c terms)) =
      FPoly.eval ((seriesOf N x terms).getD k []) c := by
  rw [← coe_eval₂, Polynomial.coeff_coe]
  exact (coeff_seriesOf N k hk c x terms).symm

/-- Check every coefficient through N by closed sparse-polynomial equality. -/
def vanishesThrough (N : ℕ) (s : TS) : Bool :=
  (List.range (N + 1)).all fun k ↦ pbeq (s.getD k []) []

theorem eval_eq_zero_of_vanishesThrough {N : ℕ} {s : TS}
    (h : vanishesThrough N s = true) (c : ℕ → K) (k : ℕ) (hk : k ≤ N) :
    FPoly.eval (s.getD k []) c = 0 := by
  have he := (List.all_eq_true.mp h) k (List.mem_range.mpr (by omega))
  rw [eq_of_pbeq he]
  exact FPoly.eval_nil c

end IntegrableSystems.PolynomialJetReplay
