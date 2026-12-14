module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.NotSolveIndep
public import IntegrableSystems.BHCC.GlobalO1LevelProp.IndetBlowup
public import IntegrableSystems.BHCC.GlobalO1LevelProp.Stratum2Branch2
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# Order-Reversal Symmetry, `SmoothRat` Calculus, 3-Face Triangular Blowup & `hC4` Exclusion (`TriangularBlowup.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!

1. **Section 1 (`revPoly`):** Order-reversal symmetry `rev4 i := 3 - i` (lifting to `rev5 k := 4 - k`
   on `Fin 5`!) which **exact-commutes with `Fin.insertNth`**, preserving `AllDegCandidate`, `Consistent5`,
   `layerPoly = 0`, `topA`, `topB`, and `diagTaylor1Vec`! Halves `m₀ ∈ Fin 4` (and `q ∈ Fin 4`) to `{0, 1}`!
2. **Section 2 (`SmoothRat`):** Compositional calculus of rational curves `num / den` in `Polynomial K`
   with `den.eval 0 ≠ 0`, supporting exact `MvPolynomial` substitution (`evalPoly`), `X^k` cancellation,
   and `val0` evaluation!
3. **Section 3 (`not_exactTopProp_order1` & `not_topProp_order1`):**
   Complete pure-kernel exclusion of ALL order-1 exact-top-proportional strata (`topB = -c(x₀,x₁,x₂) * topA`
   with `diagTaylor1Vec(topA) ≢ 0`, for BOTH constant and non-constant `c(x₀,x₁,x₂)`!) across all
   degrees `d ≤ 16`.
4. **Section 4 (`not_hC4_of_allDegCandidate`):**
   Complete pure-kernel exclusion of ALL `hC4` strata (`topA = G * (α + β y_q)`, `topB = G * (γ + δ y_q)`,
   `αδ - βγ ≠ 0`, `diagTaylor1Vec(topA) ≢ 0`) for ALL `q ∈ Fin 4` via `revPoly` + `q = 0` (0-face `ε = 0`)
   and `q = 1` (1-face / 2-face blowup)!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section RevSymmetry

/-! ## Section 1: Exact Order-Reversal Symmetry `revPoly` (Preserves `Consistent5`!) -/

variable {K : Type*} [fieldK : Field K]

def rev4 (i : Fin 4) : Fin 4 := ⟨3 - i.1, by omega⟩
def rev5 (k : Fin 5) : Fin 5 := ⟨4 - k.1, by omega⟩

lemma rev4_rev4 (i : Fin 4) : rev4 (rev4 i) = i := by revert i; decide
lemma rev5_rev5 (k : Fin 5) : rev5 (rev5 k) = k := by revert k; decide
lemma rev4_injective : Function.Injective rev4 := Function.LeftInverse.injective rev4_rev4
lemma rev5_injective : Function.Injective rev5 := Function.LeftInverse.injective rev5_rev5

def revVertex4 (v : Vertex 4) : Vertex 4 := fun i ↦ v (rev4 i)
def revVertex5 (v : Vertex 5) : Vertex 5 := fun k ↦ v (rev5 k)

lemma revVertex4_revVertex4 (v : Vertex 4) : revVertex4 (revVertex4 v) = v := by
  funext i; simp [revVertex4, rev4_rev4]

lemma revVertex5_revVertex5 (v : Vertex 5) : revVertex5 (revVertex5 v) = v := by
  funext k; simp [revVertex5, rev5_rev5]

def revVertex4Equiv : Vertex 4 ≃ Vertex 4 where
  toFun := revVertex4
  invFun := revVertex4
  left_inv := revVertex4_revVertex4
  right_inv := revVertex4_revVertex4

lemma weight_revVertex4 (v : Vertex 4) : Cube.weight (revVertex4 v) = Cube.weight v := by
  revert v; decide

lemma weight_revVertex5 (v : Vertex 5) : Cube.weight (revVertex5 v) = Cube.weight v := by
  revert v; decide

/-- **The Golden Commutation Identity**: `rev5` commutes EXACTLY with `Fin.insertNth`! -/
lemma revVertex5_insertNth (k : Fin 5) (b : Bool) (v : Vertex 4) :
    revVertex5 (Fin.insertNth k b v) = Fin.insertNth (rev5 k) b (revVertex4 v) := by
  revert k b v; decide

lemma revVertex4_top4V : revVertex4 top4V = top4V := by decide
lemma revVertex4_lagW3 (m : Fin 4) : revVertex4 (lagW3 m) = lagW3 (rev4 m) := by revert m; decide
lemma revVertex4_lagW1 (m : Fin 4) : revVertex4 (lagW1 m) = lagW1 (rev4 m) := by revert m; decide

/-- Reverse the 4 coordinate axes of a 4-cube polynomial `P`. -/
noncomputable def revPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  MvPolynomial.rename revVertex4 P

lemma revPoly_revPoly (P : MvPolynomial (Vertex 4) K) : revPoly (revPoly P) = P := by
  unfold revPoly; rw [MvPolynomial.rename_rename]
  have h : revVertex4 ∘ revVertex4 = id := funext revVertex4_revVertex4
  rw [h, MvPolynomial.rename_id]; rfl

lemma eval_revPoly (P : MvPolynomial (Vertex 4) K) (a : Vertex 4 → K) :
    eval a (revPoly P) = eval (a ∘ revVertex4) P :=
  eval_rename _ _ _

lemma pderiv_revPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    pderiv (revVertex4 v) (revPoly P) = revPoly (pderiv v P) := by
  unfold revPoly
  exact MvPolynomial.pderiv_rename (f := revVertex4) revVertex4Equiv.injective v P

lemma isMultiAffine_revPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    IsMultiAffine (revPoly P) := by
  intro v
  have hv : v = revVertex4 (revVertex4 v) := (revVertex4_revVertex4 v).symm
  rw [hv]; unfold revPoly
  rw [MvPolynomial.degreeOf_rename_of_injective (f := revVertex4) revVertex4Equiv.injective]
  exact hMA (revVertex4 v)

lemma irreducible_revPoly {P : MvPolynomial (Vertex 4) K} (hIrr : Irreducible P) :
    Irreducible (revPoly P) := by
  let e : MvPolynomial (Vertex 4) K ≃+* MvPolynomial (Vertex 4) K :=
    (MvPolynomial.renameEquiv K revVertex4Equiv).toRingEquiv
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hIrr

lemma fullSupport_revPoly {P : MvPolynomial (Vertex 4) K} (hFS : FullSupport P) :
    FullSupport (revPoly P) := by
  intro v
  have h1 : revVertex4 v ∈ P.vars := hFS (revVertex4 v)
  rw [mem_vars_iff_degreeOf_ne_zero] at h1 ⊢
  have hv : v = revVertex4 (revVertex4 v) := (revVertex4_revVertex4 v).symm
  rw [hv]; unfold revPoly
  rwa [MvPolynomial.degreeOf_rename_of_injective (f := revVertex4) revVertex4Equiv.injective]

def revInit5 (w : Cube.InitialVertex 4) : Cube.InitialVertex 4 :=
  ⟨revVertex5 w.1, by rw [weight_revVertex5]; exact w.2⟩

lemma revInit5_revInit5 (w : Cube.InitialVertex 4) : revInit5 (revInit5 w) = w :=
  Subtype.ext (revVertex5_revVertex5 w.1)

lemma consistent5_revPoly {P : MvPolynomial (Vertex 4) K}
    (hc : Consistent5 (polyFn P)) :
    Consistent5 (polyFn (revPoly P)) := by
  obtain ⟨H, ⟨a₀, ha₀⟩, hcon⟩ := hc
  refine ⟨MvPolynomial.rename revInit5 H, ⟨a₀ ∘ revInit5, ?_⟩, fun _ a ha ↦ ?_⟩
  · rw [eval_rename]
    have hcomp : (a₀ ∘ revInit5) ∘ revInit5 = a₀ := funext fun w ↦ by simp [revInit5_revInit5]
    rwa [hcomp]
  · dsimp only at ha; rw [eval_rename] at ha
    obtain ⟨F, ⟨hF_ext, hF_faces⟩, hF_uniq⟩ := hcon (fun _ ↦ ()) (a ∘ revInit5) ha
    refine ⟨fun w ↦ F (revVertex5 w), ⟨?_, ?_⟩, ?_⟩
    · intro w
      have h1 := hF_ext (revInit5 w)
      simp only [revInit5, Function.comp_apply, revVertex5_revVertex5] at h1
      exact h1
    · intro k side
      have hface := hF_faces (rev5 k) side
      change eval (fun v ↦ F (revVertex5 (Fin.insertNth k side v))) (revPoly P) = 0
      rw [eval_revPoly]
      have harg : (fun v ↦ F (revVertex5 (Fin.insertNth k side v))) ∘ revVertex4 =
          fun v ↦ F (Fin.insertNth (rev5 k) side v) := by
        funext v; simp only [Function.comp_apply, revVertex5_insertNth, revVertex4_revVertex4]
      rw [harg]; exact hface
    · intro G ⟨hG_ext, hG_faces⟩
      have hG' : (fun w ↦ G (revVertex5 w)) = F := hF_uniq (fun w ↦ G (revVertex5 w)) ⟨?_, ?_⟩
      · funext w; have := congrFun hG' (revVertex5 w); simpa [revVertex5_revVertex5] using this
      · intro w; exact hG_ext (revInit5 w)
      · intro k side
        have hface := hG_faces (rev5 k) side
        change eval (fun v ↦ G (Fin.insertNth (rev5 k) side v)) (revPoly P) = 0 at hface
        rw [eval_revPoly] at hface
        have harg : (fun v ↦ G (Fin.insertNth (rev5 k) side v)) ∘ revVertex4 =
            fun v ↦ G (revVertex5 (Fin.insertNth k side v)) := by
          funext v; simp only [Function.comp_apply, revVertex5_insertNth]
        rwa [harg] at hface

lemma allDegCandidate_revPoly {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    AllDegCandidate (revPoly P) where
  multiAffine := isMultiAffine_revPoly h.multiAffine
  irreducible := irreducible_revPoly h.irreducible
  fullSupport := fullSupport_revPoly h.fullSupport
  consistent := consistent5_revPoly h.consistent

omit [Field K] in
lemma topProfile_comp_revVertex4 (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) :
    topProfile x₀ x₁ x₂ y z ∘ revVertex4 = topProfile x₀ x₁ x₂ (y ∘ rev4) z := by
  funext v; simp only [Function.comp_apply, topProfile, weight_revVertex4]
  split_ifs with h0 h1 h2 h3
  · rfl
  · rfl
  · rfl
  · have hidx : lagW3Idx (revVertex4 v) = rev4 (lagW3Idx v) := by revert v h3; decide
    rw [hidx]
  · rfl

lemma eval_topA_revPoly {P : MvPolynomial (Vertex 4) K} (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval y (topA (revPoly P) x₀ x₁ x₂) = eval (y ∘ rev4) (topA P x₀ x₁ x₂) := by
  rw [eval_topA, eval_topA]
  have h1 : pderiv top4V (revPoly P) = revPoly (pderiv top4V P) := by
    have := pderiv_revPoly P top4V; rwa [revVertex4_top4V] at this
  rw [h1, eval_revPoly, topProfile_comp_revVertex4]

lemma eval_topB_revPoly {P : MvPolynomial (Vertex 4) K} (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval y (topB (revPoly P) x₀ x₁ x₂) = eval (y ∘ rev4) (topB P x₀ x₁ x₂) := by
  rw [eval_topB, eval_topB, eval_revPoly, topProfile_comp_revVertex4]

lemma layerPoly_revPoly {P : MvPolynomial (Vertex 4) K} (hL : layerPoly P = 0) :
    layerPoly (revPoly P) = 0 := by
  have h1 : layerPoly (revPoly P) = layerPoly P := by
    simp only [layerPoly, revPoly, MvPolynomial.rename_rename]
    congr 2; funext v; ext; simp [weightFin5, weight_revVertex4]
  rw [h1, hL]

lemma diagTaylor1Vec_topA_revPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ c : K) (m : Fin 4) :
    diagTaylor1Vec c (topA (revPoly P) x₀ x₁ x₂) m =
      diagTaylor1Vec c (topA P x₀ x₁ x₂) (rev4 m) := by
  unfold diagTaylor1Vec
  have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA (isMultiAffine_revPoly hMA) x₀ x₁ x₂ m) (fun _ ↦ c) 1
  have g1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ (rev4 m)) (fun _ ↦ c) 1
  have hup (t : K) : Function.update (fun _ : Fin 4 ↦ c) m t ∘ rev4 =
      Function.update (fun _ : Fin 4 ↦ c) (rev4 m) t := by
    funext i; by_cases hi : i = rev4 m
    · subst hi; simp [rev4_rev4]
    · have hne : rev4 i ≠ m := fun h0 ↦ hi (by rw [← rev4_rev4 i, h0])
      simp [hi, hne]
  have heq0 : eval (Function.update (fun _ : Fin 4 ↦ c) m 0) (topA (revPoly P) x₀ x₁ x₂) =
      eval (Function.update (fun _ : Fin 4 ↦ c) (rev4 m) 0) (topA P x₀ x₁ x₂) := by
    rw [eval_topA_revPoly, hup 0]
  rw [eval_topA_revPoly, hup 1, heq0] at h1
  linear_combination g1 - h1

end RevSymmetry

section SmoothRatCalculus

/-! ## Section 2: Compositional `SmoothRat K` Calculus (Rational Curves Regular at `ε = 0`) -/

variable {K : Type*} [fieldK : Field K]

/-- A rational curve `num / den` in `K(ε)` that is regular at `ε = 0` (`den.eval 0 ≠ 0`). -/
structure SmoothRat (K : Type*) [Field K] where
  num : Polynomial K
  den : Polynomial K
  hden0 : den.eval 0 ≠ 0

namespace SmoothRat

def val0 (r : SmoothRat K) : K := r.num.eval 0 / r.den.eval 0

def evalAt (r : SmoothRat K) (ε : K) : K := r.num.eval ε / r.den.eval ε

noncomputable def const (c : K) : SmoothRat K := ⟨Polynomial.C c, 1, by simp⟩

noncomputable def lin (a b : K) : SmoothRat K := ⟨Polynomial.C a + Polynomial.C b * Polynomial.X, 1, by simp⟩

lemma val0_const (c : K) : (const c).val0 = c := by simp [const, val0]
lemma val0_lin (a b : K) : (lin a b).val0 = a := by simp [lin, val0]
lemma evalAt_const (c ε : K) : (const c).evalAt ε = c := by simp [const, evalAt]
lemma evalAt_lin (a b ε : K) : (lin a b).evalAt ε = a + b * ε := by simp [lin, evalAt]

noncomputable def neg (r : SmoothRat K) : SmoothRat K := ⟨-r.num, r.den, r.hden0⟩

noncomputable def add (r s : SmoothRat K) : SmoothRat K :=
  ⟨r.num * s.den + s.num * r.den, r.den * s.den, by
    rw [Polynomial.eval_mul]; exact mul_ne_zero r.hden0 s.hden0⟩

noncomputable def mul (r s : SmoothRat K) : SmoothRat K :=
  ⟨r.num * s.num, r.den * s.den, by
    rw [Polynomial.eval_mul]; exact mul_ne_zero r.hden0 s.hden0⟩

noncomputable def div (r s : SmoothRat K) (hs0 : s.num.eval 0 ≠ 0) : SmoothRat K :=
  ⟨r.num * s.den, r.den * s.num, by
    rw [Polynomial.eval_mul]; exact mul_ne_zero r.hden0 hs0⟩

lemma evalAt_div (r s : SmoothRat K) (hs0 : s.num.eval 0 ≠ 0) (ε : K)
    (hr : r.den.eval ε ≠ 0) (hs : s.den.eval ε ≠ 0) (hsn : s.num.eval ε ≠ 0) :
    (div r s hs0).evalAt ε = r.evalAt ε / s.evalAt ε := by
  unfold div evalAt
  simp only [Polynomial.eval_mul]
  field_simp [hr, hs, hsn]

/-- Evaluate a `MvPolynomial σ K` on a `SmoothRat` assignment `f : σ → SmoothRat K` into a `SmoothRat K`,
using the common denominator `D := ∏ v : σ, (f v).den`! -/
noncomputable def evalMv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → SmoothRat K) (Q : MvPolynomial σ K) : SmoothRat K :=
  let D : Polynomial K := ∏ v : σ, (f v).den
  let numF (v : σ) : Polynomial K := (f v).num * ∏ u ∈ Finset.univ.erase v, (f u).den
  let pNum : Polynomial K :=
    ∑ m ∈ Q.support,
      Polynomial.C (Q.coeff m) * D ^ (Q.totalDegree - ∑ v ∈ m.support, m v) *
      ∏ v ∈ m.support, (numF v) ^ (m v)
  ⟨pNum, D ^ Q.totalDegree, by
    rw [Polynomial.eval_pow, Polynomial.eval_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (f v).hden0)⟩

lemma evalMv_evalAt {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → SmoothRat K) (Q : MvPolynomial σ K) (ε : K)
    (hden : ∀ v : σ, (f v).den.eval ε ≠ 0) :
    (evalMv f Q).evalAt ε = eval (fun v ↦ (f v).evalAt ε) Q := by
  unfold evalMv evalAt
  set D : Polynomial K := ∏ v : σ, (f v).den
  have hD_ev : D.eval ε ≠ 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hden v
  have hnumF (v : σ) :
      ((f v).num * ∏ u ∈ Finset.univ.erase v, (f u).den).eval ε / D.eval ε = (f v).evalAt ε := by
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, D]
    rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ (f u).den.eval ε) (Finset.mem_univ v)]
    have hprod : (∏ u ∈ Finset.univ.erase v, (f u).den.eval ε) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ hden u
    unfold evalAt; field_simp [hden v, hprod]
  rw [Polynomial.eval_finsetSum, Polynomial.eval_pow, MvPolynomial.eval_eq']
  rw [div_eq_iff (pow_ne_zero _ hD_ev), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_prod]
  have hle : (∑ v ∈ m.support, m v) ≤ Q.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  have hfin : (∏ i : σ, ((f i).num.eval ε / (f i).den.eval ε) ^ m i) =
      ∏ v ∈ m.support, ((((f v).num * ∏ u ∈ Finset.univ.erase v, (f u).den).eval ε) / D.eval ε) ^ m v := by
    rw [← Finset.prod_subset (Finset.subset_univ m.support) (fun v _ hnv ↦ by
      simp [Finsupp.notMem_support_iff.mp hnv])]
    refine Finset.prod_congr rfl fun v _ ↦ by rw [hnumF v]; rfl
  rw [hfin]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    Polynomial.eval_mul, Polynomial.eval_prod]
  have hpow : (D.eval ε) ^ Q.totalDegree =
      (D.eval ε) ^ (Q.totalDegree - ∑ v ∈ m.support, m v) * (D.eval ε) ^ (∑ v ∈ m.support, m v) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hdp : (D.eval ε) ^ (∑ v ∈ m.support, m v) ≠ 0 := pow_ne_zero _ hD_ev
  rw [hpow]; dsimp only [D]; rw [Polynomial.eval_prod] at hdp ⊢
  field_simp [hdp]

lemma evalMv_val0 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → SmoothRat K) (Q : MvPolynomial σ K) :
    (evalMv f Q).val0 = eval (fun v ↦ (f v).val0) Q :=
  evalMv_evalAt f Q 0 (fun v ↦ (f v).hden0)

/-- Cancel a single factor of `X` from `p : Polynomial K` when `p.eval 0 = 0`, returning `q` with `p = q * X`! -/
noncomputable def divX (p : Polynomial K) : Polynomial K := p.divX

lemma divX_mul_X_of_eval_zero {p : Polynomial K} (h0 : p.eval 0 = 0) :
    p.divX * Polynomial.X = p := by
  have h := Polynomial.divX_mul_X_add p
  rw [Polynomial.coeff_zero_eq_eval_zero, h0, map_zero, add_zero] at h
  exact h

/-- Solve `-B / A` where BOTH `A` and `B` vanish at `ε = 0`, cancelling the common `X` factor!
Requires `(A.num.divX).eval 0 ≠ 0`! -/
noncomputable def solveOrder1 (A B : SmoothRat K)
    (_hA0 : A.num.eval 0 = 0) (_hB0 : B.num.eval 0 = 0)
    (hA1 : A.num.divX.eval 0 ≠ 0) : SmoothRat K :=
  ⟨-B.num.divX * A.den, A.num.divX * B.den, by
    rw [Polynomial.eval_mul]; exact mul_ne_zero hA1 B.hden0⟩

lemma solveOrder1_evalAt (A B : SmoothRat K)
    (hA0 : A.num.eval 0 = 0) (hB0 : B.num.eval 0 = 0)
    (hA1 : A.num.divX.eval 0 ≠ 0) (ε : K) (hε : ε ≠ 0)
    (hAd : A.den.eval ε ≠ 0) (hBd : B.den.eval ε ≠ 0) (hAn : A.num.eval ε ≠ 0) :
    (solveOrder1 A B hA0 hB0 hA1).evalAt ε = -B.evalAt ε / A.evalAt ε := by
  unfold solveOrder1 evalAt
  have hAx := congrArg (Polynomial.eval ε) (divX_mul_X_of_eval_zero hA0)
  have hBx := congrArg (Polynomial.eval ε) (divX_mul_X_of_eval_zero hB0)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hAx hBx
  have hA1e : A.num.divX.eval ε ≠ 0 := fun h0 ↦ hAn (by rw [← hAx, h0, zero_mul])
  simp only [Polynomial.eval_mul, Polynomial.eval_neg]
  rw [← hAx, ← hBx]
  field_simp [hε, hAd, hBd, hA1e]

lemma solveOrder1_val0 (A B : SmoothRat K)
    (hA0 : A.num.eval 0 = 0) (hB0 : B.num.eval 0 = 0)
    (hA1 : A.num.divX.eval 0 ≠ 0) :
    (solveOrder1 A B hA0 hB0 hA1).val0 =
      -(B.num.coeff 1 / B.den.eval 0) / (A.num.coeff 1 / A.den.eval 0) := by
  unfold solveOrder1 val0
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_divX]
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
  have h1 : A.num.coeff 1 ≠ 0 := by
    rw [← Polynomial.coeff_divX (p := A.num) (n := 0), Polynomial.coeff_zero_eq_eval_zero]; exact hA1
  field_simp [A.hden0, B.hden0, h1]

/-! ### Section 2b: Order-`k` `SmoothRat` Solver & 5-Cube `crossPoly4` Limit Principle -/

/-- `c * X^k` as a `SmoothRat K`. -/
noncomputable def powX (k : ℕ) (c : K) : SmoothRat K :=
  ⟨Polynomial.C c * Polynomial.X ^ k, 1, by simp⟩

lemma evalAt_powX (k : ℕ) (c ε : K) : (powX k c).evalAt ε = c * ε ^ k := by
  simp [powX, evalAt]

lemma val0_powX_of_pos {k : ℕ} (hk : 0 < k) (c : K) : (powX k c).val0 = 0 := by
  simp [powX, val0, zero_pow (Nat.ne_of_gt hk)]

/-- Divide a polynomial `p : Polynomial K` by `X^k` via `k` iterations of `Polynomial.divX`. -/
noncomputable def divXk : ℕ → Polynomial K → Polynomial K
  | 0, p => p
  | k + 1, p => divXk k p.divX

lemma coeff_divXk (k : ℕ) (p : Polynomial K) (n : ℕ) :
    (divXk k p).coeff n = p.coeff (n + k) := by
  induction k generalizing p with
  | zero => simp [divXk]
  | succ k ih =>
    simp only [divXk, ih, Polynomial.coeff_divX, Nat.add_assoc]

lemma divXk_mul_X_pow {k : ℕ} {p : Polynomial K} (h0 : ∀ i < k, p.coeff i = 0) :
    divXk k p * Polynomial.X ^ k = p := by
  induction k generalizing p with
  | zero => simp [divXk]
  | succ k ih =>
    have hp0 : p.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact h0 0 (Nat.zero_lt_succ k)
    have hdiv : ∀ i < k, p.divX.coeff i = 0 := fun i hi ↦ by
      rw [Polynomial.coeff_divX]; exact h0 (i + 1) (by omega)
    have h1 := ih hdiv
    calc divXk (k + 1) p * Polynomial.X ^ (k + 1)
        = (divXk k p.divX * Polynomial.X ^ k) * Polynomial.X := by rw [divXk, pow_succ]; ring
      _ = p.divX * Polynomial.X := by rw [h1]
      _ = p := divX_mul_X_of_eval_zero hp0

/-- Order-`k` ratio `-B / A` where both `A.num` and `B.num` vanish up to order `< k`
and `A.num.coeff k ≠ 0`! -/
noncomputable def solveOrderK (k : ℕ) (A B : SmoothRat K)
    (_hA : ∀ i < k, A.num.coeff i = 0) (_hB : ∀ i < k, B.num.coeff i = 0)
    (hAk : A.num.coeff k ≠ 0) : SmoothRat K :=
  ⟨-(divXk k B.num) * A.den, divXk k A.num * B.den, by
    rw [Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero, coeff_divXk, zero_add]
    exact mul_ne_zero hAk B.hden0⟩

lemma solveOrderK_evalAt (k : ℕ) (A B : SmoothRat K)
    (hA : ∀ i < k, A.num.coeff i = 0) (hB : ∀ i < k, B.num.coeff i = 0)
    (hAk : A.num.coeff k ≠ 0) (ε : K) (hε : ε ≠ 0)
    (hAd : A.den.eval ε ≠ 0) (hBd : B.den.eval ε ≠ 0) (hAn : A.num.eval ε ≠ 0) :
    (solveOrderK k A B hA hB hAk).evalAt ε = -B.evalAt ε / A.evalAt ε := by
  unfold solveOrderK evalAt
  have hAx := congrArg (Polynomial.eval ε) (divXk_mul_X_pow hA)
  have hBx := congrArg (Polynomial.eval ε) (divXk_mul_X_pow hB)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hAx hBx
  have hAke : (divXk k A.num).eval ε ≠ 0 := fun h0 ↦ hAn (by rw [← hAx, h0, zero_mul])
  have hεk : ε ^ k ≠ 0 := pow_ne_zero k hε
  simp only [Polynomial.eval_mul, Polynomial.eval_neg]
  rw [← hAx, ← hBx]
  field_simp [hεk, hAd, hBd, hAke]

lemma solveOrderK_val0 (k : ℕ) (A B : SmoothRat K)
    (hA : ∀ i < k, A.num.coeff i = 0) (hB : ∀ i < k, B.num.coeff i = 0)
    (hAk : A.num.coeff k ≠ 0) :
    (solveOrderK k A B hA hB hAk).val0 =
      -(B.num.coeff k / B.den.eval 0) / (A.num.coeff k / A.den.eval 0) := by
  unfold solveOrderK val0
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_divXk, zero_add]
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
  field_simp [A.hden0, B.hden0, hAk]

/-- `lowerFaceSR a k` lifts `lower4 · k` to `SmoothRat` initial data `a : InitialVertex 4 → SmoothRat K`. -/
noncomputable def lowerFaceSR (a : Cube.InitialVertex 4 → SmoothRat K) (k : Fin 5) :
    Vertex 4 → SmoothRat K :=
  fun v ↦ if hv : Cube.weight (Fin.insertNth k false v) < 4 then a ⟨Fin.insertNth k false v, hv⟩ else const 0

lemma lowerFaceSR_evalAt (a : Cube.InitialVertex 4 → SmoothRat K) (k : Fin 5) (ε : K) :
    (fun v ↦ (lowerFaceSR a k v).evalAt ε) = lower4 (fun w ↦ (a w).evalAt ε) k := by
  funext v; simp only [lowerFaceSR, lower4, ext0]
  split_ifs with hv
  · rfl
  · exact evalAt_const 0 ε

lemma lowerFaceSR_val0 (a : Cube.InitialVertex 4 → SmoothRat K) (k : Fin 5) :
    (fun v ↦ (lowerFaceSR a k v).val0) = lower4 (fun w ↦ (a w).val0) k :=
  lowerFaceSR_evalAt a k 0

/-- `upperFaceSR a z i` constructs the upper face `i` in `SmoothRat K` from initial data `a` and
solved weight-4 values `z : Fin 5 → SmoothRat K`! -/
noncomputable def upperFaceSR (a : Cube.InitialVertex 4 → SmoothRat K) (z : Fin 5 → SmoothRat K) (i : Fin 5) :
    Vertex 4 → SmoothRat K :=
  fun v ↦
    if hv : Cube.weight (Fin.insertNth i true v) < 4 then a ⟨Fin.insertNth i true v, hv⟩
    else if Cube.weight (Fin.insertNth i true v) = 4 then z (missCoord (Fin.insertNth i true v))
    else const 0

lemma upperFaceSR_evalAt {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : Cube.InitialVertex 4 → SmoothRat K) (z : Fin 5 → SmoothRat K) (i : Fin 5) (ε : K)
    (hz : ∀ j : Fin 5,
      eval (lower4 (fun w ↦ (a w).evalAt ε) j) (pderiv top4V P) ≠ 0 ∧
      (z j).evalAt ε =
        -eval (lower4 (fun w ↦ (a w).evalAt ε) j) P /
         eval (lower4 (fun w ↦ (a w).evalAt ε) j) (pderiv top4V P)) :
    (fun v ↦ (upperFaceSR a z i v).evalAt ε) = upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) i := by
  have hQ := multiAffine4_polyFn hMA
  funext v; simp only [upperFaceSR, upper4, ext1]
  split_ifs with h3 h4
  · rfl
  · set j := missCoord (Fin.insertNth i true v)
    rw [(hz j).2]
    unfold lowerVal4 solve4
    have hlowB : polyFn P (Function.update (lower4 (fun w ↦ (a w).evalAt ε) j) top4V 0) =
        eval (lower4 (fun w ↦ (a w).evalAt ε) j) P := by
      rw [lower4_update_top]; rfl
    have hlowA : slope4 (polyFn P) (lower4 (fun w ↦ (a w).evalAt ε) j) =
        eval (lower4 (fun w ↦ (a w).evalAt ε) j) (pderiv top4V P) := by
      unfold slope4 polyFn
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 (fun w ↦ (a w).evalAt ε) j) 1
      rw [lower4_update_top] at h1 ⊢; linear_combination h1
    rw [hlowB, hlowA]
  · exact evalAt_const 0 ε

lemma upperFaceSR_val0 (a : Cube.InitialVertex 4 → SmoothRat K) (z : Fin 5 → SmoothRat K) (i : Fin 5) :
    (fun v ↦ (upperFaceSR a z i v).val0) =
      fun v ↦
        if hv : Cube.weight (Fin.insertNth i true v) < 4 then (a ⟨Fin.insertNth i true v, hv⟩).val0
        else if Cube.weight (Fin.insertNth i true v) = 4 then (z (missCoord (Fin.insertNth i true v))).val0
        else 0 := by
  funext v; unfold upperFaceSR
  split_ifs <;> simp [val0_const]

/-- **5-Cube `SmoothRat` Cross-Identity Limit Principle (`smoothRat_upper_cross_eq`)**:
For ANY `AllDegCandidate P` over an infinite field `K`, ANY `SmoothRat` initial data `a`, and ANY
`SmoothRat` lower-face solutions `z : Fin 5 → SmoothRat K` matching `-B_j / A_j` for all cofinitely
many `ε ≠ 0` (with `(evalMv (lowerFaceSR a j) (pderiv top4V P)).num ≠ 0` for all `j`), the
upper-face cross-identity holds **EXACTLY AT `ε = 0`** for every pair `i, j : Fin 5`!
Uses `crossPoly4 = 0` directly (ZERO `H ≠ 0` check required!). -/
theorem smoothRat_upper_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (a : Cube.InitialVertex 4 → SmoothRat K) (z : Fin 5 → SmoothRat K)
    (hA_ne : ∀ k : Fin 5, (evalMv (lowerFaceSR a k) (pderiv top4V P)).num ≠ 0)
    (hz : ∀ (k : Fin 5) (ε : K), ε ≠ 0 →
      (∀ w, (a w).den.eval ε ≠ 0) →
      (z k).den.eval ε ≠ 0 →
      eval (lower4 (fun w ↦ (a w).evalAt ε) k) (pderiv top4V P) ≠ 0 →
      (z k).evalAt ε =
        -eval (lower4 (fun w ↦ (a w).evalAt ε) k) P /
         eval (lower4 (fun w ↦ (a w).evalAt ε) k) (pderiv top4V P))
    (i j : Fin 5) :
    eval (fun v ↦ (upperFaceSR a z i v).val0) P *
      eval (fun v ↦ (upperFaceSR a z j v).val0) (pderiv top4V P) =
    eval (fun v ↦ (upperFaceSR a z j v).val0) P *
      eval (fun v ↦ (upperFaceSR a z i v).val0) (pderiv top4V P) := by
  classical
  have hMA := h.multiAffine
  have hQ := multiAffine4_polyFn hMA
  have hcross : crossPoly4 (polyFn P) i j = 0 :=
    crossPoly4_eq_zero_of_consistent5 hQ h.consistent i j
  let A := pderiv top4V P
  let Bi := evalMv (upperFaceSR a z i) P
  let Ai := evalMv (upperFaceSR a z i) A
  let Bj := evalMv (upperFaceSR a z j) P
  let Aj := evalMv (upperFaceSR a z j) A
  -- Polynomial numerator of `Bi * Aj - Bj * Ai`:
  let diffP : Polynomial K := Bi.num * Aj.num * (Bj.den * Ai.den) - Bj.num * Ai.num * (Bi.den * Aj.den)
  -- Collect all bad `ε` as roots of a single nonzero polynomial `badP`:
  let badP : Polynomial K :=
    Polynomial.X *
    (∏ w : Cube.InitialVertex 4, (a w).den) *
    (∏ k : Fin 5, (z k).den) *
    (∏ k : Fin 5, (evalMv (lowerFaceSR a k) A).num) *
    (Bi.den * Ai.den * Bj.den * Aj.den)
  have hbad_ne : badP ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun w _ h0 ↦ (a w).hden0 (by rw [h0, Polynomial.eval_zero])
    · exact Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ (z k).hden0 (by rw [h0, Polynomial.eval_zero])
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact fun h0 ↦ Bi.hden0 (by rw [h0, Polynomial.eval_zero])
      · exact fun h0 ↦ Ai.hden0 (by rw [h0, Polynomial.eval_zero])
      · exact fun h0 ↦ Bj.hden0 (by rw [h0, Polynomial.eval_zero])
      · exact fun h0 ↦ Aj.hden0 (by rw [h0, Polynomial.eval_zero])
  have hdiff_zero : diffP = 0 := by
    by_contra hne
    have hprod_ne : diffP * badP ≠ 0 := mul_ne_zero hne hbad_ne
    have hinf : Set.Infinite {ε : K | (diffP * badP).eval ε ≠ 0} := by
      refine Set.Infinite.sdiff Set.infinite_univ (diffP * badP).roots.toFinset.finite_toSet |>.mono ?_
      intro ε hε
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
        Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne, Polynomial.IsRoot.def] at hε ⊢
      exact hε
    obtain ⟨ε, hε⟩ := hinf.nonempty
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul] at hε
    have hdiff_ev : diffP.eval ε ≠ 0 := left_ne_zero_of_mul hε
    have hbad_ev : badP.eval ε ≠ 0 := right_ne_zero_of_mul hε
    simp only [badP, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at hbad_ev
    have hε0 : ε ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbad_ev)))
    have ha_den : ∀ w, (a w).den.eval ε ≠ 0 := fun w ↦
      Finset.prod_ne_zero_iff.mp
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbad_ev)))) w (Finset.mem_univ w)
    have hz_den : ∀ k, (z k).den.eval ε ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp
        (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbad_ev))) k (Finset.mem_univ k)
    have hA_ev : ∀ k, (evalMv (lowerFaceSR a k) A).num.eval ε ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp
        (right_ne_zero_of_mul (left_ne_zero_of_mul hbad_ev)) k (Finset.mem_univ k)
    have hBA_den := right_ne_zero_of_mul hbad_ev
    have hBi_d : Bi.den.eval ε ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hBA_den))
    have hAi_d : Ai.den.eval ε ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hBA_den))
    have hBj_d : Bj.den.eval ε ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hBA_den)
    have hAj_d : Aj.den.eval ε ≠ 0 := right_ne_zero_of_mul hBA_den
    have hlow_den (k : Fin 5) (v : Vertex 4) : (lowerFaceSR a k v).den.eval ε ≠ 0 := by
      unfold lowerFaceSR; split_ifs
      · exact ha_den _
      · simp [const]
    have hlowA_ne (k : Fin 5) : eval (lower4 (fun w ↦ (a w).evalAt ε) k) A ≠ 0 := by
      have hev := evalMv_evalAt (lowerFaceSR a k) A ε (hlow_den k)
      rw [lowerFaceSR_evalAt] at hev
      rw [← hev]; unfold evalAt
      have hden_k : (evalMv (lowerFaceSR a k) A).den.eval ε ≠ 0 := by
        unfold evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hlow_den k v)
      exact div_ne_zero (hA_ev k) hden_k
    have hslope_ne (k : Fin 5) : slope4 (polyFn P) (lower4 (fun w ↦ (a w).evalAt ε) k) ≠ 0 := by
      have hs : slope4 (polyFn P) (lower4 (fun w ↦ (a w).evalAt ε) k) =
          eval (lower4 (fun w ↦ (a w).evalAt ε) k) A := by
        unfold slope4 polyFn
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 (fun w ↦ (a w).evalAt ε) k) 1
        rw [lower4_update_top] at h1 ⊢; linear_combination h1
      rw [hs]; exact hlowA_ne k
    have hup_den (r : Fin 5) (v : Vertex 4) : (upperFaceSR a z r v).den.eval ε ≠ 0 := by
      unfold upperFaceSR; split_ifs
      · exact ha_den _
      · exact hz_den _
      · simp [const]
    have hup_eq (r : Fin 5) :
        (fun v ↦ (upperFaceSR a z r v).evalAt ε) = upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) r :=
      upperFaceSR_evalAt hMA a z r ε fun k ↦ ⟨hlowA_ne k, hz k ε hε0 ha_den (hz_den k) (hlowA_ne k)⟩
    have hc0 : eval (fun w ↦ (a w).evalAt ε) (crossPoly4 (polyFn P) i j) = 0 := by
      rw [hcross, map_zero]
    simp only [crossPoly4, map_sub, map_mul, eval_upperB4 hQ _ hslope_ne,
      eval_upperA4 hQ _ hslope_ne] at hc0
    have hsc_i := upperScale4_ne_zero hQ (fun w ↦ (a w).evalAt ε) hslope_ne i
    have hsc_j := upperScale4_ne_zero hQ (fun w ↦ (a w).evalAt ε) hslope_ne j
    have hcr : polyFn P (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) i) *
        slope4 (polyFn P) (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) j) =
        polyFn P (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) j) *
        slope4 (polyFn P) (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) i) := by
      have hmul : upperScale4 (polyFn P) (fun w ↦ (a w).evalAt ε) i *
          upperScale4 (polyFn P) (fun w ↦ (a w).evalAt ε) j *
          (polyFn P (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) i) *
            slope4 (polyFn P) (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) j) -
           polyFn P (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) j) *
            slope4 (polyFn P) (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) i)) = 0 := by
        linear_combination hc0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hsc_i hsc_j))
    have hslope_up (r : Fin 5) :
        slope4 (polyFn P) (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) r) =
        eval (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) r) A := by
      unfold slope4 polyFn
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) r) 1
      rw [upper4_update_top] at h1 ⊢
      change eval (Function.update (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) r) top4V 1) P -
          eval (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) r) P =
        eval (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) r) A
      dsimp only [A]; linear_combination h1
    rw [hslope_up i, hslope_up j] at hcr
    have hBi_ev : Bi.evalAt ε = polyFn P (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) i) := by
      rw [evalMv_evalAt _ _ ε (hup_den i), hup_eq i]; rfl
    have hAi_ev : Ai.evalAt ε = eval (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) i) A := by
      rw [evalMv_evalAt _ _ ε (hup_den i), hup_eq i]
    have hBj_ev : Bj.evalAt ε = polyFn P (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) j) := by
      rw [evalMv_evalAt _ _ ε (hup_den j), hup_eq j]; rfl
    have hAj_ev : Aj.evalAt ε = eval (upper4 (polyFn P) (fun w ↦ (a w).evalAt ε) j) A := by
      rw [evalMv_evalAt _ _ ε (hup_den j), hup_eq j]
    rw [← hBi_ev, ← hAi_ev, ← hBj_ev, ← hAj_ev] at hcr
    apply hdiff_ev
    simp only [diffP, Polynomial.eval_sub, Polynomial.eval_mul]
    unfold evalAt at hcr
    have hmul := congrArg (fun x ↦ x * (Bi.den.eval ε * Aj.den.eval ε * (Bj.den.eval ε * Ai.den.eval ε))) hcr
    have : Bi.num.eval ε * Aj.num.eval ε * (Bj.den.eval ε * Ai.den.eval ε) =
        Bj.num.eval ε * Ai.num.eval ε * (Bi.den.eval ε * Aj.den.eval ε) := by
      field_simp [hBi_d, hAi_d, hBj_d, hAj_d] at hcr
      linear_combination hcr
    linear_combination this
  have h0 := congrArg (Polynomial.eval 0) hdiff_zero
  simp only [diffP, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul] at h0
  rw [← evalMv_val0 (upperFaceSR a z i) P, ← evalMv_val0 (upperFaceSR a z j) A,
      ← evalMv_val0 (upperFaceSR a z j) P, ← evalMv_val0 (upperFaceSR a z i) A]
  change Bi.val0 * Aj.val0 = Bj.val0 * Ai.val0
  unfold val0
  field_simp [Bi.hden0, Ai.hden0, Bj.hden0, Aj.hden0]
  linear_combination h0

end SmoothRat

end SmoothRatCalculus

section NonK4Factorization

/-! ## Section 3a: Exact Elementary Factorization of Non-`K4` Multiaffine `topA` -/

variable {K : Type*} [fieldK : Field K]

private lemma mv_eq_of_eval_eq' [Infinite K] {σ : Type*} [Fintype σ]
    {p q : MvPolynomial σ K} (h : ∀ y : σ → K, eval y p = eval y q) : p = q :=
  sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun y _ ↦ by
    rw [map_sub, h y, sub_self])

private lemma exists_other_two_fin4 (i j : Fin 4) (hij : i ≠ j) :
    ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l ∧
      ∀ r : Fin 4, r = i ∨ r = j ∨ r = k ∨ r = l := by
  revert i j hij; decide

private lemma exists_other_two_lt_fin4 (q₀ r₁ : Fin 4) (hne : r₁ ≠ q₀) :
    ∃ a b : Fin 4, a < b ∧ a ≠ q₀ ∧ a ≠ r₁ ∧ b ≠ q₀ ∧ b ≠ r₁ ∧
      ∀ r : Fin 4, r = a ∨ r = b ∨ r = q₀ ∨ r = r₁ := by
  revert q₀ r₁ hne; decide

private lemma eval_eq_zero_of_mul_eq_zero_factor {f g : MvPolynomial (Fin 4) K}
    (hdiag : ∀ c : K, eval (fun _ ↦ c) (f * g) = 0) [Infinite K] :
    (∀ c : K, eval (fun _ ↦ c) f = 0) ∨ (∀ c : K, eval (fun _ ↦ c) g = 0) := by
  let pf : Polynomial K := aeval (fun _ : Fin 4 ↦ Polynomial.X) f
  let pg : Polynomial K := aeval (fun _ : Fin 4 ↦ Polynomial.X) g
  have hpe (p : MvPolynomial (Fin 4) K) (c : K) :
      (aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial K)) p).eval c = eval (fun _ ↦ c) p := by
    change (Polynomial.evalRingHom c) (eval₂ Polynomial.C (fun _ : Fin 4 ↦ Polynomial.X) p) = eval (fun _ ↦ c) p
    rw [MvPolynomial.eval₂_comp_left]; congr 1
    · ext x; simp
    · funext _; simp
  have hmul : pf * pg = 0 := by
    apply Polynomial.funext; intro c
    rw [Polynomial.eval_mul, Polynomial.eval_zero, hpe f c, hpe g c, ← map_mul]
    exact hdiag c
  rcases mul_eq_zero.mp hmul with hf | hg
  · left; intro c; rw [← hpe f c]; change pf.eval c = 0; rw [hf, Polynomial.eval_zero]
  · right; intro c; rw [← hpe g c]; change pg.eval c = 0; rw [hg, Polynomial.eval_zero]

private lemma degreeOf_zero_of_pderiv_zero [CharZero K] {f : MvPolynomial (Fin 4) K}
    {m : Fin 4} (hp0 : pderiv m f = 0) : f.degreeOf m = 0 := by
  rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun d hd ↦ ?_
  by_contra hgt
  let d' : Fin 4 →₀ ℕ := d - Finsupp.single m 1
  have hdd' : d' + Finsupp.single m 1 = d := by
    ext j; by_cases hj : j = m
    · subst hj; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [d', hj]
  have hc := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff d') hp0
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, hdd'] at hc
  exact (mem_support_iff.mp hd) ((mul_eq_zero.mp hc).resolve_right (Nat.cast_add_one_ne_zero (d' m)))

/-- Linear decomposition of a polynomial `f` with `f.degreeOf m ≤ 1` in `X m`:
`f = f₀ + f₁ * X m` with `f₀.degreeOf m = 0`, `f₁ = pderiv m f` (`f₁.degreeOf m = 0`). -/
private lemma mv_split_var [CharZero K] {f : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hMA : f.degreeOf m ≤ 1) :
    ∃ f₀ : MvPolynomial (Fin 4) K,
      f₀.degreeOf m = 0 ∧ (pderiv m f).degreeOf m = 0 ∧
      (∀ r : Fin 4, f₀.degreeOf r ≤ f.degreeOf r) ∧
      (∀ r : Fin 4, (pderiv m f).degreeOf r ≤ f.degreeOf r) ∧
      f = f₀ + pderiv m f * X m := by
  let f₀ : MvPolynomial (Fin 4) K := aeval (Function.update X m (0 : MvPolynomial (Fin 4) K)) f
  have hf₀_eval (y : Fin 4 → K) : eval y f₀ = eval (Function.update y m 0) f := by
    dsimp only [f₀]; rw [eval_aeval_eq]
    congr 2; funext j; by_cases hj : j = m <;> simp [hj]
  have hEq : f = f₀ + pderiv m f * X m := by
    apply mv_eq_of_eval_eq'; intro y
    rw [map_add, map_mul, eval_X, hf₀_eval]
    have h1 := eval_update_of_degreeOf_le_one hMA y (y m)
    rw [Function.update_eq_self] at h1
    linear_combination h1
  have hdeg_p (r : Fin 4) : (pderiv m f).degreeOf r ≤ f.degreeOf r := by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
    have hm : d + Finsupp.single m 1 ∈ f.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    calc d r ≤ (d + Finsupp.single m (1 : ℕ)) r := by simp
      _ ≤ f.degreeOf r := monomial_le_degreeOf r hm
  have hdeg_pm : (pderiv m f).degreeOf m = 0 := by
    rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun d hd ↦ ?_
    have hm : d + Finsupp.single m 1 ∈ f.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    have hle := (monomial_le_degreeOf m hm).trans hMA
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have hdeg_f0 (r : Fin 4) : f₀.degreeOf r ≤ f.degreeOf r := by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
    dsimp only [f₀] at hd
    rw [aeval_def, eval₂_eq'] at hd
    obtain ⟨s, hs, hds⟩ := Finset.mem_biUnion.mp (support_sum hd)
    have hterm_le : (C (f.coeff s) * ∏ j : Fin 4, (Function.update X m (0 : MvPolynomial (Fin 4) K) j) ^ s j).degreeOf r ≤ s r := by
      have hm1 := degreeOf_mul_le r (C (f.coeff s)) (∏ j : Fin 4, (Function.update X m (0 : MvPolynomial (Fin 4) K) j) ^ s j)
      rw [degreeOf_C, zero_add] at hm1
      have hp : ∀ t : Finset (Fin 4),
          (∏ j ∈ t, (Function.update X m (0 : MvPolynomial (Fin 4) K) j) ^ s j).degreeOf r ≤
          if r ∈ t then s r else 0 := by
        intro t; induction t using Finset.induction with
        | empty => simp
        | @insert x t hx ih =>
          rw [Finset.prod_insert hx]
          have h1' := degreeOf_mul_le r ((Function.update X m (0 : MvPolynomial (Fin 4) K) x) ^ s x)
            (∏ j ∈ t, (Function.update X m (0 : MvPolynomial (Fin 4) K) j) ^ s j)
          have hdeg_x : ((Function.update X m (0 : MvPolynomial (Fin 4) K) x) ^ s x).degreeOf r ≤
              if x = r then s r else 0 := by
            by_cases hxm : x = m
            · subst hxm
              have : ∀ n : ℕ, ((0 : MvPolynomial (Fin 4) K) ^ n).degreeOf r = 0 := fun n ↦ by
                cases n <;> simp
              rw [Function.update_self, this (s x)]; split_ifs <;> omega
            · rw [Function.update_of_ne hxm]
              have hpx : ∀ n : ℕ, ((X x : MvPolynomial (Fin 4) K) ^ n).degreeOf r ≤ if x = r then n else 0 := fun n ↦ by
                induction n with
                | zero => simp
                | succ n ihn =>
                  rw [pow_succ]
                  have hml := degreeOf_mul_le r ((X x : MvPolynomial (Fin 4) K) ^ n) (X x)
                  rw [degreeOf_X] at hml; split_ifs at hml ihn ⊢ <;> omega
              have := hpx (s x); split_ifs at this ⊢ with hxr
              · subst hxr; exact this
              · exact this
          by_cases hxr : x = r
          · subst hxr
            rw [ite_eq_left rfl] at hdeg_x
            rw [ite_eq_right hx] at ih
            rw [ite_eq_left (Finset.mem_insert_self x t)]; omega
          · rw [ite_eq_right hxr] at hdeg_x
            by_cases hrt : r ∈ t
            · rw [ite_eq_left hrt] at ih; rw [ite_eq_left (Finset.mem_insert_of_mem hrt)]; omega
            · rw [ite_eq_right hrt] at ih
              have hnot : r ∉ insert x t := by simp [Ne.symm hxr, hrt]
              rw [ite_eq_right hnot]; omega
      have := hp Finset.univ; simp only [Finset.mem_univ, ↓reduceIte] at this; omega
    have hds_le := monomial_le_degreeOf r hds
    exact (hds_le.trans hterm_le).trans (monomial_le_degreeOf r hs)
  have hdeg_f0m : f₀.degreeOf m = 0 := by
    have hle1 : f₀.degreeOf m ≤ 1 := (hdeg_f0 m).trans hMA
    refine degreeOf_zero_of_pderiv_zero ?_
    apply mv_eq_of_eval_eq'; intro y; rw [map_zero]
    have h1 := eval_update_of_degreeOf_le_one hle1 y 1
    rw [hf₀_eval, hf₀_eval, Function.update_idem, Function.update_idem] at h1
    linear_combination -h1
  exact ⟨f₀, hdeg_f0m, hdeg_pm, hdeg_f0, hdeg_p, hEq⟩

/-- A multiaffine polynomial `g : MvPolynomial (Fin 4) K` depending on at most 1 variable (`degreeOf r = 0`
for all `r ≠ l`) has the form `C a + C b * X l`! -/
private lemma mv_univariate_of_deg0 [CharZero K] {g : MvPolynomial (Fin 4) K} {l : Fin 4}
    (hMA : g.degreeOf l ≤ 1) (h0 : ∀ r : Fin 4, r ≠ l → g.degreeOf r = 0) :
    ∃ a b : K, g = C a + C b * X l := by
  obtain ⟨g₀, hg₀l, hg₁l, hg₀le, hg₁le, hEq⟩ := mv_split_var hMA
  have hconst (q : MvPolynomial (Fin 4) K) (hq : ∀ r : Fin 4, q.degreeOf r = 0) :
      ∃ c : K, q = C c := by
    refine ⟨eval 0 q, ?_⟩
    apply mv_eq_of_eval_eq'; intro y; rw [eval_C]
    have hstep (r : Fin 4) (u : Fin 4 → K) : eval (Function.update u r 0) q = eval u q := by
      have h1 := eval_update_of_degreeOf_le_one (by rw [hq r]; omega) u 0
      have h2 := eval_update_of_degreeOf_le_one (by rw [hq r]; omega) u (u r)
      rw [Function.update_eq_self] at h2
      have hp0 : pderiv r q = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr (hq r))
      rw [hp0, map_zero] at h1 h2; linear_combination h1 - h2
    have h0eq : Function.update (Function.update (Function.update (Function.update y 0 0) 1 0) 2 0) 3 0 = 0 :=
      funext fun r ↦ by fin_cases r <;> simp
    rw [← hstep 0 y, ← hstep 1 _, ← hstep 2 _, ← hstep 3 _, h0eq]
  obtain ⟨a, ha⟩ := hconst g₀ fun r ↦ by
    by_cases hr : r = l
    · subst hr; exact hg₀l
    · have := (hg₀le r).trans (h0 r hr).le; omega
  obtain ⟨b, hb⟩ := hconst (pderiv l g) fun r ↦ by
    by_cases hr : r = l
    · subst hr; exact hg₁l
    · have := (hg₁le r).trans (h0 r hr).le; omega
  exact ⟨a, b, by rw [hEq, ha, hb]⟩

/-- If `u * f = P₁ * P₂` where `u = C a + C b * X l ≠ 0` depends ONLY on `X l` (degree ≤ 1),
then `u` divides either `P₁` or `P₂` in `MvPolynomial (Fin 4) K`! -/
private lemma dvd_of_linear_univariate_dvd_mul [CharZero K] {l : Fin 4} {a b : K}
    (hu_ne : C a + C b * X l ≠ (0 : MvPolynomial (Fin 4) K))
    {P₁ P₂ : MvPolynomial (Fin 4) K}
    (hdvd : (C a + C b * X l) ∣ P₁ * P₂) :
    (C a + C b * X l) ∣ P₁ ∨ (C a + C b * X l) ∣ P₂ := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun h0 ↦ hu_ne (by simp [h0])
    left; refine ⟨C a⁻¹ * P₁, ?_⟩
    simp only [map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  · -- `u = C b * (X l - C (-a / b))`! Evaluation at `X l ↦ -a/b` is a ring hom to `MvPolynomial (Fin 4) K`!
    set r₀ : K := -a / b
    have hu_eq : C a + C b * X l = C b * (X l - C r₀) := by
      rw [mul_sub, ← map_mul]; simp only [r₀]
      have hbr : b * (-a / b) = -a := by field_simp [hb]
      rw [hbr, map_neg]; ring
    let ev : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
      aeval (Function.update X l (C r₀))
    have hev_u : ev (C a + C b * X l) = 0 := by
      simp only [ev, hu_eq, map_mul, map_sub, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
        Function.update_self, sub_self, mul_zero]
    have hmul0 : ev P₁ * ev P₂ = 0 := by
      obtain ⟨Q, hQ⟩ := hdvd
      rw [← map_mul, hQ, map_mul, hev_u, zero_mul]
    have hdvd_of_ev0 (Q : MvPolynomial (Fin 4) K) (hQ0 : ev Q = 0) : (X l - C r₀) ∣ Q := by
      have hsub : ∀ R : MvPolynomial (Fin 4) K, (X l - C r₀) ∣ (R - ev R) := by
        intro R; induction R using MvPolynomial.induction_on with
        | C c => simp [ev]
        | add p q ihp ihq =>
          rw [map_add, show p + q - (ev p + ev q) = (p - ev p) + (q - ev q) by ring]
          exact dvd_add ihp ihq
        | mul_X p j ih =>
          rw [map_mul, aeval_X]
          by_cases hjl : j = l
          · subst hjl; rw [Function.update_self]
            have hdecomp : p * X j - ev p * C r₀ = (p - ev p) * X j + ev p * (X j - C r₀) := by ring
            rw [hdecomp]; exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)
          · rw [Function.update_of_ne hjl]
            have hdecomp : p * X j - ev p * X j = (p - ev p) * X j := by ring
            rw [hdecomp]; exact dvd_mul_of_dvd_left ih _
      have := hsub Q; rwa [hQ0, sub_zero] at this
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · left; obtain ⟨Q, hQ⟩ := hdvd_of_ev0 P₁ h1
      refine ⟨C b⁻¹ * Q, ?_⟩
      rw [hu_eq, hQ]
      calc (X l - C r₀) * Q = C (b * b⁻¹) * ((X l - C r₀) * Q) := by rw [mul_inv_cancel₀ hb, map_one, one_mul]
        _ = C b * (X l - C r₀) * (C b⁻¹ * Q) := by rw [map_mul]; ring
    · right; obtain ⟨Q, hQ⟩ := hdvd_of_ev0 P₂ h2
      refine ⟨C b⁻¹ * Q, ?_⟩
      rw [hu_eq, hQ]
      calc (X l - C r₀) * Q = C (b * b⁻¹) * ((X l - C r₀) * Q) := by rw [mul_inv_cancel₀ hb, map_one, one_mul]
        _ = C b * (X l - C r₀) * (C b⁻¹ * Q) := by rw [map_mul]; ring

/-- For nonzero polynomials `F₁, F₂ : MvPolynomial (Fin 4) K` over an infinite field `K`,
`F₁.degreeOf m + F₂.degreeOf m ≤ (F₁ * F₂).degreeOf m`! -/
private lemma degreeOf_add_le_degreeOf_mul [Infinite K] {F₁ F₂ : MvPolynomial (Fin 4) K}
    (h1 : F₁ ≠ 0) (h2 : F₂ ≠ 0) (m : Fin 4) :
    F₁.degreeOf m + F₂.degreeOf m ≤ (F₁ * F₂).degreeOf m := by
  let evK (y : Fin 4 → K) : MvPolynomial (Fin 4) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun r ↦ if r = m then Polynomial.X else Polynomial.C (y r))
  have hev_natDeg_le (Q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
      (evK y Q).natDegree ≤ Q.degreeOf m := by
    change (MvPolynomial.eval₂ Polynomial.C (fun r ↦ if r = m then Polynomial.X else Polynomial.C (y r)) Q).natDegree ≤ Q.degreeOf m
    rw [MvPolynomial.eval₂_eq']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    have hprod : (∏ r : Fin 4, (if r = m then (Polynomial.X : Polynomial K) else Polynomial.C (y r)) ^ s r).natDegree ≤ s m := by
      have hp : ∀ t : Finset (Fin 4),
          (∏ r ∈ t, (if r = m then (Polynomial.X : Polynomial K) else Polynomial.C (y r)) ^ s r).natDegree ≤
          if m ∈ t then s m else 0 := by
        intro t; induction t using Finset.induction with
        | empty => simp
        | @insert x t hx ih =>
          rw [Finset.prod_insert hx]
          refine (Polynomial.natDegree_mul_le).trans ?_
          by_cases hxm : x = m
          · subst hxm
            simp only [↓reduceIte, Polynomial.natDegree_X_pow, Finset.mem_insert_self]
            rw [ite_eq_right hx] at ih; omega
          · simp only [hxm, ↓reduceIte, ← map_pow, Polynomial.natDegree_C, zero_add]
            by_cases hmt : m ∈ t
            · rw [ite_eq_left hmt] at ih; rw [ite_eq_left (Finset.mem_insert_of_mem hmt)]; exact ih
            · rw [ite_eq_right hmt] at ih
              have hnot : m ∉ insert x t := by simp [Ne.symm hxm, hmt]
              rw [ite_eq_right hnot]; exact ih
      have := hp Finset.univ; simpa using this
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact hprod.trans (monomial_le_degreeOf m hs)
  have hex_lead (Q : MvPolynomial (Fin 4) K) (hQ : Q ≠ 0) :
      ∃ L : MvPolynomial (Fin 4) K, L ≠ 0 ∧
        ∀ y : Fin 4 → K, eval y L ≠ 0 → evK y Q ≠ 0 ∧ (evK y Q).natDegree = Q.degreeOf m := by
    let d₀ := Q.degreeOf m
    let L : MvPolynomial (Fin 4) K :=
      ∑ s ∈ Q.support.filter (fun s ↦ s m = d₀),
        C (Q.coeff s) * ∏ r ∈ Finset.univ.erase m, (X r) ^ s r
    have hL_coeff (y : Fin 4 → K) : (evK y Q).coeff d₀ = eval y L := by
      change (MvPolynomial.eval₂ Polynomial.C (fun r ↦ if r = m then Polynomial.X else Polynomial.C (y r)) Q).coeff d₀ = eval y L
      rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Q.support (fun s ↦ s m = d₀)]
      have hnot0 : ∑ s ∈ Q.support.filter (fun s ↦ ¬ s m = d₀),
          (Polynomial.C (Q.coeff s) * ∏ r : Fin 4, (if r = m then (Polynomial.X : Polynomial K) else Polynomial.C (y r)) ^ s r).coeff d₀ = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne_d0 : s m ≠ d₀ := (Finset.mem_filter.mp hs).2
        have hsp : (∏ r : Fin 4, (if r = m then (Polynomial.X : Polynomial K) else Polynomial.C (y r)) ^ s r) =
            Polynomial.C (∏ r ∈ Finset.univ.erase m, (y r) ^ s r) * Polynomial.X ^ (s m) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
          simp only [↓reduceIte, map_prod, map_pow]
          rw [mul_comm]; congr 1
          refine Finset.prod_congr rfl fun r hr ↦ by rw [ite_eq_right (Finset.mem_erase.mp hr).1]
        rw [hsp, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne_d0.symm]
      rw [hnot0, add_zero]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have heq_d0 : s m = d₀ := (Finset.mem_filter.mp hs).2
      have hsp : (∏ r : Fin 4, (if r = m then (Polynomial.X : Polynomial K) else Polynomial.C (y r)) ^ s r) =
          Polynomial.C (∏ r ∈ Finset.univ.erase m, (y r) ^ s r) * Polynomial.X ^ d₀ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [↓reduceIte, heq_d0, map_prod, map_pow]
        rw [mul_comm]; congr 1
        refine Finset.prod_congr rfl fun r hr ↦ by rw [ite_eq_right (Finset.mem_erase.mp hr).1]
      rw [hsp, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      simp [map_mul, map_prod, map_pow]
    have hL_ne : L ≠ 0 := by
      have hne_sup : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
      obtain ⟨s₀, hs₀, hs₀_max⟩ := Finset.exists_mem_eq_sup Q.support hne_sup (fun s ↦ s m)
      have hs₀_d0 : s₀ m = d₀ := by
        rw [show d₀ = Q.degreeOf m from rfl, degreeOf_eq_sup, hs₀_max]
      let s₀' : Fin 4 →₀ ℕ := s₀.erase m
      intro hL0
      have hc := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff s₀') hL0
      rw [AddMonoidAlgebra.coeff_zero] at hc
      dsimp only [L] at hc
      rw [MvPolynomial.coeff_sum] at hc
      have hsingle : ∀ s ∈ Q.support.filter (fun s ↦ s m = d₀),
          (C (Q.coeff s) * ∏ r ∈ Finset.univ.erase m, (X r : MvPolynomial (Fin 4) K) ^ s r).coeff s₀' =
          if s = s₀ then Q.coeff s₀ else 0 := by
        intro s hs
        have hm_eq : (C (Q.coeff s) * ∏ r ∈ Finset.univ.erase m, (X r : MvPolynomial (Fin 4) K) ^ s r) =
            monomial (s.erase m) (Q.coeff s) := by
          rw [monomial_eq]; congr 1
          unfold Finsupp.prod
          symm
          rw [Finset.prod_subset (Finset.subset_univ (s.erase m).support) (fun r _ hr ↦ by
            simp [Finsupp.notMem_support_iff.mp hr])]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
          simp only [Finsupp.erase_same, pow_zero, one_mul]
          refine Finset.prod_congr rfl fun r hr ↦ by
            rw [Finsupp.erase_ne (Finset.mem_erase.mp hr).1]
        rw [hm_eq, coeff_monomial]
        have hiff : s.erase m = s₀' ↔ s = s₀ := by
          constructor
          · intro heq; ext r; by_cases hr : r = m
            · subst hr; rw [(Finset.mem_filter.mp hs).2, hs₀_d0]
            · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) heq
              simpa [s₀', Finsupp.erase_ne hr] using this
          · intro hEq; rw [hEq]
        by_cases hs0 : s = s₀
        · rw [ite_eq_left (hiff.mpr hs0), ite_eq_left hs0, hs0]
        · rw [ite_eq_right (fun h' ↦ hs0 (hiff.mp h')), ite_eq_right hs0]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', ite_eq_left (Finset.mem_filter.mpr ⟨hs₀, hs₀_d0⟩)] at hc
      exact (mem_support_iff.mp hs₀) hc
    refine ⟨L, hL_ne, fun y hy ↦ ?_⟩
    have hc_ne : (evK y Q).coeff d₀ ≠ 0 := by rwa [hL_coeff]
    have hq_ne : evK y Q ≠ 0 := fun h0 ↦ hc_ne (by rw [h0, Polynomial.coeff_zero])
    exact ⟨hq_ne, le_antisymm (hev_natDeg_le Q y) (Polynomial.le_natDegree_of_ne_zero hc_ne)⟩
  obtain ⟨L₁, hL₁, hdeg₁⟩ := hex_lead F₁ h1
  obtain ⟨L₂, hL₂, hdeg₂⟩ := hex_lead F₂ h2
  obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hL₁ hL₂)
  rw [map_mul] at hy
  obtain ⟨he1, hd1⟩ := hdeg₁ y (left_ne_zero_of_mul hy)
  obtain ⟨he2, hd2⟩ := hdeg₂ y (right_ne_zero_of_mul hy)
  calc F₁.degreeOf m + F₂.degreeOf m
      = (evK y F₁).natDegree + (evK y F₂).natDegree := by rw [hd1, hd2]
    _ = (evK y F₁ * evK y F₂).natDegree := (Polynomial.natDegree_mul he1 he2).symm
    _ = (evK y (F₁ * F₂)).natDegree := by rw [map_mul]
    _ ≤ (F₁ * F₂).degreeOf m := hev_natDeg_le (F₁ * F₂) y

/-- **Exact Elementary Non-`K4` Factorization Theorem (`nonK4_factor_of_multiaffine`)**:
For ANY nonzero multiaffine `f : MvPolynomial (Fin 4) K` (`[CharZero K]`) with `∀ c, eval (fun _ ↦ c) f = 0`
and at least one missing partner edge `i ≠ j` (`pderiv i f * pderiv j f = f * pderiv i (pderiv j f)`):
`f` factors as EITHER:
1. `(X a - X b) * H` for some `a < b : Fin 4` with `H.degreeOf a = 0`, `H.degreeOf b = 0`, `H ≠ 0`, OR
2. `G * (C α + C β * X q)` for some `q : Fin 4` with `G.degreeOf q = 0`, `∀ m, G.degreeOf m ≤ 1`,
   `∀ c, eval (fun _ ↦ c) G = 0`, `G ≠ 0`, `C α + C β * X q ≠ 0`! -/
theorem nonK4_factor_of_multiaffine [CharZero K] {f : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, f.degreeOf m ≤ 1) (hne : f ≠ 0)
    (hdiag : ∀ c : K, eval (fun _ ↦ c) f = 0)
    {i j : Fin 4} (hij : i ≠ j)
    (hdet : pderiv i f * pderiv j f = f * pderiv i (pderiv j f)) :
    (∃ (a b : Fin 4) (H : MvPolynomial (Fin 4) K), a < b ∧
      H.degreeOf a = 0 ∧ H.degreeOf b = 0 ∧ (∀ m, H.degreeOf m ≤ 1) ∧ H ≠ 0 ∧
      f = (X a - X b) * H) ∨
    (∃ (q : Fin 4) (G : MvPolynomial (Fin 4) K) (α β : K),
      G.degreeOf q = 0 ∧ (∀ m, G.degreeOf m ≤ 1) ∧ (∀ c : K, eval (fun _ ↦ c) G = 0) ∧
      G ≠ 0 ∧ C α + C β * X q ≠ 0 ∧ f = G * (C α + C β * X q)) := by
  -- Step 1: Produce a nontrivial factorization `f = F₁ * F₂` with `F₁.degreeOf i = 0 ∨ F₂.degreeOf i = 0`
  -- and `F₁, F₂` BOTH non-constant (or one factor has `degreeOf i = 0` and `f` itself has `degreeOf i = 0`!).
  have hfact_or_deg0 :
      (∃ q : Fin 4, f.degreeOf q = 0) ∨
      (∃ F₁ F₂ : MvPolynomial (Fin 4) K, f = F₁ * F₂ ∧ F₁.degreeOf i = 0 ∧ F₂.degreeOf j = 0) := by
    -- Decompose `f = A₀ + A₁ * X i + A₂ * X j + A₃ * X i * X j` with `A_r` independent of `i, j`:
    obtain ⟨f0, hf0i, hf1i, hf0le, hf1le, hf_eq⟩ := mv_split_var (hMA i)
    have hMA0j : f0.degreeOf j ≤ 1 := (hf0le j).trans (hMA j)
    have hMA1j : (pderiv i f).degreeOf j ≤ 1 := (hf1le j).trans (hMA j)
    obtain ⟨A₀, hA0j, hA2j, hA0le, hA2le, hf0_eq⟩ := mv_split_var hMA0j
    obtain ⟨A₁, hA1j, hA3j, hA1le, hA3le, hf1_eq⟩ := mv_split_var hMA1j
    set A₂ := pderiv j f0
    set A₃ := pderiv j (pderiv i f)
    have hA0i : A₀.degreeOf i = 0 := by have := (hA0le i).trans hf0i.le; omega
    have hA1i : A₁.degreeOf i = 0 := by have := (hA1le i).trans hf1i.le; omega
    have hA2i : A₂.degreeOf i = 0 := by have := (hA2le i).trans hf0i.le; omega
    have hA3i : A₃.degreeOf i = 0 := by have := (hA3le i).trans hf1i.le; omega
    have hf_decomp : f = A₀ + A₁ * X i + A₂ * X j + A₃ * X i * X j := by
      rw [hf_eq, hf0_eq, hf1_eq]; ring
    have hpd_j : pderiv j f = A₂ + A₃ * X i := by
      have h0A0 : pderiv j A₀ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hA0j)
      have h0A1 : pderiv j A₁ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hA1j)
      have h0A2 : pderiv j A₂ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hA2j)
      have h0A3 : pderiv j A₃ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hA3j)
      rw [hf_decomp, map_add, map_add, map_add, Derivation.leibniz, Derivation.leibniz,
          Derivation.leibniz, Derivation.leibniz,
          pderiv_X, pderiv_X, Pi.single_eq_of_ne hij, Pi.single_eq_same, h0A0, h0A1, h0A2, h0A3]
      simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
    have hpd_ij : pderiv i (pderiv j f) = A₃ := by
      have h0A2 : pderiv i A₂ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hA2i)
      have h0A3 : pderiv i A₃ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hA3i)
      rw [hpd_j, map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, h0A2, h0A3]
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    have hdetA : A₁ * A₂ = A₀ * A₃ := by
      rw [hpd_ij, hf1_eq, hpd_j, hf_decomp] at hdet
      linear_combination hdet
    by_cases hA30 : A₃ = 0
    · rw [hA30, mul_zero] at hdetA
      rcases mul_eq_zero.mp hdetA with hA10 | hA20
      · left; refine ⟨i, degreeOf_zero_of_pderiv_zero ?_⟩
        rw [hf1_eq, hA10, hA30]; simp
      · left; refine ⟨j, degreeOf_zero_of_pderiv_zero ?_⟩
        rw [hpd_j, hA20, hA30]; simp
    · -- `A₃ ≠ 0`! Pick the other two indices `{k, l} = Fin 4 \ {i, j}`:
      obtain ⟨k, l, hki, hkj, hli, hlj, hkl, hall⟩ := exists_other_two_fin4 i j hij
      have hMA_A (Q : MvPolynomial (Fin 4) K) (hQ : ∀ r, Q.degreeOf r ≤ f.degreeOf r) (r : Fin 4) :
          Q.degreeOf r ≤ 1 := (hQ r).trans (hMA r)
      have hA0MA : ∀ r, A₀.degreeOf r ≤ 1 := fun r ↦ ((hA0le r).trans (hf0le r)).trans (hMA r)
      have hA1MA : ∀ r, A₁.degreeOf r ≤ 1 := fun r ↦ ((hA1le r).trans (hf1le r)).trans (hMA r)
      have hA2MA : ∀ r, A₂.degreeOf r ≤ 1 := fun r ↦ ((hA2le r).trans (hf0le r)).trans (hMA r)
      have hA3MA : ∀ r, A₃.degreeOf r ≤ 1 := fun r ↦ ((hA3le r).trans (hf1le r)).trans (hMA r)
      -- Helper: if `u ≠ 0` depends ONLY on `X l` (deg ≤ 1) and `u * f = P₁ * P₂` with `P₁.deg i = 0, P₂.deg j = 0`,
      -- then `f` factors as `F₁ * F₂` with `F₁.deg i = 0, F₂.deg j = 0`!
      have hfinish_u (u P₁ P₂ : MvPolynomial (Fin 4) K)
          (hu_ne : u ≠ 0) (hu_l : u.degreeOf l ≤ 1) (hu_other : ∀ r, r ≠ l → u.degreeOf r = 0)
          (hP1i : P₁.degreeOf i = 0) (hP2j : P₂.degreeOf j = 0)
          (hEq : u * f = P₁ * P₂) :
          ∃ F₁ F₂ : MvPolynomial (Fin 4) K, f = F₁ * F₂ ∧ F₁.degreeOf i = 0 ∧ F₂.degreeOf j = 0 := by
        obtain ⟨a, b, hab⟩ := mv_univariate_of_deg0 hu_l hu_other
        have hdvd : (C a + C b * X l) ∣ P₁ * P₂ := ⟨f, by rw [← hab, hEq]⟩
        rcases dvd_of_linear_univariate_dvd_mul (hab ▸ hu_ne) hdvd with ⟨F₁, hF₁⟩ | ⟨F₂, hF₂⟩
        · rw [← hab] at hF₁
          have hfEq : f = F₁ * P₂ := mul_left_cancel₀ hu_ne (by rw [hEq, hF₁]; ring)
          have hF1i : F₁.degreeOf i = 0 := by
            have hpi0 : pderiv i P₁ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hP1i)
            rw [hF₁, Derivation.leibniz] at hpi0
            have hui0 : pderiv i u = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr (hu_other i hli.symm))
            rw [hui0, smul_zero, add_zero, smul_eq_mul] at hpi0
            exact degreeOf_zero_of_pderiv_zero ((mul_eq_zero.mp hpi0).resolve_left hu_ne)
          exact ⟨F₁, P₂, hfEq, hF1i, hP2j⟩
        · rw [← hab] at hF₂
          have hfEq : f = P₁ * F₂ := mul_left_cancel₀ hu_ne (by rw [hEq, hF₂]; ring)
          have hF2j : F₂.degreeOf j = 0 := by
            have hpj0 : pderiv j P₂ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hP2j)
            rw [hF₂, Derivation.leibniz] at hpj0
            have huj0 : pderiv j u = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr (hu_other j hlj.symm))
            rw [huj0, smul_zero, add_zero, smul_eq_mul] at hpj0
            exact degreeOf_zero_of_pderiv_zero ((mul_eq_zero.mp hpj0).resolve_left hu_ne)
          exact ⟨P₁, F₂, hfEq, hP1i, hF2j⟩
      -- Helper: `degreeOf` of `P + Q * X v` for `r ≠ v`!
      have hdeg_add_mulX (P Q : MvPolynomial (Fin 4) K) (v r : Fin 4) (hrv : r ≠ v)
          (hP : P.degreeOf r = 0) (hQ : Q.degreeOf r = 0) :
          (P + Q * X v).degreeOf r = 0 := by
        have h1 := degreeOf_add_le r P (Q * X v)
        have h2 := degreeOf_mul_le r Q (X v)
        rw [degreeOf_X, ite_eq_right hrv] at h2; omega
      -- Split `A₀, A₁, A₂, A₃` in `X k`: `A_r = u_r + v_r * X k` with `u_r, v_r` depending ONLY on `X l`!
      obtain ⟨u₀, hu0k, hv0k, hu0le, hv0le, hA0k⟩ := mv_split_var (hA0MA k)
      obtain ⟨u₁, hu1k, hv1k, hu1le, hv1le, hA1k⟩ := mv_split_var (hA1MA k)
      obtain ⟨u₂, hu2k, hv2k, hu2le, hv2le, hA2k⟩ := mv_split_var (hA2MA k)
      obtain ⟨u₃, hu3k, hv3k, hu3le, hv3le, hA3k⟩ := mv_split_var (hA3MA k)
      set v₀ := pderiv k A₀; set v₁ := pderiv k A₁; set v₂ := pderiv k A₂; set v₃ := pderiv k A₃
      have honly_l (Q : MvPolynomial (Fin 4) K) (hQi : Q.degreeOf i = 0) (hQj : Q.degreeOf j = 0)
          (hQk : Q.degreeOf k = 0) : ∀ r, r ≠ l → Q.degreeOf r = 0 := fun r hrl ↦ by
        rcases hall r with rfl | rfl | rfl | rfl
        · exact hQi
        · exact hQj
        · exact hQk
        · exact absurd rfl hrl
      have hdeg_only (Q A : MvPolynomial (Fin 4) K) (hQle : ∀ r, Q.degreeOf r ≤ A.degreeOf r)
          (hAi : A.degreeOf i = 0) (hAj : A.degreeOf j = 0) (hQk : Q.degreeOf k = 0) :
          ∀ r, r ≠ l → Q.degreeOf r = 0 :=
        honly_l Q (by have := (hQle i).trans hAi.le; omega) (by have := (hQle j).trans hAj.le; omega) hQk
      -- Equate coefficients of `(X k)^2, X k, 1` in `A₁ * A₂ = A₀ * A₃`:
      have hcoeff_k : v₁ * v₂ = v₀ * v₃ ∧ u₁ * v₂ + v₁ * u₂ = u₀ * v₃ + v₀ * u₃ ∧ u₁ * u₂ = u₀ * u₃ := by
        have heq_t (t : K) (y : Fin 4 → K) :
            (eval y u₁ + eval y v₁ * t) * (eval y u₂ + eval y v₂ * t) =
            (eval y u₀ + eval y v₀ * t) * (eval y u₃ + eval y v₃ * t) := by
          have h1 := congrArg (eval (Function.update y k t)) hdetA
          rw [hA0k, hA1k, hA2k, hA3k] at h1
          simp only [map_mul, map_add, eval_X, Function.update_self] at h1
          have hupd (Q : MvPolynomial (Fin 4) K) (hQk : Q.degreeOf k = 0) :
              eval (Function.update y k t) Q = eval y Q := by
            have e1 := eval_update_of_degreeOf_le_one (by rw [hQk]; omega) y t
            have e2 := eval_update_of_degreeOf_le_one (by rw [hQk]; omega) y (y k)
            rw [Function.update_eq_self] at e2
            have hp0 : pderiv k Q = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hQk)
            rw [hp0, map_zero] at e1 e2; linear_combination e1 - e2
          rwa [hupd u₀ hu0k, hupd v₀ hv0k, hupd u₁ hu1k, hupd v₁ hv1k,
               hupd u₂ hu2k, hupd v₂ hv2k, hupd u₃ hu3k, hupd v₃ hv3k] at h1
        refine ⟨?_, ?_, ?_⟩
        · apply mv_eq_of_eval_eq'; intro y
          have h0 := heq_t 0 y; have h1 := heq_t 1 y; have h2 := heq_t 2 y
          simp only [map_mul]; linear_combination (h2 - 2 * h1 + h0) / 2
        · apply mv_eq_of_eval_eq'; intro y
          have h0 := heq_t 0 y; have h1 := heq_t 1 y; have h2 := heq_t 2 y
          simp only [map_add, map_mul]; linear_combination (-h2 + 4 * h1 - 3 * h0) / 2
        · apply mv_eq_of_eval_eq'; intro y
          have h0 := heq_t 0 y; simp only [map_mul]; linear_combination h0
      by_cases hv30 : v₃ = 0
      · -- `A₃ = u₃` depends ONLY on `X l`! Use `A₃ * f = (A₁ + A₃ * X j) * (A₂ + A₃ * X i)`!
        have hu3_ne : u₃ ≠ 0 := fun h0 ↦ hA30 (by rw [hA3k, h0, hv30]; simp)
        have hEq_f : u₃ * f = (A₁ + A₃ * X j) * (A₂ + A₃ * X i) := by
          have hA3u : A₃ = u₃ := by rw [hA3k, hv30]; simp
          rw [hf_decomp, ← hA3u]; linear_combination -hdetA
        right
        exact hfinish_u u₃ (A₁ + A₃ * X j) (A₂ + A₃ * X i) hu3_ne ((hu3le l).trans (hA3MA l))
          (hdeg_only u₃ A₃ hu3le hA3i hA3j hu3k)
          (hdeg_add_mulX A₁ A₃ j i hij hA1i hA3i)
          (hdeg_add_mulX A₂ A₃ i j hij.symm hA2j hA3j) hEq_f
      · -- `v₃ ≠ 0`!
        by_cases hv10 : v₁ = 0
        · -- `v₀ = 0` from `v₁ * v₂ = v₀ * v₃`; if `u₁ = 0` then `A₁ = 0` (`A₃ * f` wait: `A₀ * A₃ = 0 → A₀ = 0`);
          have hv00 : v₀ = 0 := (mul_eq_zero.mp (by rw [← hcoeff_k.1, hv10, zero_mul])).resolve_right hv30
          by_cases hu10 : u₁ = 0
          · -- `A₁ = 0` → `A₀ * A₃ = 0 → A₀ = 0`, so `f = (A₂ + A₃ * X i) * X j`!
            have hA10 : A₁ = 0 := by rw [hA1k, hu10, hv10]; simp
            have hA00 : A₀ = 0 := (mul_eq_zero.mp (by rw [← hdetA, hA10, zero_mul])).resolve_right hA30
            right; refine ⟨X j, A₂ + A₃ * X i, ?_, by rw [degreeOf_X, ite_eq_right hij],
              hdeg_add_mulX A₂ A₃ i j hij.symm hA2j hA3j⟩
            rw [hf_decomp, hA00, hA10]; ring
          · -- `u₁ ≠ 0`: `u₁ * A₂ = u₀ * A₃` so `u₁ * f = (u₁ + A₃ * X j) * (u₀ + u₁ * X i)`!
            have hA1u : A₁ = u₁ := by rw [hA1k, hv10]; simp
            have hA0u : A₀ = u₀ := by rw [hA0k, hv00]; simp
            have hEq_f : u₁ * f = (u₁ + A₃ * X j) * (u₀ + u₁ * X i) := by
              rw [hf_decomp, hA1u, hA0u]
              have h12 : u₁ * A₂ = u₀ * A₃ := by rw [← hA1u, ← hA0u]; exact hdetA
              linear_combination X j * h12
            right
            exact hfinish_u u₁ (u₁ + A₃ * X j) (u₀ + u₁ * X i) hu10 ((hu1le l).trans (hA1MA l))
              (hdeg_only u₁ A₁ hu1le hA1i hA1j hu1k)
              (hdeg_add_mulX u₁ A₃ j i hij (by have := (hu1le i).trans hA1i.le; omega) hA3i)
              (hdeg_add_mulX u₀ u₁ i j hij.symm (by have := (hu0le j).trans hA0j.le; omega)
                (by have := (hu1le j).trans hA1j.le; omega)) hEq_f
        · by_cases hv20 : v₂ = 0
          · -- Symmetric: `v₀ = 0`; if `u₂ = 0` then `A₀ = 0`, else `u₂ * f = (u₀ + u₂ * X j) * (u₂ + A₃ * X i)`!
            have hv00 : v₀ = 0 := (mul_eq_zero.mp (by rw [← hcoeff_k.1, hv20, mul_zero])).resolve_right hv30
            by_cases hu20 : u₂ = 0
            · have hA20 : A₂ = 0 := by rw [hA2k, hu20, hv20]; simp
              have hA00 : A₀ = 0 := (mul_eq_zero.mp (by rw [← hdetA, hA20, mul_zero])).resolve_right hA30
              right; refine ⟨A₁ + A₃ * X j, X i, ?_, hdeg_add_mulX A₁ A₃ j i hij hA1i hA3i,
                by rw [degreeOf_X, ite_eq_right hij.symm]⟩
              rw [hf_decomp, hA00, hA20]; ring
            · have hA2u : A₂ = u₂ := by rw [hA2k, hv20]; simp
              have hA0u : A₀ = u₀ := by rw [hA0k, hv00]; simp
              have hEq_f : u₂ * f = (u₀ + u₂ * X j) * (u₂ + A₃ * X i) := by
                rw [hf_decomp, hA2u, hA0u]
                have h12 : A₁ * u₂ = u₀ * A₃ := by rw [← hA2u, ← hA0u]; exact hdetA
                linear_combination X i * h12
              right
              exact hfinish_u u₂ (u₀ + u₂ * X j) (u₂ + A₃ * X i) hu20 ((hu2le l).trans (hA2MA l))
                (hdeg_only u₂ A₂ hu2le hA2i hA2j hu2k)
                (hdeg_add_mulX u₀ u₂ j i hij (by have := (hu0le i).trans hA0i.le; omega)
                  (by have := (hu2le i).trans hA2i.le; omega))
                (hdeg_add_mulX u₂ A₃ i j hij.symm (by have := (hu2le j).trans hA2j.le; omega) hA3j) hEq_f
          · -- All four `v₀, v₁, v₂, v₃ ≠ 0`! From `v₁ v₂ = v₀ v₃`, `u₁ v₂ + v₁ u₂ = u₀ v₃ + v₀ u₃`, `u₁ u₂ = u₀ u₃`,
            -- check `(u₀ v₁ - u₁ v₀) * (u₀ v₂ - u₂ v₀) = 0`!
            have hdisc : (u₀ * v₁ - u₁ * v₀) * (u₀ * v₂ - u₂ * v₀) = 0 := by
              linear_combination u₀ ^ 2 * hcoeff_k.1 - u₀ * v₀ * hcoeff_k.2.1 + v₀ ^ 2 * hcoeff_k.2.2
            rcases mul_eq_zero.mp hdisc with h01 | h02
            · -- `u₀ * v₁ = u₁ * v₀`, hence `v₁ * A₀ = v₀ * A₁`, and `v₁ * A₂ = v₀ * A₃`,
              -- so `v₁ * f = (A₁ + A₃ * X j) * (v₀ + v₁ * X i)`!
              have hA1_ne : A₁ ≠ 0 := fun h0 ↦ hv10 (by rw [show v₁ = pderiv k A₁ from rfl, h0, map_zero])
              have hvA0 : v₁ * A₀ = v₀ * A₁ := by
                rw [hA0k, hA1k]; linear_combination h01
              have hvA2 : v₁ * A₂ = v₀ * A₃ := by
                have hm : A₁ * (v₁ * A₂ - v₀ * A₃) = 0 := by
                  linear_combination v₁ * hdetA + A₃ * hvA0
                exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hA1_ne)
              have hEq_f : v₁ * f = (A₁ + A₃ * X j) * (v₀ + v₁ * X i) := by
                rw [hf_decomp]; linear_combination hvA0 + X j * hvA2
              right
              exact hfinish_u v₁ (A₁ + A₃ * X j) (v₀ + v₁ * X i) hv10 ((hv1le l).trans (hA1MA l))
                (hdeg_only v₁ A₁ hv1le hA1i hA1j hv1k)
                (hdeg_add_mulX A₁ A₃ j i hij hA1i hA3i)
                (hdeg_add_mulX v₀ v₁ i j hij.symm (by have := (hv0le j).trans hA0j.le; omega)
                  (by have := (hv1le j).trans hA1j.le; omega)) hEq_f
            · -- Symmetric: `u₀ * v₂ = u₂ * v₀`, so `v₂ * f = (v₀ + v₂ * X j) * (A₂ + A₃ * X i)`!
              have hA2_ne : A₂ ≠ 0 := fun h0 ↦ hv20 (by rw [show v₂ = pderiv k A₂ from rfl, h0, map_zero])
              have hvA0 : v₂ * A₀ = v₀ * A₂ := by
                rw [hA0k, hA2k]; linear_combination h02
              have hvA1 : v₂ * A₁ = v₀ * A₃ := by
                have hm : A₂ * (v₂ * A₁ - v₀ * A₃) = 0 := by
                  linear_combination v₂ * hdetA + A₃ * hvA0
                exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hA2_ne)
              have hEq_f : v₂ * f = (v₀ + v₂ * X j) * (A₂ + A₃ * X i) := by
                rw [hf_decomp]; linear_combination hvA0 + X i * hvA1
              right
              exact hfinish_u v₂ (v₀ + v₂ * X j) (A₂ + A₃ * X i) hv20 ((hv2le l).trans (hA2MA l))
                (hdeg_only v₂ A₂ hv2le hA2i hA2j hv2k)
                (hdeg_add_mulX v₀ v₂ j i hij (by have := (hv0le i).trans hA0i.le; omega)
                  (by have := (hv2le i).trans hA2i.le; omega))
                (hdeg_add_mulX A₂ A₃ i j hij.symm hA2j hA3j) hEq_f
  rcases hfact_or_deg0 with ⟨q, hfq⟩ | ⟨F₁, F₂, hEq, hF1i, hF2j⟩
  · right; exact ⟨q, f, 1, 0, hfq, hMA, hdiag, hne, by simp, by simp⟩
  · -- `f = F₁ * F₂` with `F₁.degreeOf i = 0`, `F₂.degreeOf j = 0`, and disjoint variable supports!
    have hF1_ne : F₁ ≠ 0 := left_ne_zero_of_mul (hEq ▸ hne)
    have hF2_ne : F₂ ≠ 0 := right_ne_zero_of_mul (hEq ▸ hne)
    -- Helper: handle a factor `G` with `f = G * H`, `G ≠ 0`, `H ≠ 0`, `∀ c, eval (fun _ ↦ c) G = 0`, `G.degreeOf q = 0`:
    have hof_diag_factor (G H : MvPolynomial (Fin 4) K) (hGH : f = G * H)
        (hGne : G ≠ 0) (hHne : H ≠ 0) (hGdiag : ∀ c, eval (fun _ ↦ c) G = 0)
        (hdisj : ∀ m : Fin 4, G.degreeOf m = 0 ∨ H.degreeOf m = 0)
        (hGMA : ∀ m : Fin 4, G.degreeOf m ≤ 1) (hHMA : ∀ m : Fin 4, H.degreeOf m ≤ 1)
        (q₀ : Fin 4) (hGq₀ : G.degreeOf q₀ = 0) :
        (∃ (a b : Fin 4) (H' : MvPolynomial (Fin 4) K), a < b ∧
          H'.degreeOf a = 0 ∧ H'.degreeOf b = 0 ∧ (∀ m, H'.degreeOf m ≤ 1) ∧ H' ≠ 0 ∧
          f = (X a - X b) * H') ∨
        (∃ (q : Fin 4) (G' : MvPolynomial (Fin 4) K) (α β : K),
          G'.degreeOf q = 0 ∧ (∀ m, G'.degreeOf m ≤ 1) ∧ (∀ c : K, eval (fun _ ↦ c) G' = 0) ∧
          G' ≠ 0 ∧ C α + C β * X q ≠ 0 ∧ f = G' * (C α + C β * X q)) := by
      -- Count how many variables `H` depends on (`S_H := {r | H.degreeOf r ≠ 0}`):
      by_cases hH_one : ∀ r : Fin 4, r ≠ q₀ → H.degreeOf r = 0
      · -- `H` depends ONLY on `q₀` (`H = C α + C β * X q₀`)!
        obtain ⟨α, β, hHab⟩ := mv_univariate_of_deg0 (hHMA q₀) hH_one
        right; exact ⟨q₀, G, α, β, hGq₀, hGMA, hGdiag, hGne, hHab ▸ hHne, hHab ▸ hGH⟩
      · -- `H` depends on some `r₁ ≠ q₀`, so by `hdisj`, `G.degreeOf r₁ = 0` AND `G.degreeOf q₀ = 0`!
        push Not at hH_one; obtain ⟨r₁, hr₁ne, hHr₁⟩ := hH_one
        have hGr₁ : G.degreeOf r₁ = 0 := (hdisj r₁).resolve_right hHr₁
        -- Therefore `G` depends ONLY on the remaining two variables `{a, b} = Fin 4 \ {q₀, r₁}` (`a < b`)!
        obtain ⟨a, b, hab, haq, har, hbq, hbr, hall4⟩ := exists_other_two_lt_fin4 q₀ r₁ hr₁ne
        -- Write `G = (X a - X b) * c` (since `G` is multiaffine in `{a, b}` and `G(c, c) = 0`!):
        have hGvan : ∀ y : Fin 4 → K, y b = y a → eval y G = 0 := by
          intro y hy
          have hstep (r : Fin 4) (h0 : G.degreeOf r = 0) (u : Fin 4 → K) (t : K) :
              eval (Function.update u r t) G = eval u G := by
            have e1 := eval_update_of_degreeOf_le_one (by rw [h0]; omega) u t
            have e2 := eval_update_of_degreeOf_le_one (by rw [h0]; omega) u (u r)
            rw [Function.update_eq_self] at e2
            have hp0 : pderiv r G = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr h0)
            rw [hp0, map_zero] at e1 e2; linear_combination e1 - e2
          have heq : Function.update (Function.update y q₀ (y a)) r₁ (y a) = fun _ ↦ y a := by
            funext r; rcases hall4 r with rfl | rfl | rfl | rfl
            · rw [Function.update_of_ne har, Function.update_of_ne haq]
            · rw [Function.update_of_ne hbr, Function.update_of_ne hbq, hy]
            · rw [Function.update_of_ne hr₁ne.symm, Function.update_self]
            · rw [Function.update_self]
          rw [← hstep q₀ hGq₀ y (y a), ← hstep r₁ hGr₁ _ (y a), heq, hGdiag (y a)]
        -- `G = (X a - X b) * G₀` with `G₀.degreeOf a = G₀.degreeOf b = 0`:
        obtain ⟨G₀, hG0a, hG0b, _, hG_eq⟩ := eq_sub_mul_of_vanish_eq hGMA (ne_of_lt hab) hGvan
        have hG0_ne : G₀ ≠ 0 := right_ne_zero_of_mul (hG_eq ▸ hGne)
        -- `G₀` is a nonzero constant `C c` (since `G₀` has degree 0 in `a, b, q₀, r₁`!):
        have hG0_const : ∀ r : Fin 4, G₀.degreeOf r = 0 := by
          have hne_ab : (X a - X b : MvPolynomial (Fin 4) K) ≠ 0 := fun h0' ↦ by
            have := congrArg (eval (Function.update (0 : Fin 4 → K) a 1)) h0'
            simp [(ne_of_lt hab).symm] at this
          intro r; rcases hall4 r with rfl | rfl | hrq | hrr
          · exact hG0a
          · exact hG0b
          · subst hrq
            have hpd : pderiv r G = (X a - X b) * pderiv r G₀ := by
              rw [hG_eq, Derivation.leibniz, map_sub, pderiv_X, pderiv_X,
                  Pi.single_eq_of_ne haq, Pi.single_eq_of_ne hbq, sub_self, smul_zero, add_zero, smul_eq_mul]
            have h0 : pderiv r G = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hGq₀)
            rw [h0] at hpd
            exact degreeOf_zero_of_pderiv_zero ((mul_eq_zero.mp hpd.symm).resolve_left hne_ab)
          · subst hrr
            have hpd : pderiv r G = (X a - X b) * pderiv r G₀ := by
              rw [hG_eq, Derivation.leibniz, map_sub, pderiv_X, pderiv_X,
                  Pi.single_eq_of_ne har, Pi.single_eq_of_ne hbr, sub_self, smul_zero, add_zero, smul_eq_mul]
            have h0 : pderiv r G = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hGr₁)
            rw [h0] at hpd
            exact degreeOf_zero_of_pderiv_zero ((mul_eq_zero.mp hpd.symm).resolve_left hne_ab)
        -- `G.degreeOf a = 1` and `G.degreeOf b = 1` (since `G = (X a - X b) * G₀`, `G₀ ≠ 0`, `G₀.degreeOf = 0`):
        have hGa1 : G.degreeOf a ≠ 0 := fun h0 ↦ hG0_ne (by
          have hp0 : pderiv a G = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr h0)
          have hpG0 : pderiv a G₀ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hG0a)
          rw [hG_eq, Derivation.leibniz, map_sub, pderiv_X, pderiv_X, Pi.single_eq_same,
              Pi.single_eq_of_ne (ne_of_lt hab).symm, hpG0] at hp0
          simpa [smul_eq_mul] using hp0)
        have hGb1 : G.degreeOf b ≠ 0 := fun h0 ↦ hG0_ne (by
          have hp0 : pderiv b G = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr h0)
          have hpG0 : pderiv b G₀ = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hG0b)
          rw [hG_eq, Derivation.leibniz, map_sub, pderiv_X, pderiv_X, Pi.single_eq_of_ne (ne_of_lt hab),
              Pi.single_eq_same, hpG0] at hp0
          simpa [smul_eq_mul] using hp0)
        have hHa0 : H.degreeOf a = 0 := (hdisj a).resolve_left hGa1
        have hHb0 : H.degreeOf b = 0 := (hdisj b).resolve_left hGb1
        left; refine ⟨a, b, G₀ * H, hab, ?_, ?_, ?_, mul_ne_zero hG0_ne hHne, by rw [hGH, hG_eq]; ring⟩
        · have := degreeOf_mul_le a G₀ H; omega
        · have := degreeOf_mul_le b G₀ H; omega
        · intro m; have := degreeOf_mul_le m G₀ H; rw [hG0_const m, zero_add] at this; exact this.trans (hHMA m)
    -- Apply `degreeOf_add_le_degreeOf_mul` and `eval_eq_zero_of_mul_eq_zero_factor`!
    have hsum_le (m : Fin 4) : F₁.degreeOf m + F₂.degreeOf m ≤ 1 :=
      (degreeOf_add_le_degreeOf_mul hF1_ne hF2_ne m).trans (hEq ▸ hMA m)
    have hdisj : ∀ m : Fin 4, F₁.degreeOf m = 0 ∨ F₂.degreeOf m = 0 := fun m ↦ by
      have := hsum_le m; omega
    have hF1MA (m : Fin 4) : F₁.degreeOf m ≤ 1 := by have := hsum_le m; omega
    have hF2MA (m : Fin 4) : F₂.degreeOf m ≤ 1 := by have := hsum_le m; omega
    rcases eval_eq_zero_of_mul_eq_zero_factor (hEq ▸ hdiag) with h1 | h2
    · exact hof_diag_factor F₁ F₂ hEq hF1_ne hF2_ne h1 hdisj hF1MA hF2MA i hF1i
    · exact hof_diag_factor F₂ F₁ (by rw [hEq, mul_comm]) hF2_ne hF1_ne h2
        (fun m ↦ (hdisj m).symm) hF2MA hF1MA j hF2j

end NonK4Factorization

end IntegrableSystems.BHCC.GlobalO1LevelProp
