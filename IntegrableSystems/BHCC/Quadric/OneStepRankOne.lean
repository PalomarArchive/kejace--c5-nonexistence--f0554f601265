module

public import IntegrableSystems.BHCC.Quadric.OneStepSetup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Rank-one exclusion and quadratic factorization for one-step quadrics (`ONE`)

This module proves `exists_F_of_constGrad`, completing the constant-gradient reduction for
irreducible, consistent multiaffine quadrics with the literal one-step Hamming-layer form:
* In the rank `≥ 2` branch (`L_i ≠ 0` and `L_j` not a scalar multiple of `L_i`), the order-3
  cross identity `L_i * Q_j = L_j * Q_i` yields a single homogeneous linear form `F` with
  `Q_i = L_i * F` for all `i : Fin 5`;
* In the rank `= 1` branch with nonzero singleton block `M₁ = I - B(r) C(p) ≠ 0`, the adjacent
  row differences force either `∀ n, r_n p_n = 1` (reciprocal rank-one branch) or a unique defect
  `s : Fin 4` with `1 - r_s p_s ≠ 0` (single-defect rank-one branch);
* Both rank-one subbranches contradict `Irreducible P` and `Consistent5 (polyFn P)` — via a unified
  factorization contradiction from `Ahat ∣ Q`, the hyperplane-image lemma for zero pivots with a
  3×3 minor witness, direction-order reversal `revDirPoly` reducing `s ∈ {2, 3}` to `s ∈ {0, 1}`,
  a coordinate-free weight-2 derivative contradiction for vanishing pair gradients, and a two-pair
  hypergraph connectivity + Euler-identity argument for nonzero pair gradients in the reciprocal case.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric.OneStep

open Cube MvPolynomial Function Matrix

private theorem C_toE_ne_zero {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    (C (toE x) : DevRing K) ≠ 0 := by
  intro h
  have h1 : toE x = 0 := MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using h)
  exact hx (toE_injective (by simpa using h1))

private theorem removeNth_singInit_eq' (j m : Fin 5) (hjm : j ≠ m) :
    (Fin.removeNth j (singInit m).val : Vertex 4) = singV (ell j m) := by
  revert j m; decide

private theorem weight_insertNth_zero_true (v : Vertex 4) :
    weight (Fin.insertNth 0 true v : Vertex 5) = weight v + 1 := by
  revert v; decide

private theorem sum_C_neg_sum_mul_X {σ ι F : Type*} [CommRing F] [Fintype σ] [Fintype ι]
    (f : σ → ι → F) :
    ∑ N : σ, C (-∑ j : ι, f N j) * X N = -∑ j : ι, ∑ N : σ, C (f N j) * X N := by
  have hpt (N : σ) : C (-∑ j : ι, f N j) * X N = -(∑ j : ι, C (f N j) * X N) := by
    rw [map_neg, map_sum, ← neg_mul_eq_neg_mul, Finset.sum_mul]
  calc ∑ N : σ, C (-∑ j : ι, f N j) * X N
      = ∑ N : σ, -(∑ j : ι, C (f N j) * X N) := Finset.sum_congr rfl fun N _ ↦ hpt N
    _ = -∑ N : σ, ∑ j : ι, C (f N j) * X N := by rw [Finset.sum_neg_distrib]
    _ = -∑ j : ι, ∑ N : σ, C (f N j) * X N := congrArg (- ·) Finset.sum_comm

/-! ## Section 1: Linear/quadratic helpers and the rank ≥ 2 case -/

section LinearQuadHelpers

variable {K : Type*} [Field K]

/-- Partial derivatives on `MvPolynomial` commute. -/
private theorem pderiv_comm {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (M N : σ) (p : MvPolynomial σ R) :
    pderiv M (pderiv N p) = pderiv N (pderiv M p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, ih, Pi.single_apply]
    split_ifs <;> simp_all <;> ring

/-- Every `ZForm g j` is homogeneous linear. -/
private theorem ZForm_eq_sum_single (g : Vertex 4 → LayerField K) (j : Fin 5) :
    ZForm g j = ∑ M : Cube.InitialVertex 4,
      C ((ZForm g j).coeff (Finsupp.single M 1)) * X M := by
  classical
  have hZ : ∃ c : Cube.InitialVertex 4 → LayerField K, ZForm g j = ∑ M, C (c M) * X M := by
    refine ⟨fun M ↦ if M.val j = false then -g (Fin.removeNth j M.val) else 0, ?_⟩
    rw [ZForm, ← Finset.sum_neg_distrib]
    have hrhs : ∑ M : Cube.InitialVertex 4,
        C (if M.val j = false then -g (Fin.removeNth j M.val) else 0) * X M =
        ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ M.val j = false),
          -(C (g (Fin.removeNth j M.val)) * X M) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      split_ifs
      · rw [map_neg]; ring
      · simp
    rw [hrhs]
    refine Finset.sum_bij
      (fun v _ ↦ ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun v₁ _ v₂ _ heq ↦ Subtype.ext (by
        have h' := congrArg (Fin.removeNth j) (congrArg Subtype.val heq)
        simpa using h'))
      (fun M hM ↦ by
        have hMj := (Finset.mem_filter.mp hM).2
        refine ⟨⟨Fin.removeNth j M.val, removeNth_ne_top M j hMj⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
        rw [← hMj, Fin.insertNth_self_removeNth])
      (fun v _ ↦ by simp)
  rcases hZ with ⟨c, hc⟩
  rw [hc]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  rw [coeff_sum, Finset.sum_eq_single M]
  · simp
  · intro N _ hNM
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
      have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
      rw [Finsupp.single_eq_of_ne hNM.symm, Finsupp.single_eq_same] at h1
      exact zero_ne_one h1
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ M) hm

/-- Every `UForm g i v` is homogeneous linear. -/
private theorem UForm_eq_sum_single (g : Vertex 4 → LayerField K) (i : Fin 5) (v : Vertex 4) :
    ∃ c : Cube.InitialVertex 4 → LayerField K,
      UForm g i v = ∑ M : Cube.InitialVertex 4, C (c M) * X M := by
  classical
  unfold UForm
  split_ifs with hw hv
  · refine ⟨fun M ↦ if M = ⟨Fin.insertNth i true v, hw⟩ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨Fin.insertNth i true v, hw⟩]
    · simp
    · intro M _ hM; simp [hM]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · exact ⟨0, by simp⟩
  · exact ⟨_, ZForm_eq_sum_single g _⟩

/-- Coefficient extraction for a homogeneous linear polynomial `∑ M, C (c M) * X M`. -/
private theorem coeff_single_sum_linear {σ F : Type*} [CommSemiring F] [Fintype σ] [DecidableEq σ]
    (c : σ → F) (M : σ) :
    (∑ N : σ, C (c N) * X N).coeff (Finsupp.single M 1) = c M := by
  rw [coeff_sum, Finset.sum_eq_single M]
  · simp
  · intro N _ hNM
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
      have h1 := congrArg (fun f : σ →₀ ℕ ↦ f M) he
      rw [Finsupp.single_eq_of_ne hNM.symm, Finsupp.single_eq_same] at h1
      exact zero_ne_one h1
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ M) hm

/-- Partial derivative of a homogeneous linear polynomial. -/
private theorem pderiv_sum_linear {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (c : σ → F) (M : σ) :
    pderiv M (∑ N : σ, C (c N) * X N) = C (c M) := by
  rw [map_sum, Finset.sum_eq_single M]
  · simp []
  · intro N _ hNM
    simp [pderiv_X, hNM]
  · intro hm; exact absurd (Finset.mem_univ M) hm

/-- `eval₂` of `Q_poly P` at homogeneous linear forms is homogeneous quadratic. -/
private theorem eval₂_Q_poly_isHomogQuad {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (f : K →+* F) (P : MvPolynomial (Vertex 4) K) (U : Vertex 4 → MvPolynomial σ F)
    (hU : ∀ v, ∃ c : σ → F, U v = ∑ M : σ, C (c M) * X M) :
    ∃ q : σ → σ → F,
      eval₂ (C.comp f) U (Q_poly P) = ∑ M : σ, ∑ N : σ, C (q M N) * X M * X N := by
  classical
  choose c hc using hU
  refine ⟨fun M N ↦
    ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        f (quadCoeff P u v) * c u M * c v N, ?_⟩
  simp only [Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply]
  have hterm (u v : Vertex 4) :
      C (f (quadCoeff P u v)) * U u * U v =
        ∑ M : σ, ∑ N : σ, C (f (quadCoeff P u v) * c u M * c v N) * X M * X N := by
    rw [hc u, hc v]
    calc C (f (quadCoeff P u v)) * (∑ M : σ, C (c u M) * X M) * (∑ N : σ, C (c v N) * X N)
        = (∑ M : σ, C (f (quadCoeff P u v) * c u M) * X M) * (∑ N : σ, C (c v N) * X N) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun M _ ↦ by rw [← mul_assoc, ← map_mul]
      _ = ∑ M : σ, (C (f (quadCoeff P u v) * c u M) * X M) * (∑ N : σ, C (c v N) * X N) :=
            Finset.sum_mul _ _ _
      _ = ∑ M : σ, ∑ N : σ, C (f (quadCoeff P u v) * c u M * c v N) * X M * X N := by
            refine Finset.sum_congr rfl fun M _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun N _ ↦ by simp only [map_mul]; ring
  simp_rw [hterm]
  have hswap1 :
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          ∑ M : σ, ∑ N : σ, C (f (quadCoeff P u v) * c u M * c v N) * X M * X N =
      ∑ M : σ, ∑ N : σ,
        ∑ u ∈ Finset.univ.filter (· ≠ top4V),
          ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            C (f (quadCoeff P u v) * c u M * c v N) * X M * X N := by
    have hs1 : ∀ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          ∑ M : σ, ∑ N : σ, C (f (quadCoeff P u v) * c u M * c v N) * X M * X N =
        ∑ M : σ, ∑ N : σ,
          ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            C (f (quadCoeff P u v) * c u M * c v N) * X M * X N := by
      intro u _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hs1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ ?_
  simp only [map_sum, Finset.sum_mul]

/-- Partial derivative chain rule for `eval₂ (C.comp f) U (Q_poly P)`. -/
private theorem pderiv_eval₂_Q_poly {σ F : Type*} [CommRing F] [DecidableEq σ]
    (f : K →+* F) (P : MvPolynomial (Vertex 4) K) (U : Vertex 4 → MvPolynomial σ F) (M : σ) :
    pderiv M (eval₂ (C.comp f) U (Q_poly P)) =
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (· ≠ top4V),
          C (f (quadCoeff P u v)) * U u * pderiv M (U v) := by
  classical
  simp only [Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, map_sum]
  have hterm (u v : Vertex 4) :
      pderiv M (C (f (quadCoeff P u v)) * U u * U v) =
        C (f (quadCoeff P u v)) * U v * pderiv M (U u) +
        C (f (quadCoeff P u v)) * U u * pderiv M (U v) := by
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Reindex the first sum by swapping u and v
  have hswap :
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (f (quadCoeff P u v)) * U v * pderiv M (U u) =
      ∑ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u),
          C (f (quadCoeff P u v)) * U u * pderiv M (U v) := by
    have h1 : ∀ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (f (quadCoeff P u v)) * U v * pderiv M (U u) =
        ∑ v ∈ Finset.univ.filter (· ≠ top4V),
          if Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v then
            C (f (quadCoeff P u v)) * U v * pderiv M (U u) else 0 := by
      intro u _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp []
    have h2 : ∀ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u),
          C (f (quadCoeff P u v)) * U u * pderiv M (U v) =
        ∑ v ∈ Finset.univ.filter (· ≠ top4V),
          if Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u then
            C (f (quadCoeff P u v)) * U u * pderiv M (U v) else 0 := by
      intro u _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp []
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [quadCoeff_symm P v u]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hpart : (Finset.univ.filter (· ≠ top4V) : Finset (Vertex 4)) =
      insert u (Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u) ∪
        Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hvt
      by_cases hvu : v = u
      · left; exact hvu
      · right
        rcases lt_or_gt_of_ne (fun h ↦ hvu ((Fintype.equivFin (Vertex 4)).injective h)) with hlt | hgt
        · left; exact ⟨hvt, hlt⟩
        · right; exact ⟨hvt, hgt⟩
    · rintro (rfl | ⟨hvt, _⟩ | ⟨hvt, _⟩)
      · exact (Finset.mem_filter.mp hu).2
      · exact hvt
      · exact hvt
  have hnotmem : u ∉
      Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u) ∪
      Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) := by
    simp
  have hdisj : Disjoint
      (Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u))
      (Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v)) := by
    rw [Finset.disjoint_filter]; intro v _ h1 h2; exact lt_asymm h1.2 h2.2
  rw [hpart, Finset.sum_insert hnotmem, Finset.sum_union hdisj, quadCoeff_self, map_zero, map_zero,
    zero_mul, zero_mul, zero_add]

/-- Euler's identity for homogeneous degree-2 polynomials: `∑ M, X M * pderiv M G = 2 * G`. -/
private theorem euler_homog_quad {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (q : σ → σ → F) :
    ∑ K : σ, X K * pderiv K (∑ M : σ, ∑ N : σ, C (q M N) * X M * X N) =
      2 * ∑ M : σ, ∑ N : σ, C (q M N) * X M * X N := by
  have hterm (K M N : σ) :
      X K * pderiv K (C (q M N) * X M * X N) =
        (if K = N then C (q M N) * X M * X N else 0) +
        (if K = M then C (q M N) * X M * X N else 0) := by
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_X, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [Pi.single_apply]
    by_cases h1 : K = N
    · subst h1
      by_cases h2 : K = M
      · subst h2; simp; ring
      · simp [h2, Ne.symm h2]; ring
    · by_cases h2 : K = M
      · subst h2; simp [h1, Ne.symm h1]; ring
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp_rw [map_sum, Finset.mul_sum, hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Elementary linear-divides-quadratic lemma (no UFD needed): if `L₁, L₂` are linearly
independent homogeneous linear forms, `Q₁` is homogeneous quadratic, and `L₁ * Q₂ = L₂ * Q₁`,
then `Q₁ = L₁ * F` for a homogeneous linear form `F`. -/
private theorem linear_dvd_quad_of_cross {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {L₁ L₂ Q₁ Q₂ : MvPolynomial σ F}
    (c₁ c₂ : σ → F) (q₁ : σ → σ → F)
    (hL1 : L₁ = ∑ M : σ, C (c₁ M) * X M)
    (hL2 : L₂ = ∑ M : σ, C (c₂ M) * X M)
    (hQ1 : Q₁ = ∑ M : σ, ∑ N : σ, C (q₁ M N) * X M * X N)
    (hL1_ne : L₁ ≠ 0)
    (h_indep : ∀ t : F, L₂ ≠ C t * L₁)
    (hcross : L₁ * Q₂ = L₂ * Q₁) :
    ∃ f : σ → F, Q₁ = L₁ * ∑ M : σ, C (f M) * X M := by
  have hex : ∃ M₀ : σ, c₁ M₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hL1_ne; rw [hL1]; simp [hall]
  obtain ⟨M₀, hM₀⟩ := hex
  set r : σ → F := fun M ↦ if M = M₀ then 0 else -(c₁ M / c₁ M₀)
  set R : MvPolynomial σ F := ∑ M : σ, C (r M) * X M
  have hL1_fac : L₁ = C (c₁ M₀) * (X M₀ - R) := by
    have hR : R = ∑ M ∈ Finset.univ.erase M₀, C (-(c₁ M / c₁ M₀)) * X M := by
      dsimp only [R]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M₀)]
      simp only [r, ite_true, map_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      simp [Finset.ne_of_mem_erase hM]
    rw [hL1, ← Finset.add_sum_erase _ _ (Finset.mem_univ M₀), hR, mul_sub, Finset.mul_sum]
    have hsum : -(∑ M ∈ Finset.univ.erase M₀, C (c₁ M₀) * (C (-(c₁ M / c₁ M₀)) * X M)) =
        ∑ M ∈ Finset.univ.erase M₀, C (c₁ M) * X M := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← mul_assoc, ← map_mul, mul_neg, mul_div_cancel₀ _ hM₀, map_neg, neg_mul, neg_neg]
    rw [sub_eq_add_neg, hsum]
  set φ : MvPolynomial σ F →+* MvPolynomial σ F := eval₂Hom C (update X M₀ R)
  have hφ_L1 : φ L₁ = 0 := by
    rw [hL1_fac, map_mul, map_sub, eval₂Hom_C, eval₂Hom_X', update_self]
    have hφR : φ R = R := by
      simp only [R, map_sum, map_mul]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hM : M = M₀
      · subst hM; simp [r]
      · simp [φ, update_of_ne hM]
    rw [hφR, sub_self, mul_zero]
  have hφ_L2 : φ L₂ = L₂ - C (c₂ M₀ / c₁ M₀) * L₁ := by
    rw [hL2, hL1_fac, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ M₀)]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ (fun M ↦ C (c₂ M) * X M) (Finset.mem_univ M₀)]
    have h1 : φ (C (c₂ M₀) * X M₀) = C (c₂ M₀) * R := by
      simp [φ]
    have h2 : ∑ M ∈ Finset.univ.erase M₀, φ (C (c₂ M) * X M) =
        ∑ M ∈ Finset.univ.erase M₀, C (c₂ M) * X M := by
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      simp [φ, update_of_ne (Finset.ne_of_mem_erase hM)]
    rw [h1, h2, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hM₀]
    ring
  have hφ_L2_ne : φ L₂ ≠ 0 := by
    rw [hφ_L2, sub_ne_zero]
    exact h_indep (c₂ M₀ / c₁ M₀)
  have hφ_Q1 : φ Q₁ = 0 := by
    have h := congrArg φ hcross
    rw [map_mul, map_mul, hφ_L1, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hφ_L2_ne
  -- Factor `Q₁ = Q₁ - φ Q₁ = (X M₀ - R) * G` where `G` is homogeneous linear
  set gCoeff : σ → σ → σ → F := fun M N K ↦
    if M = M₀ ∧ N = M₀ then (if K = M₀ then 1 else 0) + r K
    else if M = M₀ ∧ N ≠ M₀ then if K = N then 1 else 0
    else if M ≠ M₀ ∧ N = M₀ then if K = M then 1 else 0
    else 0
  have hpair (M N : σ) :
      X M * X N - φ (X M * X N) = (X M₀ - R) * ∑ K : σ, C (gCoeff M N K) * X K := by
    rw [map_mul, eval₂Hom_X', eval₂Hom_X']
    by_cases hM : M₀ = M <;> by_cases hN : M₀ = N
    · subst hM; subst hN
      have hsum : ∑ K : σ, C (gCoeff M₀ M₀ K) * X K = X M₀ + R := by
        simp only [gCoeff, and_self, ite_true, map_add, add_mul, Finset.sum_add_distrib, R]
        congr 1
        rw [Finset.sum_eq_single M₀]
        · simp
        · intro K _ hK; simp [hK]
        · intro h; exact absurd (Finset.mem_univ M₀) h
      rw [update_self, hsum]; ring
    · subst hM
      have hN' : N ≠ M₀ := Ne.symm hN
      have hsum : ∑ K : σ, C (gCoeff M₀ N K) * X K = X N := by
        rw [Finset.sum_eq_single N]
        · simp [gCoeff, hN']
        · intro K _ hK; simp [gCoeff, hN', hK]
        · intro h; exact absurd (Finset.mem_univ N) h
      rw [update_self, update_of_ne hN', hsum]; ring
    · subst hN
      have hM' : M ≠ M₀ := Ne.symm hM
      have hsum : ∑ K : σ, C (gCoeff M M₀ K) * X K = X M := by
        rw [Finset.sum_eq_single M]
        · simp [gCoeff, hM']
        · intro K _ hK; simp [gCoeff, hM', hK]
        · intro h; exact absurd (Finset.mem_univ M) h
      rw [update_of_ne hM', update_self, hsum]; ring
    · have hM' : M ≠ M₀ := Ne.symm hM
      have hN' : N ≠ M₀ := Ne.symm hN
      have hsum : ∑ K : σ, C (gCoeff M N K) * X K = 0 := by
        apply Finset.sum_eq_zero; intro K _
        simp [gCoeff, hM', hN']
      rw [update_of_ne hM', update_of_ne hN', hsum]; ring
  refine ⟨fun K ↦ (c₁ M₀)⁻¹ * ∑ M : σ, ∑ N : σ, q₁ M N * gCoeff M N K, ?_⟩
  have hQ1_sub : Q₁ = Q₁ - φ Q₁ := by rw [hφ_Q1, sub_zero]
  rw [hQ1_sub]
  conv_lhs => rw [hQ1]
  rw [map_sum, ← Finset.sum_sub_distrib]
  have hsub2 (M : σ) :
      (∑ N : σ, C (q₁ M N) * X M * X N) - φ (∑ N : σ, C (q₁ M N) * X M * X N) =
        ∑ N : σ, (C (q₁ M N) * X M * X N - C (q₁ M N) * φ (X M) * φ (X N)) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun N _ ↦ by simp only [map_mul, φ, eval₂Hom_C]
  simp_rw [hsub2]
  have hinner : ∀ M N : σ,
      C (q₁ M N) * X M * X N - C (q₁ M N) * φ (X M) * φ (X N) =
        (X M₀ - R) * ∑ K : σ, C (q₁ M N * gCoeff M N K) * X K := by
    intro M N
    have hp := hpair M N
    rw [map_mul] at hp
    calc C (q₁ M N) * X M * X N - C (q₁ M N) * φ (X M) * φ (X N)
        = C (q₁ M N) * (X M * X N - φ (X M) * φ (X N)) := by ring
      _ = C (q₁ M N) * ((X M₀ - R) * ∑ K : σ, C (gCoeff M N K) * X K) := by rw [hp]
      _ = (X M₀ - R) * (C (q₁ M N) * ∑ K : σ, C (gCoeff M N K) * X K) := by ring
      _ = (X M₀ - R) * ∑ K : σ, C (q₁ M N * gCoeff M N K) * X K := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ by rw [map_mul, mul_assoc]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [hL1_fac, mul_assoc]
  have hcancel : C (c₁ M₀) * ((X M₀ - R) * ∑ K : σ, C ((c₁ M₀)⁻¹ * ∑ M : σ, ∑ N : σ, q₁ M N * gCoeff M N K) * X K) =
      (X M₀ - R) * ∑ K : σ, C (∑ M : σ, ∑ N : σ, q₁ M N * gCoeff M N K) * X K := by
    rw [← mul_assoc, mul_comm (C (c₁ M₀)) (X M₀ - R), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hM₀, one_mul]
  rw [hcancel]
  congr 1
  trans ∑ K : σ, ∑ M : σ, ∑ N : σ, C (q₁ M N * gCoeff M N K) * X K
  · trans ∑ M : σ, ∑ K : σ, ∑ N : σ, C (q₁ M N * gCoeff M N K) * X K
    · refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp only [map_sum, Finset.sum_mul]

/-- Rank ≥ 2 case of `exists_F_of_constGrad`. -/
private theorem exists_F_of_rank_ge_two [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    {i j : Fin 5} (hLi : LOneStep P a b c d i ≠ 0)
    (hIndep : ∀ t : LayerField K, LOneStep P a b c d j ≠ C t * LOneStep P a b c d i) :
    ∃ f : Cube.InitialVertex 4 → LayerField K,
      ∀ k : Fin 5, QOneStep P a b c d k =
        LOneStep P a b c d k * ∑ M : Cube.InitialVertex 4, C (f M) * X M := by
  obtain ⟨q, hq⟩ := eval₂_Q_poly_isHomogQuad toE P (UForm (gE P a b c d) i)
    (UForm_eq_sum_single (gE P a b c d) i)
  change QOneStep P a b c d i = _ at hq
  have hcross := second_order_cross hQ hc h1 hg i j
  obtain ⟨f, hf⟩ := linear_dvd_quad_of_cross
    (fun M ↦ (LOneStep P a b c d i).coeff (Finsupp.single M 1))
    (fun M ↦ (LOneStep P a b c d j).coeff (Finsupp.single M 1))
    q
    (LForm_eq_sum_single _ _ i)
    (LForm_eq_sum_single _ _ j)
    hq hLi hIndep hcross
  refine ⟨f, fun k ↦ ?_⟩
  have hk := second_order_cross hQ hc h1 hg i k
  change QOneStep P a b c d i = LOneStep P a b c d i * _ at hf
  rw [hf] at hk
  have hfac : LOneStep P a b c d i *
      (QOneStep P a b c d k - LOneStep P a b c d k * ∑ M : Cube.InitialVertex 4, C (f M) * X M) = 0 := by
    rw [mul_sub, hk]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hLi)

end LinearQuadHelpers

/-! ## Section 2: Injective linear substitution & unified factorization contradiction -/

section FactorizationContradiction

variable {K : Type*} [Field K]

/-- If homogeneous linear forms `U : ι → MvPolynomial σ F` over a field `F` are linearly
independent, then `eval₂Hom C U : MvPolynomial ι F →+* MvPolynomial σ F` is injective. -/
private theorem eval₂_injective_of_linearIndependent {ι σ F : Type*} [Field F]
    [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (A : ι → σ → F) (U : ι → MvPolynomial σ F)
    (hU : ∀ v, U v = ∑ M : σ, C (A v M) * X M)
    (hLI : LinearIndependent F U) :
    Injective (eval₂Hom C U : MvPolynomial ι F →+* MvPolynomial σ F) := by
  -- Show `A : ι → (σ → F)` is linearly independent
  have hLIA : LinearIndependent F A := by
    rw [Fintype.linearIndependent_iff] at hLI ⊢
    intro c hc
    apply hLI c
    have hsum : ∑ v : ι, c v • U v = ∑ M : σ, C (∑ v : ι, c v * A v M) * X M := by
      simp_rw [hU, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [map_mul, mul_assoc]
    rw [hsum]
    apply Finset.sum_eq_zero; intro M _
    have hM := congrFun hc M
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hM
    rw [hM, map_zero, zero_mul]
  -- Build a linear left inverse `g : (σ → F) →ₗ[F] (ι → F)` of `f c = ∑ v, c v • A v`
  let f : (ι → F) →ₗ[F] (σ → F) := Fintype.linearCombination F A
  have hf_inj : Injective f := Fintype.linearIndependent_iff.mp hLIA |> fun h ↦ by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext v
    exact h c (by simpa [f, Fintype.linearCombination_apply] using hc) v
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf_inj)
  -- Define `B M w := g (Pi.single M 1) w`
  let B : σ → ι → F := fun M w ↦ g (Pi.single M (1 : F)) w
  have hAB (v w : ι) : ∑ M : σ, A v M * B M w = if w = v then 1 else 0 := by
    have hAv : A v = ∑ M : σ, A v M • Pi.single M (1 : F) := by
      ext N; simp [Finset.sum_apply, Pi.single_apply]
    have hgf : g (A v) = Pi.single v (1 : F) := by
      have h1 : f (Pi.single v (1 : F)) = A v := by
        simp [f, Fintype.linearCombination_apply]
      rw [← h1]
      exact LinearMap.congr_fun hg (Pi.single v 1)
    have hval := congrFun hgf w
    conv_rhs at hval => simp [Pi.single_apply]
    rw [hAv, map_sum] at hval
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    exact hval
  -- Define the left inverse ring hom `ψ : MvPolynomial σ F →+* MvPolynomial ι F`
  let ψ : MvPolynomial σ F →+* MvPolynomial ι F :=
    eval₂Hom C (fun M ↦ ∑ w : ι, C (B M w) * X w)
  have hleft : ∀ p : MvPolynomial ι F, ψ (eval₂Hom C U p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      rw [map_mul, map_mul, ih]
      congr 1
      rw [eval₂Hom_X', hU v, map_sum]
      dsimp only [ψ]
      simp_rw [map_mul, eval₂Hom_C, eval₂Hom_X']
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ w : ι, C (∑ M : σ, A v M * B M w) * X w
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun M _ ↦ by rw [map_mul, mul_assoc]
      · simp_rw [hAB]
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hnv; simp [hnv]
        · intro h; exact absurd (Finset.mem_univ v) h
  intro p q hpq
  have := congrArg ψ hpq
  rwa [hleft p, hleft q] at this

/-- Multiaffine decomposition of a quadric `P` in its `bot4V` variable. -/
private theorem quadric_decomp_bot4V {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    P = eval₂Hom C (update X bot4V 0) P + pderiv bot4V P * X bot4V := by
  have hm := eval₂_add_of_isQuadric (C : K →+* MvPolynomial (Vertex 4) K) hQ
    (update X bot4V 0) (update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V))
  have harg : (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V 0) +
      update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) = X := by
    funext v; by_cases hv : v = bot4V
    · subst hv; simp
    · simp [update_of_ne hv]
  rw [harg, MvPolynomial.eval₂_eta] at hm
  have hs1 : ∑ v : Vertex 4,
      eval₂ C (update X bot4V 0) (pderiv v P) *
        update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) v =
      pderiv bot4V P * X bot4V := by
    rw [Finset.sum_eq_single bot4V]
    · rw [update_self]
      apply congrArg (· * X bot4V)
      rw [pderiv_eq_of_isQuadric hQ bot4V]
      simp only [eval₂_add, eval₂_C, eval₂_sum, eval₂_mul, eval₂_X]
      apply congrArg (C (linCoeff P bot4V) + ·)
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w = bot4V
      · subst hw; simp [quadCoeff_self]
      · rw [update_of_ne hw]
    · intro v _ hv; rw [update_of_ne hv, Pi.zero_apply, mul_zero]
    · intro h; exact absurd (Finset.mem_univ bot4V) h
  have hs2 : ∑ u : Vertex 4,
      ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        C (quadCoeff P u v) * update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) u *
          update (0 : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V (X bot4V) v = 0 := by
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v hv
    have huv : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hv).2)
    by_cases hu : u = bot4V
    · have hvb : v ≠ bot4V := by rw [← hu]; exact huv.symm
      rw [update_of_ne hvb, Pi.zero_apply, mul_zero]
    · rw [update_of_ne hu, Pi.zero_apply, mul_zero, zero_mul]
  rw [hs1, hs2, add_zero] at hm
  exact hm

/-- A polynomial in `MvPolynomial (Vertex 4) K` with a nonzero linear coefficient is not a unit. -/
private theorem not_isUnit_of_coeff_single_ne_zero {P : MvPolynomial (Vertex 4) K}
    {v : Vertex 4} (hv : P.coeff (Finsupp.single v 1) ≠ 0) : ¬ IsUnit P := by
  intro hu
  obtain ⟨_, hnil⟩ := MvPolynomial.isUnit_iff.mp hu
  exact hv (IsNilpotent.eq_zero (hnil (Finsupp.single v 1) (Finsupp.single_ne_zero.mpr one_ne_zero)))

/-- Helper 1 for factorization contradiction: translating `Ahat ∣ Q` gives `map toE (A_poly) ∣ map toE P`. -/
private theorem map_toE_A_poly_dvd_of_Ahat_dvd_Q {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hDvd : map toE (Ahat_poly P) ∣ map toE (Q_poly P)) :
    map toE (A_poly P a b) ∣ map toE P := by
  rcases hDvd with ⟨R, hR⟩
  let y : Vertex 4 → LayerField K := upperLayerE a b c d (τE a b c d)
  let V : Vertex 4 → MvPolynomial (Vertex 4) (LayerField K) := fun v ↦ X v - C (y v)
  let W : MvPolynomial (Vertex 4) (LayerField K) := X top4V - C (τE a b c d)
  have htr := eval₂_translated_of_constGrad (C : LayerField K →+* MvPolynomial (Vertex 4) (LayerField K))
    hQ h1 hg V W
  have harg : update (fun v ↦ C (y v) + V v) top4V (C (τE a b c d) + W) =
      (X : Vertex 4 → MvPolynomial (Vertex 4) (LayerField K)) := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [W]
    · simp [hv, V]
  rw [harg] at htr
  have hlhs (Q : MvPolynomial (Vertex 4) K) :
      eval₂ (C.comp toE) (X : Vertex 4 → MvPolynomial (Vertex 4) (LayerField K)) Q = map toE Q := by
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
    | mul_X p v ih => rw [eval₂_mul, eval₂_X, map_mul, map_X, ih]
  rw [hlhs P] at htr
  have hAhat_eq : eval₂ (C.comp toE) (update V top4V 0) (Ahat_poly P) = map toE (A_poly P a b) := by
    have htop0 : eval₂ toE y (pderiv top4V P) = 0 := eval₂_upperLayerE_pderiv_top h1 (τE a b c d)
    rw [pderiv_top_eq_A_poly hQ h1, A_poly, eval₂_add, eval₂_C, eval₂_sum] at htop0
    simp only [eval₂_mul, eval₂_C, eval₂_X] at htop0
    have hy_sum : - ∑ v : Vertex 4, toE (hK P v) * y v = toE (b / a) := by
      linear_combination -htop0
    simp only [Ahat_poly, A_poly, map_add, map_C, map_sum, map_mul, map_X,
      eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply]
    have hterm (v : Vertex 4) :
        C (toE (hK P v)) * update V top4V 0 v =
          C (toE (hK P v)) * X v - C (toE (hK P v) * y v) := by
      by_cases hv : v = top4V
      · subst hv; simp [hK_top]
      · simp [hv, V, mul_sub, map_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, ← map_sum]
    have : -(C (∑ v : Vertex 4, toE (hK P v) * y v) : MvPolynomial (Vertex 4) (LayerField K)) =
        C (toE (b / a)) := by
      rw [← map_neg, hy_sum]
    linear_combination this
  have hQ_eval : eval₂ (C.comp toE) (update V top4V 0) (Q_poly P) =
      map toE (A_poly P a b) * eval₂ C (update V top4V 0) R := by
    have h1' : eval₂ C (update V top4V 0) (map toE (Q_poly P)) =
        eval₂ (C.comp toE) (update V top4V 0) (Q_poly P) := by rw [eval₂_map]
    have h2' : eval₂ C (update V top4V 0) (map toE (Ahat_poly P)) =
        eval₂ (C.comp toE) (update V top4V 0) (Ahat_poly P) := by rw [eval₂_map]
    rw [← h1', hR, eval₂_mul, h2', hAhat_eq]
  rw [hAhat_eq, hQ_eval, ← mul_add] at htr
  exact ⟨W + eval₂ C (update V top4V 0) R, htr⟩

/-- Helper 2: descend monic divisibility `(X bot4V - S) ∣ P` from `LayerField K` to `K`. -/
private theorem descend_monic_bot4V_dvd {P S : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hS_free : eval₂Hom C (update X bot4V S) S = S)
    (hDvdE : map toE (X bot4V - S) ∣ map toE P) :
    P = pderiv bot4V P * (X bot4V - S) := by
  rcases hDvdE with ⟨T, htr⟩
  let ψ : MvPolynomial (Vertex 4) K →+* MvPolynomial (Vertex 4) K :=
    eval₂Hom C (update X bot4V S)
  let ψE : MvPolynomial (Vertex 4) (LayerField K) →+* MvPolynomial (Vertex 4) (LayerField K) :=
    eval₂Hom C (update X bot4V (map toE S))
  have hcomm (Q : MvPolynomial (Vertex 4) K) : map toE (ψ Q) = ψE (map toE Q) := by
    induction Q using MvPolynomial.induction_on with
    | C r => simp [ψ, ψE]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      rw [map_mul, map_mul, ih, map_mul, map_mul]
      congr 1
      by_cases hv : v = bot4V
      · subst hv; simp [ψ, ψE]
      · simp [ψ, ψE, update_of_ne hv]
  have hψE_A : ψE (map toE (X bot4V - S)) = 0 := by
    rw [map_sub, map_X, map_sub]
    have hX : ψE (X bot4V) = map toE S := by simp [ψE]
    have hS : ψE (map toE S) = map toE S := by rw [← hcomm S, hS_free]
    rw [hX, hS, sub_self]
  have hψP_zero : ψ P = 0 := by
    apply map_injective toE toE_injective
    rw [map_zero, hcomm P, htr, map_mul, hψE_A, zero_mul]
  have hψ_free : ψ (eval₂Hom C (update X bot4V 0) P) = eval₂Hom C (update X bot4V 0) P := by
    have hcomp (Q : MvPolynomial (Vertex 4) K) :
        ψ (eval₂Hom C (update X bot4V 0) Q) = eval₂Hom C (update X bot4V 0) Q := by
      induction Q using MvPolynomial.induction_on with
      | C r => simp [ψ]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v ih =>
        rw [map_mul, map_mul, ih]
        congr 1
        by_cases hv : v = bot4V
        · subst hv; simp [ψ]
        · simp [ψ, update_of_ne hv]
    exact hcomp P
  have hψ_pderiv : ψ (pderiv bot4V P) = pderiv bot4V P := by
    rw [pderiv_eq_of_isQuadric hQ bot4V]
    simp only [map_add, map_sum, map_mul]
    have hC (r : K) : ψ (C r) = C r := eval₂Hom_C _ _ r
    rw [hC]
    apply congrArg (C (linCoeff P bot4V) + ·)
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hC]
    by_cases hw : w = bot4V
    · subst hw; simp [quadCoeff_self]
    · rw [show ψ (X w) = X w by simp [ψ, update_of_ne hw]]
  have hd := quadric_decomp_bot4V hQ
  have hψd := congrArg ψ hd
  have hψX : ψ (X bot4V) = S := by simp [ψ]
  rw [hψP_zero, map_add, map_mul, hψ_free, hψ_pderiv, hψX] at hψd
  have hfree_eq : eval₂Hom C (update X bot4V 0) P = -(pderiv bot4V P * S) :=
    eq_neg_of_add_eq_zero_left hψd.symm
  conv_lhs => rw [hd, hfree_eq]
  ring

/-- **Unified Factorization Contradiction**: under constant gradient, if `map toE (Ahat_poly P)`
divides `map toE (Q_poly P)` over `LayerField K`, then `P` factors over `K` into two non-units,
contradicting `Irreducible P`. -/
private theorem not_irreducible_of_Ahat_dvd_Q {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hDvd : map toE (Ahat_poly P) ∣ map toE (Q_poly P)) :
    ¬ Irreducible P := by
  intro hIrr
  have hDvdA := map_toE_A_poly_dvd_of_Ahat_dvd_Q hQ h1 hg hDvd
  let S : MvPolynomial (Vertex 4) K :=
    -(C (b / a) + ∑ v ∈ Finset.univ.erase bot4V, C (hK P v) * X v)
  have hA_eq : A_poly P a b = X bot4V - S := by
    rw [A_poly, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V), hK_bot hQ h1, map_one, one_mul]
    simp only [S]; ring
  have hS_free : eval₂Hom C (update X bot4V S) S = S := by
    change eval₂Hom C (update X bot4V S) (-(C (b / a) + ∑ v ∈ Finset.univ.erase bot4V, C (hK P v) * X v)) = _
    simp only [map_neg, map_add, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    rw [neg_inj, add_right_inj]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hA_eq] at hDvdA
  have hP_fac : P = pderiv bot4V P * A_poly P a b := by
    rw [hA_eq]; exact descend_monic_bot4V_dvd hQ hS_free hDvdA
  -- Step 3: Neither factor is a unit
  have hnotU_A : ¬ IsUnit (A_poly P a b) := by
    apply not_isUnit_of_coeff_single_ne_zero (v := bot4V)
    rw [A_poly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_right (by
      intro h; have := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m bot4V) h; simp at this),
      zero_add, coeff_single_sum_linear, hK_bot hQ h1]
    exact one_ne_zero
  have hnotU_D : ¬ IsUnit (pderiv bot4V P) := by
    apply not_isUnit_of_coeff_single_ne_zero (v := top4V)
    rw [pderiv_eq_of_isQuadric hQ bot4V, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_right (by
      intro h; have := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m top4V) h; simp at this),
      zero_add, coeff_single_sum_linear, (constGrad_coeffs hQ h1 hg).1 top4V]
    have hgtop : g top4V = 1 := toE_injective (by rw [← hg top4V, gE_top h1, map_one])
    rw [hgtop]; exact one_ne_zero
  rcases hIrr.isUnit_or_isUnit hP_fac with hu | hu
  · exact hnotU_D hu
  · exact hnotU_A hu

end FactorizationContradiction

/-! ## Section 3: Hyperplane-image lemma for zero pivots with a 3×3 minor -/

section HyperplaneImage

variable {K : Type*} [Field K]

/-- The 14 middle vertices of the 4-cube (`v ≠ bot4V ∧ v ≠ top4V`). -/
abbrev Mid4 := {v : Vertex 4 // v ≠ bot4V ∧ v ≠ top4V}

private theorem card_mid4 : Fintype.card Mid4 = 14 := by decide

private theorem card_weight_le_two : Fintype.card {v : Vertex 4 // weight v ≤ 2} = 11 := by decide

/-- Decomposition of `Q_poly P` with respect to `Ahat_poly P = X bot4V - S_hat`. -/
private theorem Q_poly_sub_subst_bot4V {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) :
    let S_hat : MvPolynomial (Vertex 4) K := -∑ w : Mid4, C (hK P w.val) * X w.val
    Q_poly P - eval₂Hom C (update (update X top4V 0) bot4V S_hat) (Q_poly P) =
      Ahat_poly P * pderiv bot4V (Q_poly P) := by
  classical
  intro S_hat
  have hAhat : Ahat_poly P = X bot4V - S_hat := by
    rw [Ahat_poly, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ top4V⟩),
      hK_bot hQ h1, hK_top, map_one, map_zero, one_mul, zero_mul, zero_add]
    have hsum : ∑ w ∈ (Finset.univ.erase bot4V).erase top4V, C (hK P w) * X w =
        ∑ w : Mid4, C (hK P w.val) * X w.val := by
      refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
          (Finset.mem_erase.mp hw).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w _ ↦ ⟨w.val, Finset.mem_erase.mpr ⟨w.property.2,
          Finset.mem_erase.mpr ⟨w.property.1, Finset.mem_univ _⟩⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum]; simp only [S_hat]; ring
  rw [hAhat]
  simp only [Q_poly, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
  have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
  have huv : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hv).2.2)
  rw [map_mul, map_mul, eval₂Hom_C, eval₂Hom_X', eval₂Hom_X',
    mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_X, pderiv_X, smul_eq_mul, smul_eq_mul]
  by_cases hub : u = bot4V
  · subst hub
    have hvb : v ≠ bot4V := huv.symm
    simp [update_of_ne hvt, hvb]
    ring
  · by_cases hvb : v = bot4V
    · subst hvb
      simp [update_of_ne hut, hub]
      ring
    · simp [update_of_ne hut, update_of_ne hvt,
        hub, hvb]; ring

/-- **Hyperplane-image lemma**: under constant gradient, if `L_i = 0`, `L_j ≠ 0`, and there is a
nonzero 3×3 minor of `Z_j` on three rows `js a ≠ i` and three singleton columns `ms b ≠ i`,
then `P` factors over `K`, contradicting `Irreducible P`. -/
private theorem false_of_zero_pivot_minor3 [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    {i j : Fin 5} (hLi : LOneStep P a b c d i = 0) (hLj : LOneStep P a b c d j ≠ 0)
    (js ms : Fin 3 → Fin 5) (hjs : ∀ r, js r ≠ i) (hms : ∀ r, ms r ≠ i)
    (hdet : (Matrix.of fun r s : Fin 3 ↦
      (ZForm (gE P a b c d) (js r)).coeff (Finsupp.single (singInit (ms s)) 1)).det ≠ 0) :
    False := by
  classical
  -- Step 1: `QOneStep P a b c d i = 0` from `second_order_cross`
  have hQi : QOneStep P a b c d i = 0 := by
    have hcr := second_order_cross hQ hc h1 hg j i
    rw [hLi, zero_mul] at hcr
    exact (mul_eq_zero.mp hcr).resolve_left hLj
  -- Step 2: `UForm g i bot4V = - ∑ w : Mid4, C (toE (hK P w)) * UForm g i w`
  have hUbot : UForm (gE P a b c d) i bot4V =
      -∑ w : Mid4, C (toE (hK P w.val)) * UForm (gE P a b c d) i w.val := by
    have hL := hLi
    rw [LOneStep, LForm, ← Finset.add_sum_erase _ _
      (Finset.mem_univ (⟨bot4V, by decide⟩ : {v : Vertex 4 // v ≠ top4V}))] at hL
    simp only [hK_bot hQ h1, map_one, one_mul] at hL
    have hsum : ∑ v ∈ Finset.univ.erase (⟨bot4V, by decide⟩ : {v : Vertex 4 // v ≠ top4V}),
        C (toE (hK P v.val)) * UForm (gE P a b c d) i v.val =
        ∑ w : Mid4, C (toE (hK P w.val)) * UForm (gE P a b c d) i w.val := by
      refine Finset.sum_bij
        (fun v hv ↦ ⟨v.val, fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h), v.property⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Mid4 → Vertex 4) h))
        (fun w _ ↦ ⟨⟨w.val, w.property.2⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ w.property.1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum] at hL
    linear_combination hL
  -- Step 3: Show the 14 middle coordinates `mMap` of `UForm g i` are linearly independent
  let mMap : Mid4 → DevRing K := fun w ↦ UForm (gE P a b c d) i w.val
  let sMap : {v : Vertex 4 // weight v ≤ 2} ⊕ Fin 3 → DevRing K :=
    Sum.elim (fun v ↦ UForm (gE P a b c d) i v.val) (fun r ↦ ZForm (gE P a b c d) (js r))
  have hLI_s : LinearIndependent (LayerField K) sMap := by
    rw [Fintype.linearIndependent_iff]
    intro cv hcv_sum
    rw [Fintype.sum_sum_type] at hcv_sum
    simp only [sMap, Sum.elim_inl, Sum.elim_inr] at hcv_sum
    -- First show `cv (Sum.inr r) = 0` via the 3×3 minor
    let M3 : Matrix (Fin 3) (Fin 3) (LayerField K) :=
      Matrix.of fun r s ↦ (ZForm (gE P a b c d) (js r)).coeff (Finsupp.single (singInit (ms s)) 1)
    have hM3_vec : M3ᵀ.mulVec (fun r ↦ cv (Sum.inr r)) = 0 := by
      ext s
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M3, Matrix.of_apply, Pi.zero_apply]
      have hcs := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit (ms s)) 1)) hcv_sum
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_sum] at hcs
      have hdir0 : ∑ v : {v : Vertex 4 // weight v ≤ 2},
          (cv (Sum.inl v) • UForm (gE P a b c d) i v.val).coeff (Finsupp.single (singInit (ms s)) 1) = 0 := by
        apply Finset.sum_eq_zero; intro v _
        have hw : weight (Fin.insertNth i true v.val : Vertex 5) < 4 :=
          weight_insertNth_true_le_three v.property i
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, UForm, dite_eq_left hw, coeff_C_mul, coeff_X]
        have hne_iv : (⟨Fin.insertNth i true v.val, hw⟩ : Cube.InitialVertex 4) ≠ singInit (ms s) := by
          intro he
          have h1' := congrArg (fun M : Cube.InitialVertex 4 ↦ M.val i) he
          simp [singInit, Ne.symm (hms s)] at h1'
        have hne : Finsupp.single (⟨Fin.insertNth i true v.val, hw⟩ : Cube.InitialVertex 4) (1 : ℕ) ≠
            Finsupp.single (singInit (ms s)) 1 := fun he ↦ by
          have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (singInit (ms s))) he
          rw [Finsupp.single_eq_of_ne hne_iv.symm, Finsupp.single_eq_same] at h1'
          exact zero_ne_one h1'
        simp [hne]
      rw [hdir0, zero_add] at hcs
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hcs
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, coeff_C_mul, mul_comm]
    have hcr0 : ∀ r : Fin 3, cv (Sum.inr r) = 0 := by
      have hdetT : IsUnit M3ᵀ.det := by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
      have h := congrArg (M3ᵀ⁻¹.mulVec) hM3_vec
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      intro r; exact congrFun h r
    -- Next show `cv (Sum.inl v) = 0` by reading off the direct coordinates
    have hcl0 : ∀ v : {v : Vertex 4 // weight v ≤ 2}, cv (Sum.inl v) = 0 := by
      intro v
      have hw : weight (Fin.insertNth i true v.val : Vertex 5) < 4 :=
        weight_insertNth_true_le_three v.property i
      have hcv := congrArg (fun p : DevRing K ↦
        p.coeff (Finsupp.single ⟨Fin.insertNth i true v.val, hw⟩ 1)) hcv_sum
      simp only [hcr0, zero_smul, Finset.sum_const_zero, add_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum] at hcv
      rw [Finset.sum_eq_single v] at hcv
      · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, UForm, dite_eq_left hw, coeff_C_mul, coeff_X] at hcv
        simpa using hcv
      · intro w _ hne_w
        have hww : weight (Fin.insertNth i true w.val : Vertex 5) < 4 :=
          weight_insertNth_true_le_three w.property i
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, UForm, dite_eq_left hww, coeff_C_mul, coeff_X]
        have hne_iv : (⟨Fin.insertNth i true w.val, hww⟩ : Cube.InitialVertex 4) ≠
            ⟨Fin.insertNth i true v.val, hw⟩ := fun he ↦ hne_w (Subtype.ext (by
          have h1' := congrArg (Fin.removeNth i) (congrArg Subtype.val he)
          simpa using h1'))
        have hne : Finsupp.single (⟨Fin.insertNth i true w.val, hww⟩ : Cube.InitialVertex 4) (1 : ℕ) ≠
            Finsupp.single ⟨Fin.insertNth i true v.val, hw⟩ 1 := fun he ↦ by
          have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f ⟨Fin.insertNth i true v.val, hw⟩) he
          rw [Finsupp.single_eq_of_ne hne_iv.symm, Finsupp.single_eq_same] at h1'
          exact zero_ne_one h1'
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    intro x; cases x with
    | inl v => exact hcl0 v
    | inr r => exact hcr0 r
  have hsub : Submodule.span (LayerField K) (Set.range sMap) ≤
      Submodule.span (LayerField K) (Set.range mMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    cases x with
    | inl v =>
      by_cases hvb : v.val = bot4V
      · simp only [sMap, Sum.elim_inl, hvb, hUbot]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun w _ ↦ ?_)
        have hsm : C (toE (hK P w.val)) * UForm (gE P a b c d) i w.val =
            toE (hK P w.val) • mMap w := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [hsm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
      · have hvt : v.val ≠ top4V := fun h ↦ by
          have := (Cube.CountingCompletion.weight_eq_dimension v.val).mpr h
          have := v.property; omega
        exact Submodule.subset_span ⟨⟨v.val, hvb, hvt⟩, rfl⟩
    | inr r =>
      let w : Mid4 := ⟨lagW3 (ell i (js r)), by
        have hw3 := weight_lagW3 (ell i (js r))
        refine ⟨fun h ↦ by rw [h] at hw3; exact absurd hw3 (by decide), lagW3_ne_top4V _⟩⟩
      have hUw : mMap w = ZForm (gE P a b c d) (js r) := by
        simp only [mMap, w, UForm]
        have hnotlt : ¬ weight (Fin.insertNth i true (lagW3 (ell i (js r))) : Vertex 5) < 4 := by
          rw [weight_insertNth_true_lt4_iff, weight_lagW3]; decide
        rw [dite_eq_right hnotlt, ite_eq_right (lagW3_ne_top4V _), missCoord_insertNth_true_lagW3,
          succAbove_ell i (js r) (hjs r)]
      exact Submodule.subset_span ⟨w, hUw⟩
  have : FiniteDimensional (LayerField K) (Submodule.span (LayerField K) (Set.range mMap)) :=
    FiniteDimensional.span_of_finite (LayerField K) (Set.finite_range mMap)
  have hLI_m : LinearIndependent (LayerField K) mMap := by
    have hcard_s : Fintype.card ({v : Vertex 4 // weight v ≤ 2} ⊕ Fin 3) = 14 := by
      rw [Fintype.card_sum, card_weight_le_two, Fintype.card_fin]
    have hle1 : 14 ≤ Module.finrank (LayerField K) (Submodule.span (LayerField K) (Set.range mMap)) := by
      rw [← hcard_s, ← finrank_span_eq_card hLI_s]
      exact Submodule.finrank_mono hsub
    have hle2 : Module.finrank (LayerField K) (Submodule.span (LayerField K) (Set.range mMap)) ≤ 14 := by
      have hrange : LinearMap.range (Fintype.linearCombination (LayerField K) mMap) =
          Submodule.span (LayerField K) (Set.range mMap) := Fintype.range_linearCombination _ _
      rw [← hrange]
      calc Module.finrank (LayerField K) (LinearMap.range (Fintype.linearCombination (LayerField K) mMap))
          ≤ Module.finrank (LayerField K) (Mid4 → LayerField K) := LinearMap.finrank_range_le _
        _ = Fintype.card Mid4 := Module.finrank_pi (LayerField K)
        _ = 14 := card_mid4
    have hfin : Module.finrank (LayerField K) (Submodule.span (LayerField K) (Set.range mMap)) = Fintype.card Mid4 := by
      rw [card_mid4]; exact le_antisymm hle2 hle1
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by
      simpa [Set.finrank] using hfin.symm)
  -- Step 4: Substitute `bot4V ↦ S_hat` into `Q_poly P`, get a polynomial `Q_sub` in `Mid4`
  let S_hat_mid : MvPolynomial Mid4 K := -∑ w : Mid4, C (hK P w.val) * X w
  let subMid : Vertex 4 → MvPolynomial Mid4 K := fun v ↦
    if hv : v ≠ bot4V ∧ v ≠ top4V then X ⟨v, hv⟩
    else if v = bot4V then S_hat_mid
    else 0
  let Q_sub : MvPolynomial Mid4 K := eval₂Hom C subMid (Q_poly P)
  have hQ_sub_eval : eval₂Hom C mMap (map toE Q_sub) = 0 := by
    rw [← hQi, QOneStep]
    have hcomp (R : MvPolynomial (Vertex 4) K) :
        eval₂Hom C mMap (map toE (eval₂Hom C subMid R)) =
          eval₂ (C.comp toE) (fun v ↦ eval₂Hom C mMap (map toE (subMid v))) R := by
      induction R using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
      | mul_X p v ih => simp only [map_mul, eval₂_mul, eval₂Hom_X', eval₂_X, ih]
    change eval₂Hom C mMap (map toE (eval₂Hom C subMid (Q_poly P))) = _
    rw [hcomp]
    simp only [Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hut : u ≠ top4V := (Finset.mem_filter.mp hu).2
    have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.1
    have hval (w : Vertex 4) (hwt : w ≠ top4V) :
        eval₂Hom C mMap (map toE (subMid w)) = UForm (gE P a b c d) i w := by
      by_cases hwb : w = bot4V
      · subst hwb
        simp only [subMid, ne_eq, not_true_eq_false, false_and, dite_false, ite_true, S_hat_mid,
          map_neg, map_sum, map_mul, map_C, map_X, eval₂Hom_C, eval₂Hom_X']
        exact hUbot.symm
      · simp [subMid, hwb, hwt, mMap]
    rw [hval u hut, hval v hvt]
  -- By injectivity of `eval₂Hom C mMap`, `map toE Q_sub = 0`, hence `Q_sub = 0`
  choose A hA using fun w : Mid4 ↦ UForm_eq_sum_single (gE P a b c d) i w.val
  have hQ_sub_E : map toE Q_sub = 0 :=
    eval₂_injective_of_linearIndependent A mMap hA hLI_m (by rw [hQ_sub_eval, map_zero])
  have hQ_sub_zero : Q_sub = 0 := map_injective toE toE_injective (by rwa [map_zero])
  -- Step 5: `rename Subtype.val Q_sub = 0`, so `Q_poly P = Ahat_poly P * pderiv bot4V (Q_poly P)`
  let S_hat : MvPolynomial (Vertex 4) K := -∑ w : Mid4, C (hK P w.val) * X w.val
  have hren : rename (Subtype.val : Mid4 → Vertex 4) Q_sub =
      eval₂Hom C (update (update X top4V 0) bot4V S_hat) (Q_poly P) := by
    have h1' (R : MvPolynomial (Vertex 4) K) :
        rename (Subtype.val : Mid4 → Vertex 4) (eval₂Hom C subMid R) =
          eval₂Hom C (fun v ↦ rename Subtype.val (subMid v)) R := by
      induction R using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v ih => simp only [map_mul, eval₂Hom_X', ih]
    change rename (Subtype.val : Mid4 → Vertex 4) (eval₂Hom C subMid (Q_poly P)) = _
    rw [h1']
    have hfun : (fun v ↦ rename (Subtype.val : Mid4 → Vertex 4) (subMid v)) =
        update (update X top4V 0) bot4V S_hat := by
      funext v
      by_cases hvt : v = top4V
      · subst hvt
        have htb : top4V ≠ bot4V := by decide
        simp [subMid, htb]
      · by_cases hvb : v = bot4V
        · subst hvb
          simp [subMid, S_hat_mid, S_hat]
        · simp [subMid, hvb, hvt]
    rw [hfun]
  have hsub0 : eval₂Hom C (update (update X top4V 0) bot4V S_hat) (Q_poly P) = 0 := by
    rw [← hren, hQ_sub_zero, map_zero]
  have hQ_dvd : Q_poly P = Ahat_poly P * pderiv bot4V (Q_poly P) := by
    have hd := Q_poly_sub_subst_bot4V hQ h1
    dsimp only at hd
    rw [hsub0, sub_zero] at hd
    exact hd
  exact not_irreducible_of_Ahat_dvd_Q hQ h1 hg
    ⟨map toE (pderiv bot4V (Q_poly P)), by rw [← map_mul, ← hQ_dvd]⟩ hIrr

end HyperplaneImage

/-! ## Section 4: Shared zero-pair-gradient contradiction -/

section ZeroPairGrad

variable {K : Type*} [Field K]

/-- Weight-2 initial vertex `{i, i.succAbove k}` of the 5-cube. -/
private def pairInit (i : Fin 5) (k : Fin 4) : Cube.InitialVertex 4 :=
  ⟨Fin.insertNth i true (singV k), weight_insertNth_true_le_three (by rw [weight_singV]; omega) i⟩

private theorem weight_pairInit (i : Fin 5) (k : Fin 4) : weight (pairInit i k).val = 2 := by
  revert i k; decide

private theorem weight_removeNth_of_false (M : Vertex 5) (j : Fin 5) (h : M j = false) :
    weight (Fin.removeNth j M : Vertex 4) = weight M := by
  revert M j; decide

/-- **Zero-pair-gradient contradiction**: if `g` vanishes on all weight-2 vertices, `LOneStep 0 ≠ 0`,
and `QOneStep i = C (toE (c i)) * F` with all `c i ≠ 0`, we derive a contradiction directly from
weight-2 partial derivatives and `constGrad_coeffs`. Used in BOTH the reciprocal branch (`u = 0`)
and the generic endpoint single-defect branch (`s = 0, t ≠ -1`). -/
private theorem false_of_zero_pair_grad [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hg2 : ∀ v : Vertex 4, weight v = 2 → g v = 0)
    (hL0 : LOneStep P a b c d 0 ≠ 0)
    {F : DevRing K} {cs : Fin 5 → K} (hcs : ∀ i, cs i ≠ 0)
    (hQF : ∀ i : Fin 5, QOneStep P a b c d i = C (toE (cs i)) * F) :
    False := by
  classical
  -- Step 1: `pderiv M (ZForm g m) = 0` for every weight-2 initial vertex `M`
  have hpZ (M : Cube.InitialVertex 4) (hM2 : weight M.val = 2) (m : Fin 5) :
      pderiv M (ZForm (gE P a b c d) m) = 0 := by
    rw [ZForm_eq_sum_single, pderiv_sum_linear, coeff_ZForm]
    split_ifs with hMm
    · rw [hg, hg2 _ (by rw [weight_removeNth_of_false M.val m hMm, hM2]), map_zero, neg_zero, map_zero]
    · simp
  -- Step 2: `pderiv M F = 0` for every weight-2 initial vertex `M`
  have hpF (M : Cube.InitialVertex 4) (hM2 : weight M.val = 2) : pderiv M F = 0 := by
    -- Pick `j : Fin 5` with `M.val j = false`
    have hexj : ∃ j : Fin 5, M.val j = false := by
      by_contra hall; push Not at hall
      have h5 : weight M.val = 5 := by
        simp only [weight]
        have hf : Finset.univ.filter (fun j : Fin 5 ↦ M.val j = true) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases h : M.val j
          · exact absurd h (hall j)
          · rfl
        rw [hf, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hMj⟩ := hexj
    have hpU (v : Vertex 4) : pderiv M (UForm (gE P a b c d) j v) = 0 := by
      unfold UForm
      split_ifs with hw hv
      · rw [pderiv_X]
        have hne : (⟨Fin.insertNth j true v, hw⟩ : Cube.InitialVertex 4) ≠ M := by
          intro he
          have := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val j) he
          simp [hMj] at this
        simp [hne]
      · simp
      · exact hpZ M hM2 _
    have hpQj : pderiv M (QOneStep P a b c d j) = 0 := by
      rw [QOneStep, pderiv_eval₂_Q_poly]
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      rw [hpU v, mul_zero]
    rw [hQF j, pderiv_C_mul] at hpQj
    exact (mul_eq_zero.mp hpQj).resolve_left (C_toE_ne_zero (hcs j))
  -- Step 3: Apply `D₀ = ∑ k : Fin 4, pderiv (pairInit 0 k)` to `QOneStep 0`
  have hD0_zero : ∑ k : Fin 4, pderiv (pairInit 0 k) (QOneStep P a b c d 0) = 0 := by
    apply Finset.sum_eq_zero; intro k _
    rw [hQF 0, pderiv_C_mul, hpF (pairInit 0 k) (weight_pairInit 0 k), mul_zero]
  -- Compute `D₀ (UForm g 0 v) = if weightFin5 v = 1 then 1 else 0`
  have hD0_U (v : Vertex 4) (hvt : v ≠ top4V) :
      ∑ k : Fin 4, pderiv (pairInit 0 k) (UForm (gE P a b c d) 0 v) =
        if weightFin5 v = 1 then 1 else 0 := by
    have hlt4 : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : weight v ≠ 4 := fun h4 ↦ hvt ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    by_cases hw1 : weight v = 1
    · have hwfin : weightFin5 v = 1 := Fin.ext hw1
      simp only [hwfin, ite_true]
      -- Find unique `m : Fin 4` with `v = singV m`
      have hexm : ∃ m : Fin 4, v = singV m := by revert v hw1; decide
      obtain ⟨m, rfl⟩ := hexm
      have hw : weight (Fin.insertNth 0 true (singV m) : Vertex 5) < 4 :=
        weight_insertNth_true_le_three (by rw [weight_singV]; omega) 0
      rw [Finset.sum_eq_single m]
      · have heq : (⟨Fin.insertNth 0 true (singV m), hw⟩ : Cube.InitialVertex 4) = pairInit 0 m :=
          Subtype.ext rfl
        rw [UForm, dite_eq_left hw, pderiv_X, Pi.single_apply, ite_eq_left heq]
      · intro k _ hkm
        rw [UForm, dite_eq_left hw, pderiv_X]
        have hne : (⟨Fin.insertNth 0 true (singV m), hw⟩ : Cube.InitialVertex 4) ≠ pairInit 0 k := fun he ↦ hkm (by
          have h1' := congrArg (Fin.removeNth 0) (congrArg Subtype.val he)
          simp only [pairInit, Fin.removeNth_insertNth] at h1'
          have h2' := congrFun h1' k
          simp [singV, bot4V, hkm] at h2')
        rw [Pi.single_apply, ite_eq_right hne]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · have hwfin : weightFin5 v ≠ 1 := fun h ↦ hw1 (congrArg Fin.val h)
      simp only [hwfin, ite_false]
      apply Finset.sum_eq_zero; intro k _
      unfold UForm
      by_cases hw : weight (Fin.insertNth 0 true v : Vertex 5) < 4
      · rw [dite_eq_left hw, pderiv_X]
        have hne : (⟨Fin.insertNth 0 true v, hw⟩ : Cube.InitialVertex 4) ≠ pairInit 0 k := by
          intro he
          have h1' : weight (Fin.insertNth 0 true v : Vertex 5) = 2 := by
            have := congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) he
            simpa [weight_pairInit] using this
          have h2' := weight_insertNth_zero_true v
          omega
        rw [Pi.single_apply, ite_eq_right hne]
      · rw [dite_eq_right hw, ite_eq_right hvt]
        exact hpZ (pairInit 0 k) (weight_pairInit 0 k) _
  -- Step 4: Evaluate `D₀ (QOneStep 0) = C (toE a) * LOneStep 0` via `constGrad_coeffs`
  have hc_zero : c = 0 := by
    apply toE_injective
    have h2 := sum_gE_weight h1 2
    have hsum0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2), gE P a b c d v = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      have hvw : weight v = 2 := congrArg Fin.val (Finset.mem_filter.mp hv).2
      rw [hg v, hg2 v hvw, map_zero]
    rw [hsum0] at h2
    simpa using h2.symm
  have hD0_eq : ∑ k : Fin 4, pderiv (pairInit 0 k) (QOneStep P a b c d 0) =
      C (toE a) * LOneStep P a b c d 0 := by
    simp_rw [QOneStep, pderiv_eval₂_Q_poly]
    rw [Finset.sum_comm]
    have hswap1 : ∀ u ∈ Finset.univ.filter (· ≠ top4V),
        ∑ k : Fin 4, ∑ v ∈ Finset.univ.filter (· ≠ top4V),
          C (toE (quadCoeff P u v)) * UForm (gE P a b c d) 0 u *
            pderiv (pairInit 0 k) (UForm (gE P a b c d) 0 v) =
        C (toE a) * (C (toE (hK P u)) * UForm (gE P a b c d) 0 u) := by
      intro u _
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ Finset.univ.filter (· ≠ top4V),
          ∑ k : Fin 4, C (toE (quadCoeff P u v)) * UForm (gE P a b c d) 0 u *
            pderiv (pairInit 0 k) (UForm (gE P a b c d) 0 v) =
          if weightFin5 v = 1 then C (toE (quadCoeff P u v)) * UForm (gE P a b c d) 0 u else 0 := by
        intro v hv
        rw [← Finset.mul_sum, hD0_U v (Finset.mem_filter.mp hv).2]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hf : (Finset.univ.filter (· ≠ top4V)).filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
          Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun ht ↦ by rw [ht] at h; exact absurd h (by decide), h⟩⟩
      rw [hf, ← Finset.sum_mul, ← map_sum, ← map_sum,
        (constGrad_coeffs hQ h1 hg).2.2.1 u, hc_zero, zero_div, zero_mul, zero_add,
        map_mul, map_mul, mul_assoc]
    rw [Finset.sum_congr rfl hswap1, ← Finset.mul_sum, LOneStep, LForm]
    apply congrArg (C (toE a) * ·)
    exact Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hD0_eq] at hD0_zero
  exact hL0 ((mul_eq_zero.mp hD0_zero).resolve_left (C_toE_ne_zero h1.1))

end ZeroPairGrad

/-! ## Section 5: Invertibility of `zeroDiagMat p` and Reciprocal Rank-1 Exclusion -/

section ReciprocalExclusion

variable {K : Type*} [Field K]

/-- Helper: prove `IsUnit M.det` from `Injective M.mulVec` on `Fin 5 → K`. -/
private theorem isUnit_det_of_injective_mulVec {M : Matrix (Fin 5) (Fin 5) K}
    (hinj : Injective M.mulVec) : IsUnit M.det := by
  have hlin_inj : Injective (Matrix.toLin' M) := hinj
  have hlin_surj : Surjective (Matrix.toLin' M) :=
    LinearMap.injective_iff_surjective.mp hlin_inj
  let e : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) := LinearEquiv.ofBijective (Matrix.toLin' M) ⟨hlin_inj, hlin_surj⟩
  let N : Matrix (Fin 5) (Fin 5) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x; funext i
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
    have hN : Matrix.toLin' N = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
    rw [hN]
    exact congrFun (e.apply_symm_apply x) i
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet⟩

/-- Re-prove `zeroDiagMat_det_isUnit` cleanly using `isUnit_det_of_injective_mulVec`. -/
private theorem zeroDiagMat_isUnit_det {p : Fin 4 → K}
    (hp : ∀ n : Fin 4, p n ≠ 0) (hsum : ∑ n : Fin 4, p n ≠ 0) :
    IsUnit (zeroDiagMat p).det := by
  apply isUnit_det_of_injective_mulVec
  change Injective (Matrix.toLin' (zeroDiagMat p))
  rw [injective_iff_map_eq_zero]
  intro x hx
  change (zeroDiagMat p).mulVec x = 0 at hx
  have hadj (n : Fin 4) : x n.succ = x n.castSucc := by
    have hdiff : (zeroDiagMat p).mulVec x n.castSucc - (zeroDiagMat p).mulVec x n.succ = 0 := by
      rw [hx]; simp
    simp only [Matrix.mulVec, dotProduct] at hdiff
    have hcomb : (∑ k : Fin 5, zeroDiagMat p n.castSucc k * x k) -
        (∑ k : Fin 5, zeroDiagMat p n.succ k * x k) =
        p n * (x n.succ - x n.castSucc) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (k : Fin 5) :
          zeroDiagMat p n.castSucc k * x k - zeroDiagMat p n.succ k * x k =
            (if k = n.succ then p n * x k else 0) - (if k = n.castSucc then p n * x k else 0) := by
        have h := zeroDiagMat_row_sub p n k
        have h1 : zeroDiagMat p n.castSucc k * x k - zeroDiagMat p n.succ k * x k =
            (zeroDiagMat p n.castSucc k - zeroDiagMat p n.succ k) * x k := by ring
        rw [h1, h]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hcomb] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (hp n))
  have hconst (k : Fin 5) : x k = x 0 := by
    fin_cases k
    · rfl
    · exact hadj 0
    · exact (hadj 1).trans (hadj 0)
    · exact (hadj 2).trans ((hadj 1).trans (hadj 0))
    · exact (hadj 3).trans ((hadj 2).trans ((hadj 1).trans (hadj 0)))
  have h0 := congrFun hx 0
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
  have hmul : ∑ k : Fin 5, zeroDiagMat p 0 k * x k = (∑ n : Fin 4, p n) * x 0 := by
    simp_rw [hconst, ← Finset.sum_mul, zeroDiagMat_mul_ones]
  rw [hmul] at h0
  have hx0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left hsum
  ext k; rw [hconst k, hx0]; rfl

/-- Helper: unique index of a weight-1 initial vertex `M`. -/
private def singIdx (M : Cube.InitialVertex 4) : Fin 5 :=
  if M.val 0 = true then 0 else if M.val 1 = true then 1 else if M.val 2 = true then 2
  else if M.val 3 = true then 3 else 4

private theorem singIdx_singInit (j : Fin 5) : singIdx (singInit j) = j := by
  revert j; decide

private theorem singInit_singIdx (M : Cube.InitialVertex 4) (hw : weight M.val = 1) :
    singInit (singIdx M) = M := by
  apply Subtype.ext
  revert M hw; decide

private theorem weight_singInit (j : Fin 5) : weight (singInit j).val = 1 := by
  revert j; decide

private theorem singInit_injective : Injective singInit := by
  intro i j h; have := congrArg singIdx h; simpa [singIdx_singInit] using this

/-- Steps 6–9 of the reciprocal rank-one exclusion (`u ≠ 0`): once the transformed forms `Utilde`,
`Ltilde`, `Ftilde` satisfy the coordinate-free properties from Steps 1–5, we deduce
`Ftilde = C lam * Ltilde ^ 2`, pull it back along the 15 linearly independent forms `Utilde i₀`,
and contradict `Irreducible P`. -/
private theorem reciprocal_nonzero_u_contradiction [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (Ltilde Ftilde : DevRing K)
    (ℓ : Cube.InitialVertex 4 → LayerField K) (hℓ : Ltilde = ∑ M, C (ℓ M) * X M)
    (i₀ : Fin 5) (hi₀ : ℓ (singInit i₀) ≠ 0)
    (M01 M34 : Cube.InitialVertex 4)
    (hM01_w : 2 ≤ weight M01.val) (hM01_2 : M01.val 2 = false)
    (hM01_3 : M01.val 3 = false) (hM01_4 : M01.val 4 = false)
    (hM34_w : 2 ≤ weight M34.val) (hM34_0 : M34.val 0 = false)
    (hM34_1 : M34.val 1 = false) (hM34_2 : M34.val 2 = false)
    (hℓ_M01 : ℓ M01 ≠ 0) (hℓ_M34 : ℓ M34 ≠ 0)
    (Utilde : Fin 5 → Vertex 4 → DevRing K)
    (hUtilde_top : ∀ i : Fin 5, Utilde i top4V = 0)
    (hFtilde_eq : ∀ i : Fin 5, Ftilde = eval₂ (C.comp toE) (Utilde i) (Q_poly P))
    (hLtilde_sum : Ltilde = ∑ v : {v : Vertex 4 // v ≠ top4V}, C (toE (hK P v.val)) * Utilde i₀ v.val)
    (midCoord : Fin 5 → Mid4 → Cube.InitialVertex 4)
    (hUtilde_mid : ∀ (i : Fin 5) (w : Mid4), Utilde i w.val = X (midCoord i w))
    (hmidCoord_inj : ∀ i : Fin 5, Injective (midCoord i))
    (hUtilde_bot : ∀ i : Fin 5, Utilde i bot4V = Ltilde - ∑ w : Mid4, C (toE (hK P w.val)) * X (midCoord i w))
    (hnot_in_mid_sing : ∀ (i : Fin 5) (w : Mid4), midCoord i w ≠ singInit i)
    (hnot_in_mid_false : ∀ (i : Fin 5) (M : Cube.InitialVertex 4), 2 ≤ weight M.val → M.val i = false → ∀ w : Mid4, midCoord i w ≠ M)
    (hnot_in_mid_zero : ∀ (i : Fin 5) (M : Cube.InitialVertex 4), weight M.val = 0 → ∀ w : Mid4, midCoord i w ≠ M) :
    False := by
  classical
  -- Step 6: Every `pderiv N Ftilde` is a scalar multiple of `Ltilde`!
  have hUtilde_lin (i : Fin 5) (v : Vertex 4) :
      ∃ c : Cube.InitialVertex 4 → LayerField K, Utilde i v = ∑ M, C (c M) * X M := by
    by_cases hvt : v = top4V
    · subst hvt; refine ⟨0, ?_⟩
      simp [hUtilde_top i]
    · by_cases hvb : v = bot4V
      · subst hvb
        refine ⟨fun M ↦ ℓ M - ∑ w : Mid4, if midCoord i w = M then toE (hK P w.val) else 0, ?_⟩
        rw [hUtilde_bot i, hℓ]
        simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
        apply congrArg ((∑ M : Cube.InitialVertex 4, C (ℓ M) * X M) - ·)
        trans ∑ M : Cube.InitialVertex 4, ∑ w : Mid4,
            (if midCoord i w = M then C (toE (hK P w.val)) * X M else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
      · refine ⟨fun M ↦ if M = midCoord i ⟨v, hvb, hvt⟩ then 1 else 0, ?_⟩
        rw [hUtilde_mid i ⟨v, hvb, hvt⟩, Finset.sum_eq_single (midCoord i ⟨v, hvb, hvt⟩)]
        · simp
        · intro M _ hM; simp [hM]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hpFtilde_lin (N : Cube.InitialVertex 4) :
      ∃ cN : LayerField K, pderiv N Ftilde = C cN * Ltilde := by
    have hdecomp (i : Fin 5) : ∃ (ci : LayerField K) (di : Mid4 → LayerField K),
        pderiv N Ftilde = C ci * Ltilde + ∑ w : Mid4, C (di w) * X (midCoord i w) := by
      rw [hFtilde_eq i, pderiv_eval₂_Q_poly]
      have hpU_const (v : Vertex 4) : ∃ av : LayerField K, pderiv N (Utilde i v) = C av := by
        obtain ⟨cv, hcv⟩ := hUtilde_lin i v
        exact ⟨cv N, by rw [hcv, pderiv_sum_linear]⟩
      choose av hav using hpU_const
      simp_rw [hav]
      let coef : Vertex 4 → LayerField K := fun u ↦
        ∑ v ∈ Finset.univ.filter (· ≠ top4V), toE (quadCoeff P u v) * av v
      have hsum1 : ∑ u ∈ Finset.univ.filter (· ≠ top4V),
          ∑ v ∈ Finset.univ.filter (· ≠ top4V), C (toE (quadCoeff P u v)) * Utilde i u * C (av v) =
          C (coef bot4V) * Utilde i bot4V +
          ∑ w : Mid4, C (coef w.val) * X (midCoord i w) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ bot4V, by decide⟩)]
        congr 1
        · trans (∑ v ∈ Finset.univ.filter (· ≠ top4V), C (toE (quadCoeff P bot4V v) * av v)) * Utilde i bot4V
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ ↦ by rw [map_mul]; ring
          · rw [← map_sum]
        · refine Finset.sum_bij
            (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun w _ ↦ ⟨w.val, Finset.mem_erase.mpr ⟨w.property.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property.2⟩⟩, Subtype.ext rfl⟩)
            (fun u hu ↦ ?_)
          have hub : u ≠ bot4V := (Finset.mem_erase.mp hu).1
          have hut : u ≠ top4V := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
          rw [← hUtilde_mid i ⟨u, hub, hut⟩]
          trans (∑ v ∈ Finset.univ.filter (· ≠ top4V), C (toE (quadCoeff P u v) * av v)) * Utilde i u
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ ↦ by rw [map_mul]; ring
          · rw [← map_sum]
      rw [hsum1, hUtilde_bot i, mul_sub, Finset.mul_sum]
      refine ⟨coef bot4V, fun w ↦ coef w.val - coef bot4V * toE (hK P w.val), ?_⟩
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, map_mul, mul_assoc]
      ring
    choose ci di hdi using hdecomp
    have hcoeff_out (i : Fin 5) (M : Cube.InitialVertex 4) (hout : ∀ w : Mid4, midCoord i w ≠ M) :
        (pderiv N Ftilde).coeff (Finsupp.single M 1) = ci i * ℓ M := by
      rw [hdi i, hℓ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_single_sum_linear, coeff_sum]
      have h0 : ∑ w : Mid4, (C (di i w) * X (midCoord i w)).coeff (Finsupp.single M 1) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        rw [coeff_C_mul, coeff_X]
        have hne : Finsupp.single (midCoord i w) (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
          have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
          rw [Finsupp.single_eq_of_ne (hout w).symm, Finsupp.single_eq_same] at h1'
          exact zero_ne_one h1'
        simp [hne]
      rw [h0, add_zero]
    have hc23 : ci 2 = ci 3 := mul_right_cancel₀ hℓ_M01
      ((hcoeff_out 2 M01 (hnot_in_mid_false 2 M01 hM01_w hM01_2)).symm.trans
        (hcoeff_out 3 M01 (hnot_in_mid_false 3 M01 hM01_w hM01_3)))
    have hc24 : ci 2 = ci 4 := mul_right_cancel₀ hℓ_M01
      ((hcoeff_out 2 M01 (hnot_in_mid_false 2 M01 hM01_w hM01_2)).symm.trans
        (hcoeff_out 4 M01 (hnot_in_mid_false 4 M01 hM01_w hM01_4)))
    have hc02 : ci 0 = ci 2 := mul_right_cancel₀ hℓ_M34
      ((hcoeff_out 0 M34 (hnot_in_mid_false 0 M34 hM34_w hM34_0)).symm.trans
        (hcoeff_out 2 M34 (hnot_in_mid_false 2 M34 hM34_w hM34_2)))
    have hc12 : ci 1 = ci 2 := mul_right_cancel₀ hℓ_M34
      ((hcoeff_out 1 M34 (hnot_in_mid_false 1 M34 hM34_w hM34_1)).symm.trans
        (hcoeff_out 2 M34 (hnot_in_mid_false 2 M34 hM34_w hM34_2)))
    have hci_eq (i : Fin 5) : ci i = ci 2 := by
      fin_cases i
      · exact hc02
      · exact hc12
      · rfl
      · exact hc23.symm
      · exact hc24.symm
    have hcoeff_all (M : Cube.InitialVertex 4) :
        (pderiv N Ftilde).coeff (Finsupp.single M 1) = ci 2 * ℓ M := by
      by_cases hM0 : weight M.val = 0
      · rw [← hci_eq 0]; exact hcoeff_out 0 M (hnot_in_mid_zero 0 M hM0)
      · by_cases hM1' : weight M.val = 1
        · rw [← singInit_singIdx M hM1', ← hci_eq (singIdx M)]
          exact hcoeff_out (singIdx M) _ (hnot_in_mid_sing (singIdx M))
        · have hM2 : 2 ≤ weight M.val := by omega
          have hex_false : ∃ i : Fin 5, M.val i = false := by
            by_contra hall; push Not at hall
            have h5 : weight M.val = 5 := by
              simp only [weight]
              have hf : Finset.univ.filter (fun j : Fin 5 ↦ M.val j = true) = Finset.univ := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                cases h : M.val j
                · exact absurd h (hall j)
                · rfl
              rw [hf, Finset.card_univ, Fintype.card_fin]
            have := M.property; omega
          obtain ⟨i, hMi⟩ := hex_false
          rw [← hci_eq i]
          exact hcoeff_out i M (hnot_in_mid_false i M hM2 hMi)
    refine ⟨ci 2, ?_⟩
    have hlin_p : pderiv N Ftilde = ∑ M : Cube.InitialVertex 4,
        C ((pderiv N Ftilde).coeff (Finsupp.single M 1)) * X M := by
      have hex : ∃ c : Cube.InitialVertex 4 → LayerField K, pderiv N Ftilde = ∑ M, C (c M) * X M := by
        refine ⟨fun M ↦ ci 0 * ℓ M + ∑ w : Mid4, if midCoord 0 w = M then di 0 w else 0, ?_⟩
        rw [hdi 0, hℓ, Finset.mul_sum]
        simp_rw [map_add, add_mul, Finset.sum_add_distrib, map_mul, mul_assoc]
        apply congrArg ((∑ M : Cube.InitialVertex 4, C (ci 0) * (C (ℓ M) * X M)) + ·)
        trans ∑ M : Cube.InitialVertex 4, ∑ w : Mid4,
            (if midCoord 0 w = M then C (di 0 w) * X M else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
      rcases hex with ⟨c, hc⟩
      rw [hc]
      refine Finset.sum_congr rfl fun M _ ↦ by rw [coeff_single_sum_linear]
    rw [hlin_p, hℓ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ by rw [hcoeff_all M, map_mul, mul_assoc]
  -- Step 7: Use `pderiv_comm` + Euler's identity to get `Ftilde = C lam * Ltilde ^ 2`
  choose cN hcN using hpFtilde_lin
  set M₀ : Cube.InitialVertex 4 := singInit i₀
  have hcN_eq (N : Cube.InitialVertex 4) : cN N = (cN M₀ / ℓ M₀) * ℓ N := by
    have hcomm := pderiv_comm N M₀ Ftilde
    rw [hcN M₀, hcN N, pderiv_C_mul, pderiv_C_mul, hℓ, pderiv_sum_linear, pderiv_sum_linear,
      ← map_mul, ← map_mul] at hcomm
    have hE := MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) hcomm
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]
    linear_combination -hE
  set lam : LayerField K := cN M₀ / (2 * ℓ M₀)
  have h2ne : (2 : LayerField K) ≠ 0 := by norm_num
  have hp_diff (N : Cube.InitialVertex 4) : pderiv N (Ftilde - C lam * Ltilde ^ 2) = 0 := by
    rw [map_sub, hcN N, hcN_eq N, pderiv_C_mul, sq, Derivation.leibniz, smul_eq_mul,
      hℓ, pderiv_sum_linear]
    have hlam : 2 * lam * ℓ N = cN M₀ / ℓ M₀ * ℓ N := by
      simp only [lam]; field_simp [h2ne, hi₀]
    rw [← hℓ]
    calc C (cN M₀ / ℓ M₀ * ℓ N) * Ltilde - C lam * (Ltilde * C (ℓ N) + Ltilde * C (ℓ N))
        = C (cN M₀ / ℓ M₀ * ℓ N - 2 * lam * ℓ N) * Ltilde := by
          simp only [map_sub, map_mul, map_ofNat]; ring
      _ = 0 := by rw [hlam, sub_self, map_zero, zero_mul]
  have hFtilde_sq : Ftilde = C lam * Ltilde ^ 2 := by
    obtain ⟨qF, hqF⟩ := eval₂_Q_poly_isHomogQuad toE P (Utilde 0) (hUtilde_lin 0)
    rw [← hFtilde_eq 0] at hqF
    have hdiff_quad : Ftilde - C lam * Ltilde ^ 2 =
        ∑ M : Cube.InitialVertex 4, ∑ N : Cube.InitialVertex 4,
          C (qF M N - lam * ℓ M * ℓ N) * X M * X N := by
      rw [hqF, sq, hℓ, Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      simp only [map_sub, map_mul]; ring
    have heuler := euler_homog_quad (fun M N ↦ qF M N - lam * ℓ M * ℓ N)
    rw [← hdiff_quad] at heuler
    have hlhs0 : ∑ N : Cube.InitialVertex 4, X N * pderiv N (Ftilde - C lam * Ltilde ^ 2) = 0 := by
      apply Finset.sum_eq_zero; intro N _; rw [hp_diff N, mul_zero]
    rw [hlhs0] at heuler
    have h2dev : (2 : DevRing K) ≠ 0 := by
      have h : (2 : DevRing K) = C (2 : LayerField K) := (map_ofNat C 2).symm
      rw [h]; intro h0
      exact h2ne (MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by rw [h0, map_zero]))
    exact sub_eq_zero.mp ((mul_eq_zero.mp heuler.symm).resolve_left h2dev)
  -- Step 8: Show `{Utilde i₀ v | v ≠ top4V}` are 15 linearly independent linear forms!
  let Prop4 := {v : Vertex 4 // v ≠ top4V}
  let uMap : Prop4 → DevRing K := fun v ↦ Utilde i₀ v.val
  have hLI_u : LinearIndependent (LayerField K) uMap := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨bot4V, by decide⟩ : Prop4))] at hc
    have hbot_zero : c ⟨bot4V, by decide⟩ = 0 := by
      have h0 := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit i₀) 1)) hc
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_sum] at h0
      have hmid0 : ∑ v ∈ Finset.univ.erase (⟨bot4V, by decide⟩ : Prop4),
          (c v • uMap v).coeff (Finsupp.single (singInit i₀) 1) = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        have hvb : v.val ≠ bot4V := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        change (C (c v) * Utilde i₀ v.val).coeff _ = 0
        rw [hUtilde_mid i₀ ⟨v.val, hvb, v.property⟩, coeff_C_mul, coeff_X]
        have hne_s := hnot_in_mid_sing i₀ ⟨v.val, hvb, v.property⟩
        have hne : Finsupp.single (midCoord i₀ ⟨v.val, hvb, v.property⟩) (1 : ℕ) ≠
            Finsupp.single (singInit i₀) 1 := fun he ↦ by
          have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (singInit i₀)) he
          rw [Finsupp.single_eq_of_ne hne_s.symm, Finsupp.single_eq_same] at h1'
          exact zero_ne_one h1'
        simp [hne]
      rw [hmid0, add_zero, Algebra.smul_def, MvPolynomial.algebraMap_eq] at h0
      change (C (c ⟨bot4V, by decide⟩) * Utilde i₀ bot4V).coeff _ = 0 at h0
      rw [hUtilde_bot i₀, coeff_C_mul, coeff_sub, hℓ, coeff_single_sum_linear, coeff_sum] at h0
      have htail0 : ∑ w : Mid4, (C (toE (hK P w.val)) * X (midCoord i₀ w)).coeff
          (Finsupp.single (singInit i₀) 1) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        rw [coeff_C_mul, coeff_X]
        have hne_s := hnot_in_mid_sing i₀ w
        have hne : Finsupp.single (midCoord i₀ w) (1 : ℕ) ≠
            Finsupp.single (singInit i₀) 1 := fun he ↦ by
          have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (singInit i₀)) he
          rw [Finsupp.single_eq_of_ne hne_s.symm, Finsupp.single_eq_same] at h1'
          exact zero_ne_one h1'
        simp [hne]
      rw [htail0, sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hi₀
    rw [hbot_zero, zero_smul, zero_add] at hc
    intro v
    by_cases hvb : v = ⟨bot4V, by decide⟩
    · rwa [hvb]
    · have hvb' : v.val ≠ bot4V := fun h ↦ hvb (Subtype.ext h)
      let w₀ : Mid4 := ⟨v.val, hvb', v.property⟩
      have hcv := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (midCoord i₀ w₀) 1)) hc
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum, Finset.sum_eq_single v] at hcv
      · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hcv
        change (C (c v) * Utilde i₀ v.val).coeff _ = 0 at hcv
        rw [hUtilde_mid i₀ w₀, coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one] at hcv
        exact hcv
      · intro u hu huv
        have hub : u.val ≠ bot4V := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        change (C (c u) * Utilde i₀ u.val).coeff _ = 0
        rw [hUtilde_mid i₀ ⟨u.val, hub, u.property⟩, coeff_C_mul, coeff_X]
        have hne_m : midCoord i₀ ⟨u.val, hub, u.property⟩ ≠ midCoord i₀ w₀ := fun h ↦
          huv (Subtype.ext (congrArg (Subtype.val : Mid4 → Vertex 4) (hmidCoord_inj i₀ h)))
        have hne : Finsupp.single (midCoord i₀ ⟨u.val, hub, u.property⟩) (1 : ℕ) ≠
            Finsupp.single (midCoord i₀ w₀) 1 := fun he ↦ by
          have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (midCoord i₀ w₀)) he
          rw [Finsupp.single_eq_of_ne hne_m.symm, Finsupp.single_eq_same] at h1'
          exact zero_ne_one h1'
        simp [hne]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hvb, Finset.mem_univ v⟩) h
  -- Step 9: Pull back `Ftilde = C lam * Ltilde ^ 2` along injective `eval₂Hom C uMap`
  let toProp : MvPolynomial (Vertex 4) K →+* MvPolynomial Prop4 (LayerField K) :=
    eval₂Hom (C.comp toE) (fun v ↦ if hv : v ≠ top4V then X ⟨v, hv⟩ else 0)
  have heval_toProp (Q : MvPolynomial (Vertex 4) K) :
      eval₂Hom C uMap (toProp Q) = eval₂ (C.comp toE) (update (Utilde i₀) top4V 0) Q := by
    induction Q using MvPolynomial.induction_on with
    | C s => simp [toProp]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, eval₂_add, h₁, h₂]
    | mul_X p₁ v ih =>
      rw [map_mul, map_mul, ih, eval₂_mul]
      congr 1
      by_cases hvt : v = top4V
      · subst hvt; simp [toProp]
      · simp [toProp, hvt, uMap]
  have hQ_eval : eval₂Hom C uMap (toProp (Q_poly P)) = Ftilde := by
    rw [heval_toProp, hFtilde_eq i₀]
    simp only [Q_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2.1]
  have hA_eval : eval₂Hom C uMap (toProp (Ahat_poly P)) = Ltilde := by
    rw [heval_toProp, hLtilde_sum, Ahat_poly, eval₂_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
    have htop0 : eval₂ (C.comp toE) (update (Utilde i₀) top4V 0) (C (hK P top4V) * X top4V) = 0 := by
      rw [eval₂_mul, eval₂_C, eval₂_X, hK_top, map_zero, zero_mul]
    rw [htop0, zero_add]
    refine Finset.sum_bij (fun v hv ↦ (⟨v, Finset.ne_of_mem_erase hv⟩ : Prop4))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg (Subtype.val : Prop4 → Vertex 4) h)
      (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun v hv ↦ ?_)
    rw [eval₂_mul, eval₂_C, eval₂_X, update_of_ne (Finset.ne_of_mem_erase hv)]; rfl
  choose A_u hA_u using fun v : Prop4 ↦ hUtilde_lin i₀ v.val
  have hProp_eq : toProp (Q_poly P) = C lam * (toProp (Ahat_poly P)) ^ 2 := by
    apply eval₂_injective_of_linearIndependent A_u uMap hA_u hLI_u
    rw [map_mul, map_pow, eval₂Hom_C, hQ_eval, hA_eval, hFtilde_sq]
  have hren_toProp (Q : MvPolynomial (Vertex 4) K) (hfree : Q = eval₂Hom C (update X top4V 0) Q) :
      rename (Subtype.val : Prop4 → Vertex 4) (toProp Q) = map toE Q := by
    conv_rhs => rw [hfree]
    have hcomp (R : MvPolynomial (Vertex 4) K) :
        rename (Subtype.val : Prop4 → Vertex 4) (toProp R) =
          map toE (eval₂Hom C (update X top4V 0) R) := by
      induction R using MvPolynomial.induction_on with
      | C s => simp [toProp]
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X p₁ v ih =>
        rw [map_mul, map_mul, map_mul, map_mul, ih]
        congr 1
        by_cases hvt : v = top4V
        · subst hvt; simp [toProp]
        · simp [toProp, hvt]
    exact hcomp Q
  have hQ_free : Q_poly P = eval₂Hom C (update X top4V 0) (Q_poly P) := by
    simp only [Q_poly, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2.1]
  have hA_free : Ahat_poly P = eval₂Hom C (update X top4V 0) (Ahat_poly P) := by
    simp only [Ahat_poly, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvt : v = top4V
    · subst hvt; simp [hK_top]
    · simp [hvt]
  have hQ_eq_A2 : map toE (Q_poly P) = map toE (Ahat_poly P) * (C lam * map toE (Ahat_poly P)) := by
    have h := congrArg (rename (Subtype.val : Prop4 → Vertex 4)) hProp_eq
    rw [map_mul, map_pow, rename_C, hren_toProp (Q_poly P) hQ_free,
      hren_toProp (Ahat_poly P) hA_free] at h
    rw [h]; ring
  exact not_irreducible_of_Ahat_dvd_Q hQ h1 hg ⟨C lam * map toE (Ahat_poly P), hQ_eq_A2⟩ hIrr

set_option maxHeartbeats 800000 in
/-- **Reciprocal rank-one exclusion**: `∀ n, r_n * p_n = 1`, `∀ i, L_i = L_0 ≠ 0`, and `M₁ ≠ 0`
contradict `Irreducible P` and `Consistent5 (polyFn P)`. -/
private theorem false_of_reciprocal_rank_one [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hL0 : LOneStep P a b c d 0 ≠ 0)
    (hLeq : ∀ i : Fin 5, LOneStep P a b c d i = LOneStep P a b c d 0)
    (hM1_ne : singletonBlock (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) ≠ 0)
    (hRecip : ∀ n : Fin 4, hK P (lagW3 n) * g (singV n) = 1) :
    False := by
  classical
  let r : Fin 4 → K := fun n ↦ hK P (lagW3 n)
  let p : Fin 4 → K := fun n ↦ g (singV n)
  have hp_ne (n : Fin 4) : p n ≠ 0 := fun h ↦ by
    have h1' : r n * p n = 1 := hRecip n; rw [h, mul_zero] at h1'; exact zero_ne_one h1'
  have hr_ne (n : Fin 4) : r n ≠ 0 := fun h ↦ by
    have h1' : r n * p n = 1 := hRecip n; rw [h, zero_mul] at h1'; exact zero_ne_one h1'
  -- Step 1: Adjacent identities `g (update v n true) = p n * hK P v`
  have hadj (n : Fin 4) (v : Vertex 4) (hv : v n = false) (hw : weight v ≤ 2) :
      g (update v n true) = p n * hK P v := by
    have hsub : LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ = 0 := by
      rw [hLeq n.castSucc, hLeq n.succ, sub_self]
    have hcoeff := coeff_LForm_adjacent_sub (gE P a b c d) (fun w ↦ toE (hK P w)) n hv hw
    change (LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ).coeff _ = _ at hcoeff
    rw [hsub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hg] at hcoeff
    have hKeq : hK P v = r n * g (update v n true) := toE_injective (by
      rw [map_mul]; linear_combination -hcoeff)
    calc g (update v n true) = (p n * r n) * g (update v n true) := by
          rw [mul_comm (p n) (r n), hRecip n, one_mul]
      _ = p n * (r n * g (update v n true)) := by ring
      _ = p n * hK P v := by rw [← hKeq]
  -- Parameter `u := hK P (singV 0) / p 0`
  set u : K := hK P (singV 0) / p 0
  have hh_sing (i : Fin 4) : hK P (singV i) = u * p i := by
    by_cases hi0 : i = 0
    · subst hi0; exact (div_mul_cancel₀ _ (hp_ne 0)).symm
    · have h1' := hadj i (singV 0) (by simp [singV, bot4V, hi0]) (by rw [weight_singV]; omega)
      have h2' := hadj 0 (singV i) (by simp [singV, bot4V, Ne.symm hi0]) (by rw [weight_singV]; omega)
      have hpair : update (singV 0) i true = update (singV i) 0 true := by
        funext k; by_cases hk1 : k = i <;> by_cases hk2 : k = 0 <;>
          simp [singV, bot4V, hk1, hk2, hi0, Ne.symm hi0]
      rw [hpair] at h1'
      have heq : p 0 * hK P (singV i) = p 0 * (u * p i) := by
        calc p 0 * hK P (singV i) = p i * hK P (singV 0) := h2'.symm.trans h1'
          _ = p i * (u * p 0) := by rw [div_mul_cancel₀ _ (hp_ne 0)]
          _ = p 0 * (u * p i) := by ring
      exact mul_left_cancel₀ (hp_ne 0) heq
  have hg_pair (i j : Fin 4) (hij : i ≠ j) : g (pairV i j) = u * p i * p j := by
    have h := hadj j (singV i) (by simp [singV, bot4V, hij.symm]) (by rw [weight_singV]; omega)
    rw [pairV, h, hh_sing i]; ring
  -- Step 2: Common second-order polynomial `F := QOneStep 0`
  have hQeq (i : Fin 5) : QOneStep P a b c d i = QOneStep P a b c d 0 := by
    have hcr := second_order_cross hQ hc h1 hg 0 i
    rw [hLeq i] at hcr
    have hfac : LOneStep P a b c d 0 * (QOneStep P a b c d i - QOneStep P a b c d 0) = 0 := by
      linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hL0)
  -- Step 3: Split on `u = 0` vs `u ≠ 0`
  by_cases hu : u = 0
  · -- `u = 0` ⇒ all weight-2 entries of `g` vanish ⇒ contradiction by `false_of_zero_pair_grad`!
    have hg2 : ∀ v : Vertex 4, weight v = 2 → g v = 0 := by
      intro v hv
      have hex : ∃ i j : Fin 4, i ≠ j ∧ v = pairV i j := by revert v hv; decide
      rcases hex with ⟨i, j, hij, rfl⟩
      rw [hg_pair i j hij, hu, zero_mul, zero_mul]
    exact false_of_zero_pair_grad hQ h1 hg hg2 hL0 (cs := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      (fun i ↦ by rw [hQeq i, map_one, map_one, one_mul])
  · -- `u ≠ 0`: change coordinates to `(Z_0..Z_4, e_pairs, e_triples)` and use two-pair connectivity!
    have hsum_p : ∑ n : Fin 4, p n = a := by
      apply toE_injective
      have h := sum_gE_weight h1 1
      have hbij : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1), gE P a b c d v =
          ∑ n : Fin 4, toE (p n) := by
        refine Finset.sum_bij (fun v _ ↦ if v 0 = true then 0 else if v 1 = true then 1 else if v 2 = true then 2 else 3)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun v₁ hv₁ v₂ hv₂ heq ↦ by
            have h1' : weight v₁ = 1 := congrArg Fin.val (Finset.mem_filter.mp hv₁).2
            have h2' : weight v₂ = 1 := congrArg Fin.val (Finset.mem_filter.mp hv₂).2
            revert v₁ v₂ h1' h2' heq; decide)
          (fun n _ ↦ ⟨singV n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (weight_singV n)⟩,
            by revert n; decide⟩)
          (fun v hv ↦ by
            have h1' : weight v = 1 := congrArg Fin.val (Finset.mem_filter.mp hv).2
            have hsing : v = singV (if v 0 = true then 0 else if v 1 = true then 1 else if v 2 = true then 2 else 3) := by
              revert v h1'; decide
            rw [hg v]; conv_lhs => rw [hsing])
      rw [hbij, ← map_sum] at h
      simpa using h
    set Cmat : Matrix (Fin 5) (Fin 5) K := zeroDiagMat p
    set Bmat : Matrix (Fin 5) (Fin 5) K := zeroDiagMat r
    have hCunit : IsUnit Cmat.det := zeroDiagMat_isUnit_det hp_ne (by rw [hsum_p]; exact h1.1)
    set Cinv : Matrix (Fin 5) (Fin 5) K := Cmat⁻¹
    have hCmul : Cmat * Cinv = 1 := Matrix.mul_nonsing_inv Cmat hCunit
    have hCmulL : Cinv * Cmat = 1 := Matrix.nonsing_inv_mul Cmat hCunit
    -- Define the `tail` (weight ≥ 2 part) of `ZForm g j`
    let tail : Fin 5 → DevRing K := fun j ↦
      ∑ N ∈ Finset.univ.filter (fun N : Cube.InitialVertex 4 ↦ 2 ≤ weight N.val ∧ N.val j = false),
        C (toE (g (Fin.removeNth j N.val))) * X N
    have hZ_split (j : Fin 5) :
        ZForm (gE P a b c d) j =
          -(∑ m : Fin 5, C (toE (Cmat j m)) * X (singInit m)) - tail j := by
      rw [ZForm_eq_sum_single]
      have hpart : (Finset.univ : Finset (Cube.InitialVertex 4)) =
          Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 0) ∪
          (Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1) ∪
           Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ 2 ≤ weight M.val)) := by
        ext M; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd1 : Disjoint (Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 0))
          (Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1) ∪
           Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ 2 ≤ weight M.val)) := by
        rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ by omega,
               Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ by omega⟩
      have hd2 : Disjoint (Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1))
          (Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ 2 ≤ weight M.val)) :=
        Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ by omega
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
      -- weight 0 term is 0 since `g bot4V = 0`
      have h0 : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 0),
          C ((ZForm (gE P a b c d) j).coeff (Finsupp.single M 1)) * X M = 0 := by
        apply Finset.sum_eq_zero; intro M hM
        rw [coeff_ZForm]
        have hM0 : weight M.val = 0 := (Finset.mem_filter.mp hM).2
        split_ifs with hMj
        · have hrb : (Fin.removeNth j M.val : Vertex 4) = bot4V := by
            have := weight_removeNth_of_false M.val j hMj
            rw [hM0] at this; revert this; generalize Fin.removeNth j M.val = w; revert w; decide
          rw [hrb, gE_bot h1, neg_zero, map_zero, zero_mul]
        · simp
      -- weight 1 term is `- ∑ m, C (toE (Cmat j m)) * X (singInit m)`
      have h1_term : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1),
          C ((ZForm (gE P a b c d) j).coeff (Finsupp.single M 1)) * X M =
          -(∑ m : Fin 5, C (toE (Cmat j m)) * X (singInit m)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun M _ ↦ singIdx M) (fun _ _ ↦ Finset.mem_univ _)
          (fun M₁ hM₁ M₂ hM₂ heq ↦ by
            rw [← singInit_singIdx M₁ (Finset.mem_filter.mp hM₁).2,
                ← singInit_singIdx M₂ (Finset.mem_filter.mp hM₂).2, heq])
          (fun m _ ↦ ⟨singInit m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singInit m⟩,
            singIdx_singInit m⟩)
          (fun M hM ↦ ?_)
        have hMeq : singInit (singIdx M) = M := singInit_singIdx M (Finset.mem_filter.mp hM).2
        set m := singIdx M
        rw [← hMeq, coeff_ZForm]
        by_cases hjm : j = m
        · subst hjm; simp [singInit, Cmat, zeroDiagMat]
        · have hmf : (singInit m).val j = false := by simp [singInit, hjm]
          have hrem : (Fin.removeNth j (singInit m).val : Vertex 4) = singV (ell j m) :=
            removeNth_singInit_eq' j m hjm
          simp [hmf, hrem, hg, Cmat, zeroDiagMat, hjm, p, map_neg]; ring
      -- weight ≥ 2 term is `- tail j`
      have h2_term : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ 2 ≤ weight M.val),
          C ((ZForm (gE P a b c d) j).coeff (Finsupp.single M 1)) * X M = -tail j := by
        simp only [tail, ← Finset.sum_neg_distrib]
        rw [Finset.sum_filter]
        have hrhs : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ 2 ≤ weight M.val ∧ M.val j = false),
            -(C (toE (g (Fin.removeNth j M.val))) * X M) =
            ∑ M : Cube.InitialVertex 4,
              if 2 ≤ weight M.val then
                (if M.val j = false then -(C (toE (g (Fin.removeNth j M.val))) * X M) else 0)
              else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          by_cases h1' : 2 ≤ weight M.val <;> by_cases h2' : M.val j = false <;> simp [h1', h2']
        rw [hrhs]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        by_cases h2M : 2 ≤ weight M.val
        · rw [ite_eq_left h2M, ite_eq_left h2M, coeff_ZForm]
          by_cases hMj : M.val j = false
          · rw [ite_eq_left hMj, ite_eq_left hMj, hg, map_neg]; ring
          · simp [hMj]
        · rw [ite_eq_right h2M, ite_eq_right h2M]
      rw [h0, h1_term, h2_term, zero_add, sub_eq_add_neg]
    -- Define the automorphism `Ψ : DevRing K →+* DevRing K` (`X (singInit k) ↦ Yinv k`)
    let Yinv : Cube.InitialVertex 4 → DevRing K := fun M ↦
      if weight M.val = 1 then
        -∑ j : Fin 5, C (toE (Cinv (singIdx M) j)) * (X (singInit j) + tail j)
      else X M
    let Ψ : DevRing K →+* DevRing K := eval₂Hom C Yinv
    have hΨ_high (M : Cube.InitialVertex 4) (hM : weight M.val ≠ 1) : Ψ (X M) = X M := by
      simp [Ψ, Yinv, hM]
    have hΨ_tail (j : Fin 5) : Ψ (tail j) = tail j := by
      simp only [tail, map_sum, map_mul, eval₂Hom_C, Ψ]
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      have hN1 : weight N.val ≠ 1 := by have := (Finset.mem_filter.mp hN).2.1; omega
      simp [Yinv, hN1]
    have hΨ_Z (j : Fin 5) : Ψ (ZForm (gE P a b c d) j) = X (singInit j) := by
      rw [hZ_split j, map_sub, map_neg, map_sum, hΨ_tail j]
      have h1' : -(∑ m : Fin 5, Ψ (C (toE (Cmat j m)) * X (singInit m))) =
          ∑ r : Fin 5, C (toE ((Cmat * Cinv) j r)) * (X (singInit r) + tail r) := by
        have hstep (m : Fin 5) :
            Ψ (C (toE (Cmat j m)) * X (singInit m)) =
              -(∑ r : Fin 5, C (toE (Cmat j m * Cinv m r)) * (X (singInit r) + tail r)) := by
          rw [map_mul, eval₂Hom_C, eval₂Hom_X']
          dsimp only [Yinv]
          rw [ite_eq_left (weight_singInit m), singIdx_singInit]
          rw [show C (toE (Cmat j m)) * -∑ r : Fin 5, C (toE (Cinv m r)) * (X (singInit r) + tail r) =
            -(C (toE (Cmat j m)) * ∑ r : Fin 5, C (toE (Cinv m r)) * (X (singInit r) + tail r)) by ring]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul, ← map_mul]
        simp_rw [hstep, Finset.sum_neg_distrib, neg_neg]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_apply, map_sum, map_sum, Finset.sum_mul]
      rw [h1', hCmul]
      simp only [Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [Ne.symm hrj]
      · intro h; exact absurd (Finset.mem_univ j) h
    -- Also define the inverse `Φ` to prove `Ψ` is injective
    let Yfwd : Cube.InitialVertex 4 → DevRing K := fun M ↦
      if weight M.val = 1 then ZForm (gE P a b c d) (singIdx M) else X M
    let Φ : DevRing K →+* DevRing K := eval₂Hom C Yfwd
    have hΦΨ : ∀ q : DevRing K, Φ (Ψ q) = q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C s => simp [Φ, Ψ]
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X p₁ M ih =>
        rw [map_mul, map_mul, ih]
        congr 1
        by_cases hM1 : weight M.val = 1
        · rw [← singInit_singIdx M hM1]
          set k := singIdx M
          have hΦ_tail (j : Fin 5) : Φ (tail j) = tail j := by
            simp only [tail, map_sum, map_mul, eval₂Hom_C, Φ]
            refine Finset.sum_congr rfl fun N hN ↦ ?_
            have hN1 : weight N.val ≠ 1 := by have := (Finset.mem_filter.mp hN).2.1; omega
            simp [Yfwd, hN1]
          have hterm (j : Fin 5) :
              Φ (X (singInit j)) + Φ (tail j) = -(∑ m : Fin 5, C (toE (Cmat j m)) * X (singInit m)) := by
            rw [hΦ_tail j]
            simp only [Φ, eval₂Hom_X', Yfwd, weight_singInit, ite_true, singIdx_singInit, hZ_split j]
            ring
          have hΨk : Ψ (X (singInit k)) = -∑ j : Fin 5, C (toE (Cinv k j)) * (X (singInit j) + tail j) := by
            simp only [Ψ, eval₂Hom_X', Yinv, weight_singInit, ite_true, singIdx_singInit]
          rw [hΨk, map_neg, map_sum]
          have hstep (j : Fin 5) :
              Φ (C (toE (Cinv k j)) * (X (singInit j) + tail j)) =
                -(∑ m : Fin 5, C (toE (Cinv k j * Cmat j m)) * X (singInit m)) := by
            rw [map_mul, eval₂Hom_C, map_add, hterm j]
            rw [show C (toE (Cinv k j)) * -∑ m : Fin 5, C (toE (Cmat j m)) * X (singInit m) =
              -(C (toE (Cinv k j)) * ∑ m : Fin 5, C (toE (Cmat j m)) * X (singInit m)) by ring]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, ← map_mul, ← map_mul]
          simp_rw [hstep, Finset.sum_neg_distrib, neg_neg]
          rw [Finset.sum_comm]
          trans ∑ m : Fin 5, C (toE ((Cinv * Cmat) k m)) * X (singInit m)
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Matrix.mul_apply, map_sum, map_sum, Finset.sum_mul]
          · rw [hCmulL]
            rw [Finset.sum_eq_single k]
            · simp
            · intro m _ hmk; simp [Ne.symm hmk]
            · intro h; exact absurd (Finset.mem_univ k) h
        · simp [Ψ, Φ, Yinv, Yfwd, hM1]
    have hΨ_inj : Injective Ψ := fun p₁ p₂ h ↦ by
      have := congrArg Φ h; rwa [hΦΨ p₁, hΦΨ p₂] at this
    -- Step 4: Analyze `L̃ := Ψ (LOneStep 0)` and its coefficients `ℓ : InitialVertex 4 → LayerField K`
    set Ltilde : DevRing K := Ψ (LOneStep P a b c d 0)
    have hLtilde_lin : ∃ ℓ : Cube.InitialVertex 4 → LayerField K,
        Ltilde = ∑ M : Cube.InitialVertex 4, C (ℓ M) * X M := by
      have hY_lin (M : Cube.InitialVertex 4) :
          ∃ cM : Cube.InitialVertex 4 → LayerField K, Yinv M = ∑ N, C (cM N) * X N := by
        by_cases hM1 : weight M.val = 1
        · dsimp only [Yinv]; rw [ite_eq_left hM1]
          let fN (N : Cube.InitialVertex 4) (j : Fin 5) : LayerField K :=
            toE (Cinv (singIdx M) j) *
              ((if N = singInit j then 1 else 0) +
               (if 2 ≤ weight N.val ∧ N.val j = false then toE (g (Fin.removeNth j N.val)) else 0))
          refine ⟨fun N ↦ -∑ j : Fin 5, fN N j, ?_⟩
          have h1' (j : Fin 5) :
              ∑ N : Cube.InitialVertex 4, C (fN N j) * X N =
                C (toE (Cinv (singIdx M) j)) * (X (singInit j) + tail j) := by
            rw [mul_add]
            simp only [fN, mul_add, map_add, add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single (singInit j)]
              · simp
              · intro N _ hN; simp [hN]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [tail, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun N _ ↦ ?_
              split_ifs <;> simp [map_mul, mul_assoc]
          rw [sum_C_neg_sum_mul_X fN]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ (h1' j).symm
        · refine ⟨fun N ↦ if N = M then 1 else 0, ?_⟩
          dsimp only [Yinv]; rw [ite_eq_right hM1]
          rw [Finset.sum_eq_single M]
          · simp
          · intro N _ hN; simp [hN]
          · intro h; exact absurd (Finset.mem_univ M) h
      choose cM hcM using hY_lin
      refine ⟨fun N ↦ ∑ M : Cube.InitialVertex 4,
        (LOneStep P a b c d 0).coeff (Finsupp.single M 1) * cM M N, ?_⟩
      change Ψ (LOneStep P a b c d 0) = _
      conv_lhs => rw [LOneStep, LForm_eq_sum_single]
      rw [map_sum]
      change ∑ M : Cube.InitialVertex 4, Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single M 1)) * X M) = _
      have hterm (M : Cube.InitialVertex 4) :
          Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single M 1)) * X M) =
            ∑ N : Cube.InitialVertex 4,
              C ((LOneStep P a b c d 0).coeff (Finsupp.single M 1) * cM M N) * X N := by
        rw [map_mul, eval₂Hom_C, eval₂Hom_X', hcM M, Finset.mul_sum]
        refine Finset.sum_congr rfl fun N _ ↦ by rw [← mul_assoc, ← map_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
    obtain ⟨ℓ, hℓ⟩ := hLtilde_lin
    have hLtilde_ne : Ltilde ≠ 0 := fun h ↦ hL0 (hΨ_inj (by
      change Ltilde = Ψ 0; rw [h, map_zero]))
    -- Singleton row `m_row` of `M₁` is nonzero, so `∃ i₀, ℓ (singInit i₀) ≠ 0`
    set M1 : Matrix (Fin 5) (Fin 5) K := singletonBlock r p
    have hM1_const (i k : Fin 5) : M1 i k = M1 0 k := by
      apply toE_injective
      have hi := coeff_LForm_singInit (gE P a b c d) (fun w ↦ toE (hK P w)) (by rw [hK_bot hQ h1, map_one]) i k
      have h0 := coeff_LForm_singInit (gE P a b c d) (fun w ↦ toE (hK P w)) (by rw [hK_bot hQ h1, map_one]) 0 k
      change (LOneStep P a b c d i).coeff _ = _ at hi
      change (LOneStep P a b c d 0).coeff _ = _ at h0
      rw [hLeq i] at hi
      have heq := hi.symm.trans h0
      have hmap (i' k' : Fin 5) :
          singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) i' k' =
          toE (M1 i' k') := by
        simp only [M1, singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
          zeroDiagMat, r, p, hg, map_sub, map_sum, map_mul]
        congr 1
        · split_ifs <;> simp
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
      rwa [hmap, hmap] at heq
    set mRow : Fin 5 → K := fun k ↦ M1 0 k
    have hmRow_ne : mRow ≠ 0 := by
      intro h0; apply hM1_ne; ext i k; rw [hM1_const i k]; exact congrFun h0 k
    -- Compute `ℓ (singInit j)` directly by applying `coeff (single (singInit j) 1)` to `Ψ (LOneStep 0)`
    have hℓ_sing (j : Fin 5) : ℓ (singInit j) = toE (-∑ m : Fin 5, mRow m * Cinv m j) := by
      have hc1 : Ltilde.coeff (Finsupp.single (singInit j) 1) = ℓ (singInit j) := by
        rw [hℓ, coeff_single_sum_linear]
      rw [← hc1]
      change (Ψ (LOneStep P a b c d 0)).coeff (Finsupp.single (singInit j) 1) = _
      conv_lhs => rw [LOneStep, LForm_eq_sum_single]
      rw [map_sum Ψ, coeff_sum]
      change ∑ M : Cube.InitialVertex 4,
          (Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single M 1)) * X M)).coeff
            (Finsupp.single (singInit j) 1) = _
      have hpart : (Finset.univ : Finset (Cube.InitialVertex 4)) =
          Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val = 1) ∪
          Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val ≠ 1) := by
        ext M; simp [em]
      rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ h2' h1')]
      have hother : ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ weight M.val ≠ 1),
          (Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single M 1)) * X M)).coeff
            (Finsupp.single (singInit j) 1) = 0 := by
        apply Finset.sum_eq_zero; intro M hM
        have hM1' : weight M.val ≠ 1 := (Finset.mem_filter.mp hM).2
        rw [map_mul, eval₂Hom_C, eval₂Hom_X']
        dsimp only [Yinv]
        rw [ite_eq_right hM1', coeff_C_mul, coeff_X]
        have hne_M : M ≠ singInit j := fun h ↦ hM1' (by rw [h, weight_singInit])
        have hne : Finsupp.single M (1 : ℕ) ≠ Finsupp.single (singInit j) 1 := fun he ↦ by
          have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (singInit j)) he
          rw [Finsupp.single_eq_of_ne hne_M.symm, Finsupp.single_eq_same] at h1'
          exact zero_ne_one h1'
        simp [hne]
      rw [hother, add_zero, map_neg, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun M _ ↦ singIdx M) (fun _ _ ↦ Finset.mem_univ _)
        (fun M₁ hM₁ M₂ hM₂ heq ↦ by
          rw [← singInit_singIdx M₁ (Finset.mem_filter.mp hM₁).2,
              ← singInit_singIdx M₂ (Finset.mem_filter.mp hM₂).2, heq])
        (fun m _ ↦ ⟨singInit m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singInit m⟩,
          singIdx_singInit m⟩)
        (fun M hM ↦ ?_)
      have hMeq : singInit (singIdx M) = M := singInit_singIdx M (Finset.mem_filter.mp hM).2
      set m := singIdx M
      rw [← hMeq, map_mul, eval₂Hom_C, eval₂Hom_X']
      dsimp only [Yinv]
      rw [ite_eq_left (weight_singInit m), singIdx_singInit, coeff_C_mul, coeff_neg, coeff_sum]
      have hLm : (LOneStep P a b c d 0).coeff (Finsupp.single (singInit m) 1) = toE (mRow m) := by
        have h := coeff_LForm_singInit (gE P a b c d) (fun w ↦ toE (hK P w))
          (by rw [hK_bot hQ h1, map_one]) 0 m
        change (LOneStep P a b c d 0).coeff _ = _ at h
        rw [h]
        simp [mRow, M1, singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
          zeroDiagMat, r, p, hg]
        refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp [map_mul]
      rw [hLm]
      have hinner : ∑ k : Fin 5,
          (C (toE (Cinv m k)) * (X (singInit k) + tail k)).coeff (Finsupp.single (singInit j) 1) =
          toE (Cinv m j) := by
        rw [Finset.sum_eq_single j]
        · rw [coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, ite_eq_left rfl]
          have htail0 : (tail j).coeff (Finsupp.single (singInit j) 1) = 0 := by
            simp only [tail, coeff_sum]
            apply Finset.sum_eq_zero; intro N hN
            rw [coeff_C_mul, coeff_X]
            have hN2 : 2 ≤ weight N.val := (Finset.mem_filter.mp hN).2.1
            have hne_N : N ≠ singInit j := fun h ↦ by rw [h, weight_singInit] at hN2; omega
            have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single (singInit j) 1 := fun he ↦ by
              have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (singInit j)) he
              rw [Finsupp.single_eq_of_ne hne_N.symm, Finsupp.single_eq_same] at h1'
              exact zero_ne_one h1'
            simp [hne]
          rw [htail0, add_zero, mul_one]
        · intro k _ hkj
          rw [coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
          have hne_k : singInit k ≠ singInit j := fun h ↦ hkj (singInit_injective h)
          have hne1 : Finsupp.single (singInit k) (1 : ℕ) ≠ Finsupp.single (singInit j) 1 := fun he ↦ by
            have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (singInit j)) he
            rw [Finsupp.single_eq_of_ne hne_k.symm, Finsupp.single_eq_same] at h1'
            exact zero_ne_one h1'
          have htail0 : (tail k).coeff (Finsupp.single (singInit j) 1) = 0 := by
            simp only [tail, coeff_sum]
            apply Finset.sum_eq_zero; intro N hN
            rw [coeff_C_mul, coeff_X]
            have hN2 : 2 ≤ weight N.val := (Finset.mem_filter.mp hN).2.1
            have hne_N : N ≠ singInit j := fun h ↦ by rw [h, weight_singInit] at hN2; omega
            have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single (singInit j) 1 := fun he ↦ by
              have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f (singInit j)) he
              rw [Finsupp.single_eq_of_ne hne_N.symm, Finsupp.single_eq_same] at h1'
              exact zero_ne_one h1'
            simp [hne]
          simp [hne1, htail0]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hinner, map_mul]; ring
    have hex_i0 : ∃ i₀ : Fin 5, ℓ (singInit i₀) ≠ 0 := by
      by_contra hall; push Not at hall
      have hvec0 : Cinvᵀ.mulVec mRow = 0 := by
        ext j
        have hj := hall j
        rw [hℓ_sing j] at hj
        have h0 : -∑ m : Fin 5, mRow m * Cinv m j = 0 := toE_injective (by simpa using hj)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        have hsum : ∑ m : Fin 5, Cinv m j * mRow m = ∑ m : Fin 5, mRow m * Cinv m j :=
          Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
        rw [hsum]; linear_combination -h0
      have hm0 : mRow = 0 := by
        have h := congrArg Cmatᵀ.mulVec hvec0
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hCmulL, Matrix.transpose_one,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      exact hmRow_ne hm0
    obtain ⟨i₀, hi₀⟩ := hex_i0
    -- Compute `a * ℓ M` for any `M` with `weight M.val ≥ 2` and any `i : Fin 5` (equation 11!)
    have hℓ_high (M : Cube.InitialVertex 4) (hM2 : 2 ≤ weight M.val) (i : Fin 5) :
        toE a * ℓ M =
          toE ((∑ k : Fin 5, Cmat i k * (if M.val k = true then hK P (Fin.removeNth k M.val) else 0)) -
            (if M.val i = false then g (Fin.removeNth i M.val) else 0)) := by
      -- First express `ℓ M` from `Ψ (LOneStep 0)`
      have hℓM : ℓ M = (LOneStep P a b c d 0).coeff (Finsupp.single M 1) -
          toE (∑ j : Fin 5, (∑ m : Fin 5, mRow m * Cinv m j) *
            (if M.val j = false then g (Fin.removeNth j M.val) else 0)) := by
        have hcM : Ltilde.coeff (Finsupp.single M 1) = ℓ M := by rw [hℓ, coeff_single_sum_linear]
        rw [← hcM]
        change (Ψ (LOneStep P a b c d 0)).coeff (Finsupp.single M 1) = _
        conv_lhs => rw [LOneStep, LForm_eq_sum_single]
        rw [map_sum Ψ, coeff_sum]
        change ∑ N : Cube.InitialVertex 4,
            (Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single N 1)) * X N)).coeff (Finsupp.single M 1) = _
        have hpart : (Finset.univ : Finset (Cube.InitialVertex 4)) =
            Finset.univ.filter (fun N : Cube.InitialVertex 4 ↦ weight N.val = 1) ∪
            Finset.univ.filter (fun N : Cube.InitialVertex 4 ↦ weight N.val ≠ 1) := by
          ext N; simp [em]
        rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ h2' h1')]
        have hMne1 : weight M.val ≠ 1 := by omega
        have hpart2 : ∑ N ∈ Finset.univ.filter (fun N : Cube.InitialVertex 4 ↦ weight N.val ≠ 1),
            (Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single N 1)) * X N)).coeff (Finsupp.single M 1) =
            (LOneStep P a b c d 0).coeff (Finsupp.single M 1) := by
          rw [Finset.sum_eq_single M]
          · rw [map_mul, eval₂Hom_C, eval₂Hom_X']
            dsimp only [Yinv]
            rw [ite_eq_right hMne1, coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one]
          · intro N hN hNM
            have hNne1 : weight N.val ≠ 1 := (Finset.mem_filter.mp hN).2
            rw [map_mul, eval₂Hom_C, eval₂Hom_X']
            dsimp only [Yinv]
            rw [ite_eq_right hNne1, coeff_C_mul, coeff_X]
            have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
              have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
              rw [Finsupp.single_eq_of_ne hNM.symm, Finsupp.single_eq_same] at h1'
              exact zero_ne_one h1'
            simp [hne]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hMne1⟩) h
        have hpart1 : ∑ N ∈ Finset.univ.filter (fun N : Cube.InitialVertex 4 ↦ weight N.val = 1),
            (Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single N 1)) * X N)).coeff (Finsupp.single M 1) =
            -toE (∑ j : Fin 5, (∑ m : Fin 5, mRow m * Cinv m j) *
              (if M.val j = false then g (Fin.removeNth j M.val) else 0)) := by
          have hbij : ∑ N ∈ Finset.univ.filter (fun N : Cube.InitialVertex 4 ↦ weight N.val = 1),
              (Ψ (C ((LOneStep P a b c d 0).coeff (Finsupp.single N 1)) * X N)).coeff (Finsupp.single M 1) =
              ∑ m : Fin 5, -(toE (mRow m) * ∑ j : Fin 5, toE (Cinv m j) *
                (if M.val j = false then toE (g (Fin.removeNth j M.val)) else 0)) := by
            refine Finset.sum_bij (fun N _ ↦ singIdx N) (fun _ _ ↦ Finset.mem_univ _)
              (fun N₁ hN₁ N₂ hN₂ heq ↦ by
                rw [← singInit_singIdx N₁ (Finset.mem_filter.mp hN₁).2,
                    ← singInit_singIdx N₂ (Finset.mem_filter.mp hN₂).2, heq])
              (fun m _ ↦ ⟨singInit m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singInit m⟩,
                singIdx_singInit m⟩)
              (fun N hN ↦ ?_)
            have hNeq : singInit (singIdx N) = N := singInit_singIdx N (Finset.mem_filter.mp hN).2
            set m := singIdx N
            rw [← hNeq, map_mul, eval₂Hom_C, eval₂Hom_X']
            dsimp only [Yinv]
            rw [ite_eq_left (weight_singInit m), singIdx_singInit, coeff_C_mul, coeff_neg, coeff_sum]
            have hLm : (LOneStep P a b c d 0).coeff (Finsupp.single (singInit m) 1) = toE (mRow m) := by
              have h := coeff_LForm_singInit (gE P a b c d) (fun w ↦ toE (hK P w))
                (by rw [hK_bot hQ h1, map_one]) 0 m
              change (LOneStep P a b c d 0).coeff _ = _ at h
              rw [h]
              simp [mRow, M1, singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
                zeroDiagMat, r, p, hg]
              refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp [map_mul]
            rw [hLm, mul_neg]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
            have hne_s : singInit j ≠ M := fun h ↦ hMne1 (by rw [← h, weight_singInit])
            have hne : Finsupp.single (singInit j) (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
              have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
              rw [Finsupp.single_eq_of_ne hne_s.symm, Finsupp.single_eq_same] at h1'
              exact zero_ne_one h1'
            rw [ite_eq_right hne, zero_add]
            congr 1
            simp only [tail, coeff_sum]
            by_cases hMj : M.val j = false
            · rw [ite_eq_left hMj, Finset.sum_eq_single M]
              · simp
              · intro N' _ hN'M
                rw [coeff_C_mul, coeff_X]
                have hne' : Finsupp.single N' (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
                  have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
                  rw [Finsupp.single_eq_of_ne hN'M.symm, Finsupp.single_eq_same] at h1'
                  exact zero_ne_one h1'
                simp [hne']
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM2, hMj⟩) h
            · rw [ite_eq_right hMj]
              apply Finset.sum_eq_zero; intro N' hN'
              rw [coeff_C_mul, coeff_X]
              have hne_N' : N' ≠ M := fun h ↦ hMj (h ▸ (Finset.mem_filter.mp hN').2.2)
              have hne' : Finsupp.single N' (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
                have h1' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
                rw [Finsupp.single_eq_of_ne hne_N'.symm, Finsupp.single_eq_same] at h1'
                exact zero_ne_one h1'
              simp [hne']
          rw [hbij, Finset.sum_neg_distrib, neg_inj, map_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> simp [map_mul, mul_assoc]
        rw [hpart1, hpart2]; ring
      -- Now use `a * (mRow ᵥ* Cinv) j = (if i = j then 1 else 0) - (Cmat * Bmat) i j`
      have hmat_id (j : Fin 5) :
          a * (∑ m : Fin 5, mRow m * Cinv m j) =
            (if i = j then 1 else 0) - (Cmat * Bmat) i j := by
        have h1' : (Cmat * (M1 * Cinv)) i j = (if i = j then 1 else 0) - (Cmat * Bmat) i j := by
          have heq : Cmat * (M1 * Cinv) = 1 - Cmat * Bmat := by
            calc Cmat * (M1 * Cinv) = Cmat * ((1 - Bmat * Cmat) * Cinv) := rfl
              _ = Cmat * (Cinv - Bmat * (Cmat * Cinv)) := by rw [sub_mul, one_mul, Matrix.mul_assoc]
              _ = Cmat * (Cinv - Bmat) := by rw [hCmul, Matrix.mul_one]
              _ = Cmat * Cinv - Cmat * Bmat := by rw [mul_sub]
              _ = 1 - Cmat * Bmat := by rw [hCmul]
          rw [heq]; simp [Matrix.sub_apply, Matrix.one_apply]
        rw [← h1', Matrix.mul_apply]
        have h2' (k : Fin 5) : (M1 * Cinv) k j = ∑ m : Fin 5, mRow m * Cinv m j := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hM1_const k m]
        simp_rw [h2']
        rw [← Finset.sum_mul, zeroDiagMat_mul_ones, hsum_p]
      -- And `a * (LOneStep 0).coeff M = ∑ k, Cmat i k * (LOneStep k).coeff M`
      have hL0_sum : toE a * (LOneStep P a b c d 0).coeff (Finsupp.single M 1) =
          toE ((∑ k : Fin 5, Cmat i k * (if M.val k = true then hK P (Fin.removeNth k M.val) else 0)) -
            ∑ j : Fin 5, (Cmat * Bmat) i j * (if M.val j = false then g (Fin.removeNth j M.val) else 0)) := by
        have ha_sum : toE a = ∑ k : Fin 5, toE (Cmat i k) := by
          rw [← map_sum, zeroDiagMat_mul_ones, hsum_p]
        rw [ha_sum, Finset.sum_mul]
        have hk (k : Fin 5) :
            toE (Cmat i k) * (LOneStep P a b c d 0).coeff (Finsupp.single M 1) =
            toE (Cmat i k * (if M.val k = true then hK P (Fin.removeNth k M.val) else 0) -
              ∑ j : Fin 5, Cmat i k * Bmat k j * (if M.val j = false then g (Fin.removeNth j M.val) else 0)) := by
          rw [← hLeq k, LOneStep, coeff_LForm]
          have hsum_j : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ k ∧ M.val j = false),
              toE (hK P (lagW3 (ell k j))) * gE P a b c d (Fin.removeNth j M.val) =
              ∑ j : Fin 5, toE (Bmat k j * (if M.val j = false then g (Fin.removeNth j M.val) else 0)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hjk : j = k
            · subst hjk; simp [Bmat, zeroDiagMat]
            · by_cases hMj : M.val j = false
              · simp [hjk, Ne.symm hjk, hMj, Bmat, zeroDiagMat, r, hg, map_mul]
              · simp [hjk, hMj]
          rw [hsum_j, map_sub, map_mul, map_sum, mul_sub, Finset.mul_sum]
          congr 1
          · split_ifs <;> simp
          · refine Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul, mul_assoc]
        simp_rw [hk, ← map_sum, Finset.sum_sub_distrib]
        congr 1; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
      rw [hℓM, mul_sub, hL0_sum, ← map_mul, ← map_sub]
      congr 1
      have hterm : a * ∑ j : Fin 5, (∑ m : Fin 5, mRow m * Cinv m j) *
          (if M.val j = false then g (Fin.removeNth j M.val) else 0) =
          (if M.val i = false then g (Fin.removeNth i M.val) else 0) -
          ∑ j : Fin 5, (Cmat * Bmat) i j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) := by
        rw [Finset.mul_sum]
        have hstep (j : Fin 5) :
            a * ((∑ m : Fin 5, mRow m * Cinv m j) *
              (if M.val j = false then g (Fin.removeNth j M.val) else 0)) =
            (if i = j then (if M.val j = false then g (Fin.removeNth j M.val) else 0) else 0) -
            (Cmat * Bmat) i j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) := by
          rw [← mul_assoc, hmat_id j, sub_mul]
          congr 1; split_ifs <;> simp
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hterm]; ring
    -- Evaluate at the two pairs `{0, 1}` and `{3, 4}`!
    let M01 : Cube.InitialVertex 4 := ⟨![true, true, false, false, false], by decide⟩
    let M34 : Cube.InitialVertex 4 := ⟨![false, false, false, true, true], by decide⟩
    have hℓ_M01 : ℓ M01 ≠ 0 := by
      have h := hℓ_high M01 (by decide) 0
      have hrhs : (∑ k : Fin 5, Cmat 0 k * (if M01.val k = true then hK P (Fin.removeNth k M01.val) else 0)) -
          (if M01.val 0 = false then g (Fin.removeNth 0 M01.val) else 0) = u * p 0 * p 0 := by
        rw [Fin.sum_univ_five]
        have hr1 : (Fin.removeNth 1 M01.val : Vertex 4) = singV 0 := by decide
        have he01 : ell 0 1 = 0 := by decide
        simp [M01, Cmat, zeroDiagMat, hr1, hh_sing 0, he01]; ring
      rw [hrhs] at h
      intro h0; rw [h0, mul_zero] at h
      have hprod : u * p 0 * p 0 = 0 := toE_injective (by simpa using h.symm)
      exact mul_ne_zero (mul_ne_zero hu (hp_ne 0)) (hp_ne 0) hprod
    have hℓ_M34 : ℓ M34 ≠ 0 := by
      have h := hℓ_high M34 (by decide) 3
      have hrhs : (∑ k : Fin 5, Cmat 3 k * (if M34.val k = true then hK P (Fin.removeNth k M34.val) else 0)) -
          (if M34.val 3 = false then g (Fin.removeNth 3 M34.val) else 0) = u * p 3 * p 3 := by
        rw [Fin.sum_univ_five]
        have hr4 : (Fin.removeNth 4 M34.val : Vertex 4) = singV 3 := by decide
        have he34 : ell 3 4 = 3 := by decide
        simp [M34, Cmat, zeroDiagMat, hr4, hh_sing 3, he34]; ring
      rw [hrhs] at h
      intro h0; rw [h0, mul_zero] at h
      have hprod : u * p 3 * p 3 = 0 := toE_injective (by simpa using h.symm)
      exact mul_ne_zero (mul_ne_zero hu (hp_ne 3)) (hp_ne 3) hprod
    -- Step 5: Examine `Ũ_i := Ψ ∘ UForm g i` and `F̃ := Ψ (QOneStep 0)`
    let Utilde : Fin 5 → Vertex 4 → DevRing K := fun i v ↦ Ψ (UForm (gE P a b c d) i v)
    let Ftilde : DevRing K := Ψ (QOneStep P a b c d 0)
    have hFtilde_eq (i : Fin 5) : Ftilde = eval₂ (C.comp toE) (Utilde i) (Q_poly P) := by
      change Ψ (QOneStep P a b c d 0) = _
      rw [← hQeq i, QOneStep]
      have h := (hom_eval₂ (Q_poly P) (C.comp toE) Ψ (UForm (gE P a b c d) i)).symm
      have hcomp : Ψ.comp (C.comp toE) = C.comp toE := by ext x; simp [Ψ]
      rw [hcomp] at h
      exact h.symm
    -- Describe the 14 middle coordinates of `Utilde i`
    let midCoord (i : Fin 5) (w : Mid4) : Cube.InitialVertex 4 :=
      if hw : weight (Fin.insertNth i true w.val : Vertex 5) < 4 then
        ⟨Fin.insertNth i true w.val, hw⟩
      else singInit (missCoord (Fin.insertNth i true w.val))
    have hUtilde_mid (i : Fin 5) (w : Mid4) : Utilde i w.val = X (midCoord i w) := by
      simp only [Utilde, UForm, midCoord]
      split_ifs with hw hv
      · have hne1 : weight (Fin.insertNth i true w.val : Vertex 5) ≠ 1 := by
          have h1' := Cube.CountingCompletion.weight_insertNth i true w.val
          have h2' : weight w.val ≠ 0 := fun h0 ↦ w.property.1 (by revert h0; generalize w.val = v; revert v; decide)
          simp at h1'; omega
        exact hΨ_high _ hne1
      · exact absurd hv w.property.2
      · exact hΨ_Z _
    have hmidCoord_inj (i : Fin 5) : Injective (midCoord i) := by
      intro w₁ w₂ heq
      have h1' := congrArg Subtype.val heq
      simp only [midCoord] at h1'
      split_ifs at h1' with h₁ h₂ h₂
      · exact Subtype.ext (by have := congrArg (Fin.removeNth i) h1'; simpa using this)
      · exfalso
        dsimp only at h1'
        have hw1 : weight (Fin.insertNth i true w₁.val : Vertex 5) = 1 := by
          rw [h1']; exact weight_singInit _
        have hwi := Cube.CountingCompletion.weight_insertNth i true w₁.val
        have hne0 : weight w₁.val ≠ 0 := fun h0 ↦ w₁.property.1 (by revert h0; generalize w₁.val = v; revert v; decide)
        simp at hwi; omega
      · exfalso
        dsimp only at h1'
        have hw2 : weight (Fin.insertNth i true w₂.val : Vertex 5) = 1 := by
          rw [← h1']; exact weight_singInit _
        have hwi := Cube.CountingCompletion.weight_insertNth i true w₂.val
        have hne0 : weight w₂.val ≠ 0 := fun h0 ↦ w₂.property.1 (by revert h0; generalize w₂.val = v; revert v; decide)
        simp at hwi; omega
      · have hw1_3 : weight w₁.val = 3 := by
          rw [weight_insertNth_true_lt4_iff] at h₁
          have hle := Cube.CountingCompletion.weight_le w₁.val
          have hne4 : weight w₁.val ≠ 4 := fun h4 ↦ w₁.property.2 ((Cube.CountingCompletion.weight_eq_dimension _).mp h4)
          omega
        have hw2_3 : weight w₂.val = 3 := by
          rw [weight_insertNth_true_lt4_iff] at h₂
          have hle := Cube.CountingCompletion.weight_le w₂.val
          have hne4 : weight w₂.val ≠ 4 := fun h4 ↦ w₂.property.2 ((Cube.CountingCompletion.weight_eq_dimension _).mp h4)
          omega
        have hm := singInit_injective (Subtype.ext h1')
        rw [← lagW3_lagW3Idx w₁.val hw1_3, ← lagW3_lagW3Idx w₂.val hw2_3,
          missCoord_insertNth_true_lagW3, missCoord_insertNth_true_lagW3] at hm
        exact Subtype.ext (by
          rw [← lagW3_lagW3Idx w₁.val hw1_3, ← lagW3_lagW3Idx w₂.val hw2_3,
            Fin.succAbove_right_injective hm])
    have hUtilde_bot (i : Fin 5) :
        Utilde i bot4V = Ltilde - ∑ w : Mid4, C (toE (hK P w.val)) * X (midCoord i w) := by
      have hL : Ltilde = Ψ (LOneStep P a b c d i) := by rw [hLeq i]
      rw [hL, LOneStep, LForm, ← Finset.add_sum_erase _ _
        (Finset.mem_univ (⟨bot4V, by decide⟩ : {v : Vertex 4 // v ≠ top4V})),
        map_add, map_mul, eval₂Hom_C, hK_bot hQ h1, map_one, map_one, one_mul, map_sum]
      have hsum : ∑ v ∈ Finset.univ.erase (⟨bot4V, by decide⟩ : {v : Vertex 4 // v ≠ top4V}),
          Ψ (C (toE (hK P v.val)) * UForm (gE P a b c d) i v.val) =
          ∑ w : Mid4, C (toE (hK P w.val)) * X (midCoord i w) := by
        refine Finset.sum_bij
          (fun v hv ↦ ⟨v.val, fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h), v.property⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Mid4 → Vertex 4) h))
          (fun w _ ↦ ⟨⟨w.val, w.property.2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ w.property.1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
            Subtype.ext rfl⟩)
          (fun v hv ↦ ?_)
        rw [map_mul, eval₂Hom_C]
        exact congrArg (C (toE (hK P v.val)) * ·)
          (hUtilde_mid i ⟨v.val, fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h), v.property⟩)
      rw [hsum]; ring
    -- Check which coordinates `M` are NOT in `range (midCoord i)`
    have hnot_in_mid_sing (i : Fin 5) : ∀ w : Mid4, midCoord i w ≠ singInit i := by
      intro w heq
      have h1' := congrArg Subtype.val heq
      simp only [midCoord] at h1'
      split_ifs at h1' with hw
      · dsimp only at h1'
        have hw1 : weight (Fin.insertNth i true w.val : Vertex 5) = 1 := by rw [h1']; exact weight_singInit i
        have hwi := Cube.CountingCompletion.weight_insertNth i true w.val
        have hne0 : weight w.val ≠ 0 := fun h0 ↦ w.property.1 (by revert h0; generalize w.val = v; revert v; decide)
        simp at hwi; omega
      · have hw3 : weight w.val = 3 := by
          rw [weight_insertNth_true_lt4_iff] at hw
          have hle := Cube.CountingCompletion.weight_le w.val
          have hne4 : weight w.val ≠ 4 := fun h4 ↦ w.property.2 ((Cube.CountingCompletion.weight_eq_dimension _).mp h4)
          omega
        have hm := singInit_injective (Subtype.ext h1')
        rw [← lagW3_lagW3Idx w.val hw3, missCoord_insertNth_true_lagW3] at hm
        exact Fin.succAbove_ne i _ hm
    have hnot_in_mid_false (i : Fin 5) (M : Cube.InitialVertex 4) (hM2 : 2 ≤ weight M.val)
        (hMi : M.val i = false) : ∀ w : Mid4, midCoord i w ≠ M := by
      intro w heq
      have h1' := congrArg Subtype.val heq
      simp only [midCoord] at h1'
      split_ifs at h1' with hw
      · have hti := congrFun h1' i
        simp [hMi] at hti
      · have hw1 : weight M.val = 1 := by rw [← h1']; exact weight_singInit _
        omega
    have hnot_in_mid_zero (i : Fin 5) (M : Cube.InitialVertex 4) (hM0 : weight M.val = 0) :
        ∀ w : Mid4, midCoord i w ≠ M := by
      intro w heq
      have h1' := congrArg (fun N : Cube.InitialVertex 4 ↦ weight N.val) heq
      rw [hM0] at h1'
      simp only [midCoord] at h1'
      split_ifs at h1' with hw
      · dsimp only at h1'
        have hwi : weight (Fin.insertNth i true w.val : Vertex 5) = weight w.val + 1 := by
          have h : ∀ (j : Fin 5) (v : Vertex 4), weight (Fin.insertNth j true v : Vertex 5) = weight v + 1 := by decide
          exact h i w.val
        omega
      · rw [weight_singInit] at h1'; omega
    have hUtilde_top (i : Fin 5) : Utilde i top4V = 0 := by
      have hnotlt : ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 := by
        rw [insertNth_true_top4, weight_top5]; omega
      simp [Utilde, UForm, hnotlt]
    have hLtilde_sum : Ltilde = ∑ v : {v : Vertex 4 // v ≠ top4V}, C (toE (hK P v.val)) * Utilde i₀ v.val := by
      have hL : Ltilde = Ψ (LOneStep P a b c d i₀) := by rw [hLeq i₀]
      rw [hL, LOneStep, LForm, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [map_mul, eval₂Hom_C]
    exact reciprocal_nonzero_u_contradiction hQ hIrr h1 hg Ltilde Ftilde ℓ hℓ i₀ hi₀
      M01 M34 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hℓ_M01 hℓ_M34
      Utilde hUtilde_top hFtilde_eq hLtilde_sum midCoord hUtilde_mid hmidCoord_inj hUtilde_bot
      hnot_in_mid_sing hnot_in_mid_false hnot_in_mid_zero

end ReciprocalExclusion

/-! ## Section 6: Direction-order reversal helpers & Single-defect Rank-1 Exclusion -/

section SingleDefectExclusion

variable {K : Type*} [Field K]

private theorem removeNth_revVertex (i : Fin 5) (M : Vertex 5) :
    (Fin.removeNth i M : Vertex 4) = revVertex (Fin.removeNth i.rev (revVertex M)) := by
  revert i M; decide

private theorem revVertex_val_eq (i : Fin 5) (M : Vertex 5) :
    (revVertex M) i.rev = M i := by
  simp [revVertex]

private theorem gE_revDirPoly (P : MvPolynomial (Vertex 4) K) (a b c d : K) (v : Vertex 4) :
    gE (revDirPoly P) a b c d v = gE P a b c d (revVertex v) := by
  simp only [gE]
  apply congrArg (· / UE a b c d)
  rw [pderiv_revDirPoly, revDirPoly, eval₂_rename]
  apply congrArg (fun u ↦ eval₂ toE u (pderiv (revVertex v) P))
  funext w
  simp [lowerLayerE, weightFin5_revVertex]

private theorem hK_revDirPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    hK (revDirPoly P) v = hK P (revVertex v) := by
  simp [hK, quadCoeff_revDirPoly]

private theorem LOneStep_revDirPoly (P : MvPolynomial (Vertex 4) K) (a b c d : K) (i : Fin 5) :
    LOneStep (revDirPoly P) a b c d i = rename revInitVertex (LOneStep P a b c d i.rev) := by
  classical
  conv_lhs => rw [LOneStep, LForm_eq_sum_single]
  conv_rhs => rw [LOneStep, LForm_eq_sum_single, map_sum]
  refine Finset.sum_bij (fun M _ ↦ revInitVertex M) (fun _ _ ↦ Finset.mem_univ _)
    (fun M₁ _ M₂ _ heq ↦ by
      have := congrArg revInitVertex heq; simpa using this)
    (fun M _ ↦ ⟨revInitVertex M, Finset.mem_univ _, revInitVertex_involutive M⟩)
    (fun M _ ↦ ?_)
  rw [map_mul, rename_C, rename_X, revInitVertex_involutive]
  apply congrArg (fun c ↦ C c * X M)
  rw [coeff_LForm, coeff_LForm]
  have hMi : M.val i = (revInitVertex M).val i.rev := by simp [revInitVertex, revVertex]
  have hrem_i : Fin.removeNth i M.val = revVertex (Fin.removeNth i.rev (revInitVertex M).val) :=
    removeNth_revVertex i M.val
  rw [hMi]
  apply congrArg₂ (· - ·)
  · split_ifs
    · rw [hK_revDirPoly, hrem_i, revVertex_involutive]
    · rfl
  · refine Finset.sum_bij (fun j _ ↦ j.rev)
      (fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hj'.1 (Fin.rev_injective h), ?_⟩
        simpa [revInitVertex, revVertex] using hj'.2)
      (fun j₁ _ j₂ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ hj'.1 (by rw [← h, Fin.rev_rev]), ?_⟩, Fin.rev_rev j⟩
        simpa [revInitVertex, revVertex] using hj'.2)
      (fun j hj ↦ ?_)
    have hji : j ≠ i := (Finset.mem_filter.mp hj).2.1
    rw [hK_revDirPoly, revVertex_lagW3, ← ell_rev i j hji, gE_revDirPoly,
      removeNth_revVertex j M.val, revVertex_involutive]
    rfl

private theorem singletonBlock_rev (r p : Fin 4 → K) (i k : Fin 5) :
    singletonBlock (fun n ↦ r n.rev) (fun n ↦ p n.rev) i k = singletonBlock r p i.rev k.rev := by
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  have heq : (i = k) ↔ (i.rev = k.rev) := ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.rev_injective h⟩
  congr 1
  · by_cases h : i = k <;> simp [h]
  · refine Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.rev_injective h) (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
      (fun j _ ↦ ?_)
    simp only [zeroDiagMat]
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : j = k
      · subst h2; simp
      · have h1' : i.rev ≠ j.rev := fun h ↦ h1 (Fin.rev_injective h)
        have h2' : j.rev ≠ k.rev := fun h ↦ h2 (Fin.rev_injective h)
        simp [h1, h2, h1', h2', ell_rev i j (Ne.symm h1), ell_rev j k (Ne.symm h2)]

/-- `singletonBlock` is invariant under scaling `r ↦ a * r, p ↦ p / a`. -/
private theorem singletonBlock_scale {a : K} (ha : a ≠ 0) (r p : Fin 4 → K) :
    singletonBlock (fun n ↦ a * r n) (fun n ↦ p n / a) = singletonBlock r p := by
  ext i k
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zeroDiagMat]
  split_ifs <;> try simp
  field_simp [ha]

/-- Helper for `coeff_LForm` equality at `i = 0` vs `i = 1` when `M.val 0 = M.val 1`. -/
private theorem coeff_LForm_eq_zero_one (g h : Vertex 4 → LayerField K)
    (M : Cube.InitialVertex 4) (h01 : M.val 0 = M.val 1) :
    (LForm g h 0).coeff (Finsupp.single M 1) = (LForm g h 1).coeff (Finsupp.single M 1) := by
  have hrem01 : (Fin.removeNth 0 M.val : Vertex 4) = Fin.removeNth 1 M.val := by
    funext k; fin_cases k <;> simp [Fin.removeNth, Fin.succAbove, h01]
  rw [coeff_LForm, coeff_LForm, h01, hrem01]
  congr 1
  have h01_eq : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → ell 0 j = ell 1 j := fun j h0 h1 ↦
    ell_adjacent_eq 0 j h0 h1
  cases hM1 : M.val 1
  · have hM0 : M.val 0 = false := h01.trans hM1
    have hS0 : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ M.val j = false) =
        insert 1 (Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ j ≠ 1 ∧ M.val j = false)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h0, hMj⟩
        by_cases h1 : j = 1
        · exact Or.inl h1
        · exact Or.inr ⟨h0, h1, hMj⟩
      · rintro (rfl | ⟨h0, _, hMj⟩)
        · exact ⟨by decide, hM1⟩
        · exact ⟨h0, hMj⟩
    have hS1 : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 1 ∧ M.val j = false) =
        insert 0 (Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ j ≠ 1 ∧ M.val j = false)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, hMj⟩
        by_cases h0 : j = 0
        · exact Or.inl h0
        · exact Or.inr ⟨h0, h1, hMj⟩
      · rintro (rfl | ⟨_, h1, hMj⟩)
        · exact ⟨by decide, hM0⟩
        · exact ⟨h1, hMj⟩
    have e01 : ell 0 1 = 0 := by decide
    have e10 : ell 1 0 = 0 := by decide
    rw [hS0, hS1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), e01, e10, hrem01]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    rw [h01_eq j hj'.1 hj'.2.1]
  · have hM0 : M.val 0 = true := h01.trans hM1
    have hS0 : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ M.val j = false) =
        Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ j ≠ 1 ∧ M.val j = false) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h0, hMj⟩ ↦ ⟨h0, fun h1 ↦ by rw [h1, hM1] at hMj; exact Bool.noConfusion hMj, hMj⟩,
        fun ⟨h0, _, hMj⟩ ↦ ⟨h0, hMj⟩⟩
    have hS1 : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 1 ∧ M.val j = false) =
        Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ j ≠ 1 ∧ M.val j = false) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, hMj⟩ ↦ ⟨fun h0 ↦ by rw [h0, hM0] at hMj; exact Bool.noConfusion hMj, h1, hMj⟩,
        fun ⟨_, h1, hMj⟩ ↦ ⟨h1, hMj⟩⟩
    rw [hS0, hS1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    rw [h01_eq j hj'.1 hj'.2.1]

/-- Sum of `pbar = p / a` is `1`. -/
private theorem sum_pbar_eq_one {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g v)) :
    g (singV 0) / a + g (singV 1) / a + g (singV 2) / a + g (singV 3) / a = 1 := by
  have hsum : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a := by
    apply toE_injective
    have h := sum_gE_weight h1 1
    have hbij : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1), gE P a b c d v =
        ∑ n : Fin 4, toE (g (singV n)) := by
      refine Finset.sum_bij
        (fun v _ ↦ if v 0 = true then 0 else if v 1 = true then 1 else if v 2 = true then 2 else 3)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ by
          have h1' : weight v₁ = 1 := congrArg Fin.val (Finset.mem_filter.mp hv₁).2
          have h2' : weight v₂ = 1 := congrArg Fin.val (Finset.mem_filter.mp hv₂).2
          revert v₁ v₂ h1' h2' heq; decide)
        (fun n _ ↦ ⟨singV n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (weight_singV n)⟩,
          by revert n; decide⟩)
        (fun v hv ↦ by
          have h1' : weight v = 1 := congrArg Fin.val (Finset.mem_filter.mp hv).2
          have hsing : v = singV (if v 0 = true then 0 else if v 1 = true then 1 else if v 2 = true then 2 else 3) := by
            revert v h1'; decide
          rw [hg v]; conv_lhs => rw [hsing])
    rw [hbij, Fin.sum_univ_four] at h
    simpa [map_add] using h
  have ha := h1.1
  field_simp [ha]
  linear_combination hsum

/-- Sum of `rbar = a * r` is `1`. -/
private theorem sum_rbar_eq_one {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) :
    a * hK P (lagW3 0) + a * hK P (lagW3 1) + a * hK P (lagW3 2) + a * hK P (lagW3 3) = 1 := by
  have hsum : hK P (lagW3 0) + hK P (lagW3 1) + hK P (lagW3 2) + hK P (lagW3 3) = a⁻¹ := by
    have h := sum_hK_weight hQ h1 3
    have hbij : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3), hK P v =
        ∑ n : Fin 4, hK P (lagW3 n) := by
      refine Finset.sum_bij (fun v _ ↦ lagW3Idx v) (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ by
          rw [← lagW3_lagW3Idx v₁ (congrArg Fin.val (Finset.mem_filter.mp hv₁).2),
              ← lagW3_lagW3Idx v₂ (congrArg Fin.val (Finset.mem_filter.mp hv₂).2), heq])
        (fun n _ ↦ ⟨lagW3 n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (weight_lagW3 n)⟩,
          lagW3Idx_lagW3 n⟩)
        (fun v hv ↦ by
          rw [lagW3_lagW3Idx v (congrArg Fin.val (Finset.mem_filter.mp hv).2)])
    rw [hbij, Fin.sum_univ_four] at h
    simpa using h
  have ha := h1.1
  calc a * hK P (lagW3 0) + a * hK P (lagW3 1) + a * hK P (lagW3 2) + a * hK P (lagW3 3)
      = a * (hK P (lagW3 0) + hK P (lagW3 1) + hK P (lagW3 2) + hK P (lagW3 3)) := by ring
    _ = a * a⁻¹ := by rw [hsum]
    _ = 1 := mul_inv_cancel₀ ha

/-- Helper: `(ZForm (gE ...) j).coeff (single (singInit m) 1) = -toE (zeroDiagMat p j m)`. -/
private theorem coeff_ZForm_singInit {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v)) (j m : Fin 5) :
    (ZForm (gE P a b c d) j).coeff (Finsupp.single (singInit m) 1) =
      toE (-zeroDiagMat (fun n ↦ g (singV n)) j m) := by
  rw [coeff_ZForm]
  by_cases hjm : j = m
  · subst hjm; simp [singInit, zeroDiagMat]
  · have hmf : (singInit m).val j = false := by simp [singInit, hjm]
    have hrem : (Fin.removeNth j (singInit m).val : Vertex 4) = singV (ell j m) := by
      revert j m hjm; decide
    simp [hmf, hrem, hg, zeroDiagMat, hjm]

/-- Interior single-defect exclusion (`s = 1`). -/
private theorem false_of_single_defect_one [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    {i₀ : Fin 5} (hLi0 : LOneStep P a b c d i₀ ≠ 0)
    {cs : Fin 5 → K} (hLscale : ∀ i : Fin 5, LOneStep P a b c d i = C (toE (cs i)) * LOneStep P a b c d i₀)
    {mRow : Fin 5 → K} (hM1_rank1 : ∀ i k : Fin 5,
      singletonBlock (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) i k = cs i * mRow k)
    (hmRow_col : ∀ k : Fin 5, k ≠ 1 → k ≠ 2 → mRow k = 0)
    (hmRow_1 : mRow 1 ≠ 0)
    (hGood : ∀ n : Fin 4, n ≠ 1 → hK P (lagW3 n) * g (singV n) = 1)
    (hBad : 1 - hK P (lagW3 1) * g (singV 1) ≠ 0) :
    False := by
  set rbar : Fin 4 → K := fun n ↦ a * hK P (lagW3 n)
  set pbar : Fin 4 → K := fun n ↦ g (singV n) / a
  have ha : a ≠ 0 := h1.1
  have hM1_eq : singletonBlock rbar pbar = singletonBlock (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) :=
    singletonBlock_scale ha _ _
  have hsp : pbar 0 + pbar 1 + pbar 2 + pbar 3 = 1 := sum_pbar_eq_one h1 hg
  have hsr : rbar 0 + rbar 1 + rbar 2 + rbar 3 = 1 := sum_rbar_eq_one hQ h1
  have hgood_bar (n : Fin 4) (hn : n ≠ 1) : rbar n * pbar n = 1 := by
    have := hGood n hn
    simp only [rbar, pbar]; field_simp [ha]; exact this
  -- `(M1) 0 0 = 0` ⇒ `pbar 0 = 1`, `rbar 0 = 1`
  have hp0 : pbar 0 = 1 := by
    have h00 : singletonBlock rbar pbar 0 0 = 0 := by rw [hM1_eq, hM1_rank1, hmRow_col 0 (by decide) (by decide), mul_zero]
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, ite_true, Matrix.mul_apply,
      Fin.sum_univ_five, zeroDiagMat] at h00
    have hcalc : (rbar 0 + rbar 1 + rbar 2 + rbar 3) * pbar 0 = 1 := by
      have : ∀ (x : K), (0 * 0 + rbar (ell 0 1) * pbar (ell 1 0) + rbar (ell 0 2) * pbar (ell 2 0) +
          rbar (ell 0 3) * pbar (ell 3 0) + rbar (ell 0 4) * pbar (ell 4 0)) =
          (rbar 0 + rbar 1 + rbar 2 + rbar 3) * pbar 0 := fun _ ↦ by
        have e01 : ell 0 1 = 0 := by decide
        have e02 : ell 0 2 = 1 := by decide
        have e03 : ell 0 3 = 2 := by decide
        have e04 : ell 0 4 = 3 := by decide
        have e10 : ell 1 0 = 0 := by decide
        have e20 : ell 2 0 = 0 := by decide
        have e30 : ell 3 0 = 0 := by decide
        have e40 : ell 4 0 = 0 := by decide
        rw [e01, e02, e03, e04, e10, e20, e30, e40]; ring
      have h' : 1 - (0 * 0 + rbar (ell 0 1) * pbar (ell 1 0) + rbar (ell 0 2) * pbar (ell 2 0) +
          rbar (ell 0 3) * pbar (ell 3 0) + rbar (ell 0 4) * pbar (ell 4 0)) = 0 := by
        simpa using h00
      rw [this 0] at h'; linear_combination -h'
    rw [hsr, one_mul] at hcalc; exact hcalc
  have hr0 : rbar 0 = 1 := by have := hgood_bar 0 (by decide); rw [hp0, mul_one] at this; exact this
  -- `(M1) 4 4 = 0` ⇒ `pbar 3 = 1`, `rbar 3 = 1`
  have hp3 : pbar 3 = 1 := by
    have h44 : singletonBlock rbar pbar 4 4 = 0 := by rw [hM1_eq, hM1_rank1, hmRow_col 4 (by decide) (by decide), mul_zero]
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, ite_true, Matrix.mul_apply,
      Fin.sum_univ_five, zeroDiagMat] at h44
    have hcalc : (rbar 0 + rbar 1 + rbar 2 + rbar 3) * pbar 3 = 1 := by
      have : rbar (ell 4 0) * pbar (ell 0 4) + rbar (ell 4 1) * pbar (ell 1 4) +
          rbar (ell 4 2) * pbar (ell 2 4) + rbar (ell 4 3) * pbar (ell 3 4) + 0 * 0 =
          (rbar 0 + rbar 1 + rbar 2 + rbar 3) * pbar 3 := by
        have e40 : ell 4 0 = 0 := by decide
        have e41 : ell 4 1 = 1 := by decide
        have e42 : ell 4 2 = 2 := by decide
        have e43 : ell 4 3 = 3 := by decide
        have e04 : ell 0 4 = 3 := by decide
        have e14 : ell 1 4 = 3 := by decide
        have e24 : ell 2 4 = 3 := by decide
        have e34 : ell 3 4 = 3 := by decide
        rw [e40, e41, e42, e43, e04, e14, e24, e34]; ring
      have h' : 1 - (rbar (ell 4 0) * pbar (ell 0 4) + rbar (ell 4 1) * pbar (ell 1 4) +
          rbar (ell 4 2) * pbar (ell 2 4) + rbar (ell 4 3) * pbar (ell 3 4) + 0 * 0) = 0 := by
        simpa using h44
      rw [this] at h'; linear_combination -h'
    rw [hsr, one_mul] at hcalc; exact hcalc
  have hr3 : rbar 3 = 1 := by have := hgood_bar 3 (by decide); rw [hp3, mul_one] at this; exact this
  let t : K := pbar 2
  have ht_ne : t ≠ 0 := fun h ↦ by
    have h2' := hgood_bar 2 (by decide); change rbar 2 * t = 1 at h2'; rw [h, mul_zero] at h2'; exact zero_ne_one h2'
  -- `(M1) 0 1 = 0` ⇒ `cs 0 = 0` ⇒ `cs 1 = 0` ⇒ `LOneStep 1 = 0`, `LOneStep 2 ≠ 0`
  have hM01 : singletonBlock rbar pbar 0 1 = 0 := by
    have e02 : ell 0 2 = 1 := by decide
    have e03 : ell 0 3 = 2 := by decide
    have e04 : ell 0 4 = 3 := by decide
    have e21 : ell 2 1 = 1 := by decide
    have e31 : ell 3 1 = 1 := by decide
    have e41 : ell 4 1 = 1 := by decide
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_five, zeroDiagMat, e02, e03, e04, e21, e31, e41]
    simp only [Fin.isValue, show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide,
      show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
      show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
      show (4 : Fin 5) ≠ 1 by decide, ite_true, ite_false, zero_mul, mul_zero, zero_add]
    linear_combination -pbar 1 * (hsr - hr0)
  have hcs0 : cs 0 = 0 := by
    rw [hM1_eq, hM1_rank1] at hM01
    exact (mul_eq_zero.mp hM01).resolve_right hmRow_1
  have hcs1 : cs 1 = 0 := by
    have hdiff := singletonBlock_row_sub (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) 0 1
    change singletonBlock _ _ 0 1 - singletonBlock _ _ 1 1 = _ at hdiff
    rw [hGood 0 (by decide), sub_self, zero_mul, hM1_rank1, hM1_rank1] at hdiff
    have hfac : (cs 0 - cs 1) * mRow 1 = 0 := by linear_combination hdiff
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hmRow_1)
    rw [hcs0] at heq; exact heq.symm
  have hcs2 : cs 2 ≠ 0 := by
    have hdiff := singletonBlock_row_sub (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) 1 1
    change singletonBlock _ _ 1 1 - singletonBlock _ _ 2 1 = _ at hdiff
    rw [hM1_rank1, hM1_rank1, hcs1, zero_mul, zero_sub] at hdiff
    intro h2; rw [h2, zero_mul, neg_zero] at hdiff
    have : (1 - hK P (lagW3 1) * g (singV 1)) * 1 = 0 := by simpa using hdiff.symm
    rw [mul_one] at this; exact hBad this
  have hL1 : LOneStep P a b c d 1 = 0 := by rw [hLscale 1, hcs1, map_zero, map_zero, zero_mul]
  have hL2 : LOneStep P a b c d 2 ≠ 0 := by
    rw [hLscale 2]
    exact mul_ne_zero (C_toE_ne_zero hcs2) hLi0
  -- 3×3 minor at `i = 1`, rows `![0, 2, 3]`, cols `![0, 3, 4]`: det = `a^3 * t ≠ 0`
  let js : Fin 3 → Fin 5 := ![0, 2, 3]
  let ms : Fin 3 → Fin 5 := ![0, 3, 4]
  have hdet : (Matrix.of fun r s : Fin 3 ↦
      (ZForm (gE P a b c d) (js r)).coeff (Finsupp.single (singInit (ms s)) 1)).det ≠ 0 := by
    have hmat : (Matrix.of fun r s : Fin 3 ↦
        (ZForm (gE P a b c d) (js r)).coeff (Finsupp.single (singInit (ms s)) 1)) =
        (Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).map toE := by
      ext r s; simp [coeff_ZForm_singInit hg]
    have hmap_det : ((Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).map toE).det =
        toE (Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).det :=
      (RingHom.map_det toE _).symm
    rw [hmat, hmap_det]
    intro h0
    have hdetK : (Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).det = 0 :=
      toE_injective (by simpa using h0)
    have hgp (n : Fin 4) : g (singV n) = a * pbar n := by simp [pbar, mul_div_cancel₀ _ ha]
    rw [Matrix.det_fin_three] at hdetK
    simp only [Matrix.of_apply, js, ms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zeroDiagMat, hgp] at hdetK
    have hval : (-(0 : K) * (-(a * pbar (ell 2 3)) * -(a * pbar (ell 3 4)) -
        -(a * pbar (ell 2 4)) * -0) -
        -(a * pbar (ell 0 3)) * (-(a * pbar (ell 2 0)) * -(a * pbar (ell 3 4)) -
        -(a * pbar (ell 2 4)) * -(a * pbar (ell 3 0))) +
        -(a * pbar (ell 0 4)) * (-(a * pbar (ell 2 0)) * -0 -
        -(a * pbar (ell 2 3)) * -(a * pbar (ell 3 0)))) = a ^ 3 * t := by
      have e03 : ell 0 3 = 2 := by decide
      have e04 : ell 0 4 = 3 := by decide
      have e20 : ell 2 0 = 0 := by decide
      have e23 : ell 2 3 = 2 := by decide
      have e24 : ell 2 4 = 3 := by decide
      have e30 : ell 3 0 = 0 := by decide
      have e34 : ell 3 4 = 3 := by decide
      rw [e03, e04, e20, e23, e24, e30, e34, hp0, hp3]
      change -(0 : K) * _ - _ + _ = a ^ 3 * pbar 2
      ring
    have hzero : a ^ 3 * t = 0 := by
      have e03 : ell 0 3 = 2 := by decide
      have e04 : ell 0 4 = 3 := by decide
      have e20 : ell 2 0 = 0 := by decide
      have e23 : ell 2 3 = 2 := by decide
      have e24 : ell 2 4 = 3 := by decide
      have e30 : ell 3 0 = 0 := by decide
      have e34 : ell 3 4 = 3 := by decide
      simp only [show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
        show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide,
        show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 4 by decide,
        ite_true, ite_false, e03, e04, e20, e23, e24, e30, e34, hp0, hp3] at hdetK
      change a ^ 3 * pbar 2 = 0
      linear_combination hdetK
    exact mul_ne_zero (pow_ne_zero 3 ha) ht_ne hzero
  exact false_of_zero_pivot_minor3 hQ hIrr hc h1 hg hL1 hL2 js ms
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) hdet

/-- Endpoint single-defect exclusion (`s = 0`). -/
private theorem false_of_single_defect_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    {i₀ : Fin 5} (hLi0 : LOneStep P a b c d i₀ ≠ 0)
    {cs : Fin 5 → K} (hLscale : ∀ i : Fin 5, LOneStep P a b c d i = C (toE (cs i)) * LOneStep P a b c d i₀)
    {mRow : Fin 5 → K} (hM1_rank1 : ∀ i k : Fin 5,
      singletonBlock (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) i k = cs i * mRow k)
    (hmRow_col : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → mRow k = 0)
    (hmRow_0 : mRow 0 ≠ 0)
    (hGood : ∀ n : Fin 4, n ≠ 0 → hK P (lagW3 n) * g (singV n) = 1)
    (hBad : 1 - hK P (lagW3 0) * g (singV 0) ≠ 0) :
    False := by
  set rbar : Fin 4 → K := fun n ↦ a * hK P (lagW3 n)
  set pbar : Fin 4 → K := fun n ↦ g (singV n) / a
  have ha : a ≠ 0 := h1.1
  have hM1_eq : singletonBlock rbar pbar = singletonBlock (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) :=
    singletonBlock_scale ha _ _
  have hsp : pbar 0 + pbar 1 + pbar 2 + pbar 3 = 1 := sum_pbar_eq_one h1 hg
  have hsr : rbar 0 + rbar 1 + rbar 2 + rbar 3 = 1 := sum_rbar_eq_one hQ h1
  have hgood_bar (n : Fin 4) (hn : n ≠ 0) : rbar n * pbar n = 1 := by
    have := hGood n hn
    simp only [rbar, pbar]; field_simp [ha]; exact this
  -- `(M1) 4 4 = 0` ⇒ `pbar 3 = 1`, `rbar 3 = 1`
  have hp3 : pbar 3 = 1 := by
    have h44 : singletonBlock rbar pbar 4 4 = 0 := by rw [hM1_eq, hM1_rank1, hmRow_col 4 (by decide) (by decide), mul_zero]
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, ite_true, Matrix.mul_apply,
      Fin.sum_univ_five, zeroDiagMat] at h44
    have hcalc : (rbar 0 + rbar 1 + rbar 2 + rbar 3) * pbar 3 = 1 := by
      have : rbar (ell 4 0) * pbar (ell 0 4) + rbar (ell 4 1) * pbar (ell 1 4) +
          rbar (ell 4 2) * pbar (ell 2 4) + rbar (ell 4 3) * pbar (ell 3 4) + 0 * 0 =
          (rbar 0 + rbar 1 + rbar 2 + rbar 3) * pbar 3 := by
        have e40 : ell 4 0 = 0 := by decide
        have e41 : ell 4 1 = 1 := by decide
        have e42 : ell 4 2 = 2 := by decide
        have e43 : ell 4 3 = 3 := by decide
        have e04 : ell 0 4 = 3 := by decide
        have e14 : ell 1 4 = 3 := by decide
        have e24 : ell 2 4 = 3 := by decide
        have e34 : ell 3 4 = 3 := by decide
        rw [e40, e41, e42, e43, e04, e14, e24, e34]; ring
      have h' : 1 - (rbar (ell 4 0) * pbar (ell 0 4) + rbar (ell 4 1) * pbar (ell 1 4) +
          rbar (ell 4 2) * pbar (ell 2 4) + rbar (ell 4 3) * pbar (ell 3 4) + 0 * 0) = 0 := by
        simpa using h44
      rw [this] at h'; linear_combination -h'
    rw [hsr, one_mul] at hcalc; exact hcalc
  have hr3 : rbar 3 = 1 := by have := hgood_bar 3 (by decide); rw [hp3, mul_one] at this; exact this
  let t : K := pbar 2
  have ht_ne : t ≠ 0 := fun h ↦ by
    have h2' := hgood_bar 2 (by decide); change rbar 2 * t = 1 at h2'; rw [h, mul_zero] at h2'; exact zero_ne_one h2'
  have hr2 : rbar 2 = t⁻¹ := eq_inv_of_mul_eq_one_left (hgood_bar 2 (by decide))
  -- `(M1) 4 2 = 0` ⇒ `pbar 1 = t^2`
  have hp1 : pbar 1 = t ^ 2 := by
    have h42 : singletonBlock rbar pbar 4 2 = 0 := by rw [hM1_eq, hM1_rank1, hmRow_col 2 (by decide) (by decide), mul_zero]
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_five, zeroDiagMat] at h42
    have hcalc : (rbar 0 + rbar 1) * pbar 1 + rbar 3 * pbar 2 = 0 := by
      have e40 : ell 4 0 = 0 := by decide
      have e41 : ell 4 1 = 1 := by decide
      have e43 : ell 4 3 = 3 := by decide
      have e02 : ell 0 2 = 1 := by decide
      have e12 : ell 1 2 = 1 := by decide
      have e32 : ell 3 2 = 2 := by decide
      have h' : (0 : K) - (rbar (ell 4 0) * pbar (ell 0 2) + rbar (ell 4 1) * pbar (ell 1 2) +
          rbar (ell 4 2) * 0 + rbar (ell 4 3) * pbar (ell 3 2) + 0 * pbar (ell 4 2)) = 0 := by
        simpa using h42
      rw [e40, e41, e43, e02, e12, e32] at h'
      linear_combination -h'
    have hr01 : rbar 0 + rbar 1 = -rbar 2 := by linear_combination hsr - hr3
    rw [hr01, hr2, hr3, one_mul] at hcalc
    change -t⁻¹ * pbar 1 + t = 0 at hcalc
    have hm := congrArg (t * ·) hcalc
    rw [mul_zero, mul_add] at hm
    have hcancel : t * (-t⁻¹ * pbar 1) = -pbar 1 := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ht_ne, neg_one_mul]
    rw [hcancel] at hm
    linear_combination -hm
  have hp0 : pbar 0 = -t - t ^ 2 := by
    change pbar 0 = -pbar 2 - pbar 2 ^ 2
    linear_combination hsp - hp1 - hp3
  have hr1 : rbar 1 = (t ^ 2)⁻¹ := by
    have := hgood_bar 1 (by decide); rw [hp1] at this; exact eq_inv_of_mul_eq_one_left this
  have hr0 : rbar 0 = -(1 + t) / t ^ 2 := by
    have hsum' : rbar 0 + (t ^ 2)⁻¹ + t⁻¹ = 0 := by linear_combination hsr - hr1 - hr2 - hr3
    field_simp [ht_ne] at hsum' ⊢
    linear_combination hsum'
  have hD_ne : t ^ 2 + t + 1 ≠ 0 := by
    intro hD
    apply hBad
    have hprod : hK P (lagW3 0) * g (singV 0) = rbar 0 * pbar 0 := by
      simp only [rbar, pbar]; field_simp [ha]
    rw [hprod, hr0, hp0]
    field_simp [ht_ne]
    linear_combination -hD
  -- Compute `(M1) 0 0 = t^2 + t + 1 ≠ 0` and `(M1) 1 0 = (t^2 + t + 1) * (t + 1) / t`
  have hM00 : singletonBlock rbar pbar 0 0 = t ^ 2 + t + 1 := by
    have e01 : ell 0 1 = 0 := by decide
    have e02 : ell 0 2 = 1 := by decide
    have e03 : ell 0 3 = 2 := by decide
    have e04 : ell 0 4 = 3 := by decide
    have e10 : ell 1 0 = 0 := by decide
    have e20 : ell 2 0 = 0 := by decide
    have e30 : ell 3 0 = 0 := by decide
    have e40 : ell 4 0 = 0 := by decide
    have hsum : (0 : K) * 0 + rbar (ell 0 1) * pbar (ell 1 0) + rbar (ell 0 2) * pbar (ell 2 0) +
        rbar (ell 0 3) * pbar (ell 3 0) + rbar (ell 0 4) * pbar (ell 4 0) = pbar 0 := by
      rw [e01, e02, e03, e04, e10, e20, e30, e40]
      calc 0 * 0 + rbar 0 * pbar 0 + rbar 1 * pbar 0 + rbar 2 * pbar 0 + rbar 3 * pbar 0
          = (rbar 0 + rbar 1 + rbar 2 + rbar 3) * pbar 0 := by ring
        _ = pbar 0 := by rw [hsr, one_mul]
    have h' : singletonBlock rbar pbar 0 0 = 1 - ((0 : K) * 0 + rbar (ell 0 1) * pbar (ell 1 0) +
        rbar (ell 0 2) * pbar (ell 2 0) + rbar (ell 0 3) * pbar (ell 3 0) +
        rbar (ell 0 4) * pbar (ell 4 0)) := by
      simp [singletonBlock, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_five, zeroDiagMat]
    rw [h', hsum, hp0]; ring
  have hM10 : singletonBlock rbar pbar 1 0 = (t ^ 2 + t + 1) * (t + 1) / t := by
    have hdiff := singletonBlock_row_sub rbar pbar 0 0
    have h01 : (0 : Fin 4).castSucc = 0 := rfl
    have h02 : (0 : Fin 4).succ = 1 := rfl
    rw [h01, h02, hM00, hr0, hp0] at hdiff
    simp only [ite_true, show (0 : Fin 5) ≠ 1 by decide, ite_false, sub_zero, mul_one] at hdiff
    field_simp [ht_ne] at hdiff ⊢
    linear_combination -hdiff
  -- Relate `cs i` for all `i : Fin 5`: `cs 0 ≠ 0`, `t * cs 1 = (t + 1) * cs 0`, `cs 1 = cs 2 = cs 3 = cs 4`
  have hcs0_ne : cs 0 ≠ 0 := by
    have h := hM00
    rw [hM1_eq, hM1_rank1] at h
    intro h0; rw [h0, zero_mul] at h; exact hD_ne h.symm
  have hcs_ratio : t * cs 1 = (t + 1) * cs 0 := by
    have h0 : cs 0 * mRow 0 = t ^ 2 + t + 1 := by rw [← hM1_rank1, ← hM1_eq, hM00]
    have h1' : cs 1 * mRow 0 = (t ^ 2 + t + 1) * (t + 1) / t := by rw [← hM1_rank1, ← hM1_eq, hM10]
    apply mul_right_cancel₀ hmRow_0
    have hm := congrArg (t * ·) h1'
    rw [mul_div_cancel₀ _ ht_ne, ← h0] at hm
    linear_combination hm
  have hcs_eq_1 (n : Fin 4) (hn : n ≠ 0) : cs n.castSucc = cs n.succ := by
    have hdiff := singletonBlock_row_sub (fun m ↦ hK P (lagW3 m)) (fun m ↦ g (singV m)) n 0
    rw [hGood n hn, sub_self, zero_mul, hM1_rank1, hM1_rank1] at hdiff
    have hfac : (cs n.castSucc - cs n.succ) * mRow 0 = 0 := by linear_combination hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hmRow_0)
  have hcs_ge1 (i : Fin 5) (hi : i ≠ 0) : cs i = cs 1 := by
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · exact (hcs_eq_1 1 (by decide)).symm
    · exact ((hcs_eq_1 1 (by decide)).trans (hcs_eq_1 2 (by decide))).symm
    · exact (((hcs_eq_1 1 (by decide)).trans (hcs_eq_1 2 (by decide))).trans (hcs_eq_1 3 (by decide))).symm
  have hL0_ne : LOneStep P a b c d 0 ≠ 0 := by
    rw [hLscale 0]
    exact mul_ne_zero (C_toE_ne_zero hcs0_ne) hLi0
  -- Split on `t + 1 = 0` vs `t + 1 ≠ 0`
  by_cases ht1 : t + 1 = 0
  · -- Exceptional endpoint `t = -1`: `L_1 = 0`, `L_0 ≠ 0`, 3×3 minor det = `a^3 ≠ 0`!
    have ht_neg1 : t = -1 := by linear_combination ht1
    have hcs1_zero : cs 1 = 0 := by
      rw [ht1, zero_mul] at hcs_ratio
      exact (mul_eq_zero.mp hcs_ratio).resolve_left ht_ne
    have hL1_zero : LOneStep P a b c d 1 = 0 := by
      rw [hLscale 1, hcs1_zero, map_zero, map_zero, zero_mul]
    let js : Fin 3 → Fin 5 := ![0, 2, 3]
    let ms : Fin 3 → Fin 5 := ![2, 3, 4]
    have hdet : (Matrix.of fun r s : Fin 3 ↦
        (ZForm (gE P a b c d) (js r)).coeff (Finsupp.single (singInit (ms s)) 1)).det ≠ 0 := by
      have hmat : (Matrix.of fun r s : Fin 3 ↦
          (ZForm (gE P a b c d) (js r)).coeff (Finsupp.single (singInit (ms s)) 1)) =
          (Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).map toE := by
        ext r s; simp [coeff_ZForm_singInit hg]
      have hmap_det : ((Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).map toE).det =
          toE (Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).det :=
        (RingHom.map_det toE _).symm
      rw [hmat, hmap_det]
      intro h0
      have hdetK : (Matrix.of fun r s : Fin 3 ↦ -zeroDiagMat (fun n ↦ g (singV n)) (js r) (ms s)).det = 0 :=
        toE_injective (by simpa using h0)
      have hgp (n : Fin 4) : g (singV n) = a * pbar n := by simp [pbar, mul_div_cancel₀ _ ha]
      rw [Matrix.det_fin_three] at hdetK
      simp only [Matrix.of_apply, js, ms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zeroDiagMat, hgp] at hdetK
      have hp1_val : pbar 1 = 1 := by rw [hp1, ht_neg1]; ring
      have hp2_val : pbar 2 = -1 := ht_neg1
      have hval : (-(a * pbar (ell 0 2)) * (-(a * pbar (ell 2 3)) * -(a * pbar (ell 3 4)) -
          -(a * pbar (ell 2 4)) * -0) -
          -(a * pbar (ell 0 3)) * (-(0 : K) * -(a * pbar (ell 3 4)) -
          -(a * pbar (ell 2 4)) * -(a * pbar (ell 3 2))) +
          -(a * pbar (ell 0 4)) * (-(0 : K) * -0 -
          -(a * pbar (ell 2 3)) * -(a * pbar (ell 3 2)))) = a ^ 3 := by
        have e02 : ell 0 2 = 1 := by decide
        have e03 : ell 0 3 = 2 := by decide
        have e04 : ell 0 4 = 3 := by decide
        have e23 : ell 2 3 = 2 := by decide
        have e24 : ell 2 4 = 3 := by decide
        have e32 : ell 3 2 = 2 := by decide
        have e34 : ell 3 4 = 3 := by decide
        rw [e02, e03, e04, e23, e24, e32, e34, hp1_val, hp2_val, hp3]; ring
      have hzero : a ^ 3 = 0 := by
        have e02 : ell 0 2 = 1 := by decide
        have e03 : ell 0 3 = 2 := by decide
        have e04 : ell 0 4 = 3 := by decide
        have e23 : ell 2 3 = 2 := by decide
        have e24 : ell 2 4 = 3 := by decide
        have e32 : ell 3 2 = 2 := by decide
        have e34 : ell 3 4 = 3 := by decide
        simp only [show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide,
          show (0 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 3 by decide,
          show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 2 by decide,
          show (3 : Fin 5) ≠ 4 by decide, ite_true, ite_false,
          e02, e03, e04, e23, e24, e32, e34, hp1_val, hp2_val, hp3] at hdetK
        linear_combination hdetK
      exact pow_ne_zero 3 ha hzero
    exact false_of_zero_pivot_minor3 hQ hIrr hc h1 hg hL1_zero hL0_ne js ms
      (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) hdet
  · -- Generic endpoint `t ≠ 0, t + 1 ≠ 0`: show all weight-2 entries of `g` vanish, apply `false_of_zero_pair_grad`!
    set q : Vertex 4 → K := fun v ↦ g v / a
    have hq_sing (n : Fin 4) : q (singV n) = pbar n := rfl
    -- Adjacent identities for `n ∈ {1, 2, 3}`: `q (update v n true) = pbar n * hK P v`
    have hadj (n : Fin 4) (hn : n ≠ 0) (v : Vertex 4) (hv : v n = false) (hw : weight v ≤ 2) :
        q (update v n true) = pbar n * hK P v := by
      have hLeq_n : LOneStep P a b c d n.castSucc = LOneStep P a b c d n.succ := by
        rw [hLscale n.castSucc, hLscale n.succ, hcs_eq_1 n hn]
      have hsub : LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ = 0 := by
        rw [hLeq_n, sub_self]
      have hcoeff := coeff_LForm_adjacent_sub (gE P a b c d) (fun w ↦ toE (hK P w)) n hv hw
      change (LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ).coeff _ = _ at hcoeff
      rw [hsub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hg] at hcoeff
      have hKeq : hK P v = rbar n * q (update v n true) := by
        have hraw : hK P v = hK P (lagW3 n) * g (update v n true) := toE_injective (by
          rw [map_mul]; linear_combination -hcoeff)
        simp only [rbar, q]; field_simp [ha]; exact hraw
      calc q (update v n true) = (pbar n * rbar n) * q (update v n true) := by
            rw [mul_comm (pbar n) (rbar n), hgood_bar n hn, one_mul]
        _ = pbar n * (rbar n * q (update v n true)) := by ring
        _ = pbar n * hK P v := by rw [← hKeq]
    set u : K := hK P (singV 3)
    set H : K := hK P (singV 0)
    have hh_sing_J (n : Fin 4) (hn : n ≠ 0) : hK P (singV n) = u * pbar n := by
      by_cases hn3 : n = 3
      · subst hn3; rw [hp3, mul_one]
      · have h1' := hadj n hn (singV 3) (by simp [singV, bot4V, hn3]) (by rw [weight_singV]; omega)
        have h2' := hadj 3 (by decide) (singV n) (by simp [singV, bot4V, Ne.symm hn3]) (by rw [weight_singV]; omega)
        have hpair : update (singV 3) n true = update (singV n) 3 true := by
          funext k; by_cases hk1 : k = n <;> by_cases hk2 : k = 3 <;>
            simp [singV, bot4V, hk1, hk2, hn3, Ne.symm hn3]
        rw [hpair] at h1'
        rw [hp3, one_mul] at h2'
        calc hK P (singV n) = q (update (singV n) 3 true) := h2'.symm
          _ = pbar n * hK P (singV 3) := h1'
          _ = u * pbar n := by ring
    have hq_pair_J (m n : Fin 4) (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) :
        q (pairV m n) = u * pbar m * pbar n := by
      have h := hadj n hn (singV m) (by simp [singV, bot4V, hmn.symm]) (by rw [weight_singV]; omega)
      rw [pairV, h, hh_sing_J m hm]; ring
    have hq_pair_0 (n : Fin 4) (hn : n ≠ 0) : q (pairV 0 n) = H * pbar n := by
      have h := hadj n hn (singV 0) (by simp [singV, bot4V, hn]) (by rw [weight_singV]; omega)
      rw [pairV, h, mul_comm]
    -- For any `M` with `M.val 0 = M.val 1`, `(LOneStep 0).coeff (single M 1) = 0`!
    have hL0_coeff_eq0 (M : Cube.InitialVertex 4) (h01 : M.val 0 = M.val 1) :
        (LOneStep P a b c d 0).coeff (Finsupp.single M 1) = 0 := by
      have heq := coeff_LForm_eq_zero_one (gE P a b c d) (fun w ↦ toE (hK P w)) M h01
      change (LOneStep P a b c d 0).coeff _ = (LOneStep P a b c d 1).coeff _ at heq
      have hscale01 : LOneStep P a b c d 1 = C (toE ((t + 1) / t)) * LOneStep P a b c d 0 := by
        rw [hLscale 1, hLscale 0, ← mul_assoc, ← map_mul, ← map_mul]
        congr 2; congr 1
        rw [div_mul_eq_mul_div, eq_div_iff ht_ne]
        linear_combination hcs_ratio
      rw [hscale01, coeff_C_mul] at heq
      have hfac : (toE ((t + 1) / t) - 1) * (LOneStep P a b c d 0).coeff (Finsupp.single M 1) = 0 := by
        linear_combination -heq
      have hne : toE ((t + 1) / t) - (1 : LayerField K) ≠ 0 := by
        rw [← map_one toE, ← map_sub]
        intro h0
        have hK0 : (t + 1) / t - 1 = 0 := toE_injective (by simpa using h0)
        have hK1 : t⁻¹ = 0 := by field_simp [ht_ne] at hK0 ⊢; linear_combination hK0
        exact inv_ne_zero ht_ne hK1
      exact (mul_eq_zero.mp hfac).resolve_left hne
    -- Column 1: `M = {3, 4}` ⇒ `u = 0`
    have hu_zero : u = 0 := by
      let M34 : Cube.InitialVertex 4 := ⟨![false, false, false, true, true], by decide⟩
      have h0 := hL0_coeff_eq0 M34 (by decide)
      rw [LOneStep, coeff_LForm] at h0
      have hfilter : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ M34.val j = false) = {1, 2} := by
        ext j; fin_cases j <;> decide
      have hr1 : (Fin.removeNth 1 M34.val : Vertex 4) = pairV 2 3 := by decide
      have hr2 : (Fin.removeNth 2 M34.val : Vertex 4) = pairV 2 3 := by decide
      have e01 : ell 0 1 = 0 := by decide
      have e02 : ell 0 2 = 1 := by decide
      have hM0 : M34.val 0 = false := rfl
      rw [hM0, hfilter, Finset.sum_pair (by decide), e01, e02, hr1, hr2, hg] at h0
      simp only [Bool.false_eq_true, ite_false, zero_sub, neg_eq_zero] at h0
      have hK0 : rbar 0 * q (pairV 2 3) + rbar 1 * q (pairV 2 3) = 0 := by
        have hraw : hK P (lagW3 0) * g (pairV 2 3) + hK P (lagW3 1) * g (pairV 2 3) = 0 :=
          toE_injective (by simpa [map_add, map_mul] using h0)
        simp only [rbar, q]; field_simp [ha]
        linear_combination hraw
      have hr01 : rbar 0 + rbar 1 = -rbar 2 := by linear_combination hsr - hr3
      have hval : rbar 0 * q (pairV 2 3) + rbar 1 * q (pairV 2 3) = -u := by
        rw [hq_pair_J 2 3 (by decide) (by decide) (by decide), hp3, mul_one]
        calc rbar 0 * (u * pbar 2) + rbar 1 * (u * pbar 2)
            = (rbar 0 + rbar 1) * pbar 2 * u := by ring
          _ = -(rbar 2 * pbar 2) * u := by rw [hr01]; ring
          _ = -u := by rw [hgood_bar 2 (by decide)]; ring
      rw [hval] at hK0; linear_combination -hK0
    -- Column 2: `M = {0, 1}` ⇒ `H = 0`
    have hH_zero : H = 0 := by
      let M01 : Cube.InitialVertex 4 := ⟨![true, true, false, false, false], by decide⟩
      have h0 := hL0_coeff_eq0 M01 (by decide)
      rw [LOneStep, coeff_LForm] at h0
      have hfilter : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ M01.val j = false) = {2, 3, 4} := by
        ext j; fin_cases j <;> decide
      have hr0' : (Fin.removeNth 0 M01.val : Vertex 4) = singV 0 := by decide
      have hr2' : (Fin.removeNth 2 M01.val : Vertex 4) = pairV 0 1 := by decide
      have hr3' : (Fin.removeNth 3 M01.val : Vertex 4) = pairV 0 1 := by decide
      have hr4' : (Fin.removeNth 4 M01.val : Vertex 4) = pairV 0 1 := by decide
      have e02 : ell 0 2 = 1 := by decide
      have e03 : ell 0 3 = 2 := by decide
      have e04 : ell 0 4 = 3 := by decide
      have hM0 : M01.val 0 = true := rfl
      rw [hM0, hr0', hfilter, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        e02, e03, e04, hr2', hr3', hr4', hg] at h0
      simp only [ite_true] at h0
      have hK0 : H - (rbar 1 + rbar 2 + rbar 3) * q (pairV 0 1) = 0 := by
        have hraw : H - (hK P (lagW3 1) * g (pairV 0 1) +
            (hK P (lagW3 2) * g (pairV 0 1) + hK P (lagW3 3) * g (pairV 0 1))) = 0 :=
          toE_injective (by simpa [H, map_sub, map_add, map_mul] using h0)
        simp only [rbar, q]; field_simp [ha]
        linear_combination hraw
      have hr123 : rbar 1 + rbar 2 + rbar 3 = 1 - rbar 0 := by linear_combination hsr
      rw [hr123, hq_pair_0 1 (by decide), hr0, hp1] at hK0
      have hval : H - (1 - -(1 + t) / t ^ 2) * (H * t ^ 2) = -H * t * (t + 1) := by
        field_simp [ht_ne]; ring
      rw [hval] at hK0
      have hprod : H * (t * (t + 1)) = 0 := by linear_combination -hK0
      exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero ht_ne ht1)
    -- Every weight-2 entry of `g` vanishes!
    have hg2 : ∀ v : Vertex 4, weight v = 2 → g v = 0 := by
      intro v hv
      have hqv : q v = 0 := by
        have hex : (∃ n : Fin 4, n ≠ 0 ∧ v = pairV 0 n) ∨
            (∃ m n : Fin 4, m ≠ 0 ∧ n ≠ 0 ∧ m ≠ n ∧ v = pairV m n) := by
          revert v hv; decide
        rcases hex with ⟨n, hn, rfl⟩ | ⟨m, n, hm, hn, hmn, rfl⟩
        · rw [hq_pair_0 n hn, hH_zero, zero_mul]
        · rw [hq_pair_J m n hm hn hmn, hu_zero, zero_mul, zero_mul]
      exact (div_eq_zero_iff.mp hqv).resolve_right ha
    -- All `cs i` are nonzero and `QOneStep i = C (toE (cs i)) * F`!
    have hcs1_ne : cs 1 ≠ 0 := by
      intro h1'; rw [h1', mul_zero] at hcs_ratio
      exact mul_ne_zero ht1 hcs0_ne hcs_ratio.symm
    have hcs_ne (i : Fin 5) : cs i ≠ 0 := by
      by_cases hi : i = 0
      · rwa [hi]
      · rw [hcs_ge1 i hi]; exact hcs1_ne
    set F : DevRing K := C (toE (cs 0)⁻¹) * QOneStep P a b c d 0
    have hQF (i : Fin 5) : QOneStep P a b c d i = C (toE (cs i)) * F := by
      have hcr := second_order_cross hQ hc h1 hg 0 i
      have hLi : LOneStep P a b c d i = C (toE (cs i / cs 0)) * LOneStep P a b c d 0 := by
        rw [hLscale i, hLscale 0, ← mul_assoc, ← map_mul, ← map_mul]
        congr 2; congr 1; exact (div_mul_cancel₀ _ hcs0_ne).symm
      rw [hLi] at hcr
      have hfac : LOneStep P a b c d 0 * (QOneStep P a b c d i - C (toE (cs i)) * F) = 0 := by
        simp only [F, ← mul_assoc, ← map_mul, div_eq_mul_inv] at hcr ⊢
        linear_combination hcr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hL0_ne)
    exact false_of_zero_pair_grad hQ h1 hg hg2 hL0_ne hcs_ne hQF

/-- Full single-defect exclusion for any `s : Fin 4` (reduces `s ∈ {2, 3}` to `s ∈ {0, 1}` via
`revDirPoly`). -/
private theorem false_of_single_defect [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    {i₀ : Fin 5} (hLi0 : LOneStep P a b c d i₀ ≠ 0)
    {cs : Fin 5 → K} (hLscale : ∀ i : Fin 5, LOneStep P a b c d i = C (toE (cs i)) * LOneStep P a b c d i₀)
    {mRow : Fin 5 → K} (hM1_rank1 : ∀ i k : Fin 5,
      singletonBlock (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)) i k = cs i * mRow k)
    {s : Fin 4}
    (hmRow_col : ∀ k : Fin 5, k ≠ s.castSucc → k ≠ s.succ → mRow k = 0)
    (hmRow_s : mRow s.castSucc ≠ 0 ∧ mRow s.succ ≠ 0)
    (hGood : ∀ n : Fin 4, n ≠ s → hK P (lagW3 n) * g (singV n) = 1)
    (hBad : 1 - hK P (lagW3 s) * g (singV s) ≠ 0) :
    False := by
  fin_cases s
  · exact false_of_single_defect_zero hQ hIrr hc h1 hg hLi0 hLscale hM1_rank1
      hmRow_col hmRow_s.1 hGood hBad
  · exact false_of_single_defect_one hQ hIrr hc h1 hg hLi0 hLscale hM1_rank1
      hmRow_col hmRow_s.1 hGood hBad
  · -- `s = 2`: apply `revDirPoly` to map `s = 2 ↦ s.rev = 1`!
    let P' := revDirPoly P
    let g' : Vertex 4 → K := fun v ↦ g (revVertex v)
    have hg' (v : Vertex 4) : gE P' a b c d v = toE (g' v) := by
      rw [gE_revDirPoly, hg]
    have hLi0' : LOneStep P' a b c d i₀.rev ≠ 0 := by
      intro h0
      rw [LOneStep_revDirPoly, Fin.rev_rev] at h0
      apply hLi0
      have := congrArg (rename revInitVertex) h0
      rw [rename_rename, show revInitVertex ∘ revInitVertex = id from funext revInitVertex_involutive,
        rename_id, map_zero] at this
      exact this
    have hLscale' (i : Fin 5) :
        LOneStep P' a b c d i = C (toE (cs i.rev)) * LOneStep P' a b c d i₀.rev := by
      rw [LOneStep_revDirPoly, LOneStep_revDirPoly, Fin.rev_rev, hLscale i.rev, map_mul, rename_C]
    have hM1_rank1' (i k : Fin 5) :
        singletonBlock (fun n ↦ hK P' (lagW3 n)) (fun n ↦ g' (singV n)) i k =
        cs i.rev * mRow k.rev := by
      have hr' : (fun n : Fin 4 ↦ hK P' (lagW3 n)) = fun n ↦ hK P (lagW3 n.rev) := by
        funext n; rw [hK_revDirPoly, revVertex_lagW3]
      have hp' : (fun n : Fin 4 ↦ g' (singV n)) = fun n ↦ g (singV n.rev) := by
        funext n; simp [g', revVertex_singV]
      rw [hr', hp', singletonBlock_rev (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)), hM1_rank1]
    have hmRow_col' (k : Fin 5) (hk1 : k ≠ 1) (hk2 : k ≠ 2) : mRow k.rev = 0 := by
      apply hmRow_col k.rev
      · intro h; apply hk2; exact Fin.rev_injective (by simpa using h)
      · intro h; apply hk1; exact Fin.rev_injective (by simpa using h)
    have hmRow_1' : mRow (1 : Fin 5).rev ≠ 0 := hmRow_s.2
    have hGood' (n : Fin 4) (hn : n ≠ 1) : hK P' (lagW3 n) * g' (singV n) = 1 := by
      rw [hK_revDirPoly, revVertex_lagW3]
      change hK P (lagW3 n.rev) * g (revVertex (singV n)) = 1
      rw [revVertex_singV]
      exact hGood n.rev (fun h ↦ hn (Fin.rev_injective (by simpa using h)))
    have hBad' : 1 - hK P' (lagW3 1) * g' (singV 1) ≠ 0 := by
      rw [hK_revDirPoly, revVertex_lagW3]
      change 1 - hK P (lagW3 (1 : Fin 4).rev) * g (revVertex (singV 1)) ≠ 0
      rw [revVertex_singV]
      exact hBad
    exact false_of_single_defect_one (isQuadric_revDirPoly hQ) (irreducible_revDirPoly hIrr)
      (consistent5_revDirPoly hc) (isOneStepLayerForm_revDirPoly h1) hg' hLi0' hLscale'
      hM1_rank1' hmRow_col' hmRow_1' hGood' hBad'
  · -- `s = 3`: apply `revDirPoly` to map `s = 3 ↦ s.rev = 0`!
    let P' := revDirPoly P
    let g' : Vertex 4 → K := fun v ↦ g (revVertex v)
    have hg' (v : Vertex 4) : gE P' a b c d v = toE (g' v) := by
      rw [gE_revDirPoly, hg]
    have hLi0' : LOneStep P' a b c d i₀.rev ≠ 0 := by
      intro h0
      rw [LOneStep_revDirPoly, Fin.rev_rev] at h0
      apply hLi0
      have := congrArg (rename revInitVertex) h0
      rw [rename_rename, show revInitVertex ∘ revInitVertex = id from funext revInitVertex_involutive,
        rename_id, map_zero] at this
      exact this
    have hLscale' (i : Fin 5) :
        LOneStep P' a b c d i = C (toE (cs i.rev)) * LOneStep P' a b c d i₀.rev := by
      rw [LOneStep_revDirPoly, LOneStep_revDirPoly, Fin.rev_rev, hLscale i.rev, map_mul, rename_C]
    have hM1_rank1' (i k : Fin 5) :
        singletonBlock (fun n ↦ hK P' (lagW3 n)) (fun n ↦ g' (singV n)) i k =
        cs i.rev * mRow k.rev := by
      have hr' : (fun n : Fin 4 ↦ hK P' (lagW3 n)) = fun n ↦ hK P (lagW3 n.rev) := by
        funext n; rw [hK_revDirPoly, revVertex_lagW3]
      have hp' : (fun n : Fin 4 ↦ g' (singV n)) = fun n ↦ g (singV n.rev) := by
        funext n; simp [g', revVertex_singV]
      rw [hr', hp', singletonBlock_rev (fun n ↦ hK P (lagW3 n)) (fun n ↦ g (singV n)), hM1_rank1]
    have hmRow_col' (k : Fin 5) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : mRow k.rev = 0 := by
      apply hmRow_col k.rev
      · intro h; apply hk1; exact Fin.rev_injective (by simpa using h)
      · intro h; apply hk0; exact Fin.rev_injective (by simpa using h)
    have hmRow_0' : mRow (0 : Fin 5).rev ≠ 0 := hmRow_s.2
    have hGood' (n : Fin 4) (hn : n ≠ 0) : hK P' (lagW3 n) * g' (singV n) = 1 := by
      rw [hK_revDirPoly, revVertex_lagW3]
      change hK P (lagW3 n.rev) * g (revVertex (singV n)) = 1
      rw [revVertex_singV]
      exact hGood n.rev (fun h ↦ hn (Fin.rev_injective (by simpa using h)))
    have hBad' : 1 - hK P' (lagW3 0) * g' (singV 0) ≠ 0 := by
      rw [hK_revDirPoly, revVertex_lagW3]
      change 1 - hK P (lagW3 (0 : Fin 4).rev) * g (revVertex (singV 0)) ≠ 0
      rw [revVertex_singV]
      exact hBad
    exact false_of_single_defect_zero (isQuadric_revDirPoly hQ) (irreducible_revDirPoly hIrr)
      (consistent5_revDirPoly hc) (isOneStepLayerForm_revDirPoly h1) hg' hLi0' hLscale'
      hM1_rank1' hmRow_col' hmRow_0' hGood' hBad'

end SingleDefectExclusion

/-! ## Section 7: Rank-1 dichotomy and main public theorem `exists_F_of_constGrad` -/

section MainTheorem

variable {K : Type*} [Field K]

/-- Under constant gradient, if the first upper slopes `L_i` span a 1-dimensional space
(`L_{i₀} ≠ 0` and every `L_i` is a scalar multiple of `L_{i₀}`) AND the singleton block `M₁` is
nonzero, we derive a contradiction with `Irreducible P` and `Consistent5 (polyFn P)`. -/
private theorem false_of_rank_one_nonzero_M1 [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    {i₀ : Fin 5} (hLi0 : LOneStep P a b c d i₀ ≠ 0)
    (hRank1 : ∀ i : Fin 5, ∃ t : LayerField K, LOneStep P a b c d i = C t * LOneStep P a b c d i₀)
    (hM1_E_ne : singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) ≠ 0) :
    False := by
  classical
  set r : Fin 4 → K := fun n ↦ hK P (lagW3 n)
  set p : Fin 4 → K := fun n ↦ g (singV n)
  set M1 : Matrix (Fin 5) (Fin 5) K := singletonBlock r p
  have hM1_map (i k : Fin 5) :
      singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) i k =
        toE (M1 i k) := by
    simp only [M1, singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      zeroDiagMat, r, p, hg, map_sub, map_sum, map_mul]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
  have hM1_ne : M1 ≠ 0 := by
    intro h0; apply hM1_E_ne; ext i k; rw [hM1_map, h0]; simp
  choose t ht using hRank1
  have hM1_t (i k : Fin 5) : toE (M1 i k) = t i * toE (M1 i₀ k) := by
    have hi := coeff_LForm_singInit (gE P a b c d) (fun w ↦ toE (hK P w))
      (by rw [hK_bot hQ h1, map_one]) i k
    have hi0 := coeff_LForm_singInit (gE P a b c d) (fun w ↦ toE (hK P w))
      (by rw [hK_bot hQ h1, map_one]) i₀ k
    change (LOneStep P a b c d i).coeff _ = _ at hi
    change (LOneStep P a b c d i₀).coeff _ = _ at hi0
    rw [ht i, coeff_C_mul, hi0, hM1_map, hM1_map] at hi
    exact hi.symm
  -- Find a nonzero entry `(i₁, k₁)` of `M1`; then `M1 i₀ k₁ ≠ 0` and every `t i` lies in `K`!
  have hex_nz : ∃ i₁ k₁ : Fin 5, M1 i₁ k₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hM1_ne (by ext i k; exact hall i k)
  obtain ⟨i₁, k₁, hk1⟩ := hex_nz
  have hm0_ne : M1 i₀ k₁ ≠ 0 := by
    intro h0
    have h := hM1_t i₁ k₁
    rw [h0, map_zero, mul_zero] at h
    exact hk1 (toE_injective (by simpa using h))
  set cs : Fin 5 → K := fun i ↦ M1 i k₁ / M1 i₀ k₁
  set mRow : Fin 5 → K := fun k ↦ M1 i₀ k
  have ht_eq (i : Fin 5) : t i = toE (cs i) := by
    have h := hM1_t i k₁
    have hmE : toE (M1 i₀ k₁) ≠ 0 := fun h0 ↦ hm0_ne (toE_injective (by simpa using h0))
    rw [map_div₀, eq_div_iff hmE]
    exact h.symm
  have hLscale (i : Fin 5) : LOneStep P a b c d i = C (toE (cs i)) * LOneStep P a b c d i₀ := by
    rw [ht i, ht_eq i]
  have hM1_rank1 (i k : Fin 5) : M1 i k = cs i * mRow k := by
    apply toE_injective
    rw [map_mul, ← ht_eq i]
    exact hM1_t i k
  -- Row-difference dichotomy: either `∀ n, r n * p n = 1` or unique `s` with `1 - r s * p s ≠ 0`
  by_cases hAll : ∀ n : Fin 4, 1 - r n * p n = 0
  · -- Reciprocal branch!
    have hRecip (n : Fin 4) : r n * p n = 1 := by
      have := hAll n; linear_combination -this
    have hcs_eq (n : Fin 4) : cs n.castSucc = cs n.succ := by
      have hdiff := singletonBlock_row_sub r p n k₁
      rw [hAll n, zero_mul] at hdiff
      change M1 n.castSucc k₁ - M1 n.succ k₁ = 0 at hdiff
      rw [hM1_rank1, hM1_rank1] at hdiff
      have hfac : (cs n.castSucc - cs n.succ) * mRow k₁ = 0 := by linear_combination hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hm0_ne)
    have hcs_const (i : Fin 5) : cs i = cs 0 := by
      fin_cases i
      · rfl
      · exact (hcs_eq 0).symm
      · exact ((hcs_eq 0).trans (hcs_eq 1)).symm
      · exact (((hcs_eq 0).trans (hcs_eq 1)).trans (hcs_eq 2)).symm
      · exact ((((hcs_eq 0).trans (hcs_eq 1)).trans (hcs_eq 2)).trans (hcs_eq 3)).symm
    have hLeq (i : Fin 5) : LOneStep P a b c d i = LOneStep P a b c d 0 := by
      rw [hLscale i, hLscale 0, hcs_const i]
    have hL0 : LOneStep P a b c d 0 ≠ 0 := by
      rw [← hLeq i₀]; exact hLi0
    exact false_of_reciprocal_rank_one hQ hIrr hc h1 hg hL0 hLeq hM1_ne hRecip
  · -- Single-defect branch!
    push Not at hAll
    obtain ⟨s, hs⟩ := hAll
    -- From row difference at `s`, `mRow` is supported ONLY on `{s.castSucc, s.succ}` and nonzero on both!
    have hcs_diff_ne : cs s.castSucc - cs s.succ ≠ 0 := by
      intro h0
      have hdiff := singletonBlock_row_sub r p s s.castSucc
      change M1 s.castSucc s.castSucc - M1 s.succ s.castSucc = _ at hdiff
      rw [hM1_rank1, hM1_rank1, ← sub_mul, h0, zero_mul] at hdiff
      simp only [ite_true, castSucc_ne_succ s, ite_false, sub_zero, mul_one] at hdiff
      exact hs hdiff.symm
    have hmRow_col (k : Fin 5) (hk1' : k ≠ s.castSucc) (hk2' : k ≠ s.succ) : mRow k = 0 := by
      have hdiff := singletonBlock_row_sub r p s k
      change M1 s.castSucc k - M1 s.succ k = _ at hdiff
      rw [hM1_rank1, hM1_rank1, ← sub_mul] at hdiff
      simp only [hk1', hk2', ite_false, sub_self, mul_zero] at hdiff
      exact (mul_eq_zero.mp hdiff).resolve_left hcs_diff_ne
    have hmRow_s : mRow s.castSucc ≠ 0 ∧ mRow s.succ ≠ 0 := by
      constructor
      · intro h0
        have hdiff := singletonBlock_row_sub r p s s.castSucc
        change M1 s.castSucc s.castSucc - M1 s.succ s.castSucc = _ at hdiff
        rw [hM1_rank1, hM1_rank1, h0, mul_zero, mul_zero, sub_self] at hdiff
        simp only [ite_true, castSucc_ne_succ s, ite_false, sub_zero, mul_one] at hdiff
        exact hs hdiff.symm
      · intro h0
        have hdiff := singletonBlock_row_sub r p s s.succ
        change M1 s.castSucc s.succ - M1 s.succ s.succ = _ at hdiff
        rw [hM1_rank1, hM1_rank1, h0, mul_zero, mul_zero, sub_self] at hdiff
        simp only [ite_true, (castSucc_ne_succ s).symm, ite_false, zero_sub, mul_neg, mul_one] at hdiff
        exact hs (neg_eq_zero.mp hdiff.symm)
    -- Every other `n ≠ s` MUST satisfy `r n * p n = 1`!
    have hGood (n : Fin 4) (hns : n ≠ s) : r n * p n = 1 := by
      by_contra hbad_n
      have hbad_n' : 1 - r n * p n ≠ 0 := sub_ne_zero.mpr (Ne.symm hbad_n)
      have hcs_n_ne : cs n.castSucc - cs n.succ ≠ 0 := by
        intro h0
        have hdiff := singletonBlock_row_sub r p n n.castSucc
        change M1 n.castSucc n.castSucc - M1 n.succ n.castSucc = _ at hdiff
        rw [hM1_rank1, hM1_rank1, ← sub_mul, h0, zero_mul] at hdiff
        simp only [ite_true, castSucc_ne_succ n, ite_false, sub_zero, mul_one] at hdiff
        exact hbad_n' hdiff.symm
      have hmRow_n : mRow n.castSucc ≠ 0 ∧ mRow n.succ ≠ 0 := by
        constructor
        · intro h0
          have hdiff := singletonBlock_row_sub r p n n.castSucc
          change M1 n.castSucc n.castSucc - M1 n.succ n.castSucc = _ at hdiff
          rw [hM1_rank1, hM1_rank1, h0, mul_zero, mul_zero, sub_self] at hdiff
          simp only [ite_true, castSucc_ne_succ n, ite_false, sub_zero, mul_one] at hdiff
          exact hbad_n' hdiff.symm
        · intro h0
          have hdiff := singletonBlock_row_sub r p n n.succ
          change M1 n.castSucc n.succ - M1 n.succ n.succ = _ at hdiff
          rw [hM1_rank1, hM1_rank1, h0, mul_zero, mul_zero, sub_self] at hdiff
          simp only [ite_true, (castSucc_ne_succ n).symm, ite_false, zero_sub, mul_neg, mul_one] at hdiff
          exact hbad_n' (neg_eq_zero.mp hdiff.symm)
      -- Both `n.castSucc` and `n.succ` must belong to `{s.castSucc, s.succ}`, forcing `n = s`!
      have hmem1 : n.castSucc = s.castSucc ∨ n.castSucc = s.succ := by
        by_contra hnot; push Not at hnot
        exact hmRow_n.1 (hmRow_col n.castSucc hnot.1 hnot.2)
      have hmem2 : n.succ = s.castSucc ∨ n.succ = s.succ := by
        by_contra hnot; push Not at hnot
        exact hmRow_n.2 (hmRow_col n.succ hnot.1 hnot.2)
      apply hns
      have hv1 : n.val = s.val ∨ n.val = s.val + 1 := by
        rcases hmem1 with h | h
        · left; exact congrArg (Fin.val : Fin 5 → ℕ) h
        · right; exact congrArg (Fin.val : Fin 5 → ℕ) h
      have hv2 : n.val + 1 = s.val ∨ n.val + 1 = s.val + 1 := by
        rcases hmem2 with h | h
        · left; exact congrArg (Fin.val : Fin 5 → ℕ) h
        · right; exact congrArg (Fin.val : Fin 5 → ℕ) h
      exact Fin.ext (by omega)
    exact false_of_single_defect hQ hIrr hc h1 hg hLi0 hLscale hM1_rank1
      hmRow_col hmRow_s hGood hs

/-- **Main constant-gradient quadratic factorization theorem**: under constant lower gradient,
nonzero first slopes, and either first-slope rank `≥ 2` or nonzero singleton block `M₁ ≠ 0`,
there exists a single homogeneous linear form `F = ∑ M, C (f M) * X M` such that
`QOneStep P a b c d i = LOneStep P a b c d i * F` for every `i : Fin 5`. -/
theorem exists_F_of_constGrad {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {g : Cube.Vertex 4 → K} (hg : ∀ v, gE P a b c d v = toE (g v))
    (hLne : ∃ i : Fin 5, LOneStep P a b c d i ≠ 0)
    (hM1 : (∃ i j : Fin 5, LOneStep P a b c d i ≠ 0 ∧
        ∀ t : LayerField K, LOneStep P a b c d j ≠ MvPolynomial.C t * LOneStep P a b c d i) ∨
      singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) ≠ 0) :
    ∃ f : Cube.InitialVertex 4 → LayerField K,
      ∀ i : Fin 5, QOneStep P a b c d i =
        LOneStep P a b c d i * ∑ M : Cube.InitialVertex 4, MvPolynomial.C (f M) * MvPolynomial.X M := by
  classical
  rcases hM1 with ⟨i, j, hLi, hIndep⟩ | hM1_ne
  · exact exists_F_of_rank_ge_two hQ hc h1 hg hLi hIndep
  · by_cases hRank2 : ∃ i j : Fin 5, LOneStep P a b c d i ≠ 0 ∧
        ∀ t : LayerField K, LOneStep P a b c d j ≠ MvPolynomial.C t * LOneStep P a b c d i
    · rcases hRank2 with ⟨i, j, hLi, hIndep⟩
      exact exists_F_of_rank_ge_two hQ hc h1 hg hLi hIndep
    · exfalso
      obtain ⟨i₀, hLi0⟩ := hLne
      have hRank1 : ∀ i : Fin 5, ∃ t : LayerField K,
          LOneStep P a b c d i = MvPolynomial.C t * LOneStep P a b c d i₀ := by
        intro i
        by_contra hnot; push Not at hnot
        exact hRank2 ⟨i₀, i, hLi0, hnot⟩
      exact false_of_rank_one_nonzero_M1 hQ hIrr hc h1 hg hLi0 hRank1 hM1_ne

end MainTheorem

end IntegrableSystems.BHCC.Quadric.OneStep
