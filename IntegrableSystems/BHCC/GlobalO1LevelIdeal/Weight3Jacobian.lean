module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.TopDiagOrder
public import IntegrableSystems.BHCC.Quadric.ZeroLayerJacobian

/-!
# Weight-3 Edge-Variable Algebraic Independence (`r = 1` via Binglin Li & `r = 2` via Explicit Witness)

On the 5-cube, the ten weight-3 initial vertices are indexed by `Edge5 := {p : Fin 5 × Fin 5 // p.1 < p.2}`.
On lower face `j : Fin 5`, the four weight-3 vertices are `edge5Of j m` (`m : Fin 4`), corresponding
to `missPair j (j.succAbove m)`.

This module proves the two exact all-degree algebraic-independence theorems over any
characteristic-zero field `K`:

1. **`algIndep_neg_div_poly_of_jacobian`**: general polynomial-ratio Jacobian algebraic-independence
   criterion in `FractionRing (MvPolynomial σ K)` (extending `ZeroLayerJacobian.algIndep_neg_div_of_jacobian`
   from linear forms to arbitrary polynomials `pa, pb`).
2. **`algIndep_w3_order1`**: for ANY two linearly independent zero-sum vectors `a, b : Fin 4 → K`,
   the five linear ratios `-L_b(u_{low_j}) / L_a(u_{low_j})` are algebraically independent over `K`.
   Proved via Binglin Li's theorem (`ZeroLayerJacobian.exists_jacobian_indep_of_li_rank`) by verifying
   Hall's condition `|J| + 1 ≤ finrank (⨆ j ∈ J, span {faceVec a j, faceVec b j})` for all nonempty
   `J ⊆ Fin 5` via an elementary skew-symmetric kernel bound (`finrank (ker T) ≤ |J| - 1`).
3. **`algIndep_w3_order2`**: for ANY two linearly independent elements `α = p₁ b₁ + p₂ b₂` and
   `β = q₁ b₁ + q₂ b₂` of the 2-dimensional order-2 space (`p₁ q₂ - p₂ q₁ ≠ 0`), the five
   quadratic ratios `-β(u_{low_j}) / α(u_{low_j})` are algebraically independent over `K`.
   Proved from a single explicit integer Jacobian witness `u₀` (`det = -10368 ≠ 0`) for the
   canonical cross-ratio `-b₁ / b₂`, followed by invertible Möbius transport.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC.Quadric

section Edge5Combinatorics

/-- The ten unordered pairs `{p, q} ⊂ Fin 5` (`p < q`), indexing the ten weight-3 initial vertices
of the five-cube. -/
abbrev Edge5 := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- The unordered pair `{j, j.succAbove m} ∈ Edge5` for `j : Fin 5`, `m : Fin 4`. -/
def edge5Of (j : Fin 5) (m : Fin 4) : Edge5 :=
  let k := j.succAbove m
  if h : j < k then ⟨(j, k), h⟩
  else ⟨(k, j), lt_of_le_of_ne (not_lt.mp h) (Fin.succAbove_ne j m)⟩

theorem edge5Of_symm {j k : Fin 5} (hjk : j ≠ k) :
    edge5Of j (dIdx j k) = edge5Of k (dIdx k j) := by
  revert j k hjk; decide

theorem edge5Of_injective_right (j : Fin 5) : Function.Injective (edge5Of j) := by
  intro m₁ m₂ h
  revert j m₁ m₂ h; decide

theorem edge5Of_dIdx_lt {p q : Fin 5} (hpq : p < q) :
    edge5Of p (dIdx p q) = ⟨(p, q), hpq⟩ := by
  revert p q hpq; decide

theorem edge5Of_dIdx_gt {p q : Fin 5} (hpq : p < q) :
    edge5Of q (dIdx q p) = ⟨(p, q), hpq⟩ := by
  revert p q hpq; decide

/-- Embedding a 4-vector `a : Fin 4 → K` onto the 4 weight-3 edges incident to lower face `j`. -/
def faceVec {K : Type*} [Zero K] (a : Fin 4 → K) (j : Fin 5) : Edge5 → K :=
  fun e ↦ if e.1.1 = j then a (dIdx j e.1.2)
    else if e.1.2 = j then a (dIdx j e.1.1)
    else 0

theorem faceVec_apply_edge5Of {K : Type*} [Zero K] (a : Fin 4 → K) (j : Fin 5) (m : Fin 4) :
    faceVec a j (edge5Of j m) = a m := by
  unfold faceVec edge5Of
  by_cases h : j < j.succAbove m
  · simp [h, dIdx_succAbove]
  · have hlt : j.succAbove m < j := lt_of_le_of_ne (not_lt.mp h) (Fin.succAbove_ne j m)
    simp [h, ne_of_lt hlt, dIdx_succAbove]

theorem faceVec_apply_of_ne {K : Type*} [Zero K] (a : Fin 4 → K) (j : Fin 5) (e : Edge5)
    (h1 : e.1.1 ≠ j) (h2 : e.1.2 ≠ j) : faceVec a j e = 0 := by
  simp [faceVec, h1, h2]

theorem sum_faceVec_mul {K : Type*} [Semiring K] (a : Fin 4 → K) (j : Fin 5) (u : Edge5 → K) :
    ∑ e : Edge5, faceVec a j e * u e = ∑ m : Fin 4, a m * u (edge5Of j m) := by
  classical
  have hsub : Finset.image (edge5Of j) Finset.univ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ edge5Of_injective_right j h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [faceVec_apply_edge5Of]
  · intro e _ hnot
    have h1 : e.1.1 ≠ j := by
      intro he
      apply hnot
      refine Finset.mem_image.mpr ⟨dIdx j e.1.2, Finset.mem_univ _, ?_⟩
      rcases e with ⟨⟨p, q⟩, hpq⟩
      dsimp only at he hpq ⊢
      subst he
      exact edge5Of_dIdx_lt hpq
    have h2 : e.1.2 ≠ j := by
      intro he
      apply hnot
      refine Finset.mem_image.mpr ⟨dIdx j e.1.1, Finset.mem_univ _, ?_⟩
      rcases e with ⟨⟨p, q⟩, hpq⟩
      dsimp only at he hpq ⊢
      subst he
      exact edge5Of_dIdx_gt hpq
    rw [faceVec_apply_of_ne a j e h1 h2, zero_mul]

/-- The linear polynomial `∑ e, C (faceVec a j e) * X e` equals `∑ m, C (a m) * X (edge5Of j m)`. -/
theorem linearPoly_faceVec {K : Type*} [CommSemiring K] (a : Fin 4 → K) (j : Fin 5) :
    (∑ e : Edge5, C (faceVec a j e) * X e : MvPolynomial Edge5 K) =
      ∑ m : Fin 4, C (a m) * X (edge5Of j m) := by
  have h := sum_faceVec_mul (K := MvPolynomial Edge5 K) (fun m ↦ C (a m)) j X
  convert h using 2 with e
  unfold faceVec
  split_ifs <;> simp

end Edge5Combinatorics

/-! ## General polynomial-ratio Jacobian algebraic-independence criterion -/

section PolyRatioJacobian

variable {E : Type*} [Field E] {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem totalDegree_pderiv_lt' {n : ℕ} {F : MvPolynomial (Fin n) E}
    (i : Fin n) (hpi : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  classical
  have hsup : (pderiv i F).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun he ↦ hpi (MvPolynomial.support_eq_empty.mp he)
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
    obtain ⟨m, hm⟩ := hsup
    have hc := mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    have hm' : m + Finsupp.single i 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have hlt : 0 < (m + Finsupp.single i 1).sum fun _ e ↦ e := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega
    exact lt_of_lt_of_le hlt (le_totalDegree hm'))]
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single i 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle : (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ F.totalDegree := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hle
  omega

private theorem eq_C_of_pderiv_eq_zero' [CharZero E] {n : ℕ} {F : MvPolynomial (Fin n) E}
    (h : ∀ i : Fin n, pderiv i F = 0) : F = C (F.coeff 0) := by
  ext d
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hd0]
    obtain ⟨i, hi⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
    have hdi : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let d' : Fin n →₀ ℕ := d - Finsupp.single i 1
    have hd_eq : d' + Finsupp.single i 1 = d := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [d']; omega
      · simp [d', hji]
    have hpi := congrArg (fun p : MvPolynomial (Fin n) E ↦ p.coeff d') (h i)
    rw [coeff_pderiv, hd_eq, AddMonoidAlgebra.coeff_zero] at hpi
    have hne : ((d' i : E) + 1) ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mul_eq_zero.mp hpi).resolve_right hne

/-- **General polynomial-ratio Jacobian algebraic-independence criterion** (characteristic zero):
if `pa i, pb i ∈ E[X_σ]` have `pa i ≠ 0` and the cleared Jacobian matrix
`(pa i * ∂_{ι j} pb i - pb i * ∂_{ι j} pa i)` has nonzero determinant at some point `v : σ → E`,
then the rational functions `-pb i / pa i` are algebraically independent over `E`. -/
theorem algIndep_neg_div_poly_of_jacobian [CharZero E] {n : ℕ}
    (pa pb : Fin n → MvPolynomial σ E)
    (ha_ne : ∀ i : Fin n, pa i ≠ 0)
    (v : σ → E) (ι : Fin n → σ)
    (hdet_v : (Matrix.of fun i j : Fin n ↦
      eval v (pa i * pderiv (ι j) (pb i) - pb i * pderiv (ι j) (pa i))).det ≠ 0) :
    Function.Injective
      (aeval (fun i : Fin n ↦
        -(algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pb i)) /
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i)) :
        MvPolynomial (Fin n) E →ₐ[E] FractionRing (MvPolynomial σ E)) := by
  classical
  let z : Fin n → FractionRing (MvPolynomial σ E) :=
    fun i ↦ -(algebraMap _ _ (pb i)) / algebraMap _ _ (pa i)
  let J : Matrix (Fin n) (Fin n) (MvPolynomial σ E) :=
    Matrix.of fun i j ↦ pa i * pderiv (ι j) (pb i) - pb i * pderiv (ι j) (pa i)
  have hdet_J : J.det ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval v) h0
    rw [map_zero, RingHom.map_det] at hev
    exact hdet_v hev
  let JF : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial σ E)) :=
    (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))).mapMatrix J
  have hdet_JF : JF.det ≠ 0 := by
    rw [show JF.det = algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) J.det from
      (RingHom.map_det _ J).symm]
    intro h0
    exact hdet_J (IsFractionRing.injective (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
      (by rw [h0, map_zero]))
  rw [injective_iff_map_eq_zero]
  suffices hmain : ∀ d : ℕ, ∀ F : MvPolynomial (Fin n) E, F.totalDegree ≤ d →
      aeval z F = 0 → F = 0 by
    intro F hF; exact hmain F.totalDegree F le_rfl hF
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F hFd hFz
  by_cases hF0 : F = 0
  · exact hF0
  have hpderiv_zero : ∀ i : Fin n, pderiv i F = 0 := by
    have hvec : Matrix.vecMul
        (fun i : Fin n ↦ aeval z (pderiv i F) *
          (-(algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i)) ^ 2)⁻¹) JF = 0 := by
      ext j
      have hch := congrArg (fracDeriv (ι j)) hFz
      have h0 : fracDeriv (ι j) (0 : FractionRing (MvPolynomial σ E)) = 0 := by
        simpa [map_zero] using fracDeriv_C (E := E) (σ := σ) (ι j) 0
      rw [h0, fracDeriv_aeval] at hch
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, JF, RingHom.mapMatrix_apply,
        Matrix.map_apply, J, Matrix.of_apply]
      rw [← hch]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hzi : fracDeriv (ι j) (z i) =
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
            (-(pa i * pderiv (ι j) (pb i) - pb i * pderiv (ι j) (pa i))) /
          (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i)) ^ 2 := by
        have hz' : z i = algebraMap _ _ (-pb i) / algebraMap _ _ (pa i) := by
          simp [z, neg_div]
        rw [hz', fracDeriv_div (ι j) (-pb i) (pa i) (ha_ne i), map_neg]
        congr 1; congr 1; ring
      rw [hzi]
      have hpa0 : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i) ≠ 0 := by
        intro h
        exact ha_ne i (IsFractionRing.injective (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
          (by rw [h, map_zero]))
      simp only [map_neg, map_sub, map_mul]
      field_simp [hpa0]
    have hadj := congrArg (fun w ↦ Matrix.vecMul w JF.adjugate) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hadj
    intro i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hprod0 := (mul_eq_zero.mp hi).resolve_left hdet_JF
    have hpa0 : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i) ≠ 0 := by
      intro h
      exact ha_ne i (IsFractionRing.injective (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
        (by rw [h, map_zero]))
    have hinv0 : (-(algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i)) ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hpa0))
    have hpi_z : aeval z (pderiv i F) = 0 := (mul_eq_zero.mp hprod0).resolve_right hinv0
    by_contra hpi_ne
    have hlt : (pderiv i F).totalDegree < d := lt_of_lt_of_le (totalDegree_pderiv_lt' i hpi_ne) hFd
    exact hpi_ne (ih (pderiv i F).totalDegree hlt (pderiv i F) le_rfl hpi_z)
  have hFC := eq_C_of_pderiv_eq_zero' hpderiv_zero
  rw [hFC, aeval_C] at hFz
  have hc0 : F.coeff 0 = 0 := by
    have hinj := (algebraMap E (FractionRing (MvPolynomial σ E))).injective
    exact hinj (by rw [hFz, map_zero])
  rw [hFC, hc0, map_zero]

end PolyRatioJacobian

/-! ## Order-1 Algebraic Independence via Binglin Li's Theorem -/

section Order1AlgIndep

variable {K : Type*} [Field K]

/-- Given two linearly independent zero-sum vectors `a, b : Fin 4 → K`, there exists a nonzero
normal vector `n : Fin 4 → K` with `n 0 = 0` orthogonal to both `a` and `b`. -/
private theorem exists_normal_zero_first {a b : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0) (hb_sum : ∑ m : Fin 4, b m = 0)
    (hab : LinearIndependent K ![a, b]) :
    ∃ n : Fin 4 → K, n 0 = 0 ∧ (n 1 ≠ 0 ∨ n 2 ≠ 0 ∨ n 3 ≠ 0) ∧
      (∑ m : Fin 4, n m * a m = 0) ∧ (∑ m : Fin 4, n m * b m = 0) := by
  let n1 : K := a 2 * b 3 - a 3 * b 2
  let n2 : K := a 3 * b 1 - a 1 * b 3
  let n3 : K := a 1 * b 2 - a 2 * b 1
  by_cases hne : n1 ≠ 0 ∨ n2 ≠ 0 ∨ n3 ≠ 0
  · refine ⟨![0, n1, n2, n3], rfl, hne, ?_, ?_⟩
    · rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, n1, n2, n3]
      ring
    · rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, n1, n2, n3]
      ring
  · push Not at hne
    exfalso
    obtain ⟨h1, h2, h3⟩ := hne
    rw [Fin.sum_univ_four] at ha_sum hb_sum
    have hdep : ∀ (c d : K), c • a + d • b = 0 → c = 0 ∧ d = 0 := fun c d hcd ↦ by
      have hz := Fintype.linearIndependent_iff.mp hab ![c, d] (by simpa [Fin.sum_univ_two] using hcd)
      exact ⟨hz 0, hz 1⟩
    have hfin_ext (c d : K)
        (e0 : c * a 0 + d * b 0 = 0) (e1 : c * a 1 + d * b 1 = 0)
        (e2 : c * a 2 + d * b 2 = 0) (e3 : c * a 3 + d * b 3 = 0) :
        c • a + d • b = 0 := by
      ext m
      match m with
      | ⟨0, _⟩ => exact e0
      | ⟨1, _⟩ => exact e1
      | ⟨2, _⟩ => exact e2
      | ⟨3, _⟩ => exact e3
    by_cases ha1 : a 1 ≠ 0
    · have h0 := hfin_ext (b 1) (-a 1)
        (by linear_combination b 1 * ha_sum - a 1 * hb_sum + h3 - h2)
        (by ring) (by linear_combination -h3) (by linear_combination h2)
      exact ha1 (neg_eq_zero.mp (hdep _ _ h0).2)
    · push Not at ha1
      by_cases ha2 : a 2 ≠ 0
      · have h0 := hfin_ext (b 2) (-a 2)
          (by linear_combination b 2 * ha_sum - a 2 * hb_sum - h3 + h1)
          (by linear_combination h3) (by ring) (by linear_combination -h1)
        exact ha2 (neg_eq_zero.mp (hdep _ _ h0).2)
      · push Not at ha2
        by_cases ha3 : a 3 ≠ 0
        · have h0 := hfin_ext (b 3) (-a 3)
            (by linear_combination b 3 * ha_sum - a 3 * hb_sum + h2 - h1)
            (by linear_combination -h2) (by linear_combination h1) (by ring)
          exact ha3 (neg_eq_zero.mp (hdep _ _ h0).2)
        · push Not at ha3
          have ha0 : a 0 = 0 := by linear_combination ha_sum - ha1 - ha2 - ha3
          have h0 := hfin_ext 1 0 (by simp [ha0]) (by simp [ha1]) (by simp [ha2]) (by simp [ha3])
          exact one_ne_zero (hdep 1 0 h0).1

/-- **Hall's rank condition for Binglin Li's theorem on `Edge5`**: for ANY two linearly independent
zero-sum vectors `a, b : Fin 4 → K` and ANY nonempty `J ⊆ Fin 5`,
`J.card + 1 ≤ finrank (⨆ j ∈ J, span {faceVec a j, faceVec b j})`. -/
theorem li_rank_w3_order1 {a b : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0) (hb_sum : ∑ m : Fin 4, b m = 0)
    (hab : LinearIndependent K ![a, b])
    (J : Finset (Fin 5)) (hJ : J.Nonempty) :
    J.card + 1 ≤ Module.finrank K
      (⨆ j ∈ J, Submodule.span K ({faceVec a j, faceVec b j} : Set (Edge5 → K)) :
        Submodule K (Edge5 → K)) := by
  classical
  let T : (↥J → Fin 2 → K) →ₗ[K] (Edge5 → K) :=
    { toFun := fun c ↦ ∑ j : ↥J, (c j 0 • faceVec a j.1 + c j 1 • faceVec b j.1)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by abel
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_add, mul_smul] }
  have hrange : LinearMap.range T =
      (⨆ j ∈ J, Submodule.span K ({faceVec a j, faceVec b j} : Set (Edge5 → K))) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j.1
          (Submodule.mem_iSup_of_mem j.2 (Submodule.subset_span (Set.mem_insert _ _))))
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j.1
          (Submodule.mem_iSup_of_mem j.2 (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    · refine iSup₂_le fun j hj ↦ Submodule.span_le.mpr ?_
      rintro x (rfl | rfl)
      · refine ⟨fun k ↦ if k.1 = j then ![1, 0] else 0, ?_⟩
        change ∑ k : ↥J, _ = faceVec a j
        rw [Finset.sum_eq_single (⟨j, hj⟩ : ↥J)]
        · simp
        · intro k _ hkj
          have hne : k.1 ≠ j := fun h ↦ hkj (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine ⟨fun k ↦ if k.1 = j then ![0, 1] else 0, ?_⟩
        change ∑ k : ↥J, _ = faceVec b j
        rw [Finset.sum_eq_single (⟨j, hj⟩ : ↥J)]
        · simp
        · intro k _ hkj
          have hne : k.1 ≠ j := fun h ↦ hkj (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hrange]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank K (↥J → Fin 2 → K) = 2 * J.card := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  rw [hdom] at hrn
  suffices hker : Module.finrank K (LinearMap.ker T) ≤ J.card - 1 by
    have hpos : 1 ≤ J.card := Finset.one_le_card.mpr hJ
    omega
  let vOf (c : LinearMap.ker T) (j : Fin 5) : Fin 4 → K :=
    if hj : j ∈ J then c.1 ⟨j, hj⟩ 0 • a + c.1 ⟨j, hj⟩ 1 • b else 0
  have hv_sum (c : LinearMap.ker T) (j : Fin 5) : ∑ m : Fin 4, vOf c j m = 0 := by
    dsimp only [vOf]
    split_ifs with hj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        ha_sum, hb_sum, mul_zero, add_zero]
    · simp
  have hskew (c : LinearMap.ker T) {p q : Fin 5} (hpq : p < q) :
      vOf c p (dIdx p q) + vOf c q (dIdx q p) = 0 := by
    have hc0 : T c.1 ⟨(p, q), hpq⟩ = 0 := congrFun c.2 ⟨(p, q), hpq⟩
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hc0
    rw [Finset.sum_apply] at hc0
    have hterm (j : ↥J) :
        (c.1 j 0 • faceVec a j.1 + c.1 j 1 • faceVec b j.1) ⟨(p, q), hpq⟩ =
          if j.1 = p then vOf c p (dIdx p q)
          else if j.1 = q then vOf c q (dIdx q p) else 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjp : j.1 = p
      · have hjeq : j = ⟨p, hjp ▸ j.2⟩ := Subtype.ext hjp
        simp only [hjp, ↓reduceIte, faceVec, vOf, hjp ▸ j.2, ↓reduceDIte, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        congr 2 <;> exact congrArg (fun k : ↥J ↦ c.1 k _) hjeq
      · by_cases hjq : j.1 = q
        · have hjeq : j = ⟨q, hjq ▸ j.2⟩ := Subtype.ext hjq
          have hpq' : p ≠ q := ne_of_lt hpq
          have hqp' : q ≠ p := ne_of_gt hpq
          simp only [hjq, hpq', hqp', ↓reduceIte, faceVec, vOf, hjq ▸ j.2, ↓reduceDIte, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          congr 2 <;> exact congrArg (fun k : ↥J ↦ c.1 k _) hjeq
        · simp only [hjp, hjq, ↓reduceIte]
          have h1 : (⟨(p, q), hpq⟩ : Edge5).1.1 ≠ j.1 := Ne.symm hjp
          have h2 : (⟨(p, q), hpq⟩ : Edge5).1.2 ≠ j.1 := Ne.symm hjq
          rw [faceVec_apply_of_ne a j.1 _ h1 h2, faceVec_apply_of_ne b j.1 _ h1 h2]
          ring
    simp_rw [hterm] at hc0
    have hsum_eq : (∑ j : ↥J, if j.1 = p then vOf c p (dIdx p q)
        else if j.1 = q then vOf c q (dIdx q p) else 0) =
        vOf c p (dIdx p q) + vOf c q (dIdx q p) := by
      have hsplit : ∀ j : ↥J,
          (if j.1 = p then vOf c p (dIdx p q) else if j.1 = q then vOf c q (dIdx q p) else 0) =
          (if j.1 = p then vOf c p (dIdx p q) else 0) +
          (if j.1 = q then vOf c q (dIdx q p) else 0) := fun j ↦ by
        by_cases hjp : j.1 = p
        · simp [hjp, ne_of_lt hpq]
        · simp [hjp]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · by_cases hpJ : p ∈ J
        · rw [Finset.sum_eq_single (⟨p, hpJ⟩ : ↥J)]
          · simp
          · intro j _ hjp
            have hne : j.1 ≠ p := fun h ↦ hjp (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : j.1 ≠ p := fun h ↦ hpJ (h ▸ j.2)
            simp [hne]]
          simp [vOf, hpJ]
      · by_cases hqJ : q ∈ J
        · rw [Finset.sum_eq_single (⟨q, hqJ⟩ : ↥J)]
          · simp
          · intro j _ hjq
            have hne : j.1 ≠ q := fun h ↦ hjq (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : j.1 ≠ q := fun h ↦ hqJ (h ▸ j.2)
            simp [hne]]
          simp [vOf, hqJ]
    rw [← hsum_eq]; exact hc0
  let M (c : LinearMap.ker T) (p q : Fin 5) : K :=
    if hpq : p = q then 0 else vOf c p (dIdx p q)
  have hM_skew (c : LinearMap.ker T) (p q : Fin 5) : M c p q + M c q p = 0 := by
    by_cases hpq : p = q
    · subst hpq; simp [M]
    · rcases lt_or_gt_of_ne hpq with hlt | hgt
      · simp only [M, hpq, Ne.symm hpq, ↓reduceDIte]; exact hskew c hlt
      · simp only [M, hpq, Ne.symm hpq, ↓reduceDIte]; rw [add_comm]; exact hskew c hgt
  have hM_row_sum (c : LinearMap.ker T) (p : Fin 5) : ∑ q : Fin 5, M c p q = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hdiag : M c p p = 0 := by simp [M]
    rw [hdiag, zero_add, ← hv_sum c p]
    symm
    refine Finset.sum_bij (fun m _ ↦ p.succAbove m) (fun m _ ↦ Finset.mem_erase.mpr
      ⟨Fin.succAbove_ne p m, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun q hq ↦ ?_) (fun m _ ↦ ?_)
    · exact ⟨dIdx p q, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hq).1⟩
    · simp [M, (Fin.succAbove_ne p m).symm, dIdx_succAbove]
  have hM_zero_of_notMem (c : LinearMap.ker T) {p : Fin 5} (hp : p ∉ J) (q : Fin 5) :
      M c p q = 0 := by
    simp only [M]
    split_ifs with h
    · rfl
    · simp [vOf, hp]
  have hM_zero_of_notMem_right (c : LinearMap.ker T) (p : Fin 5) {q : Fin 5} (hq : q ∉ J) :
      M c p q = 0 := by
    have h1 := hM_skew c p q
    rw [hM_zero_of_notMem c hq p, add_zero] at h1
    exact h1
  have hM_inj (c : LinearMap.ker T) (h0 : ∀ p q : Fin 5, p < q → M c p q = 0) : c = 0 := by
    have hall : ∀ p q : Fin 5, M c p q = 0 := fun p q ↦ by
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact h0 p q hlt
      · simp [M]
      · have h1 := hM_skew c q p; rw [h0 q p hgt, zero_add] at h1; exact h1
    apply Subtype.ext
    funext j
    have hv0 : vOf c j.1 = 0 := by
      ext m
      have := hall j.1 (j.1.succAbove m)
      simpa [M, (Fin.succAbove_ne j.1 m).symm, dIdx_succAbove] using this
    simp only [vOf, j.2, ↓reduceDIte] at hv0
    have hz := Fintype.linearIndependent_iff.mp hab ![c.1 j 0, c.1 j 1] (by
      simpa [Fin.sum_univ_two] using hv0)
    ext i; fin_cases i
    · exact hz 0
    · exact hz 1
  have hM_add (c₁ c₂ : LinearMap.ker T) (p q : Fin 5) : M (c₁ + c₂) p q = M c₁ p q + M c₂ p q := by
    simp only [M]
    split_ifs with h
    · simp
    · simp only [vOf]
      split_ifs with hp
      · simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp
  have hM_smul (r : K) (c : LinearMap.ker T) (p q : Fin 5) : M (r • c) p q = r * M c p q := by
    simp only [M]
    split_ifs with h
    · simp
    · simp only [vOf]
      split_ifs with hp
      · change (r * c.1 ⟨p, hp⟩ 0) * a (dIdx p q) + (r * c.1 ⟨p, hp⟩ 1) * b (dIdx p q) =
          r * (c.1 ⟨p, hp⟩ 0 * a (dIdx p q) + c.1 ⟨p, hp⟩ 1 * b (dIdx p q))
        ring
      · simp
  have hcard_le : J.card ≤ 5 := (Finset.card_le_univ J).trans (by decide)
  have hcard_ge : 1 ≤ J.card := Finset.one_le_card.mpr hJ
  have hcases : J.card = 1 ∨ J.card = 2 ∨ J.card = 3 ∨ J.card = 4 ∨ J.card = 5 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h5
  · obtain ⟨j₀, hJeq⟩ := Finset.card_eq_one.mp h1
    have hbot : LinearMap.ker T = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h0 : (⟨x, hx⟩ : LinearMap.ker T) = 0 := hM_inj ⟨x, hx⟩ fun p q hpq ↦ by
        by_cases hp : p = j₀
        · subst hp
          exact hM_zero_of_notMem_right ⟨x, hx⟩ p (by rw [hJeq]; simp [ne_of_gt hpq])
        · exact hM_zero_of_notMem ⟨x, hx⟩ (by rw [hJeq]; simp [hp]) q
      exact congrArg Subtype.val h0
    rw [hbot, finrank_bot]; omega
  · obtain ⟨p₀, q₀, hpq0, hJeq⟩ := Finset.card_eq_two.mp h2
    let φ : LinearMap.ker T →ₗ[K] K :=
      { toFun := fun c ↦ M c p₀ q₀
        map_add' := fun c₁ c₂ ↦ hM_add c₁ c₂ p₀ q₀
        map_smul' := fun r c ↦ hM_smul r c p₀ q₀ }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      change M c p₀ q₀ = 0 at hc
      refine hM_inj c fun p q hpq ↦ ?_
      by_cases hp : p ∈ J
      · by_cases hq : q ∈ J
        · rw [hJeq, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact absurd hpq (lt_irrefl _)
          · exact hc
          · have hsk := hM_skew c p q; linear_combination hsk - hc
          · exact absurd hpq (lt_irrefl _)
        · exact hM_zero_of_notMem_right c p hq
      · exact hM_zero_of_notMem c hp q
    calc Module.finrank K (LinearMap.ker T)
        ≤ Module.finrank K K := LinearMap.finrank_le_finrank_of_injective hφ_inj
      _ = 1 := Module.finrank_self K
      _ ≤ J.card - 1 := by omega
  · obtain ⟨p₀, p₁, p₂, h01, h02, h12, hJeq⟩ := Finset.card_eq_three.mp h3
    let φ : LinearMap.ker T →ₗ[K] K :=
      { toFun := fun c ↦ M c p₀ p₁
        map_add' := fun c₁ c₂ ↦ hM_add c₁ c₂ p₀ p₁
        map_smul' := fun r c ↦ hM_smul r c p₀ p₁ }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      change M c p₀ p₁ = 0 at hc
      have hsum_on (x : Fin 5) : M c x p₀ + M c x p₁ + M c x p₂ = 0 := by
        have hs := hM_row_sum c x
        rw [← hs]
        symm
        have hsub : J ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [hJeq, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring
        · intro q _ hq; exact hM_zero_of_notMem_right c x hq
      have h00 : M c p₀ p₀ = 0 := by simp [M]
      have h11 : M c p₁ p₁ = 0 := by simp [M]
      have h02' : M c p₀ p₂ = 0 := by
        have := hsum_on p₀; linear_combination this - h00 - hc
      have h10 : M c p₁ p₀ = 0 := by
        have := hM_skew c p₀ p₁; linear_combination this - hc
      have h12' : M c p₁ p₂ = 0 := by
        have := hsum_on p₁; linear_combination this - h10 - h11
      have h20 : M c p₂ p₀ = 0 := by
        have := hM_skew c p₀ p₂; linear_combination this - h02'
      have h21 : M c p₂ p₁ = 0 := by
        have := hM_skew c p₁ p₂; linear_combination this - h12'
      refine hM_inj c fun p q hpq ↦ ?_
      by_cases hp : p ∈ J
      · by_cases hq : q ∈ J
        · rw [hJeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first | exact absurd hpq (lt_irrefl _) | assumption
        · exact hM_zero_of_notMem_right c p hq
      · exact hM_zero_of_notMem c hp q
    calc Module.finrank K (LinearMap.ker T)
        ≤ Module.finrank K K := LinearMap.finrank_le_finrank_of_injective hφ_inj
      _ = 1 := Module.finrank_self K
      _ ≤ J.card - 1 := by omega
  · have hcomp_card : Jᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, h4]
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcomp_card
    have hJr : J = Finset.univ.erase r := by
      ext x
      have hx : x ∈ Jᶜ ↔ x = r := by rw [hr_eq, Finset.mem_singleton]
      simpa using hx.not
    let q : Fin 4 → Fin 5 := fun m ↦ r.succAbove m
    let φ : LinearMap.ker T →ₗ[K] (Fin 3 → K) :=
      { toFun := fun c ↦ ![M c (q 0) (q 1), M c (q 0) (q 2), M c (q 1) (q 2)]
        map_add' := fun c₁ c₂ ↦ by ext i; fin_cases i <;> simp [hM_add]
        map_smul' := fun s c ↦ by ext i; fin_cases i <;> simp [hM_smul] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have h01 : M c (q 0) (q 1) = 0 := congrFun hc 0
      have h02 : M c (q 0) (q 2) = 0 := congrFun hc 1
      have h12 : M c (q 1) (q 2) = 0 := congrFun hc 2
      have h10 : M c (q 1) (q 0) = 0 := by have := hM_skew c (q 0) (q 1); linear_combination this - h01
      have h20 : M c (q 2) (q 0) = 0 := by have := hM_skew c (q 0) (q 2); linear_combination this - h02
      have h21 : M c (q 2) (q 1) = 0 := by have := hM_skew c (q 1) (q 2); linear_combination this - h12
      have hrnot : r ∉ J := by rw [hJr]; simp
      have hsum_q (m : Fin 4) : M c (q m) (q 0) + M c (q m) (q 1) + M c (q m) (q 2) + M c (q m) (q 3) = 0 := by
        have hs := hM_row_sum c (q m)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hM_zero_of_notMem_right c _ hrnot, zero_add] at hs
        have hbij : ∑ k : Fin 4, M c (q m) (q k) = ∑ x ∈ Finset.univ.erase r, M c (q m) x :=
          Finset.sum_bij (fun k _ ↦ q k)
            (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r k, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
            (fun x hx ↦ ⟨dIdx r x, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hx).1⟩)
            (fun _ _ ↦ rfl)
        rw [Fin.sum_univ_four] at hbij
        exact hbij.trans hs
      have h00 : M c (q 0) (q 0) = 0 := by simp [M]
      have h11 : M c (q 1) (q 1) = 0 := by simp [M]
      have h22 : M c (q 2) (q 2) = 0 := by simp [M]
      have h03 : M c (q 0) (q 3) = 0 := by have := hsum_q 0; linear_combination this - h00 - h01 - h02
      have h13 : M c (q 1) (q 3) = 0 := by have := hsum_q 1; linear_combination this - h10 - h11 - h12
      have h23 : M c (q 2) (q 3) = 0 := by have := hsum_q 2; linear_combination this - h20 - h21 - h22
      have h30 : M c (q 3) (q 0) = 0 := by have := hM_skew c (q 0) (q 3); linear_combination this - h03
      have h31 : M c (q 3) (q 1) = 0 := by have := hM_skew c (q 1) (q 3); linear_combination this - h13
      have h32 : M c (q 3) (q 2) = 0 := by have := hM_skew c (q 2) (q 3); linear_combination this - h23
      have h33 : M c (q 3) (q 3) = 0 := by simp [M]
      refine hM_inj c fun p₁ p₂ hp12 ↦ ?_
      by_cases hp1 : p₁ = r
      · subst hp1; exact hM_zero_of_notMem c hrnot p₂
      · by_cases hp2 : p₂ = r
        · subst hp2; exact hM_zero_of_notMem_right c p₁ hrnot
        · rw [← succAbove_dIdx hp1, ← succAbove_dIdx hp2]
          change M c (q (dIdx r p₁)) (q (dIdx r p₂)) = 0
          generalize dIdx r p₁ = m₁; generalize dIdx r p₂ = m₂
          match m₁, m₂ with
          | ⟨0, _⟩, ⟨0, _⟩ => exact h00 | ⟨0, _⟩, ⟨1, _⟩ => exact h01 | ⟨0, _⟩, ⟨2, _⟩ => exact h02 | ⟨0, _⟩, ⟨3, _⟩ => exact h03
          | ⟨1, _⟩, ⟨0, _⟩ => exact h10 | ⟨1, _⟩, ⟨1, _⟩ => exact h11 | ⟨1, _⟩, ⟨2, _⟩ => exact h12 | ⟨1, _⟩, ⟨3, _⟩ => exact h13
          | ⟨2, _⟩, ⟨0, _⟩ => exact h20 | ⟨2, _⟩, ⟨1, _⟩ => exact h21 | ⟨2, _⟩, ⟨2, _⟩ => exact h22 | ⟨2, _⟩, ⟨3, _⟩ => exact h23
          | ⟨3, _⟩, ⟨0, _⟩ => exact h30 | ⟨3, _⟩, ⟨1, _⟩ => exact h31 | ⟨3, _⟩, ⟨2, _⟩ => exact h32 | ⟨3, _⟩, ⟨3, _⟩ => exact h33
    calc Module.finrank K (LinearMap.ker T)
        ≤ Module.finrank K (Fin 3 → K) := LinearMap.finrank_le_finrank_of_injective hφ_inj
      _ = 3 := Module.finrank_fin_fun K
      _ = J.card - 1 := by omega
  · have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using h5)
    obtain ⟨n, hn0, hn_ne, hna, hnb⟩ := exists_normal_zero_first ha_sum hb_sum hab
    have hnorm (c : LinearMap.ker T) (j : Fin 5) : ∑ m : Fin 4, n m * vOf c j m = 0 := by
      have hj : j ∈ J := hJu ▸ Finset.mem_univ j
      simp only [vOf, hj, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      have h1 : (∑ m : Fin 4, n m * (c.1 ⟨j, hj⟩ 0 * a m)) = c.1 ⟨j, hj⟩ 0 * ∑ m : Fin 4, n m * a m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m : Fin 4, n m * (c.1 ⟨j, hj⟩ 1 * b m)) = c.1 ⟨j, hj⟩ 1 * ∑ m : Fin 4, n m * b m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h1, h2, hna, hnb, mul_zero, mul_zero, add_zero]
    have heq1 (c : LinearMap.ker T) :
        n 1 * M c 1 2 + n 2 * M c 1 3 + n 3 * M c 1 4 = 0 := by
      have h := hnorm c 1
      rw [Fin.sum_univ_four, hn0, zero_mul, zero_add] at h
      have hv (m : Fin 4) : vOf c 1 m = M c 1 ((1 : Fin 5).succAbove m) := by
        simp [M, (Fin.succAbove_ne 1 m).symm, dIdx_succAbove]
      rw [hv 1, hv 2, hv 3] at h
      exact h
    have heq2 (c : LinearMap.ker T) :
        -(n 1 * M c 1 2) + n 2 * M c 2 3 + n 3 * M c 2 4 = 0 := by
      have h := hnorm c 2
      rw [Fin.sum_univ_four, hn0, zero_mul, zero_add] at h
      have hv (m : Fin 4) : vOf c 2 m = M c 2 ((2 : Fin 5).succAbove m) := by
        simp [M, (Fin.succAbove_ne 2 m).symm, dIdx_succAbove]
      rw [hv 1, hv 2, hv 3] at h
      have hsk := hM_skew c 1 2
      change n 1 * M c 2 1 + n 2 * M c 2 3 + n 3 * M c 2 4 = 0 at h
      linear_combination h - n 1 * hsk
    have heq3 (c : LinearMap.ker T) :
        -(n 1 * M c 1 3) - n 2 * M c 2 3 + n 3 * M c 3 4 = 0 := by
      have h := hnorm c 3
      rw [Fin.sum_univ_four, hn0, zero_mul, zero_add] at h
      have hv (m : Fin 4) : vOf c 3 m = M c 3 ((3 : Fin 5).succAbove m) := by
        simp [M, (Fin.succAbove_ne 3 m).symm, dIdx_succAbove]
      rw [hv 1, hv 2, hv 3] at h
      have hsk1 := hM_skew c 1 3
      have hsk2 := hM_skew c 2 3
      change n 1 * M c 3 1 + n 2 * M c 3 2 + n 3 * M c 3 4 = 0 at h
      linear_combination h - n 1 * hsk1 - n 2 * hsk2
    have heq4 (c : LinearMap.ker T) :
        -(n 1 * M c 1 4) - n 2 * M c 2 4 - n 3 * M c 3 4 = 0 := by
      have h := hnorm c 4
      rw [Fin.sum_univ_four, hn0, zero_mul, zero_add] at h
      have hv (m : Fin 4) : vOf c 4 m = M c 4 ((4 : Fin 5).succAbove m) := by
        simp [M, (Fin.succAbove_ne 4 m).symm, dIdx_succAbove]
      rw [hv 1, hv 2, hv 3] at h
      have hsk1 := hM_skew c 1 4
      have hsk2 := hM_skew c 2 4
      have hsk3 := hM_skew c 3 4
      change n 1 * M c 4 1 + n 2 * M c 4 2 + n 3 * M c 4 3 = 0 at h
      linear_combination h - n 1 * hsk1 - n 2 * hsk2 - n 3 * hsk3
    have hzero_of_K4 (c : LinearMap.ker T)
        (h12 : M c 1 2 = 0) (h13 : M c 1 3 = 0) (h14 : M c 1 4 = 0)
        (h23 : M c 2 3 = 0) (h24 : M c 2 4 = 0) (h34 : M c 3 4 = 0) : c = 0 := by
      have h21 : M c 2 1 = 0 := by have := hM_skew c 1 2; linear_combination this - h12
      have h31 : M c 3 1 = 0 := by have := hM_skew c 1 3; linear_combination this - h13
      have h41 : M c 4 1 = 0 := by have := hM_skew c 1 4; linear_combination this - h14
      have h32 : M c 3 2 = 0 := by have := hM_skew c 2 3; linear_combination this - h23
      have h42 : M c 4 2 = 0 := by have := hM_skew c 2 4; linear_combination this - h24
      have h43 : M c 4 3 = 0 := by have := hM_skew c 3 4; linear_combination this - h34
      have h01 : M c 0 1 = 0 := by
        have hs := hM_row_sum c 1; rw [Fin.sum_univ_five] at hs
        have hsk := hM_skew c 0 1
        have h11 : M c 1 1 = 0 := by simp [M]
        linear_combination hsk - hs + h11 + h12 + h13 + h14
      have h02 : M c 0 2 = 0 := by
        have hs := hM_row_sum c 2; rw [Fin.sum_univ_five] at hs
        have hsk := hM_skew c 0 2
        have h22 : M c 2 2 = 0 := by simp [M]
        linear_combination hsk - hs + h21 + h22 + h23 + h24
      have h03 : M c 0 3 = 0 := by
        have hs := hM_row_sum c 3; rw [Fin.sum_univ_five] at hs
        have hsk := hM_skew c 0 3
        have h33 : M c 3 3 = 0 := by simp [M]
        linear_combination hsk - hs + h31 + h32 + h33 + h34
      have h04 : M c 0 4 = 0 := by
        have hs := hM_row_sum c 4; rw [Fin.sum_univ_five] at hs
        have hsk := hM_skew c 0 4
        have h44 : M c 4 4 = 0 := by simp [M]
        linear_combination hsk - hs + h41 + h42 + h43 + h44
      refine hM_inj c fun p q hpq ↦ ?_
      fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | assumption
    rcases hn_ne with hn1 | hn2 | hn3
    · let φ : LinearMap.ker T →ₗ[K] (Fin 3 → K) :=
        { toFun := fun c ↦ ![M c 2 3, M c 2 4, M c 3 4]
          map_add' := fun c₁ c₂ ↦ by ext i; fin_cases i <;> simp [hM_add]
          map_smul' := fun s c ↦ by ext i; fin_cases i <;> simp [hM_smul] }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have h23 : M c 2 3 = 0 := congrFun hc 0
        have h24 : M c 2 4 = 0 := congrFun hc 1
        have h34 : M c 3 4 = 0 := congrFun hc 2
        have h12 : M c 1 2 = 0 := (mul_eq_zero.mp (by linear_combination -(heq2 c) + n 2 * h23 + n 3 * h24)).resolve_left hn1
        have h13 : M c 1 3 = 0 := (mul_eq_zero.mp (by linear_combination -(heq3 c) - n 2 * h23 + n 3 * h34)).resolve_left hn1
        have h14 : M c 1 4 = 0 := (mul_eq_zero.mp (by linear_combination -(heq4 c) - n 2 * h24 - n 3 * h34)).resolve_left hn1
        exact hzero_of_K4 c h12 h13 h14 h23 h24 h34
      calc Module.finrank K (LinearMap.ker T)
          ≤ Module.finrank K (Fin 3 → K) := LinearMap.finrank_le_finrank_of_injective hφ_inj
        _ = 3 := Module.finrank_fin_fun K
        _ ≤ J.card - 1 := by omega
    · let φ : LinearMap.ker T →ₗ[K] (Fin 3 → K) :=
        { toFun := fun c ↦ ![M c 1 2, M c 1 4, M c 3 4]
          map_add' := fun c₁ c₂ ↦ by ext i; fin_cases i <;> simp [hM_add]
          map_smul' := fun s c ↦ by ext i; fin_cases i <;> simp [hM_smul] }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have h12 : M c 1 2 = 0 := congrFun hc 0
        have h14 : M c 1 4 = 0 := congrFun hc 1
        have h34 : M c 3 4 = 0 := congrFun hc 2
        have h13 : M c 1 3 = 0 := (mul_eq_zero.mp (by linear_combination heq1 c - n 1 * h12 - n 3 * h14)).resolve_left hn2
        have h24 : M c 2 4 = 0 := (mul_eq_zero.mp (by linear_combination -(heq4 c) - n 1 * h14 - n 3 * h34)).resolve_left hn2
        have h23 : M c 2 3 = 0 := (mul_eq_zero.mp (by linear_combination heq2 c + n 1 * h12 - n 3 * h24)).resolve_left hn2
        exact hzero_of_K4 c h12 h13 h14 h23 h24 h34
      calc Module.finrank K (LinearMap.ker T)
          ≤ Module.finrank K (Fin 3 → K) := LinearMap.finrank_le_finrank_of_injective hφ_inj
        _ = 3 := Module.finrank_fin_fun K
        _ ≤ J.card - 1 := by omega
    · let φ : LinearMap.ker T →ₗ[K] (Fin 3 → K) :=
        { toFun := fun c ↦ ![M c 1 2, M c 1 3, M c 2 3]
          map_add' := fun c₁ c₂ ↦ by ext i; fin_cases i <;> simp [hM_add]
          map_smul' := fun s c ↦ by ext i; fin_cases i <;> simp [hM_smul] }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have h12 : M c 1 2 = 0 := congrFun hc 0
        have h13 : M c 1 3 = 0 := congrFun hc 1
        have h23 : M c 2 3 = 0 := congrFun hc 2
        have h14 : M c 1 4 = 0 := (mul_eq_zero.mp (by linear_combination heq1 c - n 1 * h12 - n 2 * h13)).resolve_left hn3
        have h24 : M c 2 4 = 0 := (mul_eq_zero.mp (by linear_combination heq2 c + n 1 * h12 - n 2 * h23)).resolve_left hn3
        have h34 : M c 3 4 = 0 := (mul_eq_zero.mp (by linear_combination heq3 c + n 1 * h13 + n 2 * h23)).resolve_left hn3
        exact hzero_of_K4 c h12 h13 h14 h23 h24 h34
      calc Module.finrank K (LinearMap.ker T)
          ≤ Module.finrank K (Fin 3 → K) := LinearMap.finrank_le_finrank_of_injective hφ_inj
        _ = 3 := Module.finrank_fin_fun K
        _ ≤ J.card - 1 := by omega

/-- **Order-1 Algebraic Independence Theorem**: over any characteristic-zero field `K`, for ANY
two linearly independent zero-sum vectors `a, b : Fin 4 → K`, the five linear ratios
`z_j = -(∑ m, b m * u_{edge5Of j m}) / (∑ m, a m * u_{edge5Of j m})` are algebraically
independent over `K` in `FractionRing (MvPolynomial Edge5 K)`! -/
theorem algIndep_w3_order1 [CharZero K] {a b : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0) (hb_sum : ∑ m : Fin 4, b m = 0)
    (hab : LinearIndependent K ![a, b]) :
    Function.Injective
      (aeval (fun j : Fin 5 ↦
        -(algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (∑ m : Fin 4, C (b m) * X (edge5Of j m))) /
          algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (∑ m : Fin 4, C (a m) * X (edge5Of j m))) :
        MvPolynomial (Fin 5) K →ₐ[K] FractionRing (MvPolynomial Edge5 K)) := by
  have hjac := exists_jacobian_indep_of_li_rank (E := K) (σ := Edge5) (n := 5) (by decide)
    (faceVec a) (faceVec b) (li_rank_w3_order1 ha_sum hb_sum hab)
  have ha_ne : ∀ j : Fin 5, (∑ e : Edge5, C (faceVec a j e) * X e : MvPolynomial Edge5 K) ≠ 0 := by
    intro j h0
    have ha0 : a = 0 := by
      ext m
      have hc := congrArg (fun p : MvPolynomial Edge5 K ↦ p.coeff (Finsupp.single (edge5Of j m) 1)) h0
      rw [linearPoly_faceVec, coeff_sum] at hc
      rw [Finset.sum_eq_single m] at hc
      · simpa using hc
      · intro m' _ hm'
        have hne : edge5Of j m' ≠ edge5Of j m := fun h ↦ hm' (edge5Of_injective_right j h)
        rw [coeff_C_mul, coeff_X]
        simp [Finsupp.single_eq_single_iff, hne]
      · intro h; exact absurd (Finset.mem_univ m) h
    have hdep := Fintype.linearIndependent_iff.mp hab ![1, 0] (by simp [Fin.sum_univ_two, ha0]) 0
    exact one_ne_zero hdep
  have hind := algIndep_neg_div_of_jacobian (faceVec a) (faceVec b) ha_ne hjac
  convert hind using 3 with j
  simp only [linearPoly_faceVec]

end Order1AlgIndep

/-! ## Order-2 Algebraic Independence via Explicit Integer Witness & Möbius Transport -/

section Order2AlgIndep

variable {K : Type*} [Field K]

/-- Pullback of `b1Poly` and `b2Poly` to lower face `j : Fin 5` in `MvPolynomial Edge5 K`. -/
noncomputable def b1Face (j : Fin 5) : MvPolynomial Edge5 K :=
  (X (edge5Of j 0) - X (edge5Of j 1)) * (X (edge5Of j 2) - X (edge5Of j 3))

noncomputable def b2Face (j : Fin 5) : MvPolynomial Edge5 K :=
  (X (edge5Of j 0) - X (edge5Of j 2)) * (X (edge5Of j 1) - X (edge5Of j 3))

theorem eval_b1Face (j : Fin 5) (u : Edge5 → K) :
    MvPolynomial.eval u (b1Face j) = MvPolynomial.eval (fun m ↦ u (edge5Of j m)) b1Poly := by
  simp [b1Face, b1Poly]

theorem eval_b2Face (j : Fin 5) (u : Edge5 → K) :
    MvPolynomial.eval u (b2Face j) = MvPolynomial.eval (fun m ↦ u (edge5Of j m)) b2Poly := by
  simp [b2Face, b2Poly]

/-- Explicit integer witness `u₀ : Edge5 → ℤ` for full-rank Jacobian of `-b1Face / b2Face`:
`(0,1)↦0, (0,2)↦2, (0,3)↦2, (0,4)↦1, (1,2)↦3, (1,3)↦4, (1,4)↦0, (2,3)↦1, (2,4)↦4, (3,4)↦3`. -/
def w3WitnessInt (e : Edge5) : ℤ :=
  match e.1.1.val, e.1.2.val with
  | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 1
  | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 0
  | 2, 3 => 1 | 2, 4 => 4
  | _, _ => 3

/-- The 5 columns `ι : Fin 5 → Edge5`: `(0,1), (0,2), (0,3), (0,4), (1,2)`. -/
def w3WitnessCols : Fin 5 → Edge5
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(0, 4), by decide⟩
  | 4 => ⟨(1, 2), by decide⟩

/-- Explicit integer value of the cleared Jacobian entry `b2 * ∂_e b1 - b1 * ∂_e b2` at `w3WitnessInt`. -/
private def w3JacEntryInt (i j : Fin 5) : ℤ :=
  let u := w3WitnessInt
  let u0 := u (edge5Of i 0); let u1 := u (edge5Of i 1)
  let u2 := u (edge5Of i 2); let u3 := u (edge5Of i 3)
  let b1v := (u0 - u1) * (u2 - u3)
  let b2v := (u0 - u2) * (u1 - u3)
  let e := w3WitnessCols j
  let db1 : ℤ :=
    (if e = edge5Of i 0 then u2 - u3 else 0) +
    (if e = edge5Of i 1 then -(u2 - u3) else 0) +
    (if e = edge5Of i 2 then u0 - u1 else 0) +
    (if e = edge5Of i 3 then -(u0 - u1) else 0)
  let db2 : ℤ :=
    (if e = edge5Of i 0 then u1 - u3 else 0) +
    (if e = edge5Of i 1 then u0 - u2 else 0) +
    (if e = edge5Of i 2 then -(u1 - u3) else 0) +
    (if e = edge5Of i 3 then -(u0 - u2) else 0)
  b2v * db1 - b1v * db2

private theorem w3JacDetInt_eq :
    (Matrix.of w3JacEntryInt).det = -10368 := by
  simp only [Matrix.det_succ_row_zero, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.sum_univ_five, Fin.sum_univ_four, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  decide

private theorem w3Witness_b2_ne_zero :
    ∀ j : Fin 5, (w3WitnessInt (edge5Of j 0) - w3WitnessInt (edge5Of j 2)) *
      (w3WitnessInt (edge5Of j 1) - w3WitnessInt (edge5Of j 3)) ≠ 0 := by
  decide

private theorem eval_pderiv_b1Face (i : Fin 5) (e : Edge5) (u : Edge5 → K) :
    MvPolynomial.eval u (pderiv e (b1Face i)) =
      (if e = edge5Of i 0 then u (edge5Of i 2) - u (edge5Of i 3) else 0) +
      (if e = edge5Of i 1 then -(u (edge5Of i 2) - u (edge5Of i 3)) else 0) +
      (if e = edge5Of i 2 then u (edge5Of i 0) - u (edge5Of i 1) else 0) +
      (if e = edge5Of i 3 then -(u (edge5Of i 0) - u (edge5Of i 1)) else 0) := by
  simp only [b1Face, Derivation.leibniz, map_sub, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
  have hpi (m : Fin 4) : MvPolynomial.eval u
      (Pi.single (M := fun _ ↦ MvPolynomial Edge5 K) e 1 (edge5Of i m)) =
      if e = edge5Of i m then 1 else 0 := by
    by_cases he : e = edge5Of i m
    · subst he; simp
    · simp [Ne.symm he, he]
  rw [hpi 0, hpi 1, hpi 2, hpi 3]
  split_ifs <;> ring

private theorem eval_pderiv_b2Face (i : Fin 5) (e : Edge5) (u : Edge5 → K) :
    MvPolynomial.eval u (pderiv e (b2Face i)) =
      (if e = edge5Of i 0 then u (edge5Of i 1) - u (edge5Of i 3) else 0) +
      (if e = edge5Of i 1 then u (edge5Of i 0) - u (edge5Of i 2) else 0) +
      (if e = edge5Of i 2 then -(u (edge5Of i 1) - u (edge5Of i 3)) else 0) +
      (if e = edge5Of i 3 then -(u (edge5Of i 0) - u (edge5Of i 2)) else 0) := by
  simp only [b2Face, Derivation.leibniz, map_sub, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
  have hpi (m : Fin 4) : MvPolynomial.eval u
      (Pi.single (M := fun _ ↦ MvPolynomial Edge5 K) e 1 (edge5Of i m)) =
      if e = edge5Of i m then 1 else 0 := by
    by_cases he : e = edge5Of i m
    · subst he; simp
    · simp [Ne.symm he, he]
  rw [hpi 0, hpi 1, hpi 2, hpi 3]
  split_ifs <;> ring

/-- Canonical order-2 cross-ratios `-b1Face j / b2Face j` are algebraically independent over any
characteristic-zero field `K`. -/
theorem algIndep_w3_crossRatio [CharZero K] :
    Function.Injective
      (aeval (fun j : Fin 5 ↦
        -(algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K)) (b1Face j)) /
          algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K)) (b2Face j)) :
        MvPolynomial (Fin 5) K →ₐ[K] FractionRing (MvPolynomial Edge5 K)) := by
  let v : Edge5 → K := fun e ↦ (w3WitnessInt e : K)
  have hb2_ne : ∀ j : Fin 5, (b2Face j : MvPolynomial Edge5 K) ≠ 0 := by
    intro j h0
    have hev := congrArg (MvPolynomial.eval v) h0
    rw [map_zero, eval_b2Face, eval_b2Poly] at hev
    have hcast : (((w3WitnessInt (edge5Of j 0) - w3WitnessInt (edge5Of j 2)) *
        (w3WitnessInt (edge5Of j 1) - w3WitnessInt (edge5Of j 3)) : ℤ) : K) = 0 := by
      simpa [v] using hev
    exact w3Witness_b2_ne_zero j (Int.cast_eq_zero.mp hcast)
  have hmat_eq : (Matrix.of fun i j : Fin 5 ↦
      MvPolynomial.eval v (b2Face i * pderiv (w3WitnessCols j) (b1Face i) -
        b1Face i * pderiv (w3WitnessCols j) (b2Face i))) =
      (Int.castRingHom K).mapMatrix (Matrix.of w3JacEntryInt) := by
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast,
      map_sub, map_mul, eval_b1Face, eval_b2Face, eval_b1Poly, eval_b2Poly,
      eval_pderiv_b1Face, eval_pderiv_b2Face, w3JacEntryInt, v]
    push_cast
    rfl
  have hdet_ne : (Matrix.of fun i j : Fin 5 ↦
      MvPolynomial.eval v (b2Face i * pderiv (w3WitnessCols j) (b1Face i) -
        b1Face i * pderiv (w3WitnessCols j) (b2Face i))).det ≠ 0 := by
    rw [hmat_eq, ← RingHom.map_det, w3JacDetInt_eq]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]
    norm_num
  exact algIndep_neg_div_poly_of_jacobian b2Face b1Face hb2_ne v w3WitnessCols hdet_ne

/-- **Order-2 Algebraic Independence Theorem**: over any characteristic-zero field `K`, for ANY
`p₁, p₂, q₁, q₂ : K` with `p₁ * q₂ - p₂ * q₁ ≠ 0`, the five quadratic ratios
`z_j = -(q₁ * b1Face j + q₂ * b2Face j) / (p₁ * b1Face j + p₂ * b2Face j)` are algebraically
independent over `K` in `FractionRing (MvPolynomial Edge5 K)`! -/
theorem algIndep_w3_order2 [CharZero K] {p₁ p₂ q₁ q₂ : K} (hdet : p₁ * q₂ - p₂ * q₁ ≠ 0) :
    Function.Injective
      (aeval (fun j : Fin 5 ↦
        -(algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (C q₁ * b1Face j + C q₂ * b2Face j)) /
          algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (C p₁ * b1Face j + C p₂ * b2Face j)) :
        MvPolynomial (Fin 5) K →ₐ[K] FractionRing (MvPolynomial Edge5 K)) := by
  classical
  let R := MvPolynomial Edge5 K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  let t : Fin 5 → F := fun j ↦ -(ι (b1Face j)) / ι (b2Face j)
  let z : Fin 5 → F := fun j ↦ -(ι (C q₁ * b1Face j + C q₂ * b2Face j)) /
      ι (C p₁ * b1Face j + C p₂ * b2Face j)
  have hb2_ne : ∀ j : Fin 5, ι (b2Face j) ≠ 0 := fun j h0 ↦ by
    have hb0 : (b2Face j : R) = 0 := IsFractionRing.injective R F (by rw [h0, map_zero])
    have hev := congrArg (MvPolynomial.eval (fun e ↦ (w3WitnessInt e : K))) hb0
    rw [map_zero, eval_b2Face, eval_b2Poly] at hev
    have hcast : (((w3WitnessInt (edge5Of j 0) - w3WitnessInt (edge5Of j 2)) *
        (w3WitnessInt (edge5Of j 1) - w3WitnessInt (edge5Of j 3)) : ℤ) : K) = 0 := by
      push_cast; exact hev
    exact w3Witness_b2_ne_zero j (Int.cast_eq_zero.mp hcast)
  have hden_ne : ∀ j : Fin 5, ι (C p₁ * b1Face j + C p₂ * b2Face j) ≠ 0 := by
    intro j h0
    have hlin : (C p₁ * b1Face j + C p₂ * b2Face j : R) = 0 :=
      IsFractionRing.injective R F (by rw [h0, map_zero])
    have hp1 : p₁ = 0 := by
      let u : Edge5 → K := fun e ↦ if e = edge5Of j 1 ∨ e = edge5Of j 3 then 1 else 0
      have hev := congrArg (MvPolynomial.eval u) hlin
      rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
        eval_b1Poly, eval_b2Poly] at hev
      have h01 : edge5Of j 0 ≠ edge5Of j 1 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h21 : edge5Of j 2 ≠ edge5Of j 1 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h23 : edge5Of j 2 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      simp only [u, h01, h03, h21, h23, or_self, ↓reduceIte, true_or, or_true] at hev
      linear_combination hev
    have hp2 : p₂ = 0 := by
      let u : Edge5 → K := fun e ↦ if e = edge5Of j 2 ∨ e = edge5Of j 3 then 1 else 0
      have hev := congrArg (MvPolynomial.eval u) hlin
      rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
        eval_b1Poly, eval_b2Poly] at hev
      have h02 : edge5Of j 0 ≠ edge5Of j 2 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h12 : edge5Of j 1 ≠ edge5Of j 2 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h13 : edge5Of j 1 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      simp only [u, h02, h03, h12, h13, or_self, ↓reduceIte, true_or, or_true] at hev
      linear_combination hev
    exact hdet (by rw [hp1, hp2]; ring)
  have hnum_eq (j : Fin 5) : algebraMap K F q₁ * t j - algebraMap K F q₂ =
      -(ι (C q₁ * b1Face j + C q₂ * b2Face j)) / ι (b2Face j) := by
    have hb2 := hb2_ne j
    rw [eq_div_iff hb2]
    have hmul : t j * ι (b2Face j) = -ι (b1Face j) := div_mul_cancel₀ _ hb2
    simp only [map_add, map_mul]
    change (algebraMap K F q₁ * t j - algebraMap K F q₂) * ι (b2Face j) =
      -(algebraMap K F q₁ * ι (b1Face j) + algebraMap K F q₂ * ι (b2Face j))
    linear_combination algebraMap K F q₁ * hmul
  have hden_eq (j : Fin 5) : -algebraMap K F p₁ * t j + algebraMap K F p₂ =
      ι (C p₁ * b1Face j + C p₂ * b2Face j) / ι (b2Face j) := by
    have hb2 := hb2_ne j
    rw [eq_div_iff hb2]
    have hmul : t j * ι (b2Face j) = -ι (b1Face j) := div_mul_cancel₀ _ hb2
    simp only [map_add, map_mul]
    change (-algebraMap K F p₁ * t j + algebraMap K F p₂) * ι (b2Face j) =
      algebraMap K F p₁ * ι (b1Face j) + algebraMap K F p₂ * ι (b2Face j)
    linear_combination -(algebraMap K F p₁) * hmul
  have hz_mob (j : Fin 5) :
      z j = (algebraMap K F q₁ * t j - algebraMap K F q₂) /
        (-algebraMap K F p₁ * t j + algebraMap K F p₂) := by
    rw [hnum_eq j, hden_eq j, div_div_div_cancel_right₀ (hb2_ne j)]
  rw [injective_iff_map_eq_zero]
  intro G hGz
  set D := G.totalDegree
  let Lnum (j : Fin 5) : MvPolynomial (Fin 5) K := C q₁ * X j - C q₂
  let Lden (j : Fin 5) : MvPolynomial (Fin 5) K := C (-p₁) * X j + C p₂
  let G_pull : MvPolynomial (Fin 5) K :=
    ∑ m ∈ G.support, C (G.coeff m) * ∏ j : Fin 5, (Lnum j ^ m j * Lden j ^ (D - m j))
  have hmj_le (m : Fin 5 →₀ ℕ) (hm : m ∈ G.support) (j : Fin 5) : m j ≤ D := by
    by_cases h0 : m j = 0
    · omega
    · exact (Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)).trans (le_totalDegree hm)
  have hGpull_t : aeval t G_pull = (∏ j : Fin 5, aeval t (Lden j) ^ D) * aeval z G := by
    simp only [G_pull, map_sum, map_mul, aeval_C, map_prod, map_pow]
    conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hprod_split : (∏ j : Fin 5, aeval t (Lden j) ^ D) * (∏ j : Fin 5, z j ^ m j) =
        ∏ j : Fin 5, (aeval t (Lnum j) ^ m j * aeval t (Lden j) ^ (D - m j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hmj := hmj_le m hm j
      have hLden_val : aeval t (Lden j) = -algebraMap K F p₁ * t j + algebraMap K F p₂ := by
        simp only [Lden, map_add, map_mul, aeval_C, map_neg, aeval_X]
      have hLnum_val : aeval t (Lnum j) = algebraMap K F q₁ * t j - algebraMap K F q₂ := by
        simp only [Lnum, map_sub, map_mul, aeval_C, aeval_X]
      have hLden_ne : aeval t (Lden j) ≠ 0 := by
        rw [hLden_val, hden_eq j]
        exact div_ne_zero (hden_ne j) (hb2_ne j)
      have hz_eq : z j = aeval t (Lnum j) / aeval t (Lden j) := by
        rw [hLnum_val, hLden_val]; exact hz_mob j
      rw [hz_eq, div_pow]
      have hpow_split : aeval t (Lden j) ^ D = aeval t (Lden j) ^ m j * aeval t (Lden j) ^ (D - m j) := by
        rw [← pow_add, Nat.add_sub_cancel' hmj]
      rw [hpow_split]
      have hpow_ne : aeval t (Lden j) ^ m j ≠ 0 := pow_ne_zero _ hLden_ne
      have hcancel : aeval t (Lden j) ^ m j * (aeval t (Lnum j) ^ m j / aeval t (Lden j) ^ m j) =
          aeval t (Lnum j) ^ m j := mul_div_cancel₀ _ hpow_ne
      linear_combination aeval t (Lden j) ^ (D - m j) * hcancel
    calc algebraMap K F (G.coeff m) * ∏ j : Fin 5, (aeval t (Lnum j) ^ m j * aeval t (Lden j) ^ (D - m j))
        = algebraMap K F (G.coeff m) * ((∏ j : Fin 5, aeval t (Lden j) ^ D) * ∏ j : Fin 5, z j ^ m j) := by
          rw [hprod_split]
      _ = (∏ j : Fin 5, aeval t (Lden j) ^ D) * (algebraMap K F (G.coeff m) * ∏ j : Fin 5, z j ^ m j) := by
          ring
  have hGpull_zero : G_pull = 0 := by
    apply (injective_iff_map_eq_zero _).mp algIndep_w3_crossRatio
    rw [hGpull_t, hGz, mul_zero]
  let g_guard : MvPolynomial (Fin 5) K := ∏ j : Fin 5, (C p₁ * X j + C q₁)
  have hg_ne : g_guard ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
    have hne0 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single j 1 := by
      intro h; simpa using congrArg (fun f : Fin 5 →₀ ℕ ↦ f j) h
    have hp1 : p₁ = 0 := by
      have hc := congrArg (fun p : MvPolynomial (Fin 5) K ↦ p.coeff (Finsupp.single j 1)) h0
      simpa [hne0] using hc
    have hq1 : q₁ = 0 := by
      have hc := congrArg (fun p : MvPolynomial (Fin 5) K ↦ p.coeff 0) h0
      simpa [hne0] using hc
    exact hdet (by rw [hp1, hq1]; ring)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg_ne fun y hy ↦ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  have hyn (j : Fin 5) : p₁ * y j + q₁ ≠ 0 := by simpa using hy j (Finset.mem_univ j)
  let s : Fin 5 → K := fun j ↦ (p₂ * y j + q₂) / (p₁ * y j + q₁)
  have hLden_s (j : Fin 5) : MvPolynomial.eval s (Lden j) = (p₂ * q₁ - p₁ * q₂) / (p₁ * y j + q₁) := by
    simp only [Lden, map_add, map_mul, eval_C, eval_X, s]
    have h := hyn j
    rw [eq_div_iff h]
    have hmul : (p₂ * y j + q₂) / (p₁ * y j + q₁) * (p₁ * y j + q₁) = p₂ * y j + q₂ :=
      div_mul_cancel₀ _ h
    linear_combination (-p₁) * hmul
  have hLnum_s (j : Fin 5) : MvPolynomial.eval s (Lnum j) = y j * MvPolynomial.eval s (Lden j) := by
    rw [hLden_s]
    simp only [Lnum, map_sub, map_mul, eval_C, eval_X, s]
    have h := hyn j
    apply mul_right_cancel₀ h
    have hmul : (p₂ * y j + q₂) / (p₁ * y j + q₁) * (p₁ * y j + q₁) = p₂ * y j + q₂ :=
      div_mul_cancel₀ _ h
    have hmul2 : (p₂ * q₁ - p₁ * q₂) / (p₁ * y j + q₁) * (p₁ * y j + q₁) = p₂ * q₁ - p₁ * q₂ :=
      div_mul_cancel₀ _ h
    linear_combination q₁ * hmul - y j * hmul2
  have hLden_s_ne (j : Fin 5) : MvPolynomial.eval s (Lden j) ≠ 0 := by
    rw [hLden_s]
    exact div_ne_zero (by intro h; exact hdet (by linear_combination -h)) (hyn j)
  have hev := congrArg (MvPolynomial.eval s) hGpull_zero
  rw [map_zero] at hev
  have hfactor : MvPolynomial.eval s G_pull = (∏ j : Fin 5, MvPolynomial.eval s (Lden j) ^ D) * MvPolynomial.eval y G := by
    simp only [G_pull, map_sum, map_mul, eval_C, map_prod, map_pow]
    conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hprod_eq : (∏ j : Fin 5, MvPolynomial.eval s (Lden j) ^ D) * (∏ j : Fin 5, y j ^ m j) =
        ∏ j : Fin 5, (MvPolynomial.eval s (Lnum j) ^ m j * MvPolynomial.eval s (Lden j) ^ (D - m j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hmj := hmj_le m hm j
      have hpow_split : MvPolynomial.eval s (Lden j) ^ D =
          MvPolynomial.eval s (Lden j) ^ m j * MvPolynomial.eval s (Lden j) ^ (D - m j) := by
        rw [← pow_add, Nat.add_sub_cancel' hmj]
      rw [hLnum_s j, mul_pow, hpow_split]
      ring
    calc G.coeff m * ∏ j : Fin 5, (MvPolynomial.eval s (Lnum j) ^ m j * MvPolynomial.eval s (Lden j) ^ (D - m j))
        = G.coeff m * ((∏ j : Fin 5, MvPolynomial.eval s (Lden j) ^ D) * ∏ j : Fin 5, y j ^ m j) := by rw [hprod_eq]
      _ = (∏ j : Fin 5, MvPolynomial.eval s (Lden j) ^ D) * (G.coeff m * ∏ j : Fin 5, y j ^ m j) := by ring
  rw [hfactor] at hev
  exact (mul_eq_zero.mp hev).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero D (hLden_s_ne j))

end Order2AlgIndep

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
