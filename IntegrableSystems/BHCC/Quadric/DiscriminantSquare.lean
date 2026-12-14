module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet
public import IntegrableSystems.BHCC.Quadric.DiscriminantReducible
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# O1 Square Quadratic Discriminant Reduction (`Δ = c · L²`, `c ≠ 0`, `deg L = 1`)

Formalizes `docs/conjectures/o1-square-discriminant-reduction.md`:
- Section 2 (`α = 0`): if `L ∣ δ` then `DiscriminantReducible.exists_regularPropGradPair_of_alpha_zero_dvd`
  supplies `HasRegularPropGradPair P`; if `¬ L ∣ δ` then all three singleton exponent patterns
  (`a = 2, 1, 0`) lead to contradiction.
- Section 3–4 (`α ≠ 0`): rescale `α = 1` and `Δ = L²`; Type A is excluded, Type M+B gives
  an `s`-invariant ratio `r = L / D` and a proportional-gradient pair on the nonvanishing open,
  all-M is excluded at weight 3, and all-B yields a 2×2 Möbius matrix `M` whose eigenline gives
  a finite nonzero fixed point `ρ` and a regular proportional-gradient pair.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open MvPolynomial
open IntegrableSystems.Cube

section SquareDiscriminant

variable {K : Type*} [Field K]

/-! ### Shared helpers -/

private theorem isQuadric_C_mul' {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (c : K) :
    IsQuadric (C c * P) := by
  refine ⟨fun v ↦ ?_, (totalDegree_C_mul_le c P).trans hQ.2⟩
  exact (degreeOf_mul_le v (C c) P).trans (by rw [degreeOf_C, zero_add]; exact hQ.1 v)

private theorem assoc_of_dvd_irr {R : Type*} [CommRing R] {a b : R}
    (hb : Irreducible b) (hna : ¬ IsUnit a) (hdvd : a ∣ b) : Associated a b := by
  obtain ⟨u, hu⟩ := hdvd
  rcases hb.isUnit_or_isUnit hu with ha | hu_unit
  · exact False.elim (hna ha)
  · exact ⟨hu_unit.unit, hu.symm⟩

private theorem numN_C_mul' (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN P (C c * G) = C c * numN P G := by
  simp only [numN, eval₂_mul, eval₂_C, coeff_C_mul, map_mul]; ring

private theorem numN'_C_mul' (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN' P (C c * G) = C c * numN' P G := by
  simp only [numN', eval₂_mul, eval₂_C, coeff_C_mul, map_mul]; ring

private theorem totalDegree_add_C_mul_le {σ : Type*} {G H : MvPolynomial σ K}
    (hG : G.totalDegree ≤ 1) (hH : H.totalDegree ≤ 1) (c : K) :
    (G + C c * H).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le hG ((totalDegree_C_mul_le _ _).trans hH))

private theorem isQuadric_C_mul'' {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (c : K) :
    IsQuadric (C c * P) := by
  refine ⟨fun v ↦ ?_, (totalDegree_C_mul_le c P).trans hQ.2⟩
  exact (degreeOf_mul_le v (C c) P).trans (by rw [degreeOf_C, zero_add]; exact hQ.1 v)

/-- Classification of degree-2 divisors of `c * P^2 * Q^2` for non-associate degree-1 irreducibles `P, Q`. -/
private theorem dvd_sq_mul_sq_trichotomy {σ : Type*} {P Q f g : MvPolynomial σ K}
    (hP : P.totalDegree = 1) (hQ : Q.totalDegree = 1) (hPQ : ¬ Associated P Q)
    {k : K} (hk : k ≠ 0) (hf_deg : f.totalDegree ≤ 2) (hg_deg : g.totalDegree ≤ 2)
    (hmul : f * g = C k * P ^ 2 * Q ^ 2) :
    (∃ c : K, c ≠ 0 ∧ f = C c * P ^ 2) ∨
    (∃ c : K, c ≠ 0 ∧ f = C c * P * Q) ∨
    (∃ c : K, c ≠ 0 ∧ f = C c * Q ^ 2) := by
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hP; exact zero_ne_one hP
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hQ; exact zero_ne_one hQ
  have hP_irr : Irreducible P := irreducible_of_totalDegree_eq_one hP
  have hQ_irr : Irreducible Q := irreducible_of_totalDegree_eq_one hQ
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irr
  have hrhs_ne : C k * P ^ 2 * Q ^ 2 ≠ (0 : MvPolynomial σ K) :=
    mul_ne_zero (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hk) (pow_ne_zero 2 hP_ne)) (pow_ne_zero 2 hQ_ne)
  have hf_ne : f ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hmul, h0, zero_mul])
  have hg_ne : g ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hmul, h0, mul_zero])
  have hrhs_deg : (C k * P ^ 2 * Q ^ 2).totalDegree = 4 := by
    rw [totalDegree_mul_eq (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hk) (pow_ne_zero 2 hP_ne)) (pow_ne_zero 2 hQ_ne),
      totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact hk) (pow_ne_zero 2 hP_ne),
      totalDegree_C, zero_add, sq, sq, totalDegree_mul_eq hP_ne hP_ne, totalDegree_mul_eq hQ_ne hQ_ne, hP, hQ]
  have hf2 : f.totalDegree = 2 := by
    have hsum := totalDegree_mul_eq hf_ne hg_ne; rw [hmul, hrhs_deg] at hsum; omega
  have hPQ_not_dvd : ¬ P ∣ Q := fun hd ↦ hPQ (assoc_of_dvd_irr hQ_irr hP_irr.not_isUnit hd)
  have hQP_not_dvd : ¬ Q ∣ P := fun hd ↦ hPQ (assoc_of_dvd_irr hP_irr hQ_irr.not_isUnit hd).symm
  -- Split on whether `P ∣ f` and `Q ∣ f`.
  by_cases hPf : P ∣ f
  · obtain ⟨f1, hf1⟩ := hPf
    have hf1_ne : f1 ≠ 0 := fun h0 ↦ hf_ne (by simp [hf1, h0])
    have hf1_deg : f1.totalDegree = 1 := by
      have h1 := totalDegree_mul_eq hP_ne hf1_ne; rw [← hf1, hf2, hP] at h1; omega
    have hf1_irr : Irreducible f1 := irreducible_of_totalDegree_eq_one hf1_deg
    have hf1_prime : Prime f1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf1_irr
    have hf1_dvd : f1 ∣ C k * P * Q ^ 2 := by
      refine ⟨g, mul_left_cancel₀ hP_ne ?_⟩
      linear_combination hmul.symm + hf1 * g
    rcases hf1_prime.dvd_or_dvd hf1_dvd with h1 | hQ2
    · rcases hf1_prime.dvd_or_dvd h1 with hCk | hPd
      · exact False.elim (hf1_irr.not_isUnit (isUnit_of_dvd_unit hCk (isUnit_mvPolynomial_iff.mpr ⟨k, hk, rfl⟩)))
      · left
        obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hP_irr hf1_irr.not_isUnit hPd).symm
        exact ⟨c, hc_ne, by rw [hf1, heq]; ring⟩
    · right; left
      have hQd := hf1_prime.dvd_of_dvd_pow hQ2
      obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hQ_irr hf1_irr.not_isUnit hQd).symm
      exact ⟨c, hc_ne, by rw [hf1, heq]; ring⟩
  · -- `¬ P ∣ f` implies `P ^ 2 ∣ g`, so `f ∣ C k * Q ^ 2`, forcing `f = C c * Q ^ 2`.
    right; right
    have hP_g : P ∣ g := (hP_prime.dvd_or_dvd ⟨C k * P * Q ^ 2, by linear_combination hmul⟩).resolve_left hPf
    obtain ⟨g1, rfl⟩ := hP_g
    have hP_g1 : P ∣ g1 := by
      have h1 : f * g1 = C k * P * Q ^ 2 := mul_left_cancel₀ hP_ne (by linear_combination hmul)
      exact (hP_prime.dvd_or_dvd ⟨C k * Q ^ 2, by linear_combination h1⟩).resolve_left hPf
    obtain ⟨g2, rfl⟩ := hP_g1
    have hfg2 : f * g2 = C k * Q ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hP_ne) (by linear_combination hmul)
    have hg2_ne : g2 ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hmul, h0]; ring)
    have hg2_deg : g2.totalDegree = 0 := by
      have h1 := totalDegree_mul_eq hf_ne hg2_ne
      rw [hfg2, totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact hk) (pow_ne_zero 2 hQ_ne),
        totalDegree_C, zero_add, sq, totalDegree_mul_eq hQ_ne hQ_ne, hQ, hf2] at h1
      omega
    obtain ⟨u, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hg2_deg
    have hu_ne : u ≠ 0 := fun h0 ↦ hg2_ne (by simp [h0])
    refine ⟨k * u⁻¹, mul_ne_zero hk (inv_ne_zero hu_ne), ?_⟩
    apply mul_right_cancel₀ (by rw [ne_eq, C_eq_zero]; exact hu_ne : (C u : MvPolynomial σ K) ≠ 0)
    rw [hfg2]
    have hinv : C (k * u⁻¹) * C u = (C k : MvPolynomial σ K) := by
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]
    linear_combination -Q ^ 2 * hinv

private theorem exists_single4V_w1 (v : Vertex 4) (hv : weight v = 1) :
    ∃ n : Fin 4, v = single4V n := by
  have hcard : (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)).card = 1 := hv
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard
  refine ⟨n, ?_⟩
  funext i
  have hm : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) ↔ i = n := by rw [hn]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  by_cases hi : i = n
  · subst hi; simp [single4V, hm.mpr rfl]
  · simp [single4V, bot4V, hi, Bool.eq_false_iff.mpr (fun h ↦ hi (hm.mp h))]

private theorem exists_lagW3_w3 (v : Vertex 4) (hv : weight v = 3) :
    ∃ n : Fin 4, v = lagW3 n := by
  have hcard : (Finset.univ.filter (fun i : Fin 4 ↦ v i = false)).card = 1 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
      (p := fun i ↦ v i = true)
    have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    have hflt : Finset.univ.filter (fun i : Fin 4 ↦ ¬v i = true) =
        Finset.univ.filter (fun i : Fin 4 ↦ v i = false) := by ext i; simp
    rw [hflt, h4] at hsum
    change (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)).card = 3 at hv; omega
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard
  refine ⟨n, ?_⟩
  funext i
  have hm : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = false) ↔ i = n := by rw [hn]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  by_cases hi : i = n
  · subst hi; simp [lagW3, hm.mpr rfl]
  · have ht : v i = true := by
      cases hvi : v i
      · exact False.elim (hi (hm.mp hvi))
      · rfl
    simp [lagW3, top4V, hi, ht]

private theorem pderiv_layerPoly_w1 {P : MvPolynomial (Vertex 4) K} :
    pderiv 1 (layerPoly P) = ∑ n : Fin 4, layerGrad P (single4V n) := by
  rw [pderiv_layerPoly P 1]
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) = Finset.univ.image single4V := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv; obtain ⟨n, rfl⟩ := exists_single4V_w1 v (congrArg Fin.val hv); exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact Fin.ext (weight_single4V n)
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij; by_contra hne; have := congrFun hij i; simp [single4V, bot4V, hne] at this

private theorem pderiv_layerPoly_w3 {P : MvPolynomial (Vertex 4) K} :
    pderiv 3 (layerPoly P) = ∑ n : Fin 4, layerGrad P (lagW3 n) := by
  rw [pderiv_layerPoly P 3]
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) = Finset.univ.image lagW3 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv; obtain ⟨n, rfl⟩ := exists_lagW3_w3 v (congrArg Fin.val hv); exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact Fin.ext (weight_lagW3 n)
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij; by_contra hne; have := congrFun hij i; simp [lagW3, top4V, hne] at this

private theorem pderiv_k_mid (j : Fin 3) (q : MvPolynomial (Fin 3) K) :
    pderiv (midToFin5 j) (rename midToFin5 q) = rename midToFin5 (pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, rename_X, Derivation.leibniz, hf, pderiv_X, smul_eq_mul]
    fin_cases j <;> fin_cases i <;> simp [midToFin5]

private theorem pderiv_0_mid (q : MvPolynomial (Fin 3) K) :
    pderiv (0 : Fin 5) (rename midToFin5 q) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars; intro hm
  obtain ⟨i, _, hi⟩ := mem_vars_rename midToFin5 q hm; fin_cases i <;> simp [midToFin5] at hi

private theorem pderiv_4_mid (q : MvPolynomial (Fin 3) K) :
    pderiv (4 : Fin 5) (rename midToFin5 q) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars; intro hm
  obtain ⟨i, _, hi⟩ := mem_vars_rename midToFin5 q hm; fin_cases i <;> simp [midToFin5] at hi

/-! ### Section 2: `α = 0` with square quadratic discriminant (`¬ H ∣ δ → False`) -/

private theorem false_of_alpha_zero_square_not_dvd [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0)
    {H : MvPolynomial (Fin 3) K} (hHdeg : H.totalDegree = 1)
    {lam : K} (hlam : lam ≠ 0)
    (hβ : layerBeta P = C lam * H) (hγ : layerGamma P = H)
    (hndvd : ¬ H ∣ layerDelta P) : False := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hH_ne : H ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hHdeg; exact zero_ne_one hHdeg
  have hdisc_eq : layerDisc P = C (-lam) * H ^ 2 := by
    simp only [layerDisc, hα, hβ, hγ, map_zero, zero_mul, zero_sub, map_neg]; ring
  have hΔ : layerDisc P ≠ 0 := by
    rw [hdisc_eq]
    exact mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hlam) (pow_ne_zero 2 hH_ne)
  let H0 : R4 K := rename Fin.castSucc H
  let H1 : R4 K := rename Fin.succ H
  have hH0_deg : H0.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hHdeg]
  have hH1_deg : H1.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hHdeg]
  have hH0_ne : H0 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hH0_deg; exact zero_ne_one hH0_deg
  have hH1_ne : H1 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hH1_deg; exact zero_ne_one hH1_deg
  have hH0_irr : Irreducible H0 := irreducible_of_totalDegree_eq_one hH0_deg
  have hH1_irr : Irreducible H1 := irreducible_of_totalDegree_eq_one hH1_deg
  have hH0_prime : Prime H0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH0_irr
  have hH1_prime : Prime H1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH1_irr
  have hH01_not_assoc : ¬ Associated H0 H1 := not_associated_shift_fin3 hHdeg
  have hD_eq : centreD P = C lam * H0 := by simp [centreD, hα, hβ, H0]
  have hE_eq : centreE P = H1 := by simp [centreE, hα, hγ, H1]
  have hΔ0_eq : centreDelta0 P = C (-lam) * H0 ^ 2 := by simp [centreDelta0, hdisc_eq, H0]
  have hΔ1_eq : centreDelta1 P = C (-lam) * H1 ^ 2 := by simp [centreDelta1, hdisc_eq, H1]
  have hClam_ne : (C lam : R4 K) ≠ 0 := by rw [ne_eq, C_eq_zero]; exact hlam
  -- `centreD P` does not divide `centrePsiNum P` (since `¬ H ∣ δ`), giving injectivity of `numN` and `numN'`.
  have hndvd_psi : ¬ centreD P ∣ centrePsiNum P := by
    rintro ⟨q, hq⟩
    apply hndvd
    have h1 := congrArg (eval₂ C (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K)) hq
    have hev_cast (f : MvPolynomial (Fin 3) K) :
        eval₂ C (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) (rename Fin.castSucc f) = f := by
      rw [eval₂_rename]
      conv_rhs => rw [← eval₂_C_X f]
      congr 1; funext i; fin_cases i <;> rfl
    simp only [centrePsiNum, hD_eq, hγ, eval₂_neg, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hev_cast, mul_zero, zero_add, H0] at h1
    exact ⟨-C lam * eval₂ C ![X 0, X 1, X 2, 0] q, by linear_combination -h1⟩
  have hndvd_deltas : ¬ H1 ∣ rename Fin.succ (layerDelta P) := by
    rintro ⟨q, hq⟩
    apply hndvd
    have h1 := congrArg (eval₂ C (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K)) hq
    have hev_succ (f : MvPolynomial (Fin 3) K) :
        eval₂ C (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (rename Fin.succ f) = f := by
      rw [eval₂_rename]
      conv_rhs => rw [← eval₂_C_X f]
      congr 1; funext i; fin_cases i <;> rfl
    dsimp only [H1] at h1
    rw [eval₂_mul, hev_succ, hev_succ] at h1
    exact ⟨eval₂ C ![0, X 0, X 1, X 2] q, h1⟩
  -- Every singleton numerator is `c * H0^2`, `c * H0 * H1`, or `c * H1^2`.
  have hsing_tri (n : Fin 4) :
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * H0 ^ 2) ∨
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * H0 * H1) ∨
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * H1 ^ 2) := by
    have hcomp := numN_complementary hQ hc hΔ n
    rw [hΔ0_eq, hΔ1_eq] at hcomp
    have hmul : numN P (layerGrad P (single4V n)) * numN' P (layerGrad P (lagW3 n)) =
        C (lam ^ 2) * H0 ^ 2 * H1 ^ 2 := by
      rw [hcomp]; simp only [map_neg, map_pow]; ring
    exact dvd_sq_mul_sq_trichotomy hH0_deg hH1_deg hH01_not_assoc (pow_ne_zero 2 hlam)
      (totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ _))
      (totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ _)) hmul
  -- Non-mixing: `layerShift (H0 / H1) ≠ ± (H0 / H1)` because `H1 * s(H1) ∈ R4 K` has no `H0` pole!
  have hsH0 : layerShift hΔ (toFF4 H0) = toFF4 H1 := by
    rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom]
    dsimp only [H0, H1]
    rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  have hsH1_den : ∃ U : R4 K, layerShift hΔ (toFF4 H1) = toFF4 U / toFF4 H1 := by
    have hH1_aff := eq_affine_of_totalDegree_le_one (le_of_eq hH1_deg)
    let U : R4 K :=
      H1 * (C (H1.coeff 0) + C (H1.coeff (Finsupp.single 0 1)) * X 1 +
        C (H1.coeff (Finsupp.single 1 1)) * X 2 + C (H1.coeff (Finsupp.single 2 1)) * X 3) +
        C (H1.coeff (Finsupp.single 3 1)) * centrePhiNum P
    refine ⟨U, ?_⟩
    rw [layerShift_toFF4]
    conv_lhs => rw [hH1_aff, Fin.sum_univ_four]
    simp only [map_add, map_mul, shiftPolyHom, coe_eval₂Hom, eval₂_C, eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, centrePhi, hE_eq, U]
    have hH1F : toFF4 H1 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hH1_ne
    have hC (r : K) : constFF4 r = toFF4 (C r) := rfl
    simp only [hC]
    field_simp [hH1F]; ring
  have hno_ratio_pow : ∀ d : ℕ, d = 1 ∨ d = 2 →
      layerShift hΔ ((toFF4 H0 / toFF4 H1) ^ d) ≠ (toFF4 H0 / toFF4 H1) ^ d := by
    intro d hd heq
    have hH0F : toFF4 H0 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hH0_ne
    have hH1F : toFF4 H1 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hH1_ne
    rw [map_pow, map_div₀, hsH0] at heq
    obtain ⟨U, hU⟩ := hsH1_den
    rw [hU] at heq
    have hU_ne : toFF4 U ≠ (0 : FF4 K) := by
      intro h0
      rw [h0, zero_div, div_zero, zero_pow (by omega)] at heq
      exact pow_ne_zero d (div_ne_zero hH0F hH1F) heq.symm
    have hpoly : (toFF4 H1 ^ 2 / toFF4 U) ^ d = (toFF4 H0 / toFF4 H1) ^ d := by
      simpa [div_div_eq_mul_div, sq] using heq
    have heq_sq : (H1 ^ 3) ^ d = (H0 * U) ^ d := by
      apply toFF4_injective
      simp only [map_pow, map_mul]
      rcases hd with rfl | rfl
      · simp only [pow_one] at hpoly ⊢
        field_simp [hH0F, hH1F, hU_ne] at hpoly
        linear_combination hpoly
      · rw [div_pow, div_pow] at hpoly
        field_simp [hH0F, hH1F, hU_ne] at hpoly
        linear_combination hpoly
    have hH0_dvd : H0 ∣ H1 ^ (3 * d) := by
      rw [pow_mul, heq_sq, mul_pow]
      exact ⟨H0 ^ (d - 1) * U ^ d, by rcases hd with rfl | rfl <;> ring⟩
    exact hH01_not_assoc (assoc_of_dvd_irr hH1_irr hH0_irr.not_isUnit (hH0_prime.dvd_of_dvd_pow hH0_dvd))
  -- All four singletons have the same type `0, 1, 2`.
  have htype_eq (i j : Fin 4) (ai aj : ℕ) {ci cj : K} (hci : ci ≠ 0) (hcj : cj ≠ 0)
      (hai : ai ≤ 2) (haj : aj ≤ 2)
      (hi : numN P (layerGrad P (single4V i)) = C ci * H0 ^ ai * H1 ^ (2 - ai))
      (hj : numN P (layerGrad P (single4V j)) = C cj * H0 ^ aj * H1 ^ (2 - aj)) :
      ai = aj := by
    by_contra hne
    have hinv := layerShift_singleton_ratio hQ hc hΔ i j
    rw [hi, hj] at hinv
    have hH0F : toFF4 H0 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hH0_ne
    have hH1F : toFF4 H1 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hH1_ne
    have hciF : toFF4 (C ci) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact hci)
    have hcjF : toFF4 (C cj) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact hcj)
    have hls_C (r : K) : layerShift hΔ (toFF4 (C r)) = toFF4 (C r) := by
      rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom, eval₂_C]; rfl
    -- Factor out the constant ratio `ci / cj`.
    have hrat_eq : ∀ d : ℕ, (d = 1 ∨ d = 2) →
        (toFF4 (C ci * H0 ^ ai * H1 ^ (2 - ai)) / toFF4 (C cj * H0 ^ aj * H1 ^ (2 - aj)) =
          toFF4 (C ci) / toFF4 (C cj) * (toFF4 H0 / toFF4 H1) ^ d ∨
        toFF4 (C ci * H0 ^ ai * H1 ^ (2 - ai)) / toFF4 (C cj * H0 ^ aj * H1 ^ (2 - aj)) =
          toFF4 (C ci) / toFF4 (C cj) * ((toFF4 H0 / toFF4 H1) ^ d)⁻¹) → False := by
      intro d hd hform
      rcases hform with hf | hf
      · rw [hf, map_mul, map_div₀, hls_C, hls_C] at hinv
        exact hno_ratio_pow d hd (mul_left_cancel₀ (div_ne_zero hciF hcjF) hinv)
      · rw [hf, map_mul, map_div₀, hls_C, hls_C, map_inv₀] at hinv
        exact hno_ratio_pow d hd (inv_injective (mul_left_cancel₀ (div_ne_zero hciF hcjF) hinv))
    interval_cases ai <;> interval_cases aj
    · exact hne rfl
    · exact hrat_eq 1 (Or.inl rfl) (Or.inr (by simp only [Nat.sub_zero, Nat.reduceSub, map_mul, map_pow, pow_zero, pow_one, mul_one]; field_simp [hH0F, hH1F, hciF, hcjF]))
    · exact hrat_eq 2 (Or.inr rfl) (Or.inr (by simp only [Nat.sub_zero, Nat.sub_self, map_mul, map_pow, pow_zero, mul_one]; field_simp [hH0F, hH1F, hciF, hcjF]))
    · exact hrat_eq 1 (Or.inl rfl) (Or.inl (by simp only [Nat.sub_zero, Nat.reduceSub, map_mul, map_pow, pow_zero, pow_one, mul_one]; field_simp [hH0F, hH1F, hciF, hcjF]))
    · exact hne rfl
    · exact hrat_eq 1 (Or.inl rfl) (Or.inr (by simp only [Nat.reduceSub, Nat.sub_self, map_mul, map_pow, pow_zero, pow_one, mul_one]; field_simp [hH0F, hH1F, hciF, hcjF]))
    · exact hrat_eq 2 (Or.inr rfl) (Or.inl (by simp only [Nat.sub_zero, Nat.sub_self, map_mul, map_pow, pow_zero, mul_one]; field_simp [hH0F, hH1F, hciF, hcjF]))
    · exact hrat_eq 1 (Or.inl rfl) (Or.inl (by simp only [Nat.reduceSub, Nat.sub_self, map_mul, map_pow, pow_zero, pow_one, mul_one]; field_simp [hH0F, hH1F, hciF, hcjF]))
    · exact hne rfl
  -- Branch on the common singleton type `hsing_tri 0`.
  rcases hsing_tri 0 with ⟨c0, hc0, h0_eq⟩ | ⟨c0, hc0, h0_eq⟩ | ⟨c0, hc0, h0_eq⟩
  · -- Case 2.1 (`a = 2`): all `N_i = c_i * H0^2`, hence `G_i = (c_i / lam) * H` (independent of `X 0`),
    -- and inductively `G_v` is a scalar multiple of `H` for all `v`; wait: even `G_i` alone gives `H_1 = 0`,
    -- and for all `v` we get `H_1 = H_2 = H_3 = 0`!
    have hall2 (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * H0 ^ 2 := by
      rcases hsing_tri n with h2 | ⟨cn, hcn, h1⟩ | ⟨cn, hcn, h0⟩
      · exact h2
      · exact False.elim (by
          have := htype_eq 0 n 2 1 hc0 hcn (by decide) (by decide) (by simpa using h0_eq) (by simpa using h1); omega)
      · exact False.elim (by
          have := htype_eq 0 n 2 0 hc0 hcn (by decide) (by decide) (by simpa using h0_eq) (by simpa using h0); omega)
    choose cf hcf hcf_eq using hall2
    have hNH : numN P (rename midToFin5 H) = C lam * H0 ^ 2 := by
      have hc0' : (rename midToFin5 H).coeff (Finsupp.single 0 1) = 0 :=
        coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
      have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 H) = H0 := by
        dsimp only [H0]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
      rw [numN, hc0', map_zero, zero_mul, add_zero, hD_eq, hev]; ring
    have hN'H : numN' P (rename midToFin5 H) = H1 ^ 2 := by
      have hc4' : (rename midToFin5 H).coeff (Finsupp.single 4 1) = 0 :=
        coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
      have hev : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 H) = H1 := by
        dsimp only [H1]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
      rw [numN', hc4', map_zero, zero_mul, add_zero, hE_eq, hev]; ring
    have hall_v : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k →
        ∃ d : K, d ≠ 0 ∧ layerGrad P v = C d * rename midToFin5 H := by
      intro k; induction k with
      | zero =>
        intro v hv
        have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hv)
        subst hv0; exact ⟨lam, hlam, by rw [layerGrad_bot4V hQ, hα, hβ]; simp⟩
      | succ k ih =>
        intro v hv
        obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
          by_contra hnone
          have h0 : v = bot4V := by funext i; exact Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, ht⟩
          rw [h0] at hv
          have h0w : weight bot4V = 0 := by decide
          omega
        let u : Vertex 4 := Function.update v n false
        have hun : u n = false := by simp [u]
        have hins : insert4V n u = v := by
          funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
        have huw : weight u = k := by
          have hset : Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true) =
              insert n (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hi : i = n
            · subst hi; simp [insert4V]
            · simp [insert4V, hi]
          have h1 : weight (insert4V n u) = weight u + 1 := by
            change (Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true)).card =
              (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)).card + 1
            rw [hset, Finset.card_insert_of_notMem (by simp [hun])]
          rw [hins, hv] at h1; omega
        obtain ⟨du, hdu, hgu⟩ := ih u huw
        have hfj := numN_first_jet hQ hc hΔ u n hun
        rw [hins, hgu, numN'_C_mul', hN'H, hcf_eq n, hΔ1_eq] at hfj
        have hNv : numN P (layerGrad P v) = C (du * cf n / lam) * H0 ^ 2 := by
          apply mul_left_cancel₀ (mul_ne_zero hClam_ne (pow_ne_zero 2 hH1_ne))
          have hl : C lam * H1 ^ 2 * numN P (layerGrad P v) = -(C (-lam) * H1 ^ 2) * numN P (layerGrad P v) := by
            simp [map_neg]
          rw [hl, ← hfj]
          have hinv : C lam * C (du * cf n / lam) = (C (du * cf n) : R4 K) := by
            rw [← map_mul, mul_div_cancel₀ _ hlam]
          simp only [map_mul] at hinv ⊢
          linear_combination -H1 ^ 2 * H0 ^ 2 * hinv
        have hG0 : numN P (layerGrad P v + C (-(du * cf n / lam ^ 2)) * rename midToFin5 H) = 0 := by
          rw [numN_add, numN_C_mul', hNv, hNH]
          have h1 : C (-(du * cf n / lam ^ 2)) * C lam = (C (-(du * cf n / lam)) : R4 K) := by
            rw [← map_mul]; congr 1; field_simp [hlam]
          linear_combination H0 ^ 2 * h1 + (by simp [map_neg] :
            C (du * cf n / lam) * H0 ^ 2 + C (-(du * cf n / lam)) * H0 ^ 2 = 0)
        have hdegH : (rename midToFin5 H).totalDegree ≤ 1 := (totalDegree_rename_le _ _).trans (le_of_eq hHdeg)
        have h0 := numN_eq_zero_imp_zero_of_not_dvd hΔ hndvd_psi
          (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hdegH _) hG0
        rw [map_neg, neg_mul] at h0
        exact ⟨du * cf n / lam ^ 2, div_ne_zero (mul_ne_zero hdu (hcf n)) (pow_ne_zero 2 hlam),
          sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)⟩
    -- Therefore for each `j : Fin 3`, `pderiv 0 (pderiv (midToFin5 j) (layerPoly P)) = 0`,
    -- which equals `C lam * rename midToFin5 (pderiv j H)`, forcing `H` to be constant!
    have hH_const (j : Fin 3) : H.coeff (Finsupp.single j 1) = 0 := by
      have hp0 : pderiv (0 : Fin 5) (pderiv (midToFin5 j) (layerPoly P)) = 0 := by
        rw [pderiv_layerPoly P (midToFin5 j), map_sum]
        apply Finset.sum_eq_zero
        intro v _
        obtain ⟨d, _, hgv⟩ := hall_v (weight v) v rfl
        rw [hgv, Derivation.leibniz, pderiv_C, pderiv_0_mid]; simp
      rw [layerPoly_eq_decomp hQ, hα, hβ, hγ] at hp0
      have h0m : (0 : Fin 5) ≠ midToFin5 j := by fin_cases j <;> decide
      have h4m : (4 : Fin 5) ≠ midToFin5 j := by fin_cases j <;> decide
      simp only [map_zero, zero_mul, zero_add, map_add, map_mul, rename_C, Derivation.leibniz,
        pderiv_C, pderiv_X, pderiv_k_mid, smul_eq_mul,
        Pi.single_eq_of_ne h0m, Pi.single_eq_of_ne h4m] at hp0
      simp only [mul_zero, add_zero, zero_add, pderiv_0_mid, Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 0), Pi.single_eq_same] at hp0
      rw [pderiv_eq_C_of_totalDegree_le_one (le_of_eq hHdeg) j, rename_C] at hp0
      simp only [mul_one, ← map_mul] at hp0
      exact (mul_eq_zero.mp (C_eq_zero.mp hp0)).resolve_left hlam
    have hH0_c : H = C (H.coeff 0) := by
      rw [eq_affine_of_totalDegree_le_one (le_of_eq hHdeg), Fin.sum_univ_three]
      simp [hH_const 0, hH_const 1, hH_const 2]
    rw [hH0_c, totalDegree_C] at hHdeg; exact zero_ne_one hHdeg
  · -- Case 2.2 (`a = 1`): all `N_i = c_i * H0 * H1`.
    have hall1 (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * H0 * H1 := by
      rcases hsing_tri n with ⟨cn, hcn, h2⟩ | h1 | ⟨cn, hcn, h0⟩
      · exact False.elim (by
          have := htype_eq 0 n 1 2 hc0 hcn (by decide) (by decide) (by simpa using h0_eq) (by simpa using h2); omega)
      · exact h1
      · exact False.elim (by
          have := htype_eq 0 n 1 0 hc0 hcn (by decide) (by decide) (by simpa using h0_eq) (by simpa using h0); omega)
    choose cf hcf hcf_eq using hall1
    -- `G_i = (c_i / lam) * rename Fin.succ H` (as a polynomial in `Fin 5` via `Fin.succ`!).
    let H1_5 : MvPolynomial (Fin 5) K := rename (Fin.succ ∘ (Fin.succ : Fin 3 → Fin 4)) H
    have hH1_5_deg : H1_5.totalDegree ≤ 1 := (totalDegree_rename_le _ _).trans (le_of_eq hHdeg)
    have hNH1_5 : numN P H1_5 = C lam * H0 * H1 := by
      have hc0' : H1_5.coeff (Finsupp.single 0 1) = 0 :=
        coeff_rename_single_of_notMem_range _ _ (fun i ↦ Fin.succ_ne_zero _)
      have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) H1_5 = H1 := by
        dsimp only [H1_5, H1]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
      rw [numN, hc0', map_zero, zero_mul, add_zero, hD_eq, hev]
    have hGi_eq (n : Fin 4) : layerGrad P (single4V n) = C (cf n / lam) * H1_5 := by
      have h0 : numN P (layerGrad P (single4V n) + C (-(cf n / lam)) * H1_5) = 0 := by
        rw [numN_add, numN_C_mul', hcf_eq n, hNH1_5]
        have h1 : C (-(cf n / lam)) * C lam = (C (-cf n) : R4 K) := by
          rw [← map_mul]; congr 1; field_simp [hlam]
        linear_combination H0 * H1 * h1 + (by simp [map_neg] :
          C (cf n) * H0 * H1 + C (-cf n) * H0 * H1 = 0)
      have h1 := numN_eq_zero_imp_zero_of_not_dvd hΔ hndvd_psi
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hH1_5_deg _) h0
      rw [map_neg, neg_mul] at h1; linear_combination h1
    -- Comparing `X 0` derivative of `F_1` gives `H_1 = 0`.
    have hH_c0 : H.coeff (Finsupp.single 0 1) = 0 := by
      have hp0 : pderiv (0 : Fin 5) (pderiv (1 : Fin 5) (layerPoly P)) = 0 := by
        rw [pderiv_layerPoly_w1, map_sum]
        apply Finset.sum_eq_zero; intro n _
        rw [hGi_eq n, Derivation.leibniz, pderiv_C]
        have hp0_H1 : pderiv (0 : Fin 5) H1_5 = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hm
          obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ hm; exact Fin.succ_ne_zero _ hi
        rw [hp0_H1]; simp
      rw [layerPoly_eq_decomp hQ, hα, hβ, hγ] at hp0
      have hmid1 : (1 : Fin 5) = midToFin5 0 := rfl
      rw [hmid1] at hp0
      simp only [map_zero, zero_mul, zero_add, map_add, map_mul, rename_C, Derivation.leibniz,
        pderiv_C, pderiv_X, pderiv_k_mid, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ midToFin5 0),
        Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ midToFin5 0)] at hp0
      simp only [mul_zero, add_zero, zero_add, pderiv_0_mid, Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 0), Pi.single_eq_same] at hp0
      rw [pderiv_eq_C_of_totalDegree_le_one (le_of_eq hHdeg) 0, rename_C] at hp0
      simp only [mul_one, ← map_mul] at hp0
      exact (mul_eq_zero.mp (C_eq_zero.mp hp0)).resolve_left hlam
    -- Complementary numerators `N'_{T-n} = (lam^2 / cf n) * H0 * H1` are divisible by `H1`, forcing `rCoeff P n = 0`, hence `H_3 = 0`.
    have hH_c2 : H.coeff (Finsupp.single 2 1) = 0 := by
      have hr0 (n : Fin 4) : rCoeff P n = 0 := by
        have hcomp := numN_complementary hQ hc hΔ n
        rw [hcf_eq n, hΔ0_eq, hΔ1_eq] at hcomp
        have hH1_dvd_N' : H1 ∣ numN' P (layerGrad P (lagW3 n)) := by
          refine ⟨C (lam ^ 2 * (cf n)⁻¹) * H0, ?_⟩
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hcf n) hH0_ne) hH1_ne)
          have hl : C (cf n) * H0 * H1 * numN' P (layerGrad P (lagW3 n)) =
              C (-lam) * H0 ^ 2 * (C (-lam) * H1 ^ 2) := hcomp
          rw [hl]
          have h1 : C (cf n) * C (lam ^ 2 * (cf n)⁻¹) = (C (lam ^ 2) : R4 K) := by
            rw [← map_mul]; congr 1; field_simp [hcf n]
          simp only [map_neg, map_pow] at h1 ⊢
          linear_combination -(H0 ^ 2 * H1 ^ 2) * h1
        -- `numN' P G = H1 * a - (rCoeff P n) * (lam * H1 * X 0 + rename Fin.succ δ)`.
        have hq_eq : (layerGrad P (lagW3 n)).coeff (Finsupp.single 4 1) = rCoeff P n := by
          have hp4 := pderiv_4_layerGrad_lagW3 hQ n
          rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ _) 4] at hp4
          exact C_injective _ _ hp4
        have hN'_exp : numN' P (layerGrad P (lagW3 n)) =
            H1 * (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (layerGrad P (lagW3 n)) -
              C (rCoeff P n * lam) * X 0) - C (rCoeff P n) * rename Fin.succ (layerDelta P) := by
          rw [numN', hE_eq, hq_eq, centrePhiNum, hβ, map_mul, rename_C, map_mul]; ring
        by_contra hrne
        apply hndvd_deltas
        obtain ⟨w, hw⟩ := hH1_dvd_N'
        refine ⟨C (rCoeff P n)⁻¹ * (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K)
            (layerGrad P (lagW3 n)) - C (rCoeff P n * lam) * X 0 - w), ?_⟩
        apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact hrne : (C (rCoeff P n) : R4 K) ≠ 0)
        have hinv : C (rCoeff P n) * C (rCoeff P n)⁻¹ = (1 : R4 K) := by
          rw [← map_mul, mul_inv_cancel₀ hrne, map_one]
        linear_combination hN'_exp - hw - H1 * (eval₂ C ![X 0, X 1, X 2, X 3, 0]
            (layerGrad P (lagW3 n)) - C (rCoeff P n * lam) * X 0 - w) * hinv
      have hp4 : pderiv (4 : Fin 5) (pderiv (3 : Fin 5) (layerPoly P)) = 0 := by
        rw [pderiv_layerPoly_w3, map_sum]
        apply Finset.sum_eq_zero; intro n _
        rw [pderiv_4_layerGrad_lagW3 hQ n, hr0 n, map_zero]
      rw [layerPoly_eq_decomp hQ, hα, hβ, hγ] at hp4
      have hmid3 : (3 : Fin 5) = midToFin5 2 := rfl
      rw [hmid3] at hp4
      simp only [map_zero, zero_mul, zero_add, map_add, map_mul, rename_C, Derivation.leibniz,
        pderiv_C, pderiv_X, pderiv_k_mid, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ midToFin5 2),
        Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ midToFin5 2)] at hp4
      simp only [mul_zero, add_zero, zero_add, pderiv_4_mid, Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 4), Pi.single_eq_same] at hp4
      rw [pderiv_eq_C_of_totalDegree_le_one (le_of_eq hHdeg) 2, rename_C] at hp4
      simp only [mul_one] at hp4
      exact C_eq_zero.mp hp4
    -- Now `H = h0 + h2 * X 1` with `h2 ≠ 0`!
    set h0 : K := H.coeff 0
    set h2 : K := H.coeff (Finsupp.single 1 1)
    have hH_form : H = C h0 + C h2 * X 1 := by
      rw [eq_affine_of_totalDegree_le_one (le_of_eq hHdeg), Fin.sum_univ_three, hH_c0, hH_c2]; simp [h0, h2]
    have hh2_ne : h2 ≠ 0 := by
      intro hh2; rw [hh2, map_zero, zero_mul, add_zero] at hH_form
      rw [hH_form, totalDegree_C] at hHdeg; exact zero_ne_one hHdeg
    have hH1_5_form : H1_5 = C h0 + C h2 * X 3 := by
      simp [H1_5, hH_form]
    have hH0_form : H0 = C h0 + C h2 * X 1 := by simp [H0, hH_form]
    have hH1_form : H1 = C h0 + C h2 * X 2 := by simp [H1, hH_form]
    let J4 : R4 K := C h0 + C h2 * X 3
    let J5 : MvPolynomial (Fin 5) K := C h0 + C h2 * X 4
    have hN'H1_5 : numN' P H1_5 = H1 * J4 := by
      rw [hH1_5_form, numN', hE_eq]
      have hc4 : (C h0 + C h2 * X 3 : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) = 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X]
        have h04 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := by
          intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) h; simp at this
        have h34 : (Finsupp.single (3 : Fin 5) (1 : ℕ)) ≠ Finsupp.single 4 1 := by
          intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) h; simp at this
        simp [h04, h34]
      rw [hc4, map_zero, zero_mul, add_zero]
      simp [J4]
    -- Pair `(0, 1)`: `G_{01} = (cf 0 * cf 1 / lam^3) * J5`.
    have hG01 : layerGrad P (insert4V 1 (single4V 0)) = C (cf 0 * cf 1 / lam ^ 3) * J5 := by
      have hfj := numN_first_jet hQ hc hΔ (single4V 0) 1 (by decide)
      rw [hGi_eq 0, numN'_C_mul', hN'H1_5, hcf_eq 1, hΔ1_eq] at hfj
      have hN01 : numN P (layerGrad P (insert4V 1 (single4V 0))) = C (cf 0 * cf 1 / lam ^ 2) * H0 * J4 := by
        apply mul_left_cancel₀ (mul_ne_zero hClam_ne (pow_ne_zero 2 hH1_ne))
        have hl : C lam * H1 ^ 2 * numN P (layerGrad P (insert4V 1 (single4V 0))) =
            -(C (-lam) * H1 ^ 2) * numN P (layerGrad P (insert4V 1 (single4V 0))) := by simp [map_neg]
        rw [hl, ← hfj]
        have h1 : C lam * C (cf 0 * cf 1 / lam ^ 2) = (C (cf 0 / lam * cf 1) : R4 K) := by
          rw [← map_mul]; congr 1; field_simp [hlam]
        simp only [map_mul] at h1 ⊢
        linear_combination -H0 * J4 * H1 ^ 2 * h1
      have hNJ5 : numN P J5 = C lam * H0 * J4 := by
        rw [numN, hD_eq]
        have hc0' : J5.coeff (Finsupp.single 0 1) = 0 := by
          simp only [J5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X]
          have h00 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) h; simp at this
          have h40 : (Finsupp.single (4 : Fin 5) (1 : ℕ)) ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) h; simp at this
          simp [h00, h40]
        rw [hc0', map_zero, zero_mul, add_zero]
        simp [J5, J4]
      have h0 : numN P (layerGrad P (insert4V 1 (single4V 0)) + C (-(cf 0 * cf 1 / lam ^ 3)) * J5) = 0 := by
        rw [numN_add, numN_C_mul', hN01, hNJ5]
        have h1 : C (-(cf 0 * cf 1 / lam ^ 3)) * C lam = (C (-(cf 0 * cf 1 / lam ^ 2)) : R4 K) := by
          rw [← map_mul]; congr 1; field_simp [hlam]
        linear_combination H0 * J4 * h1 + (by simp [map_neg] :
          C (cf 0 * cf 1 / lam ^ 2) * H0 * J4 + C (-(cf 0 * cf 1 / lam ^ 2)) * H0 * J4 = 0)
      have hJ5_deg : J5.totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_C_mul_le _ _).trans (by simp)))
      have hres := numN_eq_zero_imp_zero_of_not_dvd hΔ hndvd_psi
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hJ5_deg _) h0
      rw [map_neg, neg_mul] at hres; linear_combination hres
    -- Triple `(0, 1, 2)`: `H1` must divide `N'[J5] = H1 * h0 + h2 * centrePhiNum P`, forcing `H1 ∣ rename Fin.succ δ`!
    have hfj012 := numN_first_jet hQ hc hΔ (insert4V 1 (single4V 0)) 2 (by decide)
    rw [hG01, numN'_C_mul', hcf_eq 2, hΔ1_eq] at hfj012
    have hH1_dvd_N'J5 : H1 ∣ numN' P J5 := by
      have h1 : C (cf 0 * cf 1 / lam ^ 3 * cf 2) * H0 * numN' P J5 =
          C lam * H1 * numN P (layerGrad P (insert4V 2 (insert4V 1 (single4V 0)))) := by
        apply mul_left_cancel₀ hH1_ne
        simp only [map_mul, map_neg] at hfj012 ⊢
        linear_combination hfj012
      have hne_c : C (cf 0 * cf 1 / lam ^ 3 * cf 2) ≠ (0 : R4 K) := by
        rw [ne_eq, C_eq_zero]
        exact mul_ne_zero (div_ne_zero (mul_ne_zero (hcf 0) (hcf 1)) (pow_ne_zero 3 hlam)) (hcf 2)
      have hdvd : H1 ∣ C (cf 0 * cf 1 / lam ^ 3 * cf 2) * H0 * numN' P J5 :=
        ⟨C lam * numN P (layerGrad P (insert4V 2 (insert4V 1 (single4V 0)))), by linear_combination h1⟩
      rcases hH1_prime.dvd_or_dvd hdvd with h1' | hN'
      · rcases hH1_prime.dvd_or_dvd h1' with hc' | hH0d
        · exact False.elim (hH1_irr.not_isUnit (isUnit_of_dvd_unit hc'
            (isUnit_mvPolynomial_iff.mpr ⟨_, mul_ne_zero (div_ne_zero (mul_ne_zero (hcf 0) (hcf 1)) (pow_ne_zero 3 hlam)) (hcf 2), rfl⟩)))
        · exact False.elim (hH01_not_assoc (assoc_of_dvd_irr hH0_irr hH1_irr.not_isUnit hH0d).symm)
      · exact hN'
    have hN'J5 : numN' P J5 = H1 * (C h0 - C (h2 * lam) * X 0) - C h2 * rename Fin.succ (layerDelta P) := by
      have hc4 : J5.coeff (Finsupp.single 4 1) = h2 := by
        simp only [J5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X]
        have h04 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := by
          intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) h; simp at this
        simp [h04]
      rw [numN', hE_eq, hc4, centrePhiNum, hβ, map_mul, rename_C, map_mul]
      simp only [J5, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      dsimp only [H1]; ring
    apply hndvd_deltas
    obtain ⟨w, hw⟩ := hH1_dvd_N'J5
    refine ⟨C h2⁻¹ * (C h0 - C (h2 * lam) * X 0 - w), ?_⟩
    apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact hh2_ne : (C h2 : R4 K) ≠ 0)
    have hinv : C h2 * C h2⁻¹ = (1 : R4 K) := by rw [← map_mul, mul_inv_cancel₀ hh2_ne, map_one]
    linear_combination hN'J5 - hw - H1 * (C h0 - C (h2 * lam) * X 0 - w) * hinv
  · -- Case 2.3 (`a = 0`): all `N_i = c_i * H1^2` and `N'_{T-i} = (lam^2 / c_i) * H0^2`.
    have hall0 (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * H1 ^ 2 := by
      rcases hsing_tri n with ⟨cn, hcn, h2⟩ | ⟨cn, hcn, h1⟩ | h0
      · exact False.elim (by
          have := htype_eq 0 n 0 2 hc0 hcn (by decide) (by decide) (by simpa using h0_eq) (by simpa using h2); omega)
      · exact False.elim (by
          have := htype_eq 0 n 0 1 hc0 hcn (by decide) (by decide) (by simpa using h0_eq) (by simpa using h1); omega)
      · exact h0
    choose cf hcf hcf_eq using hall0
    have hN'_lag (n : Fin 4) : numN' P (layerGrad P (lagW3 n)) = C (lam ^ 2 * (cf n)⁻¹) * H0 ^ 2 := by
      have hcomp := numN_complementary hQ hc hΔ n
      rw [hcf_eq n, hΔ0_eq, hΔ1_eq] at hcomp
      apply mul_left_cancel₀ (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hcf n) (pow_ne_zero 2 hH1_ne))
      rw [hcomp]
      have h1 : C (cf n) * C (lam ^ 2 * (cf n)⁻¹) = (C (lam ^ 2) : R4 K) := by
        rw [← map_mul]; congr 1; field_simp [hcf n]
      simp only [map_neg, map_pow] at h1 ⊢
      linear_combination -(H0 ^ 2 * H1 ^ 2) * h1
    let J : MvPolynomial (Fin 5) K := C (cf 0 / lam ^ 2) * layerGrad P (lagW3 0)
    have hJ_deg : J.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
    have hN'J : numN' P J = H0 ^ 2 := by
      rw [numN'_C_mul', hN'_lag 0, ← mul_assoc, ← map_mul]
      have : cf 0 / lam ^ 2 * (lam ^ 2 * (cf 0)⁻¹) = 1 := by field_simp [hcf 0, hlam]
      rw [this, map_one, one_mul]
    have hGlag (n : Fin 4) : layerGrad P (lagW3 n) = C (lam ^ 2 * (cf n)⁻¹) * J := by
      have h0 : numN' P (layerGrad P (lagW3 n) + C (-(lam ^ 2 * (cf n)⁻¹)) * J) = 0 := by
        rw [numN'_add, numN'_C_mul', hN'_lag n, hN'J, map_neg]; ring
      have h1 := numN'_eq_zero_imp_zero_of_not_dvd hΔ hndvd_psi
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hJ_deg _) h0
      rw [map_neg, neg_mul] at h1; linear_combination h1
    set mJ : K := J.coeff (Finsupp.single 4 1)
    have hmJ_ne : mJ ≠ 0 := by
      intro hm0
      have hm0' : J.coeff (Finsupp.single 4 1) = 0 := hm0
      have hdvd : H1 ∣ H0 ^ 2 := by
        rw [← hN'J, numN', hE_eq, hm0', map_zero, zero_mul, add_zero]
        exact dvd_mul_right H1 _
      exact hH01_not_assoc (assoc_of_dvd_irr hH0_irr hH1_irr.not_isUnit (hH1_prime.dvd_of_dvd_pow hdvd)).symm
    have hr_eq (n : Fin 4) : rCoeff P n = lam ^ 2 * (cf n)⁻¹ * mJ := by
      have hp4 := congrArg (pderiv (4 : Fin 5)) (hGlag n)
      rw [pderiv_4_layerGrad_lagW3 hQ n, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, pderiv_eq_C_of_totalDegree_le_one hJ_deg 4, ← map_mul] at hp4
      exact C_injective _ _ hp4
    -- `exact_upper_mobius` forces all `cf n` equal (`= c`).
    have hcf_const (a b : Fin 4) : cf a = cf b := by
      have hmob := exact_upper_mobius hQ hc hΔ a b
      rw [hGlag a, hGlag b] at hmob
      have hNa := numN_C_mul' P (lam ^ 2 * (cf a)⁻¹) J
      have hNb := numN_C_mul' P (lam ^ 2 * (cf b)⁻¹) J
      rw [hNa, hNb, hr_eq a, hr_eq b] at hmob
      have hrhs :
          C (lam ^ 2 * (cf b)⁻¹ * mJ) * (C (lam ^ 2 * (cf a)⁻¹) * numN P J) -
            C (lam ^ 2 * (cf a)⁻¹ * mJ) * (C (lam ^ 2 * (cf b)⁻¹) * numN P J) = 0 := by
        simp only [map_mul]; ring
      rw [hrhs] at hmob
      have hED := mul_ne_zero (centreE_ne_zero hΔ) (centreD_ne_zero hΔ)
      have hC0 := C_eq_zero.mp ((mul_eq_zero.mp hmob).resolve_left hED)
      have h1 : lam ^ 2 * mJ * ((cf a)⁻¹ - (cf b)⁻¹) = 0 := by linear_combination hC0
      exact inv_injective (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hlam) hmJ_ne)))
    set c : K := cf 0
    have hc_ne : c ≠ 0 := hcf 0
    -- Chain rule gives `H_3 = 4 * lam^2 * c⁻¹ * mJ ≠ 0`.
    have hH3_ne : H.coeff (Finsupp.single 2 1) ≠ 0 := by
      have hp4 : pderiv (4 : Fin 5) (pderiv (3 : Fin 5) (layerPoly P)) = C (4 * (lam ^ 2 * c⁻¹ * mJ)) := by
        rw [pderiv_layerPoly_w3, map_sum]
        have hterm (n : Fin 4) : pderiv 4 (layerGrad P (lagW3 n)) = C (lam ^ 2 * c⁻¹ * mJ) := by
          rw [pderiv_4_layerGrad_lagW3 hQ n, hr_eq n, hcf_const n 0]
        simp [hterm, map_mul, map_ofNat]
      rw [layerPoly_eq_decomp hQ, hα, hβ, hγ] at hp4
      have hmid3 : (3 : Fin 5) = midToFin5 2 := rfl
      rw [hmid3] at hp4
      simp only [map_zero, zero_mul, zero_add, map_add, map_mul, rename_C, Derivation.leibniz,
        pderiv_C, pderiv_X, pderiv_k_mid, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ midToFin5 2),
        Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ midToFin5 2)] at hp4
      simp only [mul_zero, add_zero, zero_add, pderiv_4_mid, Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 4), Pi.single_eq_same] at hp4
      rw [pderiv_eq_C_of_totalDegree_le_one (le_of_eq hHdeg) 2, rename_C] at hp4
      simp only [mul_one, ← map_mul] at hp4
      rw [C_injective _ _ hp4]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam) (inv_ne_zero hc_ne)) hmJ_ne)
    -- Now `numN P (pderiv 1 (layerPoly P)) = 4 * c * H1^2` has `degreeOf 3 = 2`,
    -- whereas directly `numN P (pderiv 1 (layerPoly P))` has `degreeOf 3 = 0`!
    have hNF1_rhs : numN P (pderiv 1 (layerPoly P)) = C (4 * c) * H1 ^ 2 := by
      rw [pderiv_layerPoly_w1]
      have hsum_numN : ∀ (s : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 5) K),
          numN P (∑ n ∈ s, f n) = ∑ n ∈ s, numN P (f n) := by
        intro s f; classical induction s using Finset.induction_on with
        | empty => simp [numN]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, numN_add, ih]
      rw [hsum_numN]
      have hterm (n : Fin 4) : numN P (layerGrad P (single4V n)) = C c * H1 ^ 2 := by
        rw [hcf_eq n, hcf_const n 0]
      simp [hterm, map_mul, map_ofNat, mul_assoc]
    have hH1_deg3 : H1.degreeOf 3 = 1 := by
      have hle : H1.degreeOf 3 ≤ 1 := (degreeOf_le_totalDegree _ _).trans (le_of_eq hH1_deg)
      have hge : 1 ≤ H1.degreeOf 3 := by
        have hc3 : H1.coeff (Finsupp.single 3 1) = H.coeff (Finsupp.single 2 1) := by
          have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
          rw [← hs2]; exact coeff_rename_single_of_injective (Fin.succ_injective 3) H 2
        have hmem : Finsupp.single 3 1 ∈ H1.support := mem_support_iff.mpr (by rw [hc3]; exact hH3_ne)
        simpa using monomial_le_degreeOf 3 hmem
      omega
    have hrhs_deg3 : (C (4 * c) * H1 ^ 2).degreeOf 3 = 2 := by
      have hc4 : (C (4 * c) : R4 K) ≠ 0 := by rw [ne_eq, C_eq_zero]; exact mul_ne_zero (by norm_num) hc_ne
      rw [degreeOf_mul_eq hc4 (pow_ne_zero 2 hH1_ne), degreeOf_C, zero_add,
        sq, degreeOf_mul_eq hH1_ne hH1_ne, hH1_deg3]
    have hlhs_deg3 : (numN P (pderiv 1 (layerPoly P))).degreeOf 3 = 0 := by
      -- Directly compute `pderiv 1 (layerPoly P) = C (lam * H_1) * X 0 + C H_1 * X 4 + rename midToFin5 (pderiv 0 δ)`.
      set H_1 : K := H.coeff (Finsupp.single 0 1)
      have hF1_exp : pderiv 1 (layerPoly P) =
          C (lam * H_1) * X 0 + C H_1 * X 4 + rename midToFin5 (pderiv 0 (layerDelta P)) := by
        rw [layerPoly_eq_decomp hQ, hα, hβ, hγ]
        have hmid1 : (1 : Fin 5) = midToFin5 0 := rfl
        rw [hmid1]
        simp only [map_zero, zero_mul, zero_add, map_add, map_mul, rename_C, Derivation.leibniz,
          pderiv_C, pderiv_X, pderiv_k_mid, smul_eq_mul,
          Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ midToFin5 0),
          Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ midToFin5 0)]
        rw [pderiv_eq_C_of_totalDegree_le_one (le_of_eq hHdeg) 0, rename_C]
        simp only [mul_zero, add_zero, zero_add, H_1]; ring
      have hNF1_exp : numN P (pderiv 1 (layerPoly P)) =
          C lam * (H0 * rename Fin.castSucc (pderiv 0 (layerDelta P)) -
            C H_1 * rename Fin.castSucc (layerDelta P)) := by
        rw [hF1_exp, numN, hD_eq, centrePsiNum, hγ]
        have hc0' : (C (lam * H_1) * X 0 + C H_1 * X 4 +
            rename midToFin5 (pderiv 0 (layerDelta P)) : MvPolynomial (Fin 5) K).coeff (Finsupp.single 0 1) =
            lam * H_1 := by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X,
            coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)]
          have h40 : (Finsupp.single (4 : Fin 5) (1 : ℕ)) ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) h; simp at this
          simp [h40]
        have hev_mid : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K)
            (rename midToFin5 (pderiv 0 (layerDelta P))) = rename Fin.castSucc (pderiv 0 (layerDelta P)) := by
          rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
        rw [hc0']
        simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hev_mid, Matrix.cons_val_zero,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, map_mul, H0]
        ring
      rw [hNF1_exp]
      have h3_cast (q : MvPolynomial (Fin 3) K) : (rename Fin.castSucc q : R4 K).degreeOf 3 = 0 :=
        degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
      have h1 : (H0 * rename Fin.castSucc (pderiv 0 (layerDelta P))).degreeOf 3 ≤ 0 :=
        (degreeOf_mul_le 3 _ _).trans (by rw [h3_cast, h3_cast])
      have h2 : (C H_1 * rename Fin.castSucc (layerDelta P) : R4 K).degreeOf 3 ≤ 0 :=
        (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, h3_cast])
      have h3 : (C lam * (H0 * rename Fin.castSucc (pderiv 0 (layerDelta P)) -
          C H_1 * rename Fin.castSucc (layerDelta P)) : R4 K).degreeOf 3 ≤ 0 :=
        (degreeOf_mul_le 3 (C lam) _).trans
          (by rw [degreeOf_C, zero_add]; exact (degreeOf_sub_le 3 _ _).trans (max_le h1 h2))
      omega
    rw [hNF1_rhs, hrhs_deg3] at hlhs_deg3
    exact absurd hlhs_deg3 (by decide)

/-! ### Section 3–4: `α ≠ 0` with `Δ = L²` (`o1-square-discriminant-reduction.md`) -/

private theorem numN_decomp_alpha_one {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1)
    (G : MvPolynomial (Fin 5) K) :
    numN P G =
      centreD P * (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G -
        C (G.coeff (Finsupp.single 0 1)) * rename Fin.castSucc (layerGamma P)) -
        C (G.coeff (Finsupp.single 0 1)) * centreDelta0 P := by
  simp only [numN, centreD, centrePsiNum, centreDelta0, layerDisc, hα, map_one, one_mul,
    map_sub, map_mul]; ring

private theorem centreD_deg3_alpha_one {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    (centreD P).degreeOf 3 = 1 := by
  rw [centreD, hα, map_one, one_mul]
  have hβ3 : (rename Fin.castSucc (layerBeta P)).degreeOf 3 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
  have hle : (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).degreeOf 3 ≤ 1 :=
    (degreeOf_add_le 3 _ _).trans (max_le (by simp) (by omega))
  have hge : 1 ≤ (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).degreeOf 3 := by
    have hc : (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).coeff (Finsupp.single 3 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)]; simp
    have hmem : Finsupp.single 3 1 ∈ (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).support :=
      mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
    simpa using monomial_le_degreeOf 3 hmem
  omega

private theorem centreE_deg0_alpha_one {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    (centreE P).degreeOf 0 = 1 := by
  rw [centreE, hα, map_one, one_mul]
  have hγ0 : (rename Fin.succ (layerGamma P)).degreeOf 0 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
  have hle : (X 0 + rename Fin.succ (layerGamma P) : R4 K).degreeOf 0 ≤ 1 :=
    (degreeOf_add_le 0 _ _).trans (max_le (by simp) (by omega))
  have hge : 1 ≤ (X 0 + rename Fin.succ (layerGamma P) : R4 K).degreeOf 0 := by
    have hc : (X 0 + rename Fin.succ (layerGamma P) : R4 K).coeff (Finsupp.single 0 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]; simp
    have hmem : Finsupp.single 0 1 ∈ (X 0 + rename Fin.succ (layerGamma P) : R4 K).support :=
      mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
    simpa using monomial_le_degreeOf 0 hmem
  omega

/-- Consequence 1 of (6): if `α = 1`, `Δ = L²`, and `L0 ∣ numN P G`, then `G = C m * U + C k * L`
and `numN P G = L0 * (C k * D - C m * L0)`. -/
private theorem numN_dvd_L0_conseq {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    {L : MvPolynomial (Fin 3) K} (hLdeg : L.totalDegree = 1) (hdisc : layerDisc P = L ^ 2)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hdvd : rename Fin.castSucc L ∣ numN P G) :
    ∃ m k : K, G = C m * layerGrad P top4V + C k * rename midToFin5 L ∧
      numN P G = rename Fin.castSucc L * (C k * centreD P - C m * rename Fin.castSucc L) := by
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hLdeg; exact zero_ne_one hLdeg
  have hΔ : layerDisc P ≠ 0 := by rw [hdisc]; exact pow_ne_zero 2 hL_ne
  let L0 : R4 K := rename Fin.castSucc L
  have hL0_deg : L0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hLdeg]
  have hL0_ne : L0 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hL0_deg; exact zero_ne_one hL0_deg
  have hL0_irr : Irreducible L0 := irreducible_of_totalDegree_eq_one hL0_deg
  have hL0_prime : Prime L0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL0_irr
  have hD_deg : (centreD P).totalDegree = 1 := by
    have hle := totalDegree_centreD_le hQ
    have hge : 1 ≤ (centreD P).totalDegree := by
      rw [← centreD_deg3_alpha_one hα]; exact degreeOf_le_totalDegree _ _
    omega
  have hD_irr : Irreducible (centreD P) := irreducible_of_totalDegree_eq_one hD_deg
  have hL0_not_dvd_D : ¬ L0 ∣ centreD P := by
    intro hd
    obtain ⟨c, _, heq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hD_irr hL0_irr.not_isUnit hd)
    have hL0_3 : L0.degreeOf 3 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
    have hle : (C c * L0).degreeOf 3 ≤ 0 := (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, hL0_3])
    rw [← heq, centreD_deg3_alpha_one hα] at hle; omega
  set m := G.coeff (Finsupp.single 0 1)
  set A := eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G - C m * rename Fin.castSucc (layerGamma P)
  have hN := numN_decomp_alpha_one hα G
  have hΔ0 : centreDelta0 P = L0 ^ 2 := by simp [centreDelta0, hdisc, L0]
  rw [hΔ0] at hN
  have hL0_dvd_DA : L0 ∣ centreD P * A := by
    obtain ⟨w, hw⟩ := hdvd
    exact ⟨w + C m * L0, by linear_combination hw - hN⟩
  have hL0_dvd_A : L0 ∣ A := (hL0_prime.dvd_or_dvd hL0_dvd_DA).resolve_left hL0_not_dvd_D
  have hA_deg : A.totalDegree ≤ 1 := by
    have h1 : (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G).totalDegree ≤ 1 := by
      let ev : MvPolynomial (Fin 5) K →+* R4 K := eval₂Hom C ![0, X 0, X 1, X 2, X 3]
      change (ev G).totalDegree ≤ 1
      rw [eq_affine_of_totalDegree_le_one hG, map_add, map_sum]
      refine (totalDegree_add _ _).trans (max_le (by simp [ev]) ?_)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      simp only [map_mul, ev, coe_eval₂Hom, eval₂_C, eval₂_X]
      refine (totalDegree_C_mul_le _ _).trans ?_; fin_cases i <;> simp
    exact (totalDegree_sub _ _).trans (max_le h1 ((totalDegree_C_mul_le _ _).trans
      ((totalDegree_rename_le _ _).trans (totalDegree_layerGamma_le hQ))))
  obtain ⟨k, hk_eq⟩ : ∃ k : K, A = C k * L0 := by
    obtain ⟨w, hw⟩ := hL0_dvd_A
    by_cases hw0 : w = 0
    · exact ⟨0, by simp [hw, hw0]⟩
    · have h1 := totalDegree_mul_eq hL0_ne hw0; rw [← hw, hL0_deg] at h1
      obtain ⟨k, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp (show w.totalDegree = 0 by omega)
      exact ⟨k, by rw [hw, mul_comm]⟩
  have hN_eq : numN P G = L0 * (C k * centreD P - C m * L0) := by
    change numN P G = centreD P * A - C m * L0 ^ 2 at hN
    rw [hN, hk_eq]; ring
  have hNL : numN P (rename midToFin5 L) = centreD P * L0 := by
    have hc0' : (rename midToFin5 L).coeff (Finsupp.single 0 1) = 0 :=
      coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
    have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 L) = L0 := by
      dsimp only [L0]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
    rw [numN, hc0', map_zero, zero_mul, add_zero, hev]
  have hN0 : numN P (G + C (-1) * (C m * layerGrad P top4V + C k * rename midToFin5 L)) = 0 := by
    rw [numN_add, numN_C_mul', numN_add, numN_C_mul', numN_C_mul', numN_top4V hQ, hΔ0, hNL, hN_eq]
    simp only [map_neg, map_one]; ring
  have hdeg_rhs : (C m * layerGrad P top4V + C k * rename midToFin5 L).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _))
      ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hLdeg))))
  have hG_eq := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ (by rw [hα]; exact one_ne_zero)
    (totalDegree_add_C_mul_le hG hdeg_rhs (-1)) hN0
  simp only [map_neg, map_one, neg_one_mul] at hG_eq
  exact ⟨m, k, by linear_combination hG_eq, hN_eq⟩

/-- Consequence 2 of (6): if `α = 1`, `Δ = L²`, and `numN P G = Q^2` with `Q.totalDegree ≤ 1`,
then `Q = C a * centreD P + C b * L0` and `G = C (a^2) * D_layer + C (2*a*b) * L - C (b^2) * U`. -/
private theorem numN_eq_sq_conseq [IsAlgClosed K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    {L : MvPolynomial (Fin 3) K} (hLdeg : L.totalDegree = 1) (hdisc : layerDisc P = L ^ 2)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    {Q : R4 K} (hQdeg : Q.totalDegree ≤ 1) (hNQ : numN P G = Q ^ 2) :
    ∃ a b : K, Q = C a * centreD P + C b * rename Fin.castSucc L ∧
      G = C (a ^ 2) * layerGrad P bot4V + C (2 * a * b) * rename midToFin5 L +
        C (-(b ^ 2)) * layerGrad P top4V := by
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hLdeg; exact zero_ne_one hLdeg
  have hΔ : layerDisc P ≠ 0 := by rw [hdisc]; exact pow_ne_zero 2 hL_ne
  let L0 : R4 K := rename Fin.castSucc L
  have hΔ0 : centreDelta0 P = L0 ^ 2 := by simp [centreDelta0, hdisc, L0]
  -- Reduce modulo `D` by substituting `x₃ ↦ -β(x₀,x₁,x₂)`.
  let φ : R4 K →+* MvPolynomial (Fin 3) K := eval₂Hom C ![X 0, X 1, X 2, -layerBeta P]
  have hφ_cast (f : MvPolynomial (Fin 3) K) : φ (rename Fin.castSucc f) = f := by
    rw [coe_eval₂Hom, eval₂_rename]
    conv_rhs => rw [← eval₂_C_X f]
    congr 1; funext i; fin_cases i <;> rfl
  have hφ_D : φ (centreD P) = 0 := by
    rw [centreD, hα, map_one, one_mul, map_add, hφ_cast]; simp [φ]
  set m := G.coeff (Finsupp.single 0 1)
  have hφ_sq : φ Q ^ 2 = C (-m) * L ^ 2 := by
    have h1 := congrArg φ hNQ
    rw [numN_decomp_alpha_one hα G, hΔ0, map_sub, map_mul, map_mul, map_pow, hφ_D, zero_mul,
      zero_sub, hφ_cast, map_pow] at h1
    have hφC : φ (C m) = C m := by simp [φ]
    rw [hφC] at h1
    rw [← h1, map_neg]; ring
  obtain ⟨b0, hb0⟩ := IsAlgClosed.exists_pow_nat_eq (-m) (by norm_num : 0 < 2)
  have hfac : (φ Q - C b0 * L) * (φ Q + C b0 * L) = 0 := by
    have : C b0 ^ 2 = (C (-m) : MvPolynomial (Fin 3) K) := by rw [← map_pow, hb0]
    linear_combination hφ_sq - L ^ 2 * this
  obtain ⟨b, hφ_diff⟩ : ∃ b : K, φ (Q - C b * L0) = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨b0, by rw [map_sub, map_mul, show φ (C b0) = C b0 by simp [φ], hφ_cast]; exact h1⟩
    · exact ⟨-b0, by rw [map_sub, map_mul, show φ (C (-b0)) = C (-b0) by simp [φ], hφ_cast, map_neg]; linear_combination h2⟩
  -- Any affine `R = Q - C b * L0` with `φ R = 0` equals `C a * centreD P` (where `a = R.coeff (single 3 1)`).
  let R : R4 K := Q - C b * L0
  have hR_deg : R.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le hQdeg ((totalDegree_C_mul_le _ _).trans
      ((totalDegree_rename_le _ _).trans (le_of_eq hLdeg))))
  set a : K := R.coeff (Finsupp.single 3 1)
  have hR_eq : R = C a * centreD P := by
    have hsplit := totalDegree_le_one_eq_add_C_mul_X_last hR_deg
    have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
    rw [hlast] at hsplit
    let R0 : MvPolynomial (Fin 3) K := eval₂ C (Fin.snoc X 0) R
    have hR_form : R = rename Fin.castSucc R0 + C a * X 3 := hsplit
    have hφR0 : R0 - C a * layerBeta P = 0 := by
      have h1 := hφ_diff
      change φ R = 0 at h1
      rw [hR_form, map_add, map_mul, hφ_cast] at h1
      simp only [φ, coe_eval₂Hom, eval₂_C, eval₂_X, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h1
      linear_combination h1
    have hR0_eq : R0 = C a * layerBeta P := sub_eq_zero.mp hφR0
    rw [hR_form, hR0_eq, centreD, hα, map_one, one_mul, map_mul, rename_C]; ring
  have hQ_eq : Q = C a * centreD P + C b * L0 := by
    change Q - C b * L0 = C a * centreD P at hR_eq; linear_combination hR_eq
  -- Reconstruct `G` by injectivity of `numN P`.
  have hNL : numN P (rename midToFin5 L) = centreD P * L0 := by
    have hc0' : (rename midToFin5 L).coeff (Finsupp.single 0 1) = 0 :=
      coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
    have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 L) = L0 := by
      dsimp only [L0]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
    rw [numN, hc0', map_zero, zero_mul, add_zero, hev]
  let Grhs : MvPolynomial (Fin 5) K :=
    C (a ^ 2) * layerGrad P bot4V + C (2 * a * b) * rename midToFin5 L +
      C (-(b ^ 2)) * layerGrad P top4V
  have hGrhs_deg : Grhs.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _))
      ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hLdeg)))))
      ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)))
  have hN0 : numN P (G + C (-1) * Grhs) = 0 := by
    rw [numN_add, numN_C_mul', hNQ, hQ_eq]
    dsimp only [Grhs]
    rw [numN_add, numN_add, numN_C_mul', numN_C_mul', numN_C_mul',
      numN_bot4V hQ, hNL, numN_top4V hQ, hΔ0]
    simp only [map_neg, map_one, map_mul, map_pow, map_ofNat]
    ring
  have h0 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ (by rw [hα]; exact one_ne_zero)
    (totalDegree_add_C_mul_le hG hGrhs_deg (-1)) hN0
  simp only [map_neg, map_one, neg_one_mul] at h0
  exact ⟨a, b, hQ_eq, by linear_combination h0⟩

/-- All-Type-B subcase (`§3.5 + §4`) for `α = 1` and `Δ = L²`: when every singleton numerator has
the form `C (cf n) * L1 ^ 2`, we construct a 2×2 matrix `M`, show `N[G_v] = c^v * Pk (weight v)^2`,
and extract a regular proportional-gradient pair from an eigenvector of `M`. -/
private theorem exists_regularPropGradPair_of_alpha_one_square_all_B [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1)
    {L : MvPolynomial (Fin 3) K} (hLdeg : L.totalDegree = 1) (hdisc : layerDisc P = L ^ 2)
    (hE_deg : (centreE P).totalDegree = 1)
    (hpair_from_centre : ∀ (y : Fin 4 → K) (ω : K),
      eval y (centreD P) ≠ 0 → eval y (centreE P) ≠ 0 → eval y (rename Fin.castSucc L) ≠ 0 →
      (∀ v : Vertex 4,
        eval y (numN' P (layerGrad P v)) / eval y (centreE P) =
          ω * (eval y (numN P (layerGrad P v)) / eval y (centreD P))) →
      HasRegularPropGradPair P)
    (cf : Fin 4 → K) (hcf : ∀ n : Fin 4, cf n ≠ 0)
    (hcf_eq : ∀ n : Fin 4, numN P (layerGrad P (single4V n)) = C (cf n) * rename Fin.succ L ^ 2) :
    HasRegularPropGradPair P := by
  have hα_ne : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hLdeg; exact zero_ne_one hLdeg
  have hΔ : layerDisc P ≠ 0 := by rw [hdisc]; exact pow_ne_zero 2 hL_ne
  let L0 : R4 K := rename Fin.castSucc L
  let L1 : R4 K := rename Fin.succ L
  have hL0_deg : L0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hLdeg]
  have hL1_deg : L1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hLdeg]
  have hL0_ne : L0 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hL0_deg; exact zero_ne_one hL0_deg
  have hL1_ne : L1 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hL1_deg; exact zero_ne_one hL1_deg
  have hL01_not_assoc : ¬ Associated L0 L1 := not_associated_shift_fin3 hLdeg
  have hΔ0 : centreDelta0 P = L0 ^ 2 := by simp [centreDelta0, hdisc, L0]
  have hΔ1 : centreDelta1 P = L1 ^ 2 := by simp [centreDelta1, hdisc, L1]
  -- Apply Consequence 2 to `l_1 := C (cf 0)⁻¹ * layerGrad P (single4V 0)` with `numN P l_1 = L1^2`.
  let l1 : MvPolynomial (Fin 5) K := C (cf 0)⁻¹ * layerGrad P (single4V 0)
  have hl1_deg : l1.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
  have hNl1 : numN P l1 = L1 ^ 2 := by
    rw [numN_C_mul', hcf_eq 0, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcf 0), map_one, one_mul]
  obtain ⟨a, b, hL1_lin, hl1_eq⟩ := numN_eq_sq_conseq hQ hα hLdeg hdisc hl1_deg (le_of_eq hL1_deg) hNl1
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero, zero_mul, zero_add] at hL1_lin
    have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, map_zero, zero_mul] at hL1_lin; exact hL1_ne hL1_lin
    exact hL01_not_assoc (associated_iff_exists_C_mul.mpr ⟨b, hb_ne, hL1_lin⟩)
  have hGn_eq (n : Fin 4) : layerGrad P (single4V n) = C (cf n) * l1 := by
    have h0 : numN P (layerGrad P (single4V n) + C (-cf n) * l1) = 0 := by
      rw [numN_add, numN_C_mul', hcf_eq n, hNl1, map_neg]; ring
    have h1 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
      (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hl1_deg _) h0
    rw [map_neg, neg_mul] at h1; linear_combination h1
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hl1_D : l1 = C (a ^ 2) * layerGrad P bot4V := by
      rw [hl1_eq, hb0]; simp
    have hN'l1_D : numN' P l1 = C (-a ^ 2) * L1 ^ 2 := by
      rw [hl1_D, numN'_C_mul', numN'_bot4V hQ, hΔ1, map_neg]; ring
    have hall_D : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k →
        ∃ d : K, layerGrad P v = C d * layerGrad P bot4V := by
      intro k; induction k with
      | zero =>
        intro v hv
        have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hv)
        exact ⟨1, by rw [hv0, map_one, one_mul]⟩
      | succ k ih =>
        intro v hv
        obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
          by_contra hnone
          have h0 : v = bot4V := by funext i; exact Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, ht⟩
          rw [h0] at hv
          have h0w : weight bot4V = 0 := by decide
          omega
        let u : Vertex 4 := Function.update v n false
        have hun : u n = false := by simp [u]
        have hins : insert4V n u = v := by
          funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
        have huw : weight u = k := by
          have hset : Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true) =
              insert n (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hi : i = n
            · subst hi; simp [insert4V]
            · simp [insert4V, hi]
          have h1 : weight (insert4V n u) = weight u + 1 := by
            change (Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true)).card =
              (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)).card + 1
            rw [hset, Finset.card_insert_of_notMem (by simp [hun])]
          rw [hins, hv] at h1; omega
        obtain ⟨du, hgu⟩ := ih u huw
        have hfj := numN_first_jet hQ hc hΔ u n hun
        rw [hins, hgu, numN'_C_mul', numN'_bot4V hQ, hcf_eq n, hΔ1] at hfj
        have hNv : numN P (layerGrad P v) = C (du * cf n) * L1 ^ 2 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hL1_ne)
          simp only [map_mul] at hfj ⊢; linear_combination hfj
        have hL1_aD : L1 = C a * centreD P := by rw [hL1_lin, hb0, map_zero, zero_mul, add_zero]
        have h0 : numN P (layerGrad P v + C (-(du * cf n * a ^ 2)) * layerGrad P bot4V) = 0 := by
          rw [numN_add, numN_C_mul', hNv, numN_bot4V hQ, hL1_aD]
          simp only [map_neg, map_mul, map_pow]; ring
        have hres := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
          (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) (totalDegree_layerGrad_le hQ _) _) h0
        rw [map_neg, neg_mul] at hres
        exact ⟨du * cf n * a ^ 2, by linear_combination hres⟩
    obtain ⟨d, hd⟩ := hall_D 4 top4V (by decide)
    have hp0 := congrArg (pderiv (0 : Fin 5)) hd
    rw [layerGrad_top4V hQ, layerGrad_bot4V hQ, hα, map_one, one_mul, one_mul, Derivation.leibniz,
      pderiv_C, map_add, map_add, pderiv_X, pderiv_X, pderiv_0_mid, pderiv_0_mid] at hp0
    simp at hp0
  -- Pair `(0, 1)`: `N_{01} = c0 c1 (a L1 - b E)^2`, so Consequence 2 gives `E = e L0 + f D`.
  have hN'L : numN' P (rename midToFin5 L) = centreE P * L1 := by
    have hc4' : (rename midToFin5 L).coeff (Finsupp.single 4 1) = 0 :=
      coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
    have hev : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 L) = L1 := by
      dsimp only [L1]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
    rw [numN', hc4', map_zero, zero_mul, add_zero, hev]
  have hN'l1 : numN' P l1 = -(C a * L1 - C b * centreE P) ^ 2 := by
    rw [hl1_eq, numN'_add, numN'_add, numN'_C_mul', numN'_C_mul', numN'_C_mul',
      numN'_bot4V hQ, hN'L, numN'_top4V hQ, hΔ1]
    simp only [map_neg, map_mul, map_pow, map_ofNat]; ring
  have hN01 : numN P (C (cf 0 * cf 1)⁻¹ * layerGrad P (insert4V 1 (single4V 0))) =
      (C a * L1 - C b * centreE P) ^ 2 := by
    have hfj := numN_first_jet hQ hc hΔ (single4V 0) 1 (by decide)
    rw [hGn_eq 0, numN'_C_mul', hN'l1, hcf_eq 1, hΔ1] at hfj
    rw [numN_C_mul']
    apply mul_left_cancel₀ (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero (hcf 0) (hcf 1))
      (pow_ne_zero 2 hL1_ne))
    have hinv : C (cf 0 * cf 1) * C (cf 0 * cf 1)⁻¹ = (1 : R4 K) := by
      rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero (hcf 0) (hcf 1)), map_one]
    simp only [map_mul] at hfj hinv ⊢
    linear_combination hfj + L1 ^ 2 * numN P (layerGrad P (insert4V 1 (single4V 0))) * hinv
  have hQ01_deg : (C a * L1 - C b * centreE P).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans (le_of_eq hL1_deg))
      ((totalDegree_C_mul_le _ _).trans (le_of_eq hE_deg)))
  obtain ⟨u2, v2, hQ01_lin, _⟩ := numN_eq_sq_conseq hQ hα hLdeg hdisc
    ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)) hQ01_deg hN01
  set e : K := (a * b - v2) / b
  set f : K := (a ^ 2 - u2) / b
  have hE_lin : centreE P = C e * L0 + C f * centreD P := by
    apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact hb_ne : (C b : R4 K) ≠ 0)
    have he1 : C b * C e = (C (a * b - v2) : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hb_ne]
    have hf1 : C b * C f = (C (a ^ 2 - u2) : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hb_ne]
    have h1 : C b * centreE P = C a * (C a * centreD P + C b * L0) - (C u2 * centreD P + C v2 * L0) := by
      rw [← hL1_lin, ← hQ01_lin]; ring
    simp only [map_sub, map_mul, map_pow] at he1 hf1
    linear_combination h1 - L0 * he1 - centreD P * hf1
  -- Comparing `X 0` coefficients in `L1 = a D + b L0` and `E = e L0 + f D` gives `a e - b f ≠ 0`!
  have hdet_ne : a * e - b * f ≠ 0 := by
    have h1 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) hL1_lin
    have h2 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) hE_lin
    have hL1_0 : L1.coeff (Finsupp.single 0 1) = 0 :=
      coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
    have hE_0 : (centreE P).coeff (Finsupp.single 0 1) = 1 := by
      rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]; simp
    rw [hL1_0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul] at h1
    rw [hE_0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul] at h2
    have h3 : (a * e - b * f) * L0.coeff (Finsupp.single 0 1) = a := by
      linear_combination a * h2.symm - f * h1.symm
    intro h0; rw [h0, zero_mul] at h3; exact ha_ne h3.symm
  -- Define the 2×2 matrix `M = ![![-e, -f], ![b, a]]` and `Pk k = (M^k)_{1,0} L0 + (M^k)_{1,1} D`.
  let M : Matrix (Fin 2) (Fin 2) K := ![![-e, -f], ![b, a]]
  have hM_det : M.det ≠ 0 := by
    have : M.det = -(a * e - b * f) := by
      rw [Matrix.det_fin_two]; simp [M]; ring
    rw [this]; exact neg_ne_zero.mpr hdet_ne
  let Pk : ℕ → R4 K := fun k ↦ C ((M ^ k) 1 0) * L0 + C ((M ^ k) 1 1) * centreD P
  have hP0 : Pk 0 = centreD P := by simp [Pk]
  have hDF : toFF4 (centreD P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hEF : toFF4 (centreE P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hL1F : toFF4 L1 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hL1_ne
  have hls_C (r : K) : layerShift hΔ (toFF4 (C r)) = toFF4 (C r) := by
    rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom, eval₂_C]; rfl
  have hsL0 : layerShift hΔ (toFF4 L0) = toFF4 L1 := by
    rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom]
    dsimp only [L0, L1]
    rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  have hsD : layerShift hΔ (toFF4 (centreD P)) = -(toFF4 L1 ^ 2) / toFF4 (centreE P) := by
    rw [layerShift_toFF4, shiftPolyHom_centreD hΔ, hΔ1, map_pow]
  have hs_Pk (k : ℕ) :
      layerShift hΔ (toFF4 (Pk k) / toFF4 (centreD P)) =
        toFF4 (Pk (k + 1)) / toFF4 L1 := by
    have hs_r : layerShift hΔ (toFF4 L0 / toFF4 (centreD P)) = -toFF4 (centreE P) / toFF4 L1 := by
      rw [map_div₀, hsL0, hsD, div_div_eq_mul_div, sq,
        div_eq_div_iff (neg_ne_zero.mpr (mul_ne_zero hL1F hL1F)) hL1F]
      ring
    have hPk_div : toFF4 (Pk k) / toFF4 (centreD P) =
        toFF4 (C ((M ^ k) 1 0)) * (toFF4 L0 / toFF4 (centreD P)) + toFF4 (C ((M ^ k) 1 1)) := by
      rw [div_eq_iff hDF, add_mul, mul_assoc, div_mul_cancel₀ _ hDF]
      exact ((toFF4 (K := K)).map_add _ _).trans
        (congrArg₂ (· + ·) ((toFF4 (K := K)).map_mul _ _) ((toFF4 (K := K)).map_mul _ _))
    rw [hPk_div, (layerShift hΔ).map_add, (layerShift hΔ).map_mul, hls_C, hls_C, hs_r]
    have hMsucc : M ^ (k + 1) = M ^ k * M := pow_succ M k
    have h10 : (M ^ (k + 1)) 1 0 = (M ^ k) 1 0 * (-e) + (M ^ k) 1 1 * b := by
      rw [hMsucc, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [M]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h11 : (M ^ (k + 1)) 1 1 = (M ^ k) 1 0 * (-f) + (M ^ k) 1 1 * a := by
      rw [hMsucc, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [M]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlin_alg (m10 m11 : K) :
        C m10 * (-centreE P) + C m11 * L1 =
          C (m10 * (-e) + m11 * b) * L0 + C (m10 * (-f) + m11 * a) * centreD P := by
      rw [hE_lin, hL1_lin]
      dsimp only [L0]
      simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_neg]
      ring
    have hPk_step :
        C ((M ^ k) 1 0) * (-centreE P) + C ((M ^ k) 1 1) * L1 = Pk (k + 1) := by
      dsimp only [Pk]; rw [h10, h11]; exact hlin_alg _ _
    rw [eq_div_iff hL1F, add_mul, mul_assoc, div_mul_cancel₀ _ hL1F, ← hPk_step]
    rw [(toFF4 (K := K)).map_add, (toFF4 (K := K)).map_mul, (toFF4 (K := K)).map_mul, (toFF4 (K := K)).map_neg]
  -- By induction on weight `k`: `N[G_v] = c^v * Pk k ^ 2` for every `v` of weight `k`!
  let cprod : Vertex 4 → K := fun v ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ v i = true), cf i
  have hcprod_ne (v : Vertex 4) : cprod v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hcf i
  have hall_Pk : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k →
      numN P (layerGrad P v) = C (cprod v) * Pk k ^ 2 := by
    intro k; induction k with
    | zero =>
      intro v hv
      have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hv)
      subst hv0
      have hflt : Finset.univ.filter (fun i : Fin 4 ↦ bot4V i = true) = ∅ := by ext i; simp [bot4V]
      simp [cprod, hflt, numN_bot4V hQ, hP0]
    | succ k ih =>
      intro v hv
      obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
        by_contra hnone
        have h0 : v = bot4V := by funext i; exact Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, ht⟩
        rw [h0] at hv
        have h0w : weight bot4V = 0 := by decide
        omega
      let u : Vertex 4 := Function.update v n false
      have hun : u n = false := by simp [u]
      have hins : insert4V n u = v := by
        funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
      have hset : Finset.univ.filter (fun i : Fin 4 ↦ v i = true) =
          insert n (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hi : i = n
        · subst hi; simp [hvn]
        · simp [u, hi]
      have huw : weight u = k := by
        change (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)).card = k
        change (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)).card = k + 1 at hv
        rw [hset, Finset.card_insert_of_notMem (by simp [hun])] at hv; omega
      have hcp : cprod v = cf n * cprod u := by
        dsimp only [cprod]; rw [hset, Finset.prod_insert (by simp [hun])]
      have hNu := ih u huw
      have hN'u : toFF4 (numN' P (layerGrad P u)) / toFF4 (centreE P) =
          -(toFF4 (C (cprod u)) * toFF4 (Pk (k + 1)) ^ 2) / toFF4 (centreE P) := by
        rw [← layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ u), hNu]
        have hrew : toFF4 (C (cprod u) * Pk k ^ 2) / toFF4 (centreD P) =
            toFF4 (C (cprod u)) * toFF4 (centreD P) * (toFF4 (Pk k) / toFF4 (centreD P)) ^ 2 := by
          rw [(toFF4 (K := K)).map_mul, (toFF4 (K := K)).map_pow]; field_simp [hDF]
        rw [hrew, (layerShift hΔ).map_mul, (layerShift hΔ).map_mul, (layerShift hΔ).map_pow,
          hls_C, hsD, hs_Pk k]
        field_simp [hEF, hL1F]
      have hfj := congrArg (toFF4 (K := K)) (numN_first_jet hQ hc hΔ u n hun)
      rw [hins, hcf_eq n, hΔ1] at hfj
      simp only [RingHom.map_mul, RingHom.map_neg, RingHom.map_pow] at hfj
      change toFF4 (numN' P (layerGrad P u)) * (toFF4 (C (cf n)) * toFF4 L1 ^ 2) =
        -toFF4 L1 ^ 2 * toFF4 (numN P (layerGrad P v)) at hfj
      apply toFF4_injective
      simp only [RingHom.map_mul, RingHom.map_pow, hcp]
      field_simp [hEF] at hN'u
      apply mul_left_cancel₀ (pow_ne_zero 2 hL1F)
      linear_combination hfj - toFF4 (C (cf n)) * toFF4 L1 ^ 2 * hN'u
  -- At `v = top4V` (`k = 4`): `-L0^2 = C (cprod top4V) * (Pk 4)^2`, forcing `(M^4) 1 1 = 0`!
  have htop4 := hall_Pk 4 top4V (by decide)
  rw [numN_top4V hQ, hΔ0] at htop4
  have hM4_11 : (M ^ 4) 1 1 = 0 := by
    by_contra hne
    have hPk4_deg3 : (Pk 4).degreeOf 3 = 1 := by
      have hL0_3 : L0.degreeOf 3 = 0 :=
        degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
      have h1 : (C ((M ^ 4) 1 0) * L0 : R4 K).degreeOf 3 ≤ 0 :=
        (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, hL0_3])
      have h2 : (C ((M ^ 4) 1 1) * centreD P : R4 K).degreeOf 3 = 1 := by
        rw [degreeOf_mul_eq (by rw [ne_eq, C_eq_zero]; exact hne) (centreD_ne_zero hΔ),
          degreeOf_C, zero_add, centreD_deg3_alpha_one hα]
      have hle : (Pk 4).degreeOf 3 ≤ 1 :=
        (degreeOf_add_le 3 (C ((M ^ 4) 1 0) * L0) (C ((M ^ 4) 1 1) * centreD P)).trans
          (max_le (by omega) (le_of_eq h2))
      have hge : 1 ≤ (Pk 4).degreeOf 3 := by
        by_contra hlt
        have h0 : (Pk 4).degreeOf 3 = 0 := by omega
        have : (C ((M ^ 4) 1 1) * centreD P : R4 K).degreeOf 3 ≤ 0 := by
          have : C ((M ^ 4) 1 1) * centreD P = Pk 4 - C ((M ^ 4) 1 0) * L0 := by simp [Pk]
          rw [this]; exact (degreeOf_sub_le 3 _ _).trans (max_le (by omega) h1)
        omega
      omega
    have hPk4_ne : Pk 4 ≠ 0 := by intro h0; rw [h0, degreeOf_zero] at hPk4_deg3; exact zero_ne_one hPk4_deg3
    have hrhs_3 : (C (cprod top4V) * Pk 4 ^ 2).degreeOf 3 = 2 := by
      rw [degreeOf_mul_eq (by rw [ne_eq, C_eq_zero]; exact hcprod_ne top4V) (pow_ne_zero 2 hPk4_ne),
        degreeOf_C, zero_add, sq, degreeOf_mul_eq hPk4_ne hPk4_ne, hPk4_deg3]
    have hlhs_3 : (-L0 ^ 2 : R4 K).degreeOf 3 = 0 := by
      have hL0_3 : L0.degreeOf 3 = 0 :=
        degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
      rw [degreeOf_neg, sq, degreeOf_mul_eq hL0_ne hL0_ne, hL0_3]
    rw [← htop4, hlhs_3] at hrhs_3
    exact absurd hrhs_3 (by decide)
  -- §4: Pick an eigenvector `v ≠ 0` of `M` over `[IsAlgClosed K]` with eigenvalue `μ ≠ 0`.
  let Tlin : Module.End K (Fin 2 → K) := Matrix.toLin' M
  obtain ⟨μ, hμ_ev⟩ := Module.End.exists_eigenvalue Tlin
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ_ev
  have hMw : Matrix.mulVec M w = μ • w := Module.End.mem_eigenspace_iff.mp hw_mem
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hMw
    have h1 : Matrix.mulVec M⁻¹ (Matrix.mulVec M w) = 0 := by rw [hMw, Matrix.mulVec_zero]
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] at h1
    exact hw_ne h1
  have hw1_ne : w 1 ≠ 0 := by
    intro hw1
    have h1 := congrFun hMw 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, hw1, mul_zero,
      add_zero] at h1
    have hw0 : w 0 = 0 := (mul_eq_zero.mp h1).resolve_left hb_ne
    exact hw_ne (by funext i; fin_cases i <;> assumption)
  set ρ : K := w 0 / w 1
  have hMρ : Matrix.mulVec M ![ρ, 1] = μ • ![ρ, 1] := by
    have hw_eq : w = w 1 • ![ρ, 1] := by
      funext i; fin_cases i
      · simp [ρ, mul_div_cancel₀ _ hw1_ne]
      · simp
    rw [hw_eq, Matrix.mulVec_smul, smul_comm] at hMw
    exact smul_right_injective (Fin 2 → K) hw1_ne hMw
  have hMpow_ρ : ∀ k : ℕ, Matrix.mulVec (M ^ k) ![ρ, 1] = μ ^ k • ![ρ, 1] := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMρ, smul_smul, pow_succ]
  have hρ_ne : ρ ≠ 0 := by
    intro hρ0
    have h4 := congrFun (hMpow_ρ 4) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hρ0, hM4_11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, mul_one] at h4
    exact pow_ne_zero 4 hμ_ne h4.symm
  have hMρ0 : -e * ρ - f = μ * ρ := by
    have h0 := congrFun hMρ 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    linear_combination h0
  -- Pick a point `y : Fin 4 → K` with `eval y L0 = ρ` and `eval y (centreD P) = 1`!
  obtain ⟨z3, hz3⟩ : ∃ z3 : Fin 3 → K, eval z3 L = ρ := by
    have haff := eq_affine_of_totalDegree_le_one (le_of_eq hLdeg)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, L.coeff (Finsupp.single j 1) ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hLc : L = C (L.coeff 0) := by
        rw [haff, Fin.sum_univ_three]; simp [hnone 0, hnone 1, hnone 2]
      rw [hLc, totalDegree_C] at hLdeg; exact zero_ne_one hLdeg
    refine ⟨Function.update 0 j ((ρ - L.coeff 0) / L.coeff (Finsupp.single j 1)), ?_⟩
    conv_lhs => arg 2; rw [haff]
    rw [map_add, eval_C, map_sum, Finset.sum_eq_single j]
    · simp only [map_mul, eval_C, eval_X, Function.update_self]
      rw [mul_div_cancel₀ _ hj]; ring
    · intro k _ hkj; simp [hkj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  let y : Fin 4 → K := ![z3 0, z3 1, z3 2, 1 - eval z3 (layerBeta P)]
  have hy_cast (q : MvPolynomial (Fin 3) K) : eval y (rename Fin.castSucc q) = eval z3 q := by
    rw [eval_rename]
    have hfn : y ∘ Fin.castSucc = z3 := by funext i; fin_cases i <;> rfl
    rw [hfn]
  have hy_L0 : eval y L0 = ρ := by rw [hy_cast]; exact hz3
  have hy_D : eval y (centreD P) = 1 := by
    rw [centreD, hα, map_one, one_mul, map_add, eval_X, hy_cast]
    change 1 - eval z3 (layerBeta P) + eval z3 (layerBeta P) = 1; ring
  have hy_E : eval y (centreE P) = -(μ * ρ) := by
    rw [hE_lin, map_add, map_mul, map_mul, eval_C, eval_C, hy_L0, hy_D]; linear_combination -hMρ0
  have hy_Pk (k : ℕ) : eval y (Pk k) = μ ^ k := by
    dsimp only [Pk]
    rw [map_add, map_mul, map_mul, eval_C, eval_C, hy_L0, hy_D, mul_one]
    have hk := congrFun (hMpow_ρ k) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one] at hk
    exact hk
  refine hpair_from_centre y (μ / ρ) (by rw [hy_D]; exact one_ne_zero)
    (by rw [hy_E]; exact neg_ne_zero.mpr (mul_ne_zero hμ_ne hρ_ne))
    (by rw [hy_L0]; exact hρ_ne) (fun v ↦ ?_)
  set k := weight v
  have hNv := hall_Pk k v rfl
  have hN'v : numN' P (layerGrad P v) = -(C (cprod v) * Pk (k + 1) ^ 2) := by
    apply toFF4_injective
    have h1 := layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ v)
    rw [hNv] at h1
    have hrew : toFF4 (C (cprod v) * Pk k ^ 2) / toFF4 (centreD P) =
        toFF4 (C (cprod v)) * toFF4 (centreD P) * (toFF4 (Pk k) / toFF4 (centreD P)) ^ 2 := by
      rw [(toFF4 (K := K)).map_mul, (toFF4 (K := K)).map_pow]; field_simp [hDF]
    rw [hrew, (layerShift hΔ).map_mul, (layerShift hΔ).map_mul, (layerShift hΔ).map_pow,
      hls_C, hsD, hs_Pk k] at h1
    rw [(toFF4 (K := K)).map_neg, (toFF4 (K := K)).map_mul, (toFF4 (K := K)).map_pow]
    field_simp [hEF, hL1F] at h1
    linear_combination -h1
  rw [hN'v, hNv, map_neg, map_mul, map_mul, map_pow, map_pow, eval_C, hy_Pk (k + 1), hy_Pk k,
    hy_E, hy_D, pow_succ]
  field_simp [hμ_ne, hρ_ne]; ring

/-- Main normalized theorem for `α = 1` and `Δ = L²` (`o1-square-discriminant-reduction.md` §§3–4). -/
private theorem exists_regularPropGradPair_of_alpha_one_square [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1)
    {L : MvPolynomial (Fin 3) K} (hLdeg : L.totalDegree = 1) (hdisc : layerDisc P = L ^ 2) :
    HasRegularPropGradPair P := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hα_ne : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hLdeg; exact zero_ne_one hLdeg
  have hΔ : layerDisc P ≠ 0 := by rw [hdisc]; exact pow_ne_zero 2 hL_ne
  let L0 : R4 K := rename Fin.castSucc L
  let L1 : R4 K := rename Fin.succ L
  have hL0_deg : L0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hLdeg]
  have hL1_deg : L1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hLdeg]
  have hL0_ne : L0 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hL0_deg; exact zero_ne_one hL0_deg
  have hL1_ne : L1 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hL1_deg; exact zero_ne_one hL1_deg
  have hL0_irr : Irreducible L0 := irreducible_of_totalDegree_eq_one hL0_deg
  have hL1_irr : Irreducible L1 := irreducible_of_totalDegree_eq_one hL1_deg
  have hL0_prime : Prime L0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL0_irr
  have hL1_prime : Prime L1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL1_irr
  have hL01_not_assoc : ¬ Associated L0 L1 := not_associated_shift_fin3 hLdeg
  have hΔ0 : centreDelta0 P = L0 ^ 2 := by simp [centreDelta0, hdisc, L0]
  have hΔ1 : centreDelta1 P = L1 ^ 2 := by simp [centreDelta1, hdisc, L1]
  have hD_deg : (centreD P).totalDegree = 1 := by
    have hle := totalDegree_centreD_le hQ
    have hge : 1 ≤ (centreD P).totalDegree := by
      rw [← centreD_deg3_alpha_one hα]; exact degreeOf_le_totalDegree _ _
    omega
  have hE_deg : (centreE P).totalDegree = 1 := by
    have hle := totalDegree_centreE_le hQ
    have hge : 1 ≤ (centreE P).totalDegree := by
      rw [← centreE_deg0_alpha_one hα]; exact degreeOf_le_totalDegree _ _
    omega
  have hD_irr : Irreducible (centreD P) := irreducible_of_totalDegree_eq_one hD_deg
  have hE_irr : Irreducible (centreE P) := irreducible_of_totalDegree_eq_one hE_deg
  have hL1_not_dvd_E : ¬ L1 ∣ centreE P := by
    intro hd
    obtain ⟨c, _, heq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hE_irr hL1_irr.not_isUnit hd)
    have hL1_0 : L1.degreeOf 0 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
    have hle : (C c * L1).degreeOf 0 ≤ 0 := (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hL1_0])
    rw [← heq, centreE_deg0_alpha_one hα] at hle; omega
  have hL0_not_dvd_D : ¬ L0 ∣ centreD P := by
    intro hd
    obtain ⟨c, _, heq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hD_irr hL0_irr.not_isUnit hd)
    have hL0_3 : L0.degreeOf 3 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
    have hle : (C c * L0).degreeOf 3 ≤ 0 := (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, hL0_3])
    rw [← heq, centreD_deg3_alpha_one hα] at hle; omega
  -- Every singleton numerator is Type A (`c L0^2`), Type M (`c L0 L1`), or Type B (`c L1^2`).
  have hsing_tri (n : Fin 4) :
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L0 ^ 2) ∨
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L0 * L1) ∨
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L1 ^ 2) := by
    have hcomp := numN_complementary hQ hc hΔ n
    rw [hΔ0, hΔ1] at hcomp
    exact dvd_sq_mul_sq_trichotomy hL0_deg hL1_deg hL01_not_assoc one_ne_zero
      (totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ _))
      (totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ _))
      (by simpa [map_one, one_mul] using hcomp)
  -- §3.1: Exclude Type A.
  have hno_typeA (i : Fin 4) {ci : K} (hci : ci ≠ 0)
      (hi : numN P (layerGrad P (single4V i)) = C ci * L0 ^ 2) : False := by
    have hGi : layerGrad P (single4V i) = C (-ci) * layerGrad P top4V := by
      have hN0 : numN P (layerGrad P (single4V i) + C ci * layerGrad P top4V) = 0 := by
        rw [numN_add, numN_C_mul', hi, numN_top4V hQ, hΔ0]; ring
      have h0 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) (totalDegree_layerGrad_le hQ _) ci) hN0
      rw [map_neg, neg_mul]; linear_combination h0
    have hN'i : numN' P (layerGrad P (single4V i)) = C (-ci) * centreE P ^ 2 := by
      rw [hGi, numN'_C_mul', numN'_top4V hQ]
    -- Every `j ≠ i` must be Type B (`L1^2`).
    have hj_typeB (j : Fin 4) (hij : j ≠ i) :
        ∃ cj : K, cj ≠ 0 ∧ numN P (layerGrad P (single4V j)) = C cj * L1 ^ 2 := by
      have hfj := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, hij])
      rw [hN'i, hΔ1] at hfj
      have hL1_not_c : ¬ L1 ∣ C (-ci) := fun hd ↦ hL1_irr.not_isUnit
        (isUnit_of_dvd_unit hd (isUnit_mvPolynomial_iff.mpr ⟨-ci, neg_ne_zero.mpr hci, rfl⟩))
      have hL1_not_L0 : ¬ L1 ∣ L0 := fun hd ↦ hL01_not_assoc (assoc_of_dvd_irr hL0_irr hL1_irr.not_isUnit hd).symm
      rcases hsing_tri j with ⟨cj, hcj, hjA⟩ | ⟨cj, hcj, hjM⟩ | hB
      · exfalso
        rw [hjA] at hfj
        have hdvd : L1 ∣ C (-ci) * centreE P ^ 2 * (C cj * L0 ^ 2) :=
          ⟨-L1 * numN P (layerGrad P (insert4V j (single4V i))), by linear_combination hfj⟩
        rcases hL1_prime.dvd_or_dvd hdvd with h1 | h2
        · rcases hL1_prime.dvd_or_dvd h1 with hc1 | hE2
          · exact hL1_not_c hc1
          · exact hL1_not_dvd_E (hL1_prime.dvd_of_dvd_pow hE2)
        · rcases hL1_prime.dvd_or_dvd h2 with hc2 | hL02
          · exact hL1_irr.not_isUnit (isUnit_of_dvd_unit hc2 (isUnit_mvPolynomial_iff.mpr ⟨cj, hcj, rfl⟩))
          · exact hL1_not_L0 (hL1_prime.dvd_of_dvd_pow hL02)
      · exfalso
        rw [hjM] at hfj
        have h1 : C (-ci) * centreE P ^ 2 * (C cj * L0) = -L1 * numN P (layerGrad P (insert4V j (single4V i))) :=
          mul_right_cancel₀ hL1_ne (by linear_combination hfj)
        have hdvd : L1 ∣ C (-ci) * centreE P ^ 2 * (C cj * L0) :=
          ⟨-numN P (layerGrad P (insert4V j (single4V i))), by linear_combination h1⟩
        rcases hL1_prime.dvd_or_dvd hdvd with h1' | h2'
        · rcases hL1_prime.dvd_or_dvd h1' with hc1 | hE2
          · exact hL1_not_c hc1
          · exact hL1_not_dvd_E (hL1_prime.dvd_of_dvd_pow hE2)
        · rcases hL1_prime.dvd_or_dvd h2' with hc2 | hL0d
          · exact hL1_irr.not_isUnit (isUnit_of_dvd_unit hc2 (isUnit_mvPolynomial_iff.mpr ⟨cj, hcj, rfl⟩))
          · exact hL1_not_L0 hL0d
      · exact hB
    -- For any `j ≠ i`, reverse pair gives `E = C e * L0`, `G_j = C (cj * e^2) * D_layer`, `L1^2 = e^2 D^2`.
    have hj_data (j : Fin 4) (hij : j ≠ i) :
        ∃ e cj : K, e ≠ 0 ∧ cj ≠ 0 ∧ centreE P = C e * L0 ∧
          layerGrad P (single4V j) = C (cj * e ^ 2) * layerGrad P bot4V ∧
          L1 ^ 2 = C (e ^ 2) * centreD P ^ 2 := by
      obtain ⟨cj, hcj, hjB⟩ := hj_typeB j hij
      have hfj1 := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, hij])
      rw [hN'i, hjB, hΔ1] at hfj1
      have hNij : numN P (layerGrad P (insert4V j (single4V i))) = C (ci * cj) * centreE P ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hL1_ne)
        simp only [map_mul, map_neg] at hfj1 ⊢; linear_combination hfj1
      have hfj2 := numN_first_jet hQ hc hΔ (single4V j) i (by simp [single4V, bot4V, hij.symm])
      rw [insert4V_single4V_comm, hNij, hi, hΔ1] at hfj2
      have hL0_dvd : L0 ∣ L1 ^ 2 * (C (ci * cj) * centreE P ^ 2) :=
        ⟨-L0 * (C ci * numN' P (layerGrad P (single4V j))), by linear_combination hfj2⟩
      have hL0_dvd_E : L0 ∣ centreE P := by
        rcases hL0_prime.dvd_or_dvd hL0_dvd with hL12 | h2
        · exact False.elim (hL01_not_assoc (assoc_of_dvd_irr hL1_irr hL0_irr.not_isUnit (hL0_prime.dvd_of_dvd_pow hL12)))
        · rcases hL0_prime.dvd_or_dvd h2 with hcc | hE2
          · exact False.elim (hL0_irr.not_isUnit (isUnit_of_dvd_unit hcc
              (isUnit_mvPolynomial_iff.mpr ⟨ci * cj, mul_ne_zero hci hcj, rfl⟩)))
          · exact hL0_prime.dvd_of_dvd_pow hE2
      obtain ⟨e, he, hE_eq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hE_irr hL0_irr.not_isUnit hL0_dvd_E)
      have hN'j : numN' P (layerGrad P (single4V j)) = C (-cj * e ^ 2) * L1 ^ 2 := by
        apply mul_left_cancel₀ (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hci) (pow_ne_zero 2 hL0_ne))
        rw [hE_eq, mul_pow] at hfj2
        simp only [map_mul, map_neg, map_pow] at hfj2 ⊢
        linear_combination hfj2
      have hGj : layerGrad P (single4V j) = C (cj * e ^ 2) * layerGrad P bot4V := by
        have hN'0 : numN' P (layerGrad P (single4V j) + C (-(cj * e ^ 2)) * layerGrad P bot4V) = 0 := by
          rw [numN'_add, numN'_C_mul', hN'j, numN'_bot4V hQ, hΔ1]
          simp only [map_neg, map_mul, map_pow]; ring
        have h0 := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
          (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) (totalDegree_layerGrad_le hQ _) _) hN'0
        rw [map_neg, neg_mul] at h0; linear_combination h0
      have hL1sq : L1 ^ 2 = C (e ^ 2) * centreD P ^ 2 := by
        have h1 := congrArg (numN P) hGj
        rw [hjB, numN_C_mul', numN_bot4V hQ] at h1
        apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact hcj : (C cj : R4 K) ≠ 0)
        simpa only [map_mul, mul_assoc] using h1
      exact ⟨e, cj, he, hcj, hE_eq, hGj, hL1sq⟩
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 4, j0 ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, Ne.symm hi0⟩
    obtain ⟨e, _, he, _, _, _, hL1sq⟩ := hj_data j0 hj0
    -- From `L1^2 = e^2 D^2`, `D` is `X 0`-free (`β₁ = 0`).
    have hD_deg0 : (centreD P).degreeOf 0 = 0 := by
      have hL1_0 : L1.degreeOf 0 = 0 :=
        degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun k ↦ Fin.succ_ne_zero k)
      have h2 : (C (e ^ 2) * centreD P ^ 2).degreeOf 0 = 2 * (centreD P).degreeOf 0 := by
        rw [degreeOf_mul_eq (by rw [ne_eq, C_eq_zero]; exact pow_ne_zero 2 he) (pow_ne_zero 2 (centreD_ne_zero hΔ)),
          degreeOf_C, zero_add, sq, degreeOf_mul_eq (centreD_ne_zero hΔ) (centreD_ne_zero hΔ)]
        omega
      rw [← hL1sq, sq, degreeOf_mul_eq hL1_ne hL1_ne, hL1_0] at h2
      omega
    have hβ1_zero : (layerBeta P).coeff (Finsupp.single 0 1) = 0 := by
      have hD0 : (centreD P).coeff (Finsupp.single 0 1) = 0 := by
        by_contra hne
        have := monomial_le_degreeOf 0 (mem_support_iff.mpr hne); simp [hD_deg0] at this
      rw [centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X] at hD0
      have h30 : (Finsupp.single (3 : Fin 4) (1 : ℕ)) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) h; simp at this
      have hc0' : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
      rw [ite_eq_right h30, zero_add, ← hc0', coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at hD0
      exact hD0
    -- Chain rule: `pderiv 0 (pderiv 1 (layerPoly P)) = C (-ci)` (only `i` contributes!), contradicting `β₁ = 0`.
    have hsum0 : pderiv (0 : Fin 5) (pderiv (1 : Fin 5) (layerPoly P)) = C (-ci) := by
      rw [pderiv_layerPoly_w1, map_sum, Finset.sum_eq_single i]
      · rw [hGi, Derivation.leibniz, pderiv_C, layerGrad_top4V hQ, hα, map_one, one_mul, map_add,
          pderiv_X, pderiv_0_mid]; simp
      · intro j _ hji
        obtain ⟨e', cj', _, _, _, hGj, _⟩ := hj_data j hji
        rw [hGj, Derivation.leibniz, pderiv_C, layerGrad_bot4V hQ, hα, map_one, one_mul, map_add,
          pderiv_X, pderiv_0_mid]
        simp []
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hchain0 : pderiv (0 : Fin 5) (pderiv (1 : Fin 5) (layerPoly P)) =
        C ((layerBeta P).coeff (Finsupp.single 0 1)) := by
      rw [layerPoly_eq_decomp hQ]
      have hmid1 : (1 : Fin 5) = midToFin5 0 := rfl
      rw [hmid1]
      simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, pderiv_k_mid, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ midToFin5 0),
        Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ midToFin5 0)]
      simp only [mul_zero, zero_mul, add_zero, zero_add, pderiv_0_mid,
        Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 0), Pi.single_eq_same]
      rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerBeta_le hQ) 0, rename_C]; simp
    rw [hchain0, hβ1_zero, map_zero] at hsum0
    exact neg_ne_zero.mpr hci (C_eq_zero.mp hsum0.symm)
  -- Hence every singleton is Type M (`c L0 L1`) or Type B (`c L1^2`).
  have hsing_MB (n : Fin 4) :
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L0 * L1) ∨
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L1 ^ 2) := by
    rcases hsing_tri n with ⟨c, hc_ne, hA⟩ | hM | hB
    · exact False.elim (hno_typeA n hc_ne hA)
    · exact Or.inl hM
    · exact Or.inr hB
  -- Helper: build `HasRegularPropGradPair P` from any point `y : Fin 4 → K` where `D(y), E(y), L0(y)` are nonzero
  -- and `eval y (numN' P (layerGrad P v)) / eval y (centreE P) = ω * (eval y (numN P (layerGrad P v)) / eval y (centreD P))`.
  have hpair_from_centre (y : Fin 4 → K) (ω : K)
      (hDy : eval y (centreD P) ≠ 0) (hEy : eval y (centreE P) ≠ 0) (hL0y : eval y L0 ≠ 0)
      (hprop : ∀ v : Vertex 4,
        eval y (numN' P (layerGrad P v)) / eval y (centreE P) =
          ω * (eval y (numN P (layerGrad P v)) / eval y (centreD P))) :
      HasRegularPropGradPair P := by
    let x0 : K := eval y (centrePsiNum P) / eval y (centreD P)
    let x5 : K := eval y (centrePhiNum P) / eval y (centreE P)
    let x : Fin 6 → K := ![x0, y 0, y 1, y 2, y 3, x5]
    have hmid_low (q : MvPolynomial (Fin 3) K) :
        eval ![x 0, x 1, x 2, x 3, x 4] (rename midToFin5 q) = eval y (rename Fin.castSucc q) := by
      rw [eval_rename, eval_rename]
      have hfn : (![x 0, x 1, x 2, x 3, x 4] : Fin 5 → K) ∘ midToFin5 = y ∘ Fin.castSucc := by
        funext i; fin_cases i <;> rfl
      rw [hfn]
    have hmid_up (q : MvPolynomial (Fin 3) K) :
        eval ![x 1, x 2, x 3, x 4, x 5] (rename midToFin5 q) = eval y (rename Fin.succ q) := by
      rw [eval_rename, eval_rename]
      have hfn : (![x 1, x 2, x 3, x 4, x 5] : Fin 5 → K) ∘ midToFin5 = y ∘ Fin.succ := by
        funext i; fin_cases i <;> rfl
      rw [hfn]
    have hF0 : eval ![x 0, x 1, x 2, x 3, x 4] (layerPoly P) = 0 := by
      rw [layerPoly_eq_decomp hQ]
      simp only [map_add, map_mul, eval_C, eval_X, hmid_low]
      have hx0 : (![x 0, x 1, x 2, x 3, x 4] : Fin 5 → K) 0 = x0 := rfl
      have hx4 : (![x 0, x 1, x 2, x 3, x 4] : Fin 5 → K) 4 = y 3 := rfl
      rw [hx0, hx4]
      simp only [x0, centrePsiNum, map_neg, map_add, map_mul, eval_X]
      have hD_ev : eval y (centreD P) = layerAlpha P * y 3 + eval y (rename Fin.castSucc (layerBeta P)) := by
        simp [centreD]
      field_simp [hDy]; rw [hD_ev]; ring
    have hF1 : eval ![x 1, x 2, x 3, x 4, x 5] (layerPoly P) = 0 := by
      rw [layerPoly_eq_decomp hQ]
      simp only [map_add, map_mul, eval_C, eval_X, hmid_up]
      have hx0 : (![x 1, x 2, x 3, x 4, x 5] : Fin 5 → K) 0 = y 0 := rfl
      have hx4 : (![x 1, x 2, x 3, x 4, x 5] : Fin 5 → K) 4 = x5 := rfl
      rw [hx0, hx4]
      simp only [x5, centrePhiNum, map_neg, map_add, map_mul, eval_X]
      have hE_ev : eval y (centreE P) = layerAlpha P * y 0 + eval y (rename Fin.succ (layerGamma P)) := by
        simp [centreE]
      field_simp [hEy]; rw [hE_ev]; ring
    have hev_low (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
        eval ![x 0, x 1, x 2, x 3, x 4] G = eval y (numN P G) / eval y (centreD P) := by
      have hsplit := totalDegree_le_one_eq_add_C_mul_X hG
      have htail : eval ![x 0, x 1, x 2, x 3, x 4] (rename Fin.succ (eval₂ C (Fin.cons 0 X) G)) =
          eval y (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) := by
        rw [eval_rename]
        have hL := hom_eval₂ G C (eval (![x 0, x 1, x 2, x 3, x 4] ∘ Fin.succ)) (Fin.cons 0 X)
        have hR := hom_eval₂ G C (eval y) (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K)
        rw [hL, hR]; congr 1
        · ext c; simp
        · funext i; fin_cases i
          · change eval (![x 0, x 1, x 2, x 3, x 4] ∘ Fin.succ) 0 = eval y 0; simp
          · change eval (![x 0, x 1, x 2, x 3, x 4] ∘ Fin.succ) (X 0) = eval y (X 0); simp [x]
          · change eval (![x 0, x 1, x 2, x 3, x 4] ∘ Fin.succ) (X 1) = eval y (X 1); simp [x]
          · change eval (![x 0, x 1, x 2, x 3, x 4] ∘ Fin.succ) (X 2) = eval y (X 2); simp [x]
          · change eval (![x 0, x 1, x 2, x 3, x 4] ∘ Fin.succ) (X 3) = eval y (X 3); simp [x]
      conv_lhs => rw [hsplit]
      rw [map_add, map_mul, eval_C, eval_X, htail]
      have hx0 : (![x 0, x 1, x 2, x 3, x 4] : Fin 5 → K) 0 = x0 := rfl
      rw [hx0]
      simp only [x0, numN, map_add, map_mul, eval_C]
      field_simp [hDy]
    have hev_up (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
        eval ![x 1, x 2, x 3, x 4, x 5] G = eval y (numN' P G) / eval y (centreE P) := by
      have hsplit := totalDegree_le_one_eq_add_C_mul_X_last hG
      have htail : eval ![x 1, x 2, x 3, x 4, x 5] (rename Fin.castSucc (eval₂ C (Fin.snoc X 0) G)) =
          eval y (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) := by
        rw [eval_rename]
        have hL := hom_eval₂ G C (eval (![x 1, x 2, x 3, x 4, x 5] ∘ Fin.castSucc)) (Fin.snoc X 0)
        have hR := hom_eval₂ G C (eval y) (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K)
        rw [hL, hR]; congr 1
        · ext c; simp
        · funext i; fin_cases i
          · change eval (![x 1, x 2, x 3, x 4, x 5] ∘ Fin.castSucc) (X 0) = eval y (X 0); simp [x]
          · change eval (![x 1, x 2, x 3, x 4, x 5] ∘ Fin.castSucc) (X 1) = eval y (X 1); simp [x]
          · change eval (![x 1, x 2, x 3, x 4, x 5] ∘ Fin.castSucc) (X 2) = eval y (X 2); simp [x]
          · change eval (![x 1, x 2, x 3, x 4, x 5] ∘ Fin.castSucc) (X 3) = eval y (X 3); simp [x]
          · change eval (![x 1, x 2, x 3, x 4, x 5] ∘ Fin.castSucc) 0 = eval y 0; simp
      conv_lhs => rw [hsplit]
      rw [map_add, map_mul, eval_C, eval_X, htail]
      have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
      rw [hlast]
      have hx4 : (![x 1, x 2, x 3, x 4, x 5] : Fin 5 → K) 4 = x5 := rfl
      rw [hx4]
      simp only [x5, numN', map_add, map_mul, eval_C]
      field_simp [hEy]
    exact hasRegularPropGradPair_of_layer x hF0 hF1
      (by rw [hev_low _ (totalDegree_layerGrad_le hQ _), numN_top4V hQ, hΔ0, map_neg, map_pow]
          exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hL0y)) hDy)
      (by rw [hev_up _ (totalDegree_layerGrad_le hQ _), numN'_top4V hQ, map_pow, sq, mul_div_cancel_right₀ _ hEy]
          exact hEy)
      ⟨ω, fun v ↦ by
        rw [hev_up _ (totalDegree_layerGrad_le hQ v), hev_low _ (totalDegree_layerGrad_le hQ v)]
        exact hprop v⟩
  -- Split on whether some singleton is Type M vs all singletons are Type B!
  by_cases hexM : ∃ i : Fin 4, ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V i)) = C c * L0 * L1
  · -- At least one Type M singleton!
    obtain ⟨i0, ci0, hci0, hi0M⟩ := hexM
    -- §3.2: `L1 = a * D + b * L0` with `a ≠ 0`, and `G_{i0} = ci0 * (-b * U + a * L)`.
    have hdvd_i0 : L0 ∣ numN P (layerGrad P (single4V i0)) := ⟨C ci0 * L1, by rw [hi0M]; ring⟩
    obtain ⟨m0, k0, hGi0_raw, hNi0_raw⟩ :=
      numN_dvd_L0_conseq hQ hα hLdeg hdisc (totalDegree_layerGrad_le hQ _) hdvd_i0
    set a : K := k0 / ci0
    set b : K := -m0 / ci0
    have hL1_lin : L1 = C a * centreD P + C b * L0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hci0) hL0_ne)
      have h1 : C ci0 * L0 * L1 = L0 * (C k0 * centreD P - C m0 * L0) := hi0M.symm.trans hNi0_raw
      have ha1 : C ci0 * C a = (C k0 : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hci0]
      have hb1 : C ci0 * C b = (C (-m0) : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hci0]
      simp only [map_neg] at hb1
      linear_combination h1 - centreD P * L0 * ha1 - L0 ^ 2 * hb1
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero, zero_mul, zero_add] at hL1_lin
      have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, map_zero, zero_mul] at hL1_lin; exact hL1_ne hL1_lin
      exact hL01_not_assoc (associated_iff_exists_C_mul.mpr ⟨b, hb_ne, hL1_lin⟩)
    -- Split: is there ALSO a Type B singleton (mix M+B, §3.3), or are all 4 Type M (§3.4)?
    by_cases hexB : ∃ j : Fin 4, ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V j)) = C c * L1 ^ 2
    · -- §3.3: Mix of M and B! Gives `b = 0`, `L1 = a D`, `E = -a L0`, `r = L0 / D` is `layerShift`-invariant!
      obtain ⟨j0, cj0, hcj0, hj0B⟩ := hexB
      have hinv := layerShift_singleton_ratio hQ hc hΔ i0 j0
      rw [hi0M, hj0B] at hinv
      have hL0F : toFF4 L0 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hL0_ne
      have hL1F : toFF4 L1 ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr hL1_ne
      have hDF : toFF4 (centreD P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
      have hEF : toFF4 (centreE P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
      have hci0F : toFF4 (C ci0) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact hci0)
      have hcj0F : toFF4 (C cj0) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact hcj0)
      have hls_C (r : K) : layerShift hΔ (toFF4 (C r)) = toFF4 (C r) := by
        rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom, eval₂_C]; rfl
      have hrat : toFF4 (C ci0 * L0 * L1) / toFF4 (C cj0 * L1 ^ 2) =
          (toFF4 (C ci0) / toFF4 (C cj0)) * (toFF4 L0 / toFF4 L1) := by
        simp only [map_mul, map_pow]; field_simp [hL0F, hL1F, hci0F, hcj0F]
      rw [hrat, map_mul, map_div₀, hls_C, hls_C] at hinv
      have hs_L0_L1 : layerShift hΔ (toFF4 L0 / toFF4 L1) = toFF4 L0 / toFF4 L1 :=
        mul_left_cancel₀ (div_ne_zero hci0F hcj0F) hinv
      have hsL0 : layerShift hΔ (toFF4 L0) = toFF4 L1 := by
        rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom]
        dsimp only [L0, L1]
        rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
        congr 1; funext i; fin_cases i <;> rfl
      have hsD : layerShift hΔ (toFF4 (centreD P)) = -(toFF4 L1 ^ 2) / toFF4 (centreE P) := by
        rw [layerShift_toFF4, shiftPolyHom_centreD hΔ, hΔ1, map_pow]
      have hsL1_1 : layerShift hΔ (toFF4 L1) = toFF4 L1 ^ 2 / toFF4 L0 := by
        rw [map_div₀, hsL0] at hs_L0_L1
        have hsL1_ne : layerShift hΔ (toFF4 L1) ≠ 0 := by
          intro h0; exact hL1F ((layerShift hΔ).injective (h0.trans (layerShift hΔ).map_zero.symm))
        field_simp [hL0F, hL1F, hsL1_ne] at hs_L0_L1 ⊢; linear_combination -hs_L0_L1
      have hsL1_2 : layerShift hΔ (toFF4 L1) =
          toFF4 (C a) * (-(toFF4 L1 ^ 2) / toFF4 (centreE P)) + toFF4 (C b) * toFF4 L1 := by
        conv_lhs => rw [hL1_lin]
        simp only [map_add, map_mul, hls_C, hsD, hsL0]
      have hED_eq : centreE P * centreD P = -(L0 * L1) := by
        apply toFF4_injective
        have heq := hsL1_1.symm.trans hsL1_2
        have hlinF := congrArg (toFF4 (K := K)) hL1_lin
        simp only [map_add, map_mul, map_neg] at heq hlinF ⊢
        field_simp [hL0F, hL1F, hEF] at heq
        -- `L1 * E = L0 * (-a L1 + b E)` and `L1 = a D + b L0` → `a * (E * D + L0 * L1) = 0`!
        have haF : toFF4 (C a) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact ha_ne)
        apply mul_left_cancel₀ haF
        linear_combination heq - toFF4 (centreE P) * hlinF
      have hD_dvd_L1 : centreD P ∣ L1 := by
        have hD_prime : Prime (centreD P) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hD_irr
        have hdvd : centreD P ∣ L0 * L1 := ⟨-centreE P, by linear_combination hED_eq⟩
        exact (hD_prime.dvd_or_dvd hdvd).resolve_left (fun hDL0 ↦
          hL0_not_dvd_D (assoc_of_dvd_irr hL0_irr hD_irr.not_isUnit hDL0).symm.dvd)
      have hb0 : b = 0 := by
        obtain ⟨u, hu⟩ := hD_dvd_L1
        have hD_dvd_bL0 : centreD P ∣ C b * L0 := ⟨u - C a, by linear_combination hu - hL1_lin⟩
        by_contra hbne
        have hD_prime : Prime (centreD P) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hD_irr
        rcases hD_prime.dvd_or_dvd hD_dvd_bL0 with hDb | hDL0
        · exact hD_irr.not_isUnit (isUnit_of_dvd_unit hDb (isUnit_mvPolynomial_iff.mpr ⟨b, hbne, rfl⟩))
        · exact hL0_not_dvd_D (assoc_of_dvd_irr hL0_irr hD_irr.not_isUnit hDL0).symm.dvd
      have hL1_aD : L1 = C a * centreD P := by rw [hL1_lin, hb0, map_zero, zero_mul, add_zero]
      have hE_aL0 : centreE P = C (-a) * L0 := by
        apply mul_right_cancel₀ (centreD_ne_zero hΔ)
        rw [hED_eq, hL1_aD, map_neg]; ring
      -- Now `s(L0 / D) = L0 / D` and every `g_v / D` is `layerShift`-invariant, so `s(g_v) = (s(D)/D) * g_v`!
      have hs_r : layerShift hΔ (toFF4 L0 / toFF4 (centreD P)) = toFF4 L0 / toFF4 (centreD P) := by
        rw [map_div₀, hsL0, hsD, hL1_aD, hE_aL0]
        simp only [map_mul, map_neg]
        have haF : toFF4 (C a) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact ha_ne)
        field_simp [hDF, hL0F, haF]
      have hsing_inv (n : Fin 4) :
          layerShift hΔ (toFF4 (numN P (layerGrad P (single4V n))) / toFF4 (centreD P) ^ 2) =
            toFF4 (numN P (layerGrad P (single4V n))) / toFF4 (centreD P) ^ 2 := by
        rcases hsing_MB n with ⟨cn, _, hnM⟩ | ⟨cn, _, hnB⟩
        · rw [hnM, hL1_aD]
          have hrew : toFF4 (C cn * L0 * (C a * centreD P)) / toFF4 (centreD P) ^ 2 =
              toFF4 (C (cn * a)) * (toFF4 L0 / toFF4 (centreD P)) := by
            simp only [map_mul]; field_simp [hDF]
          rw [hrew, map_mul, hls_C, hs_r]
        · rw [hnB, hL1_aD]
          have hrew : toFF4 (C cn * (C a * centreD P) ^ 2) / toFF4 (centreD P) ^ 2 =
              toFF4 (C (cn * a ^ 2)) := by
            simp only [map_mul, map_pow]; field_simp [hDF]
          rw [hrew, hls_C]
      have hall_prop : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k →
          toFF4 (numN' P (layerGrad P v)) / toFF4 (centreE P) =
            (toFF4 (C a) * toFF4 (centreD P) / toFF4 L0) *
              (toFF4 (numN P (layerGrad P v)) / toFF4 (centreD P)) := by
        intro k; induction k with
        | zero =>
          intro v hv
          have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hv)
          subst hv0
          rw [numN'_bot4V hQ, numN_bot4V hQ, hΔ1, hL1_aD, hE_aL0]
          simp only [map_neg, map_pow, map_mul]
          have haF : toFF4 (C a) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact ha_ne)
          field_simp [hDF, hL0F, haF]
        | succ k ih =>
          intro v hv
          obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
            by_contra hnone
            have h0 : v = bot4V := by funext i; exact Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, ht⟩
            rw [h0] at hv
            have h0w : weight bot4V = 0 := by decide
            omega
          let u : Vertex 4 := Function.update v n false
          have hun : u n = false := by simp [u]
          have hins : insert4V n u = v := by
            funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
          have huw : weight u = k := by
            have hset : Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true) =
                insert n (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hi : i = n
              · subst hi; simp [insert4V]
              · simp [insert4V, hi]
            have h1 : weight (insert4V n u) = weight u + 1 := by
              change (Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true)).card =
                (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)).card + 1
              rw [hset, Finset.card_insert_of_notMem (by simp [hun])]
            rw [hins, hv] at h1; omega
          have hfj := congrArg (toFF4 (K := K)) (numN_first_jet hQ hc hΔ u n hun)
          rw [hins, hΔ1, hL1_aD] at hfj
          simp only [map_mul, map_neg, map_pow] at hfj
          have hiu := ih u huw
          have haF : toFF4 (C a) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact ha_ne)
          -- Express `N_v / D` as `(N_u / D) * (N_n / D^2) * ...` and apply `layerShift`!
          have hNv_rel : toFF4 (numN P (layerGrad P v)) / toFF4 (centreD P) =
              (toFF4 (numN P (layerGrad P u)) / toFF4 (centreD P)) *
                (toFF4 (numN P (layerGrad P (single4V n))) / toFF4 (centreD P) ^ 2) := by
            have hE_ev : toFF4 (centreE P) = -toFF4 (C a) * toFF4 L0 := by
              rw [hE_aL0, map_mul, map_neg, map_neg]
            rw [hE_ev] at hiu
            field_simp [hDF, hL0F, haF] at hiu ⊢
            apply mul_left_cancel₀ (pow_ne_zero 2 haF)
            linear_combination hfj + toFF4 (numN P (layerGrad P (single4V n))) * hiu
          rw [← layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ v), hNv_rel, map_mul,
            layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ u), hiu, hsing_inv n]
          ring
      -- Choose `y` with `D(y) * E(y) * L0(y) ≠ 0` and apply `hpair_from_centre`!
      obtain ⟨y, hy⟩ := exists_eval_ne_zero
        (mul_ne_zero (mul_ne_zero (centreD_ne_zero hΔ) (centreE_ne_zero hΔ)) hL0_ne)
      rw [map_mul, map_mul] at hy
      have hDy : eval y (centreD P) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
      have hEy : eval y (centreE P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
      have hL0y : eval y L0 ≠ 0 := right_ne_zero_of_mul hy
      refine hpair_from_centre y (a * eval y (centreD P) / eval y L0) hDy hEy hL0y (fun v ↦ ?_)
      have hv_ff := hall_prop (weight v) v rfl
      have hv_poly : numN' P (layerGrad P v) * L0 =
          C a * centreE P * numN P (layerGrad P v) := by
        apply toFF4_injective
        simp only [map_mul]
        field_simp [hDF, hEF, hL0F] at hv_ff
        linear_combination hv_ff
      have hv_ev := congrArg (eval y) hv_poly
      simp only [map_mul, eval_C] at hv_ev
      field_simp [hDy, hEy, hL0y]
      linear_combination hv_ev
    · -- §3.4: All 4 singletons are Type M → contradiction!
      push Not at hexB
      have hallM (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L0 * L1 := by
        rcases hsing_MB n with hM | ⟨cn, hcn, hB⟩
        · exact hM
        · exact False.elim (hexB n cn hcn hB)
      choose cf hcf hcf_eq using hallM
      let G0 : MvPolynomial (Fin 5) K := C (-b) * layerGrad P top4V + C a * rename midToFin5 L
      have hG0_deg : G0.totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _))
          ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hLdeg))))
      have hNG0 : numN P G0 = L0 * L1 := by
        have hNL : numN P (rename midToFin5 L) = centreD P * L0 := by
          have hc0' : (rename midToFin5 L).coeff (Finsupp.single 0 1) = 0 :=
            coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
          have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 L) = L0 := by
            dsimp only [L0]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
          rw [numN, hc0', map_zero, zero_mul, add_zero, hev]
        rw [numN_add, numN_C_mul', numN_C_mul', numN_top4V hQ, hΔ0, hNL, hL1_lin, map_neg]; ring
      have hN'G0 : numN' P G0 = centreE P * (C (-b) * centreE P + C a * L1) := by
        have hN'L : numN' P (rename midToFin5 L) = centreE P * L1 := by
          have hc4' : (rename midToFin5 L).coeff (Finsupp.single 4 1) = 0 :=
            coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
          have hev : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 L) = L1 := by
            dsimp only [L1]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
          rw [numN', hc4', map_zero, zero_mul, add_zero, hev]
        rw [numN'_add, numN'_C_mul', numN'_C_mul', numN'_top4V hQ, hN'L]; ring
      have hGn_eq (n : Fin 4) : layerGrad P (single4V n) = C (cf n) * G0 := by
        have h0 : numN P (layerGrad P (single4V n) + C (-cf n) * G0) = 0 := by
          rw [numN_add, numN_C_mul', hcf_eq n, hNG0, map_neg]; ring
        have h1 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
          (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hG0_deg _) h0
        rw [map_neg, neg_mul] at h1; linear_combination h1
      -- Pair `(0, 1)`: `L1` divides `C (-b) * E^2`, forcing `b = 0`.
      have hfj01 := numN_first_jet hQ hc hΔ (single4V 0) 1 (by decide)
      rw [hGn_eq 0, numN'_C_mul', hN'G0, hcf_eq 1, hΔ1] at hfj01
      have hpair_rel : C (cf 0 * cf 1) * L0 * centreE P * (C (-b) * centreE P + C a * L1) =
          -L1 * numN P (layerGrad P (insert4V 1 (single4V 0))) := by
        apply mul_right_cancel₀ hL1_ne
        simp only [map_mul] at hfj01 ⊢; linear_combination hfj01
      have hb0 : b = 0 := by
        by_contra hbne
        have hdvd : L1 ∣ C (cf 0 * cf 1) * L0 * centreE P * (C (-b) * centreE P) :=
          ⟨-numN P (layerGrad P (insert4V 1 (single4V 0))) - C (cf 0 * cf 1) * L0 * centreE P * C a,
            by linear_combination hpair_rel⟩
        rcases hL1_prime.dvd_or_dvd hdvd with h1 | h2
        · rcases hL1_prime.dvd_or_dvd h1 with h1' | hE
          · rcases hL1_prime.dvd_or_dvd h1' with hc' | hL0d
            · exact hL1_irr.not_isUnit (isUnit_of_dvd_unit hc'
                (isUnit_mvPolynomial_iff.mpr ⟨_, mul_ne_zero (hcf 0) (hcf 1), rfl⟩))
            · exact hL01_not_assoc (assoc_of_dvd_irr hL0_irr hL1_irr.not_isUnit hL0d).symm
          · exact hL1_not_dvd_E hE
        · rcases hL1_prime.dvd_or_dvd h2 with hcb | hE
          · exact hL1_irr.not_isUnit (isUnit_of_dvd_unit hcb
              (isUnit_mvPolynomial_iff.mpr ⟨-b, neg_ne_zero.mpr hbne, rfl⟩))
          · exact hL1_not_dvd_E hE
      -- Now `b = 0`, `L1 = a D`, `N_{01} = -c0 c1 a L0 E`.
      have hL1_aD : L1 = C a * centreD P := by rw [hL1_lin, hb0, map_zero, zero_mul, add_zero]
      have hN01 : numN P (layerGrad P (insert4V 1 (single4V 0))) = C (-(cf 0 * cf 1 * a)) * L0 * centreE P := by
        rw [hb0, neg_zero, map_zero, zero_mul, zero_add] at hpair_rel
        apply mul_left_cancel₀ hL1_ne
        simp only [map_neg, map_mul] at hpair_rel ⊢; linear_combination hpair_rel
      -- Consequence 1 on `N_{01}` gives `E = e L0 + f D` with `e ≠ 0`, `G_{01} = c0 c1 a (e U - f L)`.
      have hdvd01 : L0 ∣ numN P (layerGrad P (insert4V 1 (single4V 0))) :=
        ⟨C (-(cf 0 * cf 1 * a)) * centreE P, by rw [hN01]; ring⟩
      obtain ⟨m1, k1, hG01_raw, hN01_raw⟩ :=
        numN_dvd_L0_conseq hQ hα hLdeg hdisc (totalDegree_layerGrad_le hQ _) hdvd01
      set s01 : K := cf 0 * cf 1 * a
      have hs01 : s01 ≠ 0 := mul_ne_zero (mul_ne_zero (hcf 0) (hcf 1)) ha_ne
      set e : K := m1 / s01
      set f : K := -k1 / s01
      have hE_lin : centreE P = C e * L0 + C f * centreD P := by
        apply mul_left_cancel₀ (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hs01) hL0_ne)
        have h1 : C (-s01) * L0 * centreE P = L0 * (C k1 * centreD P - C m1 * L0) := hN01.symm.trans hN01_raw
        have he1 : C s01 * C e = (C m1 : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hs01]
        have hf1 : C s01 * C f = (C (-k1) : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hs01]
        simp only [map_neg] at h1 hf1
        linear_combination -h1 - L0 ^ 2 * he1 - centreD P * L0 * hf1
      have he_ne : e ≠ 0 := by
        intro he0
        rw [he0, map_zero, zero_mul, zero_add] at hE_lin
        have hD_0 : (centreD P).degreeOf 0 = 0 := by
          have hL1_0 : L1.degreeOf 0 = 0 :=
            degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun k ↦ Fin.succ_ne_zero k)
          have h1 := degreeOf_mul_eq (by rw [ne_eq, C_eq_zero]; exact ha_ne) (centreD_ne_zero hΔ) (n := (0 : Fin 4))
          rw [← hL1_aD, hL1_0, degreeOf_C, zero_add] at h1; exact h1.symm
        have hle : (C f * centreD P).degreeOf 0 ≤ 0 := (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hD_0])
        rw [← hE_lin, centreE_deg0_alpha_one hα] at hle; omega
      -- Compute `N'[G_{01}]` and apply triple identity `(0, 1, 2)` modulo `D`!
      have hN'L : numN' P (rename midToFin5 L) = centreE P * L1 := by
        have hc4' : (rename midToFin5 L).coeff (Finsupp.single 4 1) = 0 :=
          coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
        have hev : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 L) = L1 := by
          dsimp only [L1]; rw [eval₂_rename, rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
        rw [numN', hc4', map_zero, zero_mul, add_zero, hev]
      have hN'01 : numN' P (layerGrad P (insert4V 1 (single4V 0))) =
          C s01 * centreE P * (C e * centreE P - C (f * a) * centreD P) := by
        rw [hG01_raw, numN'_add, numN'_C_mul', numN'_C_mul', numN'_top4V hQ, hN'L, hL1_aD]
        have he1 : C s01 * C e = (C m1 : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hs01]
        have hf1 : C s01 * C f = (C (-k1) : R4 K) := by rw [← map_mul, mul_div_cancel₀ _ hs01]
        simp only [map_neg, map_mul] at hf1 ⊢
        linear_combination -(centreE P ^ 2) * he1 + centreE P * C a * centreD P * hf1
      have hfj012 := numN_first_jet hQ hc hΔ (insert4V 1 (single4V 0)) 2 (by decide)
      rw [hN'01, hcf_eq 2, hΔ1, hL1_aD] at hfj012
      -- Reduce modulo `D` via `φ : x₃ ↦ -β`: LHS becomes `s01 * cf 2 * e^3 * L^3 ≠ 0`, RHS becomes `0`!
      have h012_cancel :
          C (s01 * cf 2) * centreE P * (C e * centreE P - C (f * a) * centreD P) * L0 =
            -(C a * centreD P) * numN P (layerGrad P (insert4V 2 (insert4V 1 (single4V 0)))) := by
        apply mul_right_cancel₀ (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact ha_ne) (centreD_ne_zero hΔ))
        simp only [map_mul] at hfj012 ⊢; linear_combination hfj012
      let φ : R4 K →+* MvPolynomial (Fin 3) K := eval₂Hom C ![X 0, X 1, X 2, -layerBeta P]
      have hφ_cast (q : MvPolynomial (Fin 3) K) : φ (rename Fin.castSucc q) = q := by
        rw [coe_eval₂Hom, eval₂_rename]
        conv_rhs => rw [← eval₂_C_X q]
        congr 1; funext i; fin_cases i <;> rfl
      have hφ_D : φ (centreD P) = 0 := by
        rw [centreD, hα, map_one, one_mul, map_add, hφ_cast]; simp [φ]
      have hφ_E : φ (centreE P) = C e * L := by
        rw [hE_lin, map_add, map_mul, map_mul, hφ_D, mul_zero, add_zero]
        dsimp only [L0]; rw [hφ_cast]; simp [φ]
      have hφC (r : K) : φ (C r) = C r := by simp [φ]
      have h0 := congrArg φ h012_cancel
      dsimp only [L0] at h0
      simp only [map_mul, map_sub, map_neg, hφ_D, hφ_E, hφ_cast, hφC, mul_zero, sub_zero, zero_mul, neg_zero] at h0
      have hne_lhs : C (s01 * cf 2 * e ^ 3) * L ^ 3 ≠ (0 : MvPolynomial (Fin 3) K) :=
        mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero (mul_ne_zero hs01 (hcf 2)) (pow_ne_zero 3 he_ne))
          (pow_ne_zero 3 hL_ne)
      exact False.elim (hne_lhs (by
        simp only [map_mul, map_pow]
        linear_combination h0))
  · -- §3.5 + §4: All four singletons are Type B (`numN P (layerGrad P (single4V n)) = C (cf n) * L1^2`)!
    push Not at hexM
    have hallB (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L1 ^ 2 := by
      rcases hsing_MB n with ⟨cn, hcn, hM⟩ | hB
      · exact False.elim (hexM n cn hcn hM)
      · exact hB
    choose cf hcf hcf_eq using hallB
    exact exists_regularPropGradPair_of_alpha_one_square_all_B hQ hc hα hLdeg hdisc hE_deg
      hpair_from_centre cf hcf hcf_eq

/-! ### Main theorem for square quadratic discriminants -/

/-- Main square quadratic discriminant reduction:
if `layerDisc P = C c * L ^ 2` with `c ≠ 0` and `L.totalDegree = 1`, then
`HasRegularPropGradPair P`. -/
theorem exists_regularPropGradPair_of_layerDisc_square [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    {c : K} (hc0 : c ≠ 0)
    {L : MvPolynomial (Fin 3) K} (hLdeg : L.totalDegree = 1)
    (hdisc : layerDisc P = C c * L ^ 2) :
    HasRegularPropGradPair P := by
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hLdeg; exact zero_ne_one hLdeg
  have hL_irr : Irreducible L := irreducible_of_totalDegree_eq_one hLdeg
  have hL_prime : Prime L := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL_irr
  by_cases hα : layerAlpha P = 0
  · -- `α = 0`: `layerDisc P = -β * γ = C c * L^2`, so `β = C b * L` and `γ = C g * L`.
    have hbg : layerBeta P * layerGamma P = C (-c) * L ^ 2 := by
      have h := hdisc
      simp only [layerDisc, hα, map_zero, zero_mul, zero_sub] at h
      rw [map_neg]; linear_combination -h
    have hrhs_ne : C (-c) * L ^ 2 ≠ (0 : MvPolynomial (Fin 3) K) :=
      mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hc0) (pow_ne_zero 2 hL_ne)
    have hβ_ne : layerBeta P ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hbg, h0, zero_mul])
    have hγ_ne : layerGamma P ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hbg, h0, mul_zero])
    have hdeg_sum : (layerBeta P).totalDegree + (layerGamma P).totalDegree = 2 := by
      rw [← totalDegree_mul_eq hβ_ne hγ_ne, hbg,
        totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hc0) (pow_ne_zero 2 hL_ne),
        totalDegree_C, zero_add, sq, totalDegree_mul_eq hL_ne hL_ne, hLdeg]
    have hβ_deg1 : (layerBeta P).totalDegree = 1 := by
      have := totalDegree_layerBeta_le hQ; have := totalDegree_layerGamma_le hQ; omega
    have hγ_deg1 : (layerGamma P).totalDegree = 1 := by omega
    have hβ_irr : Irreducible (layerBeta P) := irreducible_of_totalDegree_eq_one hβ_deg1
    have hγ_irr : Irreducible (layerGamma P) := irreducible_of_totalDegree_eq_one hγ_deg1
    have hL_dvd_β : L ∣ layerBeta P := by
      have h1 : layerBeta P ∣ C (-c) * L ^ 2 := ⟨layerGamma P, hbg.symm⟩
      have hβ_prime : Prime (layerBeta P) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hβ_irr
      rcases hβ_prime.dvd_or_dvd h1 with hCc | hL2
      · exact False.elim (hβ_irr.not_isUnit (isUnit_of_dvd_unit hCc
          (isUnit_mvPolynomial_iff.mpr ⟨-c, neg_ne_zero.mpr hc0, rfl⟩)))
      · exact (assoc_of_dvd_irr hL_irr hβ_irr.not_isUnit (hβ_prime.dvd_of_dvd_pow hL2)).symm.dvd
    have hL_dvd_γ : L ∣ layerGamma P := by
      have h1 : layerGamma P ∣ C (-c) * L ^ 2 := ⟨layerBeta P, by rw [mul_comm (layerGamma P), hbg]⟩
      have hγ_prime : Prime (layerGamma P) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hγ_irr
      rcases hγ_prime.dvd_or_dvd h1 with hCc | hL2
      · exact False.elim (hγ_irr.not_isUnit (isUnit_of_dvd_unit hCc
          (isUnit_mvPolynomial_iff.mpr ⟨-c, neg_ne_zero.mpr hc0, rfl⟩)))
      · exact (assoc_of_dvd_irr hL_irr hγ_irr.not_isUnit (hγ_prime.dvd_of_dvd_pow hL2)).symm.dvd
    obtain ⟨b, hb, hβ_eq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hβ_irr hL_irr.not_isUnit hL_dvd_β)
    obtain ⟨g, hg, hγ_eq⟩ := associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hγ_irr hL_irr.not_isUnit hL_dvd_γ)
    by_cases hdvd : L ∣ layerDelta P
    · exact exists_regularPropGradPair_of_alpha_zero_dvd hQ hc hα hLdeg hb hg hβ_eq hγ_eq hdvd
    · -- Rescale `P' := C g⁻¹ * P` so `γ = L, β = C (b/g) * L, ¬ L ∣ δ`, and apply `false_of_alpha_zero_square_not_dvd`.
      exfalso
      let P' : MvPolynomial (Vertex 4) K := C g⁻¹ * P
      refine false_of_alpha_zero_square_not_dvd (isQuadric_C_mul' hQ _) (consistent5_C_mul (inv_ne_zero hg) hc)
        (by rw [layerAlpha_C_mul, hα, mul_zero]) hLdeg (div_ne_zero hb hg) ?_ ?_ ?_
      · rw [layerBeta_C_mul, hβ_eq, ← mul_assoc, ← map_mul, inv_mul_eq_div]
      · rw [layerGamma_C_mul, hγ_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg, map_one, one_mul]
      · rintro ⟨q, hq⟩
        rw [layerDelta_C_mul] at hq
        apply hdvd
        refine ⟨C g * q, ?_⟩
        apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact inv_ne_zero hg : (C g⁻¹ : MvPolynomial (Fin 3) K) ≠ 0)
        rw [hq]
        have hgi : C g⁻¹ * C g = (1 : MvPolynomial (Fin 3) K) := by rw [← map_mul, inv_mul_cancel₀ hg, map_one]
        linear_combination -(L * q) * hgi
  · -- `α ≠ 0`: rescale `P' := C α⁻¹ * P` and absorb `√(c / α²)` into `L'`.
    let P' : MvPolynomial (Vertex 4) K := C (layerAlpha P)⁻¹ * P
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((layerAlpha P)⁻¹ ^ 2 * c) (by norm_num : 0 < 2)
    have hs_ne : s ≠ 0 := by
      intro hs0; rw [hs0, zero_pow (by norm_num)] at hs
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hα)) hc0 hs.symm
    let L' : MvPolynomial (Fin 3) K := C s * L
    have hL'deg : L'.totalDegree = 1 := by
      rw [totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact hs_ne) hL_ne, totalDegree_C, zero_add, hLdeg]
    have hdisc' : layerDisc P' = L' ^ 2 := by
      rw [layerDisc_C_mul, hdisc, ← mul_assoc, ← map_mul, ← sq, ← hs, map_pow]; simp only [L', mul_pow]
    have hpair' : HasRegularPropGradPair P' :=
      exists_regularPropGradPair_of_alpha_one_square (isQuadric_C_mul' hQ _)
        (consistent5_C_mul (inv_ne_zero hα) hc)
        (by rw [layerAlpha_C_mul, inv_mul_cancel₀ hα]) hL'deg hdisc'
    exact (hasRegularPropGradPair_C_mul_iff (inv_ne_zero hα)).mp hpair'

end SquareDiscriminant

end IntegrableSystems.BHCC.Quadric
