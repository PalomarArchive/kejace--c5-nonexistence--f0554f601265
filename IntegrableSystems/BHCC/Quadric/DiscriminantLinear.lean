module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet

/-!
# O1 Linear Discriminant Exclusion (`deg Δ = 1`)

Formalizes:
- `docs/conjectures/o1-linear-discriminant-exclusion.md` (`layerAlpha P ≠ 0`), and
- `docs/conjectures/o1-linear-discriminant-zero-endpoint.md` (`layerAlpha P = 0`, using
  `hcRev : Consistent5 (polyFn (complementPoly P))` for the `deg β = 0, deg γ = 1` orientation).

Together they prove `false_of_layerDisc_deg_one`: no consistent multiaffine quadric
can have `(layerDisc P).totalDegree = 1`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open MvPolynomial
open IntegrableSystems.Cube

section LinearDiscriminant

variable {K : Type*} [Field K]

/-! ### Shared rescaling & small helpers -/

private theorem isQuadric_C_mul {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (c : K) :
    IsQuadric (C c * P) := by
  refine ⟨fun v ↦ ?_, (totalDegree_C_mul_le c P).trans hQ.2⟩
  exact (degreeOf_mul_le v (C c) P).trans (by rw [degreeOf_C, zero_add]; exact hQ.1 v)

private theorem numN_C_mul' (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN P (C c * G) = C c * numN P G := by
  simp only [numN, eval₂_mul, eval₂_C, coeff_C_mul, map_mul]; ring

private theorem numN'_C_mul' (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN' P (C c * G) = C c * numN' P G := by
  simp only [numN', eval₂_mul, eval₂_C, coeff_C_mul, map_mul]; ring

private theorem assoc_of_dvd_irr {R : Type*} [CommRing R] {a b : R}
    (hb : Irreducible b) (hna : ¬ IsUnit a) (hdvd : a ∣ b) : Associated a b := by
  obtain ⟨u, hu⟩ := hdvd
  rcases hb.isUnit_or_isUnit hu with ha | hu_unit
  · exact False.elim (hna ha)
  · exact ⟨hu_unit.unit, hu.symm⟩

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

private theorem totalDegree_add_C_mul_le {σ : Type*} {G H : MvPolynomial σ K}
    (hG : G.totalDegree ≤ 1) (hH : H.totalDegree ≤ 1) (c : K) :
    (G + C c * H).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le hG ((totalDegree_C_mul_le _ _).trans hH))

/-! ### Part 1: `α ≠ 0` and `deg Δ = 1` (`o1-linear-discriminant-exclusion.md`) -/

private theorem numN_decomp_alpha_one {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1)
    (G : MvPolynomial (Fin 5) K) :
    numN P G =
      centreD P * (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G -
        C (G.coeff (Finsupp.single 0 1)) * rename Fin.castSucc (layerGamma P)) -
        C (G.coeff (Finsupp.single 0 1)) * centreDelta0 P := by
  simp only [numN, centreD, centrePsiNum, centreDelta0, layerDisc, hα, map_one, one_mul,
    map_sub, map_mul]
  ring

private theorem numN'_decomp_alpha_one {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1)
    (G : MvPolynomial (Fin 5) K) :
    numN' P G =
      centreE P * (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G -
        C (G.coeff (Finsupp.single 4 1)) * rename Fin.succ (layerBeta P)) -
        C (G.coeff (Finsupp.single 4 1)) * centreDelta1 P := by
  simp only [numN', centreE, centrePhiNum, centreDelta1, layerDisc, hα, map_one, one_mul,
    map_sub, map_mul]
  ring

/-- For `α = 1` and `deg Δ = 1`, `numN P G` cannot be a nonzero constant. -/
private theorem numN_not_nonzero_const {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 1) (G : MvPolynomial (Fin 5) K) {c : K} (hc : c ≠ 0) :
    numN P G ≠ C c := by
  intro heq
  let φ : R4 K →+* MvPolynomial (Fin 3) K := eval₂Hom C ![X 0, X 1, X 2, -layerBeta P]
  have hφ_cast (q : MvPolynomial (Fin 3) K) : φ (rename Fin.castSucc q) = q := by
    rw [coe_eval₂Hom, eval₂_rename]
    conv_rhs => rw [← eval₂_C_X q]
    congr 1; funext i; fin_cases i <;> rfl
  have hφ_D : φ (centreD P) = 0 := by
    rw [centreD, hα, map_one, one_mul, map_add, hφ_cast]
    simp [φ]
  have h1 := congrArg φ heq
  rw [numN_decomp_alpha_one hα G, map_sub, map_mul, map_mul, hφ_D, zero_mul, zero_sub,
    centreDelta0, hφ_cast] at h1
  simp only [φ, coe_eval₂Hom, eval₂_C] at h1
  set m := G.coeff (Finsupp.single 0 1)
  by_cases hm : m = 0
  · rw [hm, map_zero, zero_mul, neg_zero] at h1
    exact hc (C_eq_zero.mp h1.symm)
  · have hL_ne : layerDisc P ≠ 0 := by
      intro h0; rw [h0, totalDegree_zero] at hdeg; exact zero_ne_one hdeg
    rw [← neg_mul] at h1
    have h2 : (-C m * layerDisc P).totalDegree = 1 := by
      rw [← map_neg, totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hm) hL_ne,
        totalDegree_C, zero_add, hdeg]
    rw [h1, totalDegree_C] at h2
    exact zero_ne_one h2

/-- For `α = 1` and `deg Δ = 1`, `numN' P G` cannot be a nonzero constant. -/
private theorem numN'_not_nonzero_const {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 1) (G : MvPolynomial (Fin 5) K) {c : K} (hc : c ≠ 0) :
    numN' P G ≠ C c := by
  intro heq
  let φ : R4 K →+* MvPolynomial (Fin 3) K := eval₂Hom C ![-layerGamma P, X 0, X 1, X 2]
  have hφ_succ (q : MvPolynomial (Fin 3) K) : φ (rename Fin.succ q) = q := by
    rw [coe_eval₂Hom, eval₂_rename]
    conv_rhs => rw [← eval₂_C_X q]
    congr 1; funext i; fin_cases i <;> rfl
  have hφ_E : φ (centreE P) = 0 := by
    rw [centreE, hα, map_one, one_mul, map_add, hφ_succ]
    simp [φ]
  have h1 := congrArg φ heq
  rw [numN'_decomp_alpha_one hα G, map_sub, map_mul, map_mul, hφ_E, zero_mul, zero_sub,
    centreDelta1, hφ_succ] at h1
  simp only [φ, coe_eval₂Hom, eval₂_C] at h1
  set n := G.coeff (Finsupp.single 4 1)
  by_cases hn : n = 0
  · rw [hn, map_zero, zero_mul, neg_zero] at h1
    exact hc (C_eq_zero.mp h1.symm)
  · have hL_ne : layerDisc P ≠ 0 := by
      intro h0; rw [h0, totalDegree_zero] at hdeg; exact zero_ne_one hdeg
    rw [← neg_mul] at h1
    have h2 : (-C n * layerDisc P).totalDegree = 1 := by
      rw [← map_neg, totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hn) hL_ne,
        totalDegree_C, zero_add, hdeg]
    rw [h1, totalDegree_C] at h2
    exact zero_ne_one h2

private theorem centreD_degreeOf_3_alpha_one {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    (centreD P).degreeOf 3 = 1 := by
  rw [centreD, hα, map_one, one_mul]
  have hβ3 : (rename Fin.castSucc (layerBeta P)).degreeOf 3 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
  have hle : (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).degreeOf 3 ≤ 1 :=
    (degreeOf_add_le 3 _ _).trans (max_le (by simp) (by omega))
  have hge : 1 ≤ (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).degreeOf 3 := by
    have hc : (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).coeff (Finsupp.single 3 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)]
      simp
    have hmem : Finsupp.single 3 1 ∈ (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).support :=
      mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
    simpa using monomial_le_degreeOf 3 hmem
  omega

private theorem centreE_degreeOf_0_alpha_one {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    (centreE P).degreeOf 0 = 1 := by
  rw [centreE, hα, map_one, one_mul]
  have hγ0 : (rename Fin.succ (layerGamma P)).degreeOf 0 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
  have hle : (X 0 + rename Fin.succ (layerGamma P) : R4 K).degreeOf 0 ≤ 1 :=
    (degreeOf_add_le 0 _ _).trans (max_le (by simp) (by omega))
  have hge : 1 ≤ (X 0 + rename Fin.succ (layerGamma P) : R4 K).degreeOf 0 := by
    have hc : (X 0 + rename Fin.succ (layerGamma P) : R4 K).coeff (Finsupp.single 0 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]
      simp
    have hmem : Finsupp.single 0 1 ∈ (X 0 + rename Fin.succ (layerGamma P) : R4 K).support :=
      mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
    simpa using monomial_le_degreeOf 0 hmem
  omega

/-- If `α = 1`, `deg Δ = 1`, and `(numN P G).totalDegree ≤ 1`, then `G = C m * U + C k`. -/
private theorem eq_C_mul_U_add_C_of_deg_numN_le_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 1)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hNdeg : (numN P G).totalDegree ≤ 1) :
    ∃ m k : K, G = C m * layerGrad P top4V + C k ∧
      numN P G = C k * centreD P - C m * centreDelta0 P := by
  set m := G.coeff (Finsupp.single 0 1)
  set A := eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G -
      C m * rename Fin.castSucc (layerGamma P)
  have hN := numN_decomp_alpha_one hα G
  change numN P G = centreD P * A - C m * centreDelta0 P at hN
  have hDA_deg : (centreD P * A).totalDegree ≤ 1 := by
    have h1 : centreD P * A = numN P G + C m * centreDelta0 P := by linear_combination -hN
    rw [h1]
    refine (totalDegree_add _ _).trans (max_le hNdeg ?_)
    exact (totalDegree_C_mul_le _ _).trans (by
      rw [centreDelta0, totalDegree_rename_of_injective (Fin.castSucc_injective 3), hdeg])
  have hD_deg : (centreD P).totalDegree = 1 := by
    have hle := totalDegree_centreD_le hQ
    have hge : 1 ≤ (centreD P).totalDegree := by
      rw [← centreD_degreeOf_3_alpha_one hα]
      exact degreeOf_le_totalDegree _ _
    omega
  have hA_deg : A.totalDegree = 0 := by
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hmul := totalDegree_mul_eq (centreD_ne_zero hΔ) hA0
      rw [hD_deg] at hmul; omega
  obtain ⟨k, hk⟩ := totalDegree_eq_zero_iff_exists_C.mp hA_deg
  have hN_eq : numN P G = C k * centreD P - C m * centreDelta0 P := by
    rw [hN, hk]; ring
  have hN_C : numN P (C k : MvPolynomial (Fin 5) K) = C k * centreD P := by
    have hc0 : (C k : MvPolynomial (Fin 5) K).coeff (Finsupp.single 0 1) = 0 := by
      rw [coeff_C]
      have : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) h; simp at this
      simp [this]
    simp only [numN, eval₂_C, hc0, map_zero, zero_mul, add_zero, mul_comm]
  have hN_diff : numN P (G + C (-1) * (C m * layerGrad P top4V + C k)) = 0 := by
    rw [numN_add, numN_C_mul', numN_add, numN_C_mul', numN_top4V hQ, hN_C, hN_eq]
    simp only [map_neg, map_one]; ring
  have hG_eq : G = C m * layerGrad P top4V + C k := by
    have hdeg_rhs : (C m * layerGrad P top4V + C k).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)) (by simp))
    have h0 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ (by rw [hα]; exact one_ne_zero)
      (totalDegree_add_C_mul_le hG hdeg_rhs (-1)) hN_diff
    simp only [map_neg, map_one, neg_one_mul] at h0
    linear_combination h0
  exact ⟨m, k, hG_eq, hN_eq⟩

/-- Symmetrically, if `α = 1`, `deg Δ = 1`, and `(numN' P G).totalDegree ≤ 1`,
then `G = C q * D_layer + C t`. -/
private theorem eq_C_mul_D_add_C_of_deg_numN'_le_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 1)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hN'deg : (numN' P G).totalDegree ≤ 1) :
    ∃ q t : K, G = C q * layerGrad P bot4V + C t ∧
      numN' P G = C t * centreE P - C q * centreDelta1 P := by
  set q := G.coeff (Finsupp.single 4 1)
  set A := eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G -
      C q * rename Fin.succ (layerBeta P)
  have hN' := numN'_decomp_alpha_one hα G
  change numN' P G = centreE P * A - C q * centreDelta1 P at hN'
  have hEA_deg : (centreE P * A).totalDegree ≤ 1 := by
    have h1 : centreE P * A = numN' P G + C q * centreDelta1 P := by linear_combination -hN'
    rw [h1]
    refine (totalDegree_add _ _).trans (max_le hN'deg ?_)
    exact (totalDegree_C_mul_le _ _).trans (by
      rw [centreDelta1, totalDegree_rename_of_injective (Fin.succ_injective 3), hdeg])
  have hE_deg : (centreE P).totalDegree = 1 := by
    have hle := totalDegree_centreE_le hQ
    have hge : 1 ≤ (centreE P).totalDegree := by
      rw [← centreE_degreeOf_0_alpha_one hα]
      exact degreeOf_le_totalDegree _ _
    omega
  have hA_deg : A.totalDegree = 0 := by
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hmul := totalDegree_mul_eq (centreE_ne_zero hΔ) hA0
      rw [hE_deg] at hmul; omega
  obtain ⟨t, ht⟩ := totalDegree_eq_zero_iff_exists_C.mp hA_deg
  have hN'_eq : numN' P G = C t * centreE P - C q * centreDelta1 P := by
    rw [hN', ht]; ring
  have hN'_C : numN' P (C t : MvPolynomial (Fin 5) K) = C t * centreE P := by
    have hc4 : (C t : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) = 0 := by
      rw [coeff_C]
      have : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := by
        intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) h; simp at this
      simp [this]
    simp only [numN', eval₂_C, hc4, map_zero, zero_mul, add_zero, mul_comm]
  have hN'_diff : numN' P (G + C (-1) * (C q * layerGrad P bot4V + C t)) = 0 := by
    rw [numN'_add, numN'_C_mul', numN'_add, numN'_C_mul', numN'_bot4V hQ, hN'_C, hN'_eq]
    simp only [map_neg, map_one]; ring
  have hG_eq : G = C q * layerGrad P bot4V + C t := by
    have hdeg_rhs : (C q * layerGrad P bot4V + C t).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)) (by simp))
    have h0 := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ (by rw [hα]; exact one_ne_zero)
      (totalDegree_add_C_mul_le hG hdeg_rhs (-1)) hN'_diff
    simp only [map_neg, map_one, neg_one_mul] at h0
    linear_combination h0
  exact ⟨q, t, hG_eq, hN'_eq⟩

/-- If `α = 1`, `Δ ≠ 0`, and `(numN P G).degreeOf 3 = 0`, then `G = C m * layerGrad P top4V`. -/
private theorem eq_C_mul_U_of_degreeOf_3_numN_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P = 1)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hdeg3 : (numN P G).degreeOf 3 = 0) :
    ∃ m : K, G = C m * layerGrad P top4V := by
  set m := G.coeff (Finsupp.single 0 1)
  set A := eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G -
      C m * rename Fin.castSucc (layerGamma P)
  have hN := numN_decomp_alpha_one hα G
  change numN P G = centreD P * A - C m * centreDelta0 P at hN
  have hDA_deg3 : (centreD P * A).degreeOf 3 = 0 := by
    have h1 : centreD P * A = numN P G + C m * centreDelta0 P := by linear_combination -hN
    rw [h1]
    have hΔ3 : (centreDelta0 P).degreeOf 3 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
    have h2 : (C m * centreDelta0 P).degreeOf 3 ≤ 0 :=
      (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, hΔ3])
    have h3 := (degreeOf_add_le 3 (numN P G) (C m * centreDelta0 P)).trans (max_le (by omega) h2)
    omega
  have hA0 : A = 0 := by
    by_contra hAne
    have hmul := degreeOf_mul_eq (centreD_ne_zero hΔ) hAne (n := (3 : Fin 4))
    rw [hDA_deg3, centreD_degreeOf_3_alpha_one hα] at hmul
    omega
  have hN_eq : numN P (G + C (-m) * layerGrad P top4V) = 0 := by
    rw [numN_add, numN_C_mul', numN_top4V hQ, hN, hA0, mul_zero, zero_sub]
    simp only [map_neg]; ring
  have h0 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ (by rw [hα]; exact one_ne_zero)
    (totalDegree_add_C_mul_le hG (totalDegree_layerGrad_le hQ _) (-m)) hN_eq
  rw [map_neg, neg_mul] at h0
  exact ⟨m, sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)⟩

private theorem pderiv_layerPoly_weight1' {P : MvPolynomial (Vertex 4) K} :
    pderiv 1 (layerPoly P) = ∑ n : Fin 4, layerGrad P (single4V n) := by
  rw [pderiv_layerPoly P 1]
  have hfilt :
      Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) = Finset.univ.image single4V := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv; obtain ⟨n, rfl⟩ := exists_single4V_w1 v (congrArg Fin.val hv); exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact Fin.ext (weight_single4V n)
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij; by_contra hne; have := congrFun hij i; simp [single4V, bot4V, hne] at this

private theorem pderiv_layerPoly_weight3' {P : MvPolynomial (Vertex 4) K} :
    pderiv 3 (layerPoly P) = ∑ n : Fin 4, layerGrad P (lagW3 n) := by
  rw [pderiv_layerPoly P 3]
  have hfilt :
      Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) = Finset.univ.image lagW3 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv; obtain ⟨n, rfl⟩ := exists_lagW3_w3 v (congrArg Fin.val hv); exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact Fin.ext (weight_lagW3 n)
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij; by_contra hne; have := congrFun hij i; simp [lagW3, top4V, hne] at this

/-- Exclusion of `(layerDisc P).totalDegree = 1` when `layerAlpha P = 1`. -/
private theorem false_of_layerDisc_deg_one_alpha_one [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hdeg : (layerDisc P).totalDegree = 1) (hα : layerAlpha P = 1) : False := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hα_ne : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hΔ : layerDisc P ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hdeg; exact zero_ne_one hdeg
  let L0 : R4 K := centreDelta0 P
  let L1 : R4 K := centreDelta1 P
  have hL0_deg : L0.totalDegree = 1 := by
    dsimp only [L0, centreDelta0]
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hdeg]
  have hL1_deg : L1.totalDegree = 1 := by
    dsimp only [L1, centreDelta1]
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hdeg]
  have hL0_irr : Irreducible L0 := irreducible_of_totalDegree_eq_one hL0_deg
  have hL1_irr : Irreducible L1 := irreducible_of_totalDegree_eq_one hL1_deg
  have hL0_prime : Prime L0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL0_irr
  have hL1_prime : Prime L1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL1_irr
  have hL01_not_assoc : ¬ Associated L0 L1 := not_associated_shift_fin3 hdeg
  have hE_deg : (centreE P).totalDegree = 1 := by
    have hle := totalDegree_centreE_le hQ
    have hge : 1 ≤ (centreE P).totalDegree := by
      rw [← centreE_degreeOf_0_alpha_one hα]; exact degreeOf_le_totalDegree _ _
    omega
  have hE_irr : Irreducible (centreE P) := irreducible_of_totalDegree_eq_one hE_deg
  have hL1_not_dvd_E : ¬ L1 ∣ centreE P := by
    intro hdvd
    have hassoc : Associated L1 (centreE P) :=
      assoc_of_dvd_irr hE_irr hL1_irr.not_isUnit hdvd
    obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp hassoc
    have h0 := centreE_degreeOf_0_alpha_one hα
    have hL1_0 : L1.degreeOf 0 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
    have hle : (C c * L1).degreeOf 0 ≤ 0 := (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hL1_0])
    rw [← heq, h0] at hle; omega
  -- Every singleton numerator `numN P (layerGrad P (single4V n))` is Type A (`c * L0`) or Type B (`c * L1`).
  have hsing_dich (n : Fin 4) :
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L0) ∨
      (∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L1) := by
    have hcomp := numN_complementary hQ hc hΔ n
    change numN P (layerGrad P (single4V n)) * numN' P (layerGrad P (lagW3 n)) = L0 * L1 at hcomp
    have hN_ne := numN_ne_zero hQ hc hΔ (single4V n)
    have hN'_ne := numN'_ne_zero hQ hc hΔ (lagW3 n)
    have hdeg_sum := totalDegree_mul_eq hN_ne hN'_ne
    rw [hcomp, totalDegree_mul_eq (centreDelta0_ne_zero hΔ) (centreDelta1_ne_zero hΔ),
      hL0_deg, hL1_deg] at hdeg_sum
    have hN_deg_ne0 : (numN P (layerGrad P (single4V n))).totalDegree ≠ 0 := by
      intro h0
      obtain ⟨c, hc_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp h0
      have hc_ne : c ≠ 0 := by intro hc0; apply hN_ne; rw [hc_eq, hc0, map_zero]
      exact numN_not_nonzero_const hα hdeg _ hc_ne hc_eq
    have hN'_deg_ne0 : (numN' P (layerGrad P (lagW3 n))).totalDegree ≠ 0 := by
      intro h0
      obtain ⟨c, hc_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp h0
      have hc_ne : c ≠ 0 := by intro hc0; apply hN'_ne; rw [hc_eq, hc0, map_zero]
      exact numN'_not_nonzero_const hα hdeg _ hc_ne hc_eq
    have hN_deg1 : (numN P (layerGrad P (single4V n))).totalDegree = 1 := by omega
    have hirr : Irreducible (numN P (layerGrad P (single4V n))) :=
      irreducible_of_totalDegree_eq_one hN_deg1
    have hprime : Prime (numN P (layerGrad P (single4V n))) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hdvd : numN P (layerGrad P (single4V n)) ∣ L0 * L1 := ⟨_, hcomp.symm⟩
    rcases hprime.dvd_or_dvd hdvd with h0 | h1
    · left
      obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp
        (assoc_of_dvd_irr hL0_irr hirr.not_isUnit h0).symm
      exact ⟨c, hc_ne, heq⟩
    · right
      obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp
        (assoc_of_dvd_irr hL1_irr hirr.not_isUnit h1).symm
      exact ⟨c, hc_ne, heq⟩
  -- Exclude Type A completely.
  have hno_typeA (i : Fin 4) {ci : K} (hci : ci ≠ 0)
      (hi : numN P (layerGrad P (single4V i)) = C ci * L0) : False := by
    have hGi : layerGrad P (single4V i) = C (-ci) * layerGrad P top4V := by
      have hN0 : numN P (layerGrad P (single4V i) + C ci * layerGrad P top4V) = 0 := by
        rw [numN_add, numN_C_mul', hi, numN_top4V hQ]; change C ci * L0 + C ci * -L0 = 0; ring
      have h0 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) (totalDegree_layerGrad_le hQ _) ci) hN0
      rw [map_neg, neg_mul]; linear_combination h0
    have hN'i : numN' P (layerGrad P (single4V i)) = C (-ci) * centreE P ^ 2 := by
      rw [hGi, numN'_C_mul', numN'_top4V hQ]
    -- Every `j ≠ i` must be Type B.
    have hj_typeB (j : Fin 4) (hij : j ≠ i) :
        ∃ cj : K, cj ≠ 0 ∧ numN P (layerGrad P (single4V j)) = C cj * L1 := by
      rcases hsing_dich j with ⟨cj, hcj, hjA⟩ | hB
      · exfalso
        have hfj := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, hij])
        rw [hN'i, hjA] at hfj
        have hfj' : C (-ci) * centreE P ^ 2 * (C cj * L0) =
            -L1 * numN P (layerGrad P (insert4V j (single4V i))) := hfj
        have hdvd : L1 ∣ C (-ci) * centreE P ^ 2 * (C cj * L0) :=
          ⟨-numN P (layerGrad P (insert4V j (single4V i))), by linear_combination hfj'⟩
        rcases hL1_prime.dvd_or_dvd hdvd with h1 | h2
        · rcases hL1_prime.dvd_or_dvd h1 with hc1 | hE2
          · exact hL1_irr.not_isUnit (isUnit_of_dvd_unit hc1 (isUnit_mvPolynomial_iff.mpr ⟨-ci, neg_ne_zero.mpr hci, rfl⟩))
          · exact hL1_not_dvd_E (hL1_prime.dvd_of_dvd_pow hE2)
        · rcases hL1_prime.dvd_or_dvd h2 with hc2 | hL0d
          · exact hL1_irr.not_isUnit (isUnit_of_dvd_unit hc2 (isUnit_mvPolynomial_iff.mpr ⟨cj, hcj, rfl⟩))
          · exact hL01_not_assoc (assoc_of_dvd_irr hL0_irr hL1_irr.not_isUnit hL0d).symm
      · exact hB
    -- Pick one `j0 ≠ i` to deduce `centreE P = C κ * L0`.
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 4, j0 ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, Ne.symm hi0⟩
    obtain ⟨cj0, hcj0, hj0B⟩ := hj_typeB j0 hj0
    have hNij0 : numN P (layerGrad P (insert4V j0 (single4V i))) = C (ci * cj0) * centreE P ^ 2 := by
      have hfj := numN_first_jet hQ hc hΔ (single4V i) j0 (by simp [single4V, bot4V, hj0])
      rw [hN'i, hj0B] at hfj
      apply mul_left_cancel₀ (centreDelta1_ne_zero hΔ)
      have hfj' : C (-ci) * centreE P ^ 2 * (C cj0 * L1) =
          -L1 * numN P (layerGrad P (insert4V j0 (single4V i))) := hfj
      change L1 * numN P (layerGrad P (insert4V j0 (single4V i))) = L1 * (C (ci * cj0) * centreE P ^ 2)
      simp only [map_mul, map_neg] at hfj' ⊢
      linear_combination hfj'
    have hE_assoc : ∃ κ : K, κ ≠ 0 ∧ centreE P = C κ * L0 := by
      have hfj := numN_first_jet hQ hc hΔ (single4V j0) i (by simp [single4V, bot4V, hj0.symm])
      rw [insert4V_single4V_comm, hNij0, hi] at hfj
      have hfj' : numN' P (layerGrad P (single4V j0)) * (C ci * L0) =
          -L1 * (C (ci * cj0) * centreE P ^ 2) := hfj
      have hdvd : L0 ∣ L1 * (C (ci * cj0) * centreE P ^ 2) :=
        ⟨-numN' P (layerGrad P (single4V j0)) * C ci, by linear_combination hfj'⟩
      rcases hL0_prime.dvd_or_dvd hdvd with hL1d | h2
      · exact False.elim (hL01_not_assoc (assoc_of_dvd_irr hL1_irr hL0_irr.not_isUnit hL1d))
      · rcases hL0_prime.dvd_or_dvd h2 with hcd | hE2
        · exact False.elim (hL0_irr.not_isUnit (isUnit_of_dvd_unit hcd
            (isUnit_mvPolynomial_iff.mpr ⟨ci * cj0, mul_ne_zero hci hcj0, rfl⟩)))
        · have hEd := hL0_prime.dvd_of_dvd_pow hE2
          exact associated_iff_exists_C_mul.mp (assoc_of_dvd_irr hE_irr hL0_irr.not_isUnit hEd)
    obtain ⟨κ, hκ, hE_eq⟩ := hE_assoc
    -- Now `pderiv 4` of `layerGrad P (lagW3 k)` is `-1/ci` for `k = i` and `0` for `k ≠ i`.
    have hp4_i : pderiv 4 (layerGrad P (lagW3 i)) = C (-ci⁻¹) := by
      have hcomp := numN_complementary hQ hc hΔ i
      rw [hi] at hcomp
      have hN' : numN' P (layerGrad P (lagW3 i)) = C ci⁻¹ * L1 := by
        apply mul_left_cancel₀ (mul_ne_zero (by simp [hci] : C ci ≠ (0 : R4 K)) (centreDelta0_ne_zero hΔ))
        change C ci * L0 * numN' P (layerGrad P (lagW3 i)) = C ci * L0 * (C ci⁻¹ * L1)
        rw [hcomp]
        have hci_inv : C ci * C ci⁻¹ = (1 : R4 K) := by rw [← map_mul, mul_inv_cancel₀ hci, map_one]
        linear_combination -(L0 * L1) * hci_inv
      have hN'0 : numN' P (layerGrad P (lagW3 i) + C ci⁻¹ * layerGrad P bot4V) = 0 := by
        rw [numN'_add, numN'_C_mul', hN', numN'_bot4V hQ]; change C ci⁻¹ * L1 + C ci⁻¹ * -L1 = 0; ring
      have hG := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) (totalDegree_layerGrad_le hQ _) _) hN'0
      have hG' : layerGrad P (lagW3 i) = C (-ci⁻¹) * layerGrad P bot4V := by
        rw [map_neg, neg_mul]; linear_combination hG
      rw [hG', Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        layerGrad_bot4V hQ, hα, map_one, one_mul, map_add, pderiv_X]
      have h4m : pderiv (4 : Fin 5) (rename midToFin5 (layerBeta P)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hm
        obtain ⟨k, _, hk⟩ := mem_vars_rename midToFin5 _ hm; fin_cases k <;> simp [midToFin5] at hk
      rw [h4m]; simp
    have hp4_ne (j : Fin 4) (hij : j ≠ i) : pderiv 4 (layerGrad P (lagW3 j)) = 0 := by
      obtain ⟨cj, hcj, hjB⟩ := hj_typeB j hij
      have hcomp := numN_complementary hQ hc hΔ j
      rw [hjB] at hcomp
      have hN' : numN' P (layerGrad P (lagW3 j)) = C (cj⁻¹ * κ⁻¹) * centreE P := by
        apply mul_left_cancel₀ (mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact hcj) (centreDelta1_ne_zero hΔ))
        change C cj * L1 * numN' P (layerGrad P (lagW3 j)) = C cj * L1 * (C (cj⁻¹ * κ⁻¹) * centreE P)
        rw [hcomp, hE_eq]
        have h1 : C cj * C (cj⁻¹ * κ⁻¹) * C κ = (1 : R4 K) := by
          rw [← map_mul, ← map_mul]
          have : cj * (cj⁻¹ * κ⁻¹) * κ = 1 := by field_simp [hcj, hκ]
          rw [this, map_one]
        linear_combination -(L0 * L1) * h1
      have hN'_C : numN' P (C (-(cj⁻¹ * κ⁻¹)) : MvPolynomial (Fin 5) K) =
          C (-(cj⁻¹ * κ⁻¹)) * centreE P := by
        have hc4 : (C (-(cj⁻¹ * κ⁻¹)) : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) = 0 := by
          rw [coeff_C]
          have : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := by
            intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) h; simp at this
          simp [this]
        rw [numN', eval₂_C, hc4, map_zero, zero_mul, add_zero, mul_comm]
      have hN'0 : numN' P (layerGrad P (lagW3 j) + C (-(cj⁻¹ * κ⁻¹))) = 0 := by
        rw [numN'_add, hN', hN'_C, map_neg]; ring
      have hG := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
        ((totalDegree_add _ _).trans (max_le (totalDegree_layerGrad_le hQ _) (by rw [totalDegree_C]; decide))) hN'0
      have hG' : layerGrad P (lagW3 j) = C (cj⁻¹ * κ⁻¹) := by
        rw [map_neg] at hG; linear_combination hG
      rw [hG', pderiv_C]
    -- Compare `pderiv 4 (pderiv 3 (layerPoly P))` with `γ₃ = 0` (from `E = κ L0` being `X 3`-free).
    have hγ3_zero : (layerGamma P).coeff (Finsupp.single 2 1) = 0 := by
      have hE3 : (centreE P).coeff (Finsupp.single 3 1) = 0 := by
        rw [hE_eq, coeff_C_mul]
        dsimp only [L0, centreDelta0]
        rw [coeff_rename_single_of_notMem_range Fin.castSucc _ (fun k ↦ Fin.ne_of_lt k.is_lt), mul_zero]
      rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X] at hE3
      have h03 : (Finsupp.single (0 : Fin 4) (1 : ℕ)) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) h; simp at this
      have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      rw [ite_eq_right h03, zero_add, ← hs2, coeff_rename_single_of_injective (Fin.succ_injective 3)] at hE3
      exact hE3
    have hsum : pderiv 4 (pderiv 3 (layerPoly P)) = C (-ci⁻¹) := by
      rw [pderiv_layerPoly_weight3', map_sum, Finset.sum_eq_single i]
      · exact hp4_i
      · intro j _ hji; exact hp4_ne j hji
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hchain : pderiv 4 (pderiv 3 (layerPoly P)) = C ((layerGamma P).coeff (Finsupp.single 2 1)) := by
      have hp3_mid (f : MvPolynomial (Fin 3) K) :
          pderiv (3 : Fin 5) (rename midToFin5 f) = rename midToFin5 (pderiv 2 f) := by
        induction f using MvPolynomial.induction_on with
        | C r => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f i hf =>
          simp only [map_mul, rename_X, Derivation.leibniz, hf, pderiv_X, smul_eq_mul]
          fin_cases i <;> simp [midToFin5]
      have hp4_mid (f : MvPolynomial (Fin 3) K) : pderiv (4 : Fin 5) (rename midToFin5 f) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hm
        obtain ⟨k, _, hk⟩ := mem_vars_rename midToFin5 _ hm; fin_cases k <;> simp [midToFin5] at hk
      rw [layerPoly_eq_decomp hQ]
      simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, hp3_mid, smul_eq_mul]
      simp only [mul_zero, zero_mul, add_zero, zero_add, hp4_mid,
        Pi.single_eq_same]
      rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGamma_le hQ) 2, rename_C]
      simp
    rw [hchain, hγ3_zero, map_zero] at hsum
    exact neg_ne_zero.mpr (inv_ne_zero hci) (C_eq_zero.mp hsum.symm)
  -- Therefore every singleton has Type B: `numN P (layerGrad P (single4V n)) = C (cf n) * L1`.
  have hall_B (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C c * L1 := by
    rcases hsing_dich n with ⟨c, hc_ne, hA⟩ | hB
    · exact False.elim (hno_typeA n hc_ne hA)
    · exact hB
  choose cf hcf_ne hcf_eq using hall_B
  -- Reconstruct `l_1, l_2, l_3` with `G_v = c^v * l_|v|` and `N[l_k] = L_k, N'[l_k] = -L_{k+1}`.
  let cprod : K := cf 0 * cf 1 * cf 2 * cf 3
  have hcprod_ne : cprod ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hcf_ne 0) (hcf_ne 1)) (hcf_ne 2)) (hcf_ne 3)
  let l1 : MvPolynomial (Fin 5) K := C (cf 0)⁻¹ * layerGrad P (single4V 0)
  have hl1_deg : l1.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
  have hNl1 : numN P l1 = L1 := by
    rw [numN_C_mul', hcf_eq 0, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcf_ne 0), map_one, one_mul]
  have hGs_eq (n : Fin 4) : layerGrad P (single4V n) = C (cf n) * l1 := by
    have h0 : numN P (layerGrad P (single4V n) + C (-cf n) * l1) = 0 := by
      rw [numN_add, numN_C_mul', hcf_eq n, hNl1, map_neg]; ring
    have h1 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
      (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hl1_deg _) h0
    rw [map_neg, neg_mul] at h1; linear_combination h1
  let l2 : MvPolynomial (Fin 5) K := C (cf 0 * cf 1)⁻¹ * layerGrad P (insert4V 1 (single4V 0))
  have hl2_deg : l2.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
  have hNl2 : numN P l2 = -numN' P l1 := by
    have hfj := numN_first_jet hQ hc hΔ (single4V 0) 1 (by decide)
    rw [hGs_eq 0, numN'_C_mul', hcf_eq 1] at hfj
    have hfj' : C (cf 0) * numN' P l1 * (C (cf 1) * L1) =
        -L1 * numN P (layerGrad P (insert4V 1 (single4V 0))) := hfj
    have hc01 : (C (cf 0 * cf 1) : R4 K) ≠ 0 := by
      rw [ne_eq, C_eq_zero]; exact mul_ne_zero (hcf_ne 0) (hcf_ne 1)
    apply mul_left_cancel₀ (mul_ne_zero hc01 (centreDelta1_ne_zero hΔ))
    rw [numN_C_mul']
    have hinv : C (cf 0 * cf 1) * C (cf 0 * cf 1)⁻¹ = (1 : R4 K) := by
      rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero (hcf_ne 0) (hcf_ne 1)), map_one]
    change C (cf 0 * cf 1) * L1 * (C (cf 0 * cf 1)⁻¹ * numN P (layerGrad P (insert4V 1 (single4V 0)))) =
      C (cf 0 * cf 1) * L1 * -numN' P l1
    simp only [map_mul] at hfj' hinv ⊢
    linear_combination hfj' + L1 * numN P (layerGrad P (insert4V 1 (single4V 0))) * hinv
  have hGpair_eq (i j : Fin 4) (hij : i ≠ j) :
      layerGrad P (insert4V j (single4V i)) = C (cf i * cf j) * l2 := by
    have hfj := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, hij.symm])
    rw [hGs_eq i, numN'_C_mul', hcf_eq j] at hfj
    have hfj' : C (cf i) * numN' P l1 * (C (cf j) * L1) =
        -L1 * numN P (layerGrad P (insert4V j (single4V i))) := hfj
    have hNij : numN P (layerGrad P (insert4V j (single4V i))) = C (cf i * cf j) * numN P l2 := by
      apply mul_left_cancel₀ (centreDelta1_ne_zero hΔ)
      rw [hNl2]
      change L1 * numN P (layerGrad P (insert4V j (single4V i))) = L1 * (C (cf i * cf j) * -numN' P l1)
      simp only [map_mul] at hfj' ⊢
      linear_combination hfj'
    have h0 : numN P (layerGrad P (insert4V j (single4V i)) + C (-(cf i * cf j)) * l2) = 0 := by
      rw [numN_add, numN_C_mul', hNij, map_neg]; ring
    have h1 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
      (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hl2_deg _) h0
    rw [map_neg, neg_mul] at h1; linear_combination h1
  let l3 : MvPolynomial (Fin 5) K := C (cprod⁻¹ * cf 0) * layerGrad P (lagW3 0)
  have hl3_deg : l3.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
  have hN'l3 : numN' P l3 = C cprod⁻¹ * L0 := by
    have hcomp := numN_complementary hQ hc hΔ 0
    rw [hcf_eq 0] at hcomp
    have hcomp' : C (cf 0) * L1 * numN' P (layerGrad P (lagW3 0)) = L0 * L1 := hcomp
    have hc0 : (C (cf 0) : R4 K) ≠ 0 := by rw [ne_eq, C_eq_zero]; exact hcf_ne 0
    apply mul_left_cancel₀ (mul_ne_zero hc0 (centreDelta1_ne_zero hΔ))
    rw [numN'_C_mul']
    change C (cf 0) * L1 * (C (cprod⁻¹ * cf 0) * numN' P (layerGrad P (lagW3 0))) =
      C (cf 0) * L1 * (C cprod⁻¹ * L0)
    simp only [map_mul]
    linear_combination C cprod⁻¹ * C (cf 0) * hcomp'
  have hGlag_eq (n : Fin 4) : layerGrad P (lagW3 n) = C (cprod * (cf n)⁻¹) * l3 := by
    have hcomp := numN_complementary hQ hc hΔ n
    rw [hcf_eq n] at hcomp
    have hN' : numN' P (layerGrad P (lagW3 n)) = C (cprod * (cf n)⁻¹) * numN' P l3 := by
      apply mul_left_cancel₀ (mul_ne_zero (by simp [hcf_ne n] : C (cf n) ≠ (0 : R4 K)) (centreDelta1_ne_zero hΔ))
      rw [hN'l3]
      change C (cf n) * L1 * numN' P (layerGrad P (lagW3 n)) =
        C (cf n) * L1 * (C (cprod * (cf n)⁻¹) * (C cprod⁻¹ * L0))
      rw [hcomp]
      have h1 : C (cf n) * C (cprod * (cf n)⁻¹) * C cprod⁻¹ = (1 : R4 K) := by
        rw [← map_mul, ← map_mul]
        have : cf n * (cprod * (cf n)⁻¹) * cprod⁻¹ = 1 := by field_simp [hcf_ne n, hcprod_ne]
        rw [this, map_one]
      linear_combination -(L0 * L1) * h1
    have h0 : numN' P (layerGrad P (lagW3 n) + C (-(cprod * (cf n)⁻¹)) * l3) = 0 := by
      rw [numN'_add, numN'_C_mul', hN', map_neg]; ring
    have h1 := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
      (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) hl3_deg _) h0
    rw [map_neg, neg_mul] at h1; linear_combination h1
  have hN'l2 : numN' P l2 = -numN P l3 := by
    have hfj := numN_first_jet hQ hc hΔ (insert4V 1 (single4V 0)) 2 (by decide)
    have hins : insert4V 2 (insert4V 1 (single4V 0)) = lagW3 3 := by
      funext k; fin_cases k <;> decide
    rw [hins, hGpair_eq 0 1 (by decide), numN'_C_mul', hcf_eq 2, hGlag_eq 3, numN_C_mul'] at hfj
    have hcf3 : cprod * (cf 3)⁻¹ = cf 0 * cf 1 * cf 2 := by
      simp only [cprod]; field_simp [hcf_ne 3]
    rw [hcf3] at hfj
    have hfac : C (cf 0 * cf 1 * cf 2) * L1 ≠ (0 : R4 K) :=
      mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero (mul_ne_zero (hcf_ne 0) (hcf_ne 1)) (hcf_ne 2))
        (centreDelta1_ne_zero hΔ)
    apply mul_left_cancel₀ hfac
    have hfj' : C (cf 0 * cf 1) * numN' P l2 * (C (cf 2) * L1) =
        -L1 * (C (cf 0 * cf 1 * cf 2) * numN P l3) := hfj
    simp only [map_mul] at hfj' ⊢
    linear_combination hfj'
  -- Extract `η = (pderiv 4 l3).coeff 0`, so `rCoeff P n = (cprod / cf n) * η`.
  let η : K := l3.coeff (Finsupp.single 4 1)
  have hp4_l3 : pderiv 4 l3 = C η := pderiv_eq_C_of_totalDegree_le_one hl3_deg 4
  have hr_eq (n : Fin 4) : rCoeff P n = cprod * (cf n)⁻¹ * η := by
    have h1 := congrArg (pderiv (4 : Fin 5)) (hGlag_eq n)
    rw [pderiv_4_layerGrad_lagW3 hQ n, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, hp4_l3, ← map_mul] at h1
    exact C_injective _ _ h1
  -- Case split on `η = 0` vs `η ≠ 0`.
  by_cases hη : η = 0
  · -- Subcase `η = 0`: `l3` is independent of `X 4`, so `N'[l3] = E * l3 = L0 / cprod` forces `l3 = C h`.
    have hl3_4 : l3.coeff (Finsupp.single 4 1) = 0 := hη
    have hN'l3_fac : numN' P l3 = eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) l3 * centreE P := by
      simp only [numN', hl3_4, map_zero, zero_mul, add_zero, mul_comm]
    rw [hN'l3_fac] at hN'l3
    set a3 : R4 K := eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) l3
    have ha3_ne : a3 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hN'l3
      exact mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact inv_ne_zero hcprod_ne) (centreDelta0_ne_zero hΔ) hN'l3.symm
    have ha3_deg : a3.totalDegree = 0 := by
      have h1 := totalDegree_mul_eq ha3_ne (centreE_ne_zero hΔ)
      rw [hN'l3, totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact inv_ne_zero hcprod_ne) (centreDelta0_ne_zero hΔ),
        totalDegree_C, zero_add, hL0_deg, hE_deg] at h1
      omega
    obtain ⟨h, hh_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp ha3_deg
    have hh_ne : h ≠ 0 := by intro h0; apply ha3_ne; rw [hh_eq, h0, map_zero]
    have hl3_eq : l3 = C h := by
      have hN'h : numN' P (C (-h) : MvPolynomial (Fin 5) K) = C (-h) * centreE P := by
        have hc4 : (C (-h) : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) = 0 := by
          rw [coeff_C]
          have : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := by
            intro hc0; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) hc0; simp at this
          simp [this]
        rw [numN', eval₂_C, hc4, map_zero, zero_mul, add_zero, mul_comm]
      have h0 : numN' P (l3 + C (-h)) = 0 := by
        rw [numN'_add, hN'l3_fac, hh_eq, hN'h, map_neg]; ring
      have h1 := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne
        ((totalDegree_add _ _).trans (max_le hl3_deg (by rw [totalDegree_C]; decide))) h0
      rw [map_neg] at h1; linear_combination h1
    have hE_eq : centreE P = C (h⁻¹ * cprod⁻¹) * L0 := by
      rw [hh_eq] at hN'l3
      apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact hh_ne)
      rw [hN'l3, ← mul_assoc, ← map_mul]
      have : h * (h⁻¹ * cprod⁻¹) = cprod⁻¹ := by field_simp [hh_ne]
      rw [this]
    have hE_deg3 : (centreE P).degreeOf 3 = 0 := by
      rw [hE_eq]
      have hL03 : L0.degreeOf 3 = 0 :=
        degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun k ↦ Fin.ne_of_lt k.is_lt)
      have hle := (degreeOf_mul_le 3 (C (h⁻¹ * cprod⁻¹)) L0).trans (by rw [degreeOf_C, hL03])
      omega
    -- `N[l1] = L1` has degree 1, so `l1 = C m * U + C k`, hence `N[l2] = -N'[l1]` is `X 3`-free.
    obtain ⟨m, k, hl1_eq, _⟩ := eq_C_mul_U_add_C_of_deg_numN_le_one hQ hΔ hα hdeg hl1_deg (by rw [hNl1, hL1_deg])
    have hN'l1 : numN' P l1 = C m * centreE P ^ 2 + C k * centreE P := by
      have hN'k : numN' P (C k : MvPolynomial (Fin 5) K) = C k * centreE P := by
        have hc4 : (C k : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) = 0 := by
          rw [coeff_C]
          have : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := by
            intro hc0; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) hc0; simp at this
          simp [this]
        rw [numN', eval₂_C, hc4, map_zero, zero_mul, add_zero, mul_comm]
      rw [hl1_eq, numN'_add, numN'_C_mul', numN'_top4V hQ, hN'k]
    have hNl2_deg3 : (numN P l2).degreeOf 3 = 0 := by
      rw [hNl2, hN'l1, degreeOf_neg]
      have hE2_3 : (centreE P ^ 2).degreeOf 3 ≤ 0 := by
        rw [sq]; exact (degreeOf_mul_le 3 _ _).trans (by rw [hE_deg3])
      have h1 : (C m * centreE P ^ 2).degreeOf 3 ≤ 0 :=
        (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, zero_add]; exact hE2_3)
      have h2 : (C k * centreE P).degreeOf 3 ≤ 0 :=
        (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, hE_deg3])
      have h3 := (degreeOf_add_le 3 _ _).trans (max_le h1 h2)
      omega
    obtain ⟨m2, hl2_eq⟩ := eq_C_mul_U_of_degreeOf_3_numN_eq_zero hQ hΔ hα hl2_deg hNl2_deg3
    have hN'l2_deg3 : (numN' P l2).degreeOf 3 = 0 := by
      rw [hl2_eq, numN'_C_mul', numN'_top4V hQ]
      have hE2_3 : (centreE P ^ 2).degreeOf 3 ≤ 0 := by
        rw [sq]; exact (degreeOf_mul_le 3 _ _).trans (by rw [hE_deg3])
      have h1 : (C m2 * centreE P ^ 2).degreeOf 3 ≤ 0 :=
        (degreeOf_mul_le 3 _ _).trans (by rw [degreeOf_C, zero_add]; exact hE2_3)
      omega
    -- But `numN' P l2 = -numN P l3 = -C h * centreD P` has `degreeOf 3 = 1`!
    have hNl3_eq : numN P l3 = C h * centreD P := by
      rw [hl3_eq]
      have hc0 : (C h : MvPolynomial (Fin 5) K).coeff (Finsupp.single 0 1) = 0 := by
        rw [coeff_C]
        have : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro hc0; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) hc0; simp at this
        simp [this]
      simp only [numN, eval₂_C, hc0, map_zero, zero_mul, add_zero, mul_comm]
    rw [hN'l2, hNl3_eq, degreeOf_neg,
      degreeOf_mul_eq (by rw [ne_eq, C_eq_zero]; exact hh_ne) (centreD_ne_zero hΔ),
      degreeOf_C, zero_add, centreD_degreeOf_3_alpha_one hα] at hN'l2_deg3
    exact one_ne_zero hN'l2_deg3
  · -- Subcase `η ≠ 0`: `exact_upper_mobius` forces all `cf n` equal (`= c`).
    have hcf_const (a b : Fin 4) : cf a = cf b := by
      have hmob := exact_upper_mobius hQ hc hΔ a b
      rw [hGlag_eq a, hGlag_eq b] at hmob
      have hNa : numN P (C (cprod * (cf a)⁻¹) * l3) = C (cprod * (cf a)⁻¹) * numN P l3 :=
        numN_C_mul' P _ l3
      have hNb : numN P (C (cprod * (cf b)⁻¹) * l3) = C (cprod * (cf b)⁻¹) * numN P l3 :=
        numN_C_mul' P _ l3
      rw [hNa, hNb, hr_eq a, hr_eq b] at hmob
      have hrhs :
          C (cprod * (cf b)⁻¹ * η) * (C (cprod * (cf a)⁻¹) * numN P l3) -
            C (cprod * (cf a)⁻¹ * η) * (C (cprod * (cf b)⁻¹) * numN P l3) = 0 := by
        simp only [map_mul]; ring
      rw [hrhs] at hmob
      have hED := mul_ne_zero (centreE_ne_zero hΔ) (centreD_ne_zero hΔ)
      have hC0 : cprod * (cf a)⁻¹ * η - cprod * (cf b)⁻¹ * η = 0 :=
        C_eq_zero.mp ((mul_eq_zero.mp hmob).resolve_left hED)
      have h1 : cprod * η * ((cf a)⁻¹ - (cf b)⁻¹) = 0 := by linear_combination hC0
      exact inv_injective (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hcprod_ne hη)))
    set c : K := cf 0
    have hc_ne : c ≠ 0 := hcf_ne 0
    have hGs' (n : Fin 4) : layerGrad P (single4V n) = C c * l1 := by
      rw [hGs_eq n, hcf_const n 0]
    have hGlag' (n : Fin 4) : layerGrad P (lagW3 n) = C (c ^ 3) * l3 := by
      rw [hGlag_eq n, hcf_const n 0]
      have hcp : cprod * c⁻¹ = c ^ 3 := by
        simp only [cprod, hcf_const 1 0, hcf_const 2 0, hcf_const 3 0, c]
        field_simp [hc_ne]
      rw [hcp]
    -- `G_1 = c * l1`, `H = c^3 * l3` have degree-1 numerators `c * L1` and `c⁻¹ * L0`.
    let G1 : MvPolynomial (Fin 5) K := C c * l1
    let H3 : MvPolynomial (Fin 5) K := C (c ^ 3) * l3
    have hNG1 : numN P G1 = C c * L1 := by rw [numN_C_mul', hNl1]
    have hN'H3 : numN' P H3 = C c⁻¹ * L0 := by
      rw [numN'_C_mul', hN'l3, ← mul_assoc, ← map_mul]
      have : c ^ 3 * cprod⁻¹ = c⁻¹ := by
        simp only [cprod, hcf_const 1 0, hcf_const 2 0, hcf_const 3 0, c]
        field_simp [hc_ne]
      rw [this]
    have hG1_deg : G1.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans hl1_deg
    have hH3_deg : H3.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans hl3_deg
    obtain ⟨m, k, hG1_eq, hNG1_eq⟩ := eq_C_mul_U_add_C_of_deg_numN_le_one hQ hΔ hα hdeg hG1_deg
      (by rw [hNG1]; exact (totalDegree_C_mul_le _ _).trans (le_of_eq hL1_deg))
    obtain ⟨q, t, hH3_eq, hN'H3_eq⟩ := eq_C_mul_D_add_C_of_deg_numN'_le_one hQ hΔ hα hdeg hH3_deg
      (by rw [hN'H3]; exact (totalDegree_C_mul_le _ _).trans (le_of_eq hL0_deg))
    -- Chain rule: `pderiv 1 (layerPoly P) = 4 * G1` and `pderiv 3 (layerPoly P) = 4 * H3`.
    have hF1 : pderiv 1 (layerPoly P) = C 4 * G1 := by
      rw [pderiv_layerPoly_weight1']
      simp only [hGs', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, G1, map_ofNat]
    have hF3 : pderiv 3 (layerPoly P) = C 4 * H3 := by
      rw [pderiv_layerPoly_weight3']
      simp only [hGlag', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, H3, map_ofNat]
    -- Helper: `pderiv 1 (rename midToFin5 q) = rename midToFin5 (pderiv 0 q)` and `pderiv 3 ... = ... pderiv 2 q`.
    have hp1_mid (f : MvPolynomial (Fin 3) K) :
        pderiv (1 : Fin 5) (rename midToFin5 f) = rename midToFin5 (pderiv 0 f) := by
      induction f using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f i hf =>
        simp only [map_mul, rename_X, Derivation.leibniz, hf, pderiv_X, smul_eq_mul]
        fin_cases i <;> simp [midToFin5]
    have hp3_mid (f : MvPolynomial (Fin 3) K) :
        pderiv (3 : Fin 5) (rename midToFin5 f) = rename midToFin5 (pderiv 2 f) := by
      induction f using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f i hf =>
        simp only [map_mul, rename_X, Derivation.leibniz, hf, pderiv_X, smul_eq_mul]
        fin_cases i <;> simp [midToFin5]
    -- From `F_1 = 4 (m (X 0 + γ) + k)` extract `β₁ = 4 m`, `γ₁ = 0`, `δ₁ = 4 m γ + 4 k`, hence `a = 4 k`.
    let a : K := (layerDisc P).coeff (Finsupp.single 0 1)
    let b : K := (layerDisc P).coeff (Finsupp.single 2 1)
    have ha_eq : a = 4 * k := by
      have h1 := hF1
      rw [layerPoly_eq_decomp hQ, hα, map_one, one_mul, hG1_eq, layerGrad_top4V hQ, hα, map_one,
        one_mul] at h1
      simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hp1_mid,
        Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 1),
        Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 1),
        mul_zero, add_zero, zero_add] at h1
      -- Evaluate `h1` at `X 0 ↦ 0, X 4 ↦ 0` to get `pderiv 0 δ = 4 m γ + 4 k`,
      -- and take `pderiv 0` and `pderiv 4` of `h1` to get `pderiv 0 β = 4 m`, `pderiv 0 γ = 0`.
      have hev_mid (f : MvPolynomial (Fin 3) K) :
          eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (rename midToFin5 f) = f := by
        rw [eval₂_rename]
        conv_rhs => rw [← eval₂_C_X f]
        congr 1; funext i; fin_cases i <;> rfl
      have hβ1 : pderiv 0 (layerBeta P) = C (4 * m) := by
        have hp := congrArg (eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) ∘
          pderiv (0 : Fin 5)) h1
        have hp0_mid (f : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 5) (rename midToFin5 f) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hm
          obtain ⟨j, _, hj⟩ := mem_vars_rename midToFin5 _ hm; fin_cases j <;> simp [midToFin5] at hj
        simp only [Function.comp_apply, map_add, Derivation.leibniz, pderiv_X, pderiv_C, hp0_mid,
          smul_eq_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hev_mid] at hp
        simpa [map_mul, map_ofNat] using hp
      have hγ1 : pderiv 0 (layerGamma P) = 0 := by
        have hp := congrArg (eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) ∘
          pderiv (4 : Fin 5)) h1
        have hp4_mid (f : MvPolynomial (Fin 3) K) : pderiv (4 : Fin 5) (rename midToFin5 f) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hm
          obtain ⟨j, _, hj⟩ := mem_vars_rename midToFin5 _ hm; fin_cases j <;> simp [midToFin5] at hj
        simp only [Function.comp_apply, map_add, Derivation.leibniz, pderiv_X, pderiv_C, hp4_mid,
          smul_eq_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hev_mid] at hp
        simpa using hp
      have hδ1 : pderiv 0 (layerDelta P) = C (4 * m) * layerGamma P + C (4 * k) := by
        have hp := congrArg (eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K)) h1
        simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hev_mid, Matrix.cons_val_zero,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero] at hp
        rw [hp]; simp only [map_mul, map_ofNat]; ring
      have hdisc0 : pderiv 0 (layerDisc P) = C (4 * k) := by
        rw [layerDisc, hα, map_one, one_mul, map_sub, Derivation.leibniz, hβ1, hγ1, hδ1]
        simp only [smul_eq_mul, mul_zero]; ring
      rw [pderiv_eq_C_of_totalDegree_le_one (le_of_eq hdeg) 0] at hdisc0
      exact C_injective _ _ hdisc0
    have hb_eq : b = 4 * t := by
      have h3 := hF3
      rw [layerPoly_eq_decomp hQ, hα, map_one, one_mul, hH3_eq, layerGrad_bot4V hQ, hα, map_one,
        one_mul] at h3
      simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hp3_mid,
        Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 3),
        Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 3),
        mul_zero, add_zero, zero_add] at h3
      have hev_mid (f : MvPolynomial (Fin 3) K) :
          eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (rename midToFin5 f) = f := by
        rw [eval₂_rename]
        conv_rhs => rw [← eval₂_C_X f]
        congr 1; funext i; fin_cases i <;> rfl
      have hγ3 : pderiv 2 (layerGamma P) = C (4 * q) := by
        have hp := congrArg (eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) ∘
          pderiv (4 : Fin 5)) h3
        have hp4_mid (f : MvPolynomial (Fin 3) K) : pderiv (4 : Fin 5) (rename midToFin5 f) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hm
          obtain ⟨j, _, hj⟩ := mem_vars_rename midToFin5 _ hm; fin_cases j <;> simp [midToFin5] at hj
        simp only [Function.comp_apply, map_add, Derivation.leibniz, pderiv_X, pderiv_C, hp4_mid,
          smul_eq_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hev_mid] at hp
        simpa [map_mul, map_ofNat] using hp
      have hβ3 : pderiv 2 (layerBeta P) = 0 := by
        have hp := congrArg (eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) ∘
          pderiv (0 : Fin 5)) h3
        have hp0_mid (f : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 5) (rename midToFin5 f) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hm
          obtain ⟨j, _, hj⟩ := mem_vars_rename midToFin5 _ hm; fin_cases j <;> simp [midToFin5] at hj
        simp only [Function.comp_apply, map_add, Derivation.leibniz, pderiv_X, pderiv_C, hp0_mid,
          smul_eq_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hev_mid] at hp
        simpa using hp
      have hδ3 : pderiv 2 (layerDelta P) = C (4 * q) * layerBeta P + C (4 * t) := by
        have hp := congrArg (eval₂ C (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K)) h3
        simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hev_mid, Matrix.cons_val_zero,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero] at hp
        rw [hp]; simp only [map_mul, map_ofNat]; ring
      have hdisc2 : pderiv 2 (layerDisc P) = C (4 * t) := by
        rw [layerDisc, hα, map_one, one_mul, map_sub, Derivation.leibniz, hβ3, hγ3, hδ3]
        simp only [smul_eq_mul, mul_zero]; ring
      rw [pderiv_eq_C_of_totalDegree_le_one (le_of_eq hdeg) 2] at hdisc2
      exact C_injective _ _ hdisc2
    -- Compare `X 3`-coeff in `C k * D - C m * L0 = C c * L1` and `X 0`-coeff in `C t * E - C q * L1 = C c⁻¹ * L0`.
    have hk_cb : k = c * b := by
      have h1 : C k * centreD P - C m * L0 = C c * L1 := hNG1_eq.symm.trans hNG1
      have h2 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 3 1)) h1
      dsimp only [L0, L1, centreDelta0, centreDelta1] at h2
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.castSucc _ (fun j ↦ Fin.ne_of_lt j.is_lt),
        coeff_rename_single_of_notMem_range Fin.castSucc _ (fun j ↦ Fin.ne_of_lt j.is_lt)] at h2
      have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      rw [← hs2, coeff_rename_single_of_injective (Fin.succ_injective 3)] at h2
      simpa [b] using h2
    have ht_ca : t = c⁻¹ * a := by
      have h1 : C t * centreE P - C q * L1 = C c⁻¹ * L0 := hN'H3_eq.symm.trans hN'H3
      have h2 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) h1
      dsimp only [L0, L1, centreDelta0, centreDelta1] at h2
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun j ↦ Fin.succ_ne_zero j),
        coeff_rename_single_of_notMem_range Fin.succ _ (fun j ↦ Fin.succ_ne_zero j)] at h2
      have hc0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
      rw [← hc0, coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h2
      simpa [a] using h2
    have h15a : (15 : K) * a = 0 := by
      have ha16 : a = 16 * a := by
        calc a = 4 * k := ha_eq
          _ = 4 * (c * b) := by rw [hk_cb]
          _ = 4 * (c * (4 * t)) := by rw [hb_eq]
          _ = 4 * (c * (4 * (c⁻¹ * a))) := by rw [ht_ca]
          _ = 16 * a := by field_simp [hc_ne]; ring
      linear_combination -ha16
    have ha0 : a = 0 := (mul_eq_zero.mp h15a).resolve_left (by norm_num)
    have hk0 : k = 0 := by
      have : 4 * k = 0 := ha_eq.symm.trans ha0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hL01 : C (-m) * L0 = C c * L1 := by
      have h1 : C k * centreD P - C m * L0 = C c * L1 := hNG1_eq.symm.trans hNG1
      rw [hk0, map_zero, zero_mul, zero_sub] at h1
      rw [map_neg, neg_mul]; exact h1
    have hm_ne : -m ≠ 0 := by
      intro hm0
      rw [hm0, map_zero, zero_mul] at hL01
      exact mul_ne_zero (by simp [hc_ne]) (centreDelta1_ne_zero hΔ) hL01.symm
    have hassoc : Associated L0 L1 := associated_iff_exists_C_mul.mpr
      ⟨-m * c⁻¹, mul_ne_zero hm_ne (inv_ne_zero hc_ne), by
        apply mul_left_cancel₀ (by simp [hc_ne] : C c ≠ (0 : R4 K))
        rw [← hL01, ← mul_assoc, ← map_mul]
        have : c * (-m * c⁻¹) = -m := by field_simp [hc_ne]
        rw [this]⟩
    exact hL01_not_assoc hassoc

/-- Exclusion of `(layerDisc P).totalDegree = 1` when `layerAlpha P ≠ 0`. -/
theorem false_of_layerDisc_deg_one_alpha_ne_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hdeg : (layerDisc P).totalDegree = 1) (hα : layerAlpha P ≠ 0) : False := by
  let P' : MvPolynomial (Vertex 4) K := C (layerAlpha P)⁻¹ * P
  have hQ' : IsQuadric P' := isQuadric_C_mul hQ _
  have hc' : Consistent5 (polyFn P') := consistent5_C_mul (inv_ne_zero hα) hc
  have hα' : layerAlpha P' = 1 := by
    rw [layerAlpha_C_mul, inv_mul_cancel₀ hα]
  have hdeg' : (layerDisc P').totalDegree = 1 := by
    have hΔ : layerDisc P ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hdeg; exact zero_ne_one hdeg
    rw [layerDisc_C_mul, totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero (inv_ne_zero hα) (inv_ne_zero hα)) hΔ,
      totalDegree_C, zero_add, hdeg]
  exact false_of_layerDisc_deg_one_alpha_one hQ' hc' hdeg' hα'

/-! ### Part 2: `α = 0` and `deg Δ = 1` (`o1-linear-discriminant-zero-endpoint.md`) -/

/-- Polynomial-shift obstruction when `α = 0`, `layerGamma P = 1`, `(layerBeta P).totalDegree = 1`. -/
private theorem false_of_layerDisc_deg_one_alpha_zero_gamma_one [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0) (hγ : layerGamma P = 1)
    (hβdeg : (layerBeta P).totalDegree = 1) : False := by
  have hβ_ne : layerBeta P ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hβdeg; exact zero_ne_one hβdeg
  have hdisc_eq : layerDisc P = -layerBeta P := by simp [layerDisc, hα, hγ]
  have hΔ : layerDisc P ≠ 0 := by rw [hdisc_eq]; exact neg_ne_zero.mpr hβ_ne
  let B0 : R4 K := rename Fin.castSucc (layerBeta P)
  let B1 : R4 K := rename Fin.succ (layerBeta P)
  have hB1_deg : B1.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hβdeg]
  have hB1_ne : B1 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hB1_deg; exact zero_ne_one hB1_deg
  have hB1_irr : Irreducible B1 := irreducible_of_totalDegree_eq_one hB1_deg
  have hB1_prime : Prime B1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hB1_irr
  have hD_eq : centreD P = B0 := by simp [centreD, hα, B0]
  have hE_eq : centreE P = 1 := by simp [centreE, hα, hγ]
  have hΔ1_eq : centreDelta1 P = -B1 := by simp [centreDelta1, hdisc_eq, B1]
  let phi : R4 K := -(B1 * X 0 + rename Fin.succ (layerDelta P))
  have hPhiNum_eq : centrePhiNum P = phi := rfl
  let sHom : R4 K →+* R4 K := eval₂Hom C ![X 1, X 2, X 3, phi]
  have hs_toFF4 (p : R4 K) : toFF4 (sHom p) = layerShift hΔ (toFF4 p) := by
    rw [layerShift_toFF4]
    have hphiF : centrePhi P = toFF4 phi := by simp [centrePhi, hPhiNum_eq, hE_eq]
    change toFF4 (eval₂Hom C ![X 1, X 2, X 3, phi] p) =
      eval₂Hom constFF4 ![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), centrePhi P] p
    rw [hphiF, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  have hs_inj : Function.Injective sHom := by
    intro p q hpq
    apply toFF4_injective
    apply (layerShift hΔ).injective
    rw [← hs_toFF4, ← hs_toFF4, hpq]
  have hs_nonconst (p : R4 K) (hp : p.totalDegree ≠ 0) : (sHom p).totalDegree ≠ 0 := by
    intro h0
    obtain ⟨c, hc_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp h0
    have hp_eq : p = C c := hs_inj (by rw [hc_eq]; simp [sHom])
    rw [hp_eq, totalDegree_C] at hp; exact hp rfl
  -- Polynomial array `gv v := numN' P (layerGrad P v)` in `R4 K`.
  let gv : Vertex 4 → R4 K := fun v ↦ numN' P (layerGrad P v)
  have hgv_ne (v : Vertex 4) : gv v ≠ 0 := numN'_ne_zero hQ hc hΔ v
  have hgv_bot : gv bot4V = B1 := by simp [gv, numN'_bot4V hQ, hΔ1_eq]
  have hgv_top : gv top4V = 1 := by simp [gv, numN'_top4V hQ, hE_eq]
  have hgv_fj (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
      sHom (gv v) * gv (single4V n) = sHom B1 * gv (insert4V n v) := by
    have hfj := numN_first_jet hQ hc hΔ v n hvn
    rw [hΔ1_eq, neg_neg] at hfj
    have hDne : toFF4 (centreD P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
    have h1 : toFF4 (gv v) * (toFF4 (numN P (layerGrad P (single4V n))) / toFF4 (centreD P)) =
        toFF4 B1 * (toFF4 (numN P (layerGrad P (insert4V n v))) / toFF4 (centreD P)) := by
      have hff := congrArg (toFF4 (K := K)) hfj
      simp only [map_mul] at hff
      field_simp [hDne]; linear_combination hff
    have h2 := congrArg (layerShift hΔ) h1
    simp only [map_mul, layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ _), hE_eq, map_one,
      div_one, ← hs_toFF4] at h2
    exact toFF4_injective (by simpa only [map_mul] using h2)
  have hgv_comp (n : Fin 4) : gv (single4V n) * sHom (gv (lagW3 n)) = sHom B1 := by
    have h := hgv_fj (lagW3 n) n (lagW3_apply_self n)
    rw [insert4V_lagW3, hgv_top, mul_one] at h; linear_combination h
  have hgv_inv (i j : Fin 4) : sHom (gv (single4V i)) * gv (single4V j) =
      sHom (gv (single4V j)) * gv (single4V i) := by
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 := hgv_fj (single4V i) j (by simp [single4V, bot4V, Ne.symm hij])
      have h2 := hgv_fj (single4V j) i (by simp [single4V, bot4V, hij])
      rw [h1, h2, insert4V_single4V_comm]
  -- Key non-fixpoint fact: `sHom B1 ≠ C c * B1` for all `c : K`.
  let b0 : K := (layerBeta P).coeff 0
  let b1 : K := (layerBeta P).coeff (Finsupp.single 0 1)
  let b2 : K := (layerBeta P).coeff (Finsupp.single 1 1)
  let b3 : K := (layerBeta P).coeff (Finsupp.single 2 1)
  have hB1_aff : B1 = C b0 + C b1 * X 1 + C b2 * X 2 + C b3 * X 3 := by
    have hβ := eq_affine_of_totalDegree_le_one (le_of_eq hβdeg)
    rw [Fin.sum_univ_three] at hβ
    change rename Fin.succ (layerBeta P) = _
    rw [hβ]
    simp only [map_add, map_mul, rename_C, rename_X, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    rw [hs2]; ring
  have hsB1_eq : sHom B1 = -C b3 * B1 * X 0 + (C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P)) := by
    conv_lhs => rw [hB1_aff]
    simp only [map_add, map_mul, sHom, coe_eval₂Hom, eval₂_C, eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, phi]
    ring
  have hB1_deg0 : B1.degreeOf 0 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
  have hr_deg0 : (C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P) : R4 K).degreeOf 0 = 0 := by
    have hd0 : (rename Fin.succ (layerDelta P) : R4 K).degreeOf 0 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
    have hX2_0 : (X 2 : R4 K).degreeOf 0 = 0 := by rw [degreeOf_X]; decide
    have hX3_0 : (X 3 : R4 K).degreeOf 0 = 0 := by rw [degreeOf_X]; decide
    have h1 : (C b0 + C b1 * X 2 + C b2 * X 3 : R4 K).degreeOf 0 ≤ 0 := by
      refine (degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_add_le 0 _ _).trans (max_le (by simp) ?_)) ?_)
      · exact (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hX2_0])
      · exact (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hX3_0])
    have h2 : (C b3 * rename Fin.succ (layerDelta P) : R4 K).degreeOf 0 ≤ 0 :=
      (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hd0])
    have h3 := (degreeOf_sub_le (0 : Fin 4) _ _).trans (max_le h1 h2)
    omega
  have hsB1_ne_C_mul_B1 (c : K) : sHom B1 ≠ C c * B1 := by
    intro heq
    by_cases hb3 : b3 = 0
    · have hsB1' : sHom B1 = C b0 + C b1 * X 2 + C b2 * X 3 := by
        rw [hsB1_eq, hb3, map_zero]; ring
      rw [hsB1', hB1_aff, hb3, map_zero, zero_mul, add_zero] at heq
      have hX1 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 1 1)) heq
      have hX3 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 3 1)) heq
      have hX2 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 2 1)) heq
      have h12 : (Finsupp.single (2 : Fin 4) (1 : ℕ)) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 1) h; simp at this
      have h13 : (Finsupp.single (3 : Fin 4) (1 : ℕ)) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 1) h; simp at this
      have h01 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 1) h; simp at this
      have h23 : (Finsupp.single (2 : Fin 4) (1 : ℕ)) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
      have h03 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
      have h13' : (Finsupp.single (1 : Fin 4) (1 : ℕ)) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
      have h02 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 2) h; simp at this
      simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
        coeff_C, ↓reduceIte, h12, h13, h01, h23, h03, h13', h02, h12.symm, h23.symm,
        mul_zero, add_zero, zero_add, mul_one] at hX1 hX2 hX3
      have hb2_0 : b2 = 0 := hX3
      rw [hb2_0, mul_zero] at hX2
      have hb1_0 : b1 = 0 := hX2
      have hB1_c : B1 = C b0 := by rw [hB1_aff, hb1_0, hb2_0, hb3]; simp
      rw [hB1_c, totalDegree_C] at hB1_deg; exact zero_ne_one hB1_deg
    · have hdeg_lhs : (sHom B1).degreeOf 0 = 1 := by
        rw [hsB1_eq]
        have h1 : (-C b3 * B1 * X 0 : R4 K).degreeOf 0 = 1 := by
          have hne : -C b3 * B1 ≠ (0 : R4 K) := mul_ne_zero (by rw [← map_neg]; simp [hb3]) hB1_ne
          rw [degreeOf_mul_eq hne (X_ne_zero 0), degreeOf_mul_eq (by rw [← map_neg]; simp [hb3]) hB1_ne,
            ← map_neg, degreeOf_C, hB1_deg0, degreeOf_X]; simp
        have hle : (-C b3 * B1 * X 0 + (C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P))).degreeOf 0 ≤ 1 :=
          (degreeOf_add_le 0 _ _).trans (max_le (le_of_eq h1) (by rw [hr_deg0]; decide))
        have hge : 1 ≤ (-C b3 * B1 * X 0 + (C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P))).degreeOf 0 := by
          by_contra hlt
          have h0 : (-C b3 * B1 * X 0 + (C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P))).degreeOf 0 = 0 := by omega
          have hsub : (-C b3 * B1 * X 0 : R4 K).degreeOf 0 ≤ 0 := by
            have heq' : (-C b3 * B1 * X 0 : R4 K) =
                (-C b3 * B1 * X 0 + (C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P))) -
                  (C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P)) := by ring
            rw [heq']; exact (degreeOf_sub_le 0 _ _).trans (max_le (by omega) (by omega))
          omega
        omega
      have hdeg_rhs : (C c * B1).degreeOf 0 ≤ 0 :=
        (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hB1_deg0])
      rw [heq] at hdeg_lhs; omega
  have hsB1_ne_0 : sHom B1 ≠ 0 := fun h0 ↦ hB1_ne (hs_inj (h0.trans sHom.map_zero.symm))
  have hsB1_deg_ne0 : (sHom B1).totalDegree ≠ 0 := hs_nonconst B1 (by omega)
  -- Common exclusion of `g_i = C c_i` and `g_i = C c_i * sHom B1`.
  have hno_all_const (cf : Fin 4 → K) (hcf : ∀ n, cf n ≠ 0) (hg : ∀ n, gv (single4V n) = C (cf n)) : False := by
    have hfj := hgv_fj (single4V 0) 1 (by decide)
    rw [hg 0, hg 1] at hfj
    have hsC : sHom (C (cf 0)) = C (cf 0) := by simp [sHom]
    rw [hsC] at hfj
    have hdvd : (sHom B1).totalDegree + (gv (insert4V 1 (single4V 0))).totalDegree = 0 := by
      rw [← totalDegree_mul_eq hsB1_ne_0 (hgv_ne _), ← hfj, ← map_mul, totalDegree_C]
    exact hsB1_deg_ne0 (by omega)
  have hno_all_sB1 (cf : Fin 4 → K) (hcf : ∀ n, cf n ≠ 0)
      (hg : ∀ n, gv (single4V n) = C (cf n) * sHom B1) : False := by
    have hsC (c : K) : sHom (C c) = C c := by simp [sHom]
    have hiter : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k → k ≥ 1 →
        ∃ d : K, d ≠ 0 ∧ gv v = C d * (sHom^[k] B1) := by
      intro k
      induction k with
      | zero => intro _ _ hk; omega
      | succ k ih =>
        intro v hv _
        rcases k with _ | k
        · obtain ⟨n, rfl⟩ := exists_single4V_w1 v hv
          exact ⟨cf n, hcf n, hg n⟩
        · obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
            by_contra hnone; push Not at hnone
            have h0 : v = bot4V := by funext i; exact Bool.eq_false_iff.mpr (hnone i)
            rw [h0] at hv
            have h0w : weight bot4V = 0 := by decide
            omega
          let u : Vertex 4 := Function.update v n false
          have hun : u n = false := by simp [u]
          have hins : insert4V n u = v := by
            funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
          have huw : weight u = k + 1 := by
            have hset : Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true) =
                insert n (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hi : i = n
              · subst hi; simp [insert4V]
              · simp [insert4V, hi]
            have h1 : weight (insert4V n u) = weight u + 1 := by
              change (Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true)).card =
                (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)).card + 1
              rw [hset, Finset.card_insert_of_notMem (by simp [hun])]
            rw [hins, hv] at h1; omega
          obtain ⟨du, hdu, hgu⟩ := ih u huw (by omega)
          have hfj := hgv_fj u n hun
          rw [hins, hgu, hg n, map_mul, hsC] at hfj
          have hstep : sHom (sHom^[k + 1] B1) = sHom^[k + 2] B1 :=
            (Function.iterate_succ_apply' sHom (k + 1) B1).symm
          rw [hstep] at hfj
          have hgv' : gv v = C (du * cf n) * (sHom^[k + 2] B1) := by
            apply mul_left_cancel₀ hsB1_ne_0
            rw [← hfj, map_mul]; ring
          exact ⟨du * cf n, mul_ne_zero hdu (hcf n), hgv'⟩
    obtain ⟨d, hd, htop⟩ := hiter 4 top4V (by decide) (by omega)
    rw [hgv_top] at htop
    have hdeg_s4 : (sHom^[4] B1).totalDegree ≠ 0 := by
      have : ∀ m : ℕ, (sHom^[m] B1).totalDegree ≠ 0 := by
        intro m; induction m with
        | zero => simp [hB1_deg]
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hs_nonconst _ ihm
      exact this 4
    have hs4_ne : sHom^[4] B1 ≠ 0 := fun h0 ↦ hdeg_s4 (by simp [h0])
    have h1 := totalDegree_mul_eq (by simp [hd] : C d ≠ (0 : R4 K)) hs4_ne
    rw [← htop, totalDegree_one, totalDegree_C, zero_add] at h1
    exact hdeg_s4 h1.symm
  -- Split on whether `sHom B1` is irreducible or `b3 ≠ 0 ∧ B1 ∣ r`.
  set r : R4 K := C b0 + C b1 * X 2 + C b2 * X 3 - C b3 * rename Fin.succ (layerDelta P)
  by_cases hred : b3 ≠ 0 ∧ B1 ∣ r
  · -- Section 1.2: `sHom B1 = B1 * m` with `m = -b3 X 0 + q` nonconstant affine.
    obtain ⟨hb3, q, hq⟩ := hred
    have hr_deg : r.totalDegree ≤ 2 := by
      have h1 : (C b0 + C b1 * X 2 + C b2 * X 3 : R4 K).totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
          ((totalDegree_C_mul_le _ _).trans (by simp)))) ((totalDegree_C_mul_le _ _).trans (by simp)))
      have h2 : (C b3 * rename Fin.succ (layerDelta P) : R4 K).totalDegree ≤ 2 :=
        (totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (totalDegree_layerDelta_le hQ))
      exact (totalDegree_sub _ _).trans (max_le (by omega) h2)
    have hq_deg : q.totalDegree ≤ 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have h1 := totalDegree_mul_eq hB1_ne hq0
        rw [← hq, hB1_deg] at h1; omega
    have hq_deg0 : q.degreeOf 0 = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have h1 := degreeOf_mul_eq hB1_ne hq0 (n := (0 : Fin 4))
        rw [← hq, hr_deg0, hB1_deg0, zero_add] at h1; exact h1.symm
    let m : R4 K := -C b3 * X 0 + q
    have hsB1_fac : sHom B1 = B1 * m := by
      rw [hsB1_eq]; change _ + r = B1 * (-C b3 * X 0 + q); rw [hq]; ring
    have hm_deg0 : m.degreeOf 0 = 1 := by
      have h1 : (-C b3 * X 0 : R4 K).degreeOf 0 = 1 := by
        rw [← map_neg, degreeOf_mul_eq (by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hb3) (X_ne_zero 0),
          degreeOf_C, degreeOf_X]; simp
      have hle : m.degreeOf 0 ≤ 1 := (degreeOf_add_le 0 (-C b3 * X 0) q).trans (max_le (le_of_eq h1) (by omega))
      have hge : 1 ≤ m.degreeOf 0 := by
        by_contra hlt
        have hm0 : m.degreeOf 0 = 0 := by omega
        have : (-C b3 * X 0 : R4 K).degreeOf 0 ≤ 0 := by
          have : (-C b3 * X 0 : R4 K) = m - q := by simp [m]
          rw [this]; exact (degreeOf_sub_le 0 m q).trans (max_le (by omega) (by omega))
        omega
      omega
    have hm_deg : m.totalDegree = 1 := by
      have hle : m.totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by rw [← map_neg]; exact (totalDegree_C_mul_le _ _).trans (by simp)) hq_deg)
      have hge : 1 ≤ m.totalDegree := by rw [← hm_deg0]; exact degreeOf_le_totalDegree _ _
      omega
    have hm_ne : m ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hm_deg; exact zero_ne_one hm_deg
    have hm_irr : Irreducible m := irreducible_of_totalDegree_eq_one hm_deg
    have hm_prime : Prime m := UniqueFactorizationMonoid.irreducible_iff_prime.mp hm_irr
    have hB1m_not_assoc : ¬ Associated B1 m := by
      intro h
      obtain ⟨c, _, heq⟩ := associated_iff_exists_C_mul.mp h
      have hle : (C c * B1).degreeOf 0 ≤ 0 := (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hB1_deg0])
      rw [← heq, hm_deg0] at hle; omega
    -- Each `gv (single4V n)` divides `B1 * m`, so has the form `C c * B1^a * m^e` with `a, e ∈ {0, 1}`.
    have hsing_fac (n : Fin 4) :
        ∃ (c : K) (a e : Bool), c ≠ 0 ∧
          gv (single4V n) = C c * (if a then B1 else 1) * (if e then m else 1) := by
      have hdvd : gv (single4V n) ∣ B1 * m := ⟨sHom (gv (lagW3 n)), by rw [← hsB1_fac, hgv_comp n]⟩
      by_cases hB : B1 ∣ gv (single4V n)
      · obtain ⟨u, hu⟩ := hB
        have hu_dvd : u ∣ m := by
          obtain ⟨w, hw⟩ := hdvd
          refine ⟨w, mul_left_cancel₀ hB1_ne ?_⟩
          rw [hu] at hw; linear_combination hw
        by_cases hu_unit : IsUnit u
        · obtain ⟨c, hc_ne, rfl⟩ := isUnit_mvPolynomial_iff.mp hu_unit
          exact ⟨c, true, false, hc_ne, by rw [hu]; simp [mul_comm]⟩
        · obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp
            (assoc_of_dvd_irr hm_irr hu_unit hu_dvd).symm
          exact ⟨c, true, true, hc_ne, by rw [hu, heq]; simp; ring⟩
      · have hdvd_m : gv (single4V n) ∣ m := by
          obtain ⟨w, hw⟩ := hdvd
          have hB_w : B1 ∣ w := (hB1_prime.dvd_or_dvd ⟨m, hw.symm⟩).resolve_left hB
          obtain ⟨w', rfl⟩ := hB_w
          exact ⟨w', mul_left_cancel₀ hB1_ne (by linear_combination hw)⟩
        by_cases hunit : IsUnit (gv (single4V n))
        · obtain ⟨c, hc_ne, heq⟩ := isUnit_mvPolynomial_iff.mp hunit
          exact ⟨c, false, false, hc_ne, by simp [heq]⟩
        · obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp
            (assoc_of_dvd_irr hm_irr hunit hdvd_m).symm
          exact ⟨c, false, true, hc_ne, by simp [heq]⟩
    choose cf af ef hcf_ne hgv_fac using hsing_fac
    -- Prove `sHom m ≠ C c * m^2`, `sHom m ≠ C c * m`, `sHom m ≠ C c` for all `c ≠ 0`.
    have hsC (c : K) : sHom (C c) = C c := by simp [sHom]
    have hsm_deg0_le : (sHom m).degreeOf 0 ≤ 1 := by
      have hadd : ∀ p q : R4 K, p.degreeOf 0 ≤ 1 → q.degreeOf 0 ≤ 1 → (p + q).degreeOf 0 ≤ 1 :=
        fun p q hp hq ↦ (degreeOf_add_le 0 p q).trans (max_le hp hq)
      have haff := eq_affine_of_totalDegree_le_one (le_of_eq hm_deg)
      rw [haff, Fin.sum_univ_four, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul,
        map_mul]
      simp only [sHom, coe_eval₂Hom, eval₂_C, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hphi0 : phi.degreeOf 0 ≤ 1 := by
        dsimp only [phi]
        rw [degreeOf_neg]
        refine (degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le 0 _ _).trans (by rw [hB1_deg0, degreeOf_X]; simp)
        · rw [degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]; decide
      have hX1_0 : (X 1 : R4 K).degreeOf 0 = 0 := by rw [degreeOf_X]; decide
      have hX2_0 : (X 2 : R4 K).degreeOf 0 = 0 := by rw [degreeOf_X]; decide
      have hX3_0 : (X 3 : R4 K).degreeOf 0 = 0 := by rw [degreeOf_X]; decide
      have h0 : (C (m.coeff 0) : R4 K).degreeOf 0 ≤ 1 := by simp
      have h1 : (C (m.coeff (Finsupp.single 0 1)) * X 1 : R4 K).degreeOf 0 ≤ 1 :=
        (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hX1_0]; decide)
      have h2 : (C (m.coeff (Finsupp.single 1 1)) * X 2 : R4 K).degreeOf 0 ≤ 1 :=
        (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hX2_0]; decide)
      have h3 : (C (m.coeff (Finsupp.single 2 1)) * X 3 : R4 K).degreeOf 0 ≤ 1 :=
        (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hX3_0]; decide)
      have h4 : (C (m.coeff (Finsupp.single 3 1)) * phi : R4 K).degreeOf 0 ≤ 1 :=
        (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, zero_add]; exact hphi0)
      exact hadd _ _ h0 (hadd _ _ (hadd _ _ (hadd _ _ h1 h2) h3) h4)
    have hsm_ne_C (c : K) : sHom m ≠ C c := fun heq ↦
      hs_nonconst m (by omega) (by rw [heq, totalDegree_C])
    have hsm_ne_m2 (c : K) (hc_ne : c ≠ 0) : sHom m ≠ C c * m ^ 2 := by
      intro heq
      have h2 : (C c * m ^ 2).degreeOf 0 = 2 := by
        rw [degreeOf_mul_eq (by simp [hc_ne]) (pow_ne_zero 2 hm_ne), degreeOf_C, zero_add,
          sq, degreeOf_mul_eq hm_ne hm_ne, hm_deg0]
      rw [← heq] at h2; omega
    have hsm_ne_m (c : K) (hc_ne : c ≠ 0) : sHom m ≠ C c * m := by
      intro heq
      -- Compare `pderiv 0` (the `X 0`-coefficient): `pderiv 0 (sHom m) = -m_3 * B1`,
      -- while `pderiv 0 (C c * m) = -c * b3` (a nonzero constant!).
      have hsm_p0 : pderiv 0 (sHom m) = C (-(m.coeff (Finsupp.single 3 1))) * B1 := by
        have haff := eq_affine_of_totalDegree_le_one (le_of_eq hm_deg)
        have hsm_aff : sHom m =
            C (m.coeff 0) + C (m.coeff (Finsupp.single 0 1)) * X 1 +
              C (m.coeff (Finsupp.single 1 1)) * X 2 + C (m.coeff (Finsupp.single 2 1)) * X 3 +
              C (m.coeff (Finsupp.single 3 1)) * phi := by
          conv_lhs => rw [haff, Fin.sum_univ_four]
          simp only [map_add, map_mul, sHom, coe_eval₂Hom, eval₂_C, eval₂_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons]
          ring
        rw [hsm_aff]
        have hp0_B1 : pderiv (0 : Fin 4) B1 = 0 :=
          pderiv_eq_zero_of_notMem_vars (by intro hm0; obtain ⟨i, _, hi⟩ := mem_vars_rename Fin.succ _ hm0; exact Fin.succ_ne_zero i hi)
        have hp0_δ : pderiv (0 : Fin 4) (rename Fin.succ (layerDelta P)) = 0 :=
          pderiv_eq_zero_of_notMem_vars (by intro hm0; obtain ⟨i, _, hi⟩ := mem_vars_rename Fin.succ _ hm0; exact Fin.succ_ne_zero i hi)
        have hp0_phi : pderiv (0 : Fin 4) phi = -B1 := by
          dsimp only [phi]
          simp [Derivation.leibniz, hp0_B1, hp0_δ]
        simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, hp0_phi, smul_eq_mul,
          Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
          Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)]
        simp [map_neg]
      have hm_p0 : pderiv 0 (C c * m) = C (-c * b3) := by
        have hp0_q : pderiv (0 : Fin 4) q = 0 := by
          have := eq_affine_of_totalDegree_le_one hq_deg
          rw [this, Fin.sum_univ_four]
          have hq0_coeff : q.coeff (Finsupp.single 0 1) = 0 := by
            by_contra hne
            have hmem : Finsupp.single 0 1 ∈ q.support := mem_support_iff.mpr hne
            have := monomial_le_degreeOf 0 hmem; simp [hq_deg0] at this
          simp [hq0_coeff]
        simp [m, Derivation.leibniz, hp0_q, map_neg, map_mul]
      have h0 := congrArg (pderiv (0 : Fin 4)) heq
      rw [hsm_p0, hm_p0] at h0
      by_cases hm3 : m.coeff (Finsupp.single 3 1) = 0
      · rw [hm3, neg_zero, map_zero, zero_mul] at h0
        exact mul_ne_zero (neg_ne_zero.mpr hc_ne) hb3 (C_eq_zero.mp h0.symm)
      · have hdeg1 : (C (-(m.coeff (Finsupp.single 3 1))) * B1).totalDegree = 1 := by
          rw [totalDegree_mul_eq (by simp [hm3]) hB1_ne, totalDegree_C, zero_add, hB1_deg]
        rw [h0, totalDegree_C] at hdeg1; exact zero_ne_one hdeg1
    -- All four pairs `(af n, ef n)` are equal.
    have hall_eq_type (i j : Fin 4) : af i = af j ∧ ef i = ef j := by
      have hinv := hgv_inv i j
      rw [hgv_fac i, hgv_fac j] at hinv
      simp only [map_mul, hsC] at hinv
      have hci_cj : C (cf i) * C (cf j) ≠ (0 : R4 K) := by
        rw [← map_mul, ne_eq, C_eq_zero]; exact mul_ne_zero (hcf_ne i) (hcf_ne j)
      -- Cancel `C (cf i) * C (cf j)` after regrouping.
      have hcore :
          sHom (if af i then B1 else 1) * sHom (if ef i then m else 1) *
              ((if af j then B1 else 1) * (if ef j then m else 1)) =
            sHom (if af j then B1 else 1) * sHom (if ef j then m else 1) *
              ((if af i then B1 else 1) * (if ef i then m else 1)) := by
        apply mul_left_cancel₀ hci_cj
        linear_combination hinv
      have hsm_ne : sHom m ≠ 0 := fun h0 ↦ hm_ne (hs_inj (h0.trans sHom.map_zero.symm))
      have hsB1_ne : sHom B1 ≠ 0 := by rw [hsB1_fac]; exact mul_ne_zero hB1_ne hm_ne
      by_cases haf : af i = af j
      · refine ⟨haf, ?_⟩
        rw [haf] at hcore
        have hfac_ne : sHom (if af j then B1 else 1) * (if af j then B1 else 1) ≠ 0 := by
          cases af j <;> simp [hsB1_ne, hB1_ne]
        have hcore_e :
            sHom (if ef i then m else 1) * (if ef j then m else 1) =
              sHom (if ef j then m else 1) * (if ef i then m else 1) := by
          apply mul_left_cancel₀ hfac_ne
          linear_combination hcore
        cases hei : ef i <;> cases hej : ef j <;> simp [hei, hej] at hcore_e
        · rfl
        · exfalso; apply hsm_ne_m 1 one_ne_zero; rw [map_one, one_mul]; exact hcore_e.symm
        · exfalso; apply hsm_ne_m 1 one_ne_zero; rw [map_one, one_mul]; exact hcore_e
        · rfl
      · exfalso
        by_cases hef : ef i = ef j
        · rw [hef] at hcore
          have hfac_ne : sHom (if ef j then m else 1) * (if ef j then m else 1) ≠ 0 := by
            cases ef j <;> simp [hsm_ne, hm_ne]
          have hcore_a :
              sHom (if af i then B1 else 1) * (if af j then B1 else 1) =
                sHom (if af j then B1 else 1) * (if af i then B1 else 1) := by
            apply mul_left_cancel₀ hfac_ne
            linear_combination hcore
          cases hai : af i <;> cases haj : af j <;> simp [hai, haj] at haf hcore_a
          · apply hsB1_ne_C_mul_B1 1; rw [map_one, one_mul]; exact hcore_a.symm
          · apply hsB1_ne_C_mul_B1 1; rw [map_one, one_mul]; exact hcore_a
        · cases hai : af i <;> cases haj : af j <;> cases hei : ef i <;> cases hej : ef j <;>
            simp [hai, haj, hei, hej] at haf hef hcore
          · apply hsm_ne_C 1; rw [map_one]
            rw [hsB1_fac] at hcore
            apply mul_left_cancel₀ (mul_ne_zero hB1_ne hm_ne); linear_combination -hcore
          · apply hsm_ne_m2 1 one_ne_zero; rw [map_one, one_mul]
            rw [hsB1_fac] at hcore
            apply mul_left_cancel₀ hB1_ne; linear_combination hcore
          · apply hsm_ne_m2 1 one_ne_zero; rw [map_one, one_mul]
            rw [hsB1_fac] at hcore
            apply mul_left_cancel₀ hB1_ne; linear_combination -hcore
          · apply hsm_ne_C 1; rw [map_one]
            rw [hsB1_fac] at hcore
            apply mul_left_cancel₀ (mul_ne_zero hB1_ne hm_ne); linear_combination hcore
    -- Exclude all four common types `(af 0, ef 0)`.
    cases ha0 : af 0 <;> cases he0 : ef 0
    · -- `(false, false)`: all `gv (single4V n) = C (cf n)`.
      exact hno_all_const cf hcf_ne fun n ↦ by
        obtain ⟨ha, he⟩ := hall_eq_type n 0
        simpa [ha, he, ha0, he0] using hgv_fac n
    · -- `(false, true)`: all `gv (single4V n) = C (cf n) * m`.
      have hgm (n : Fin 4) : gv (single4V n) = C (cf n) * m := by
        obtain ⟨ha, he⟩ := hall_eq_type n 0
        simpa [ha, he, ha0, he0] using hgv_fac n
      -- Pair identity gives `B1 ∣ sHom m`, so `sHom m = B1 * n` with `n = a * m + k`.
      have hfj01 := hgv_fj (single4V 0) 1 (by decide)
      rw [hgm 0, hgm 1, map_mul, hsC, hsB1_fac] at hfj01
      have hpair : sHom m * C (cf 0 * cf 1) = B1 * gv (insert4V 1 (single4V 0)) := by
        apply mul_left_cancel₀ hm_ne
        simp only [map_mul] at hfj01 ⊢; linear_combination hfj01
      set n : R4 K := C (cf 0 * cf 1)⁻¹ * gv (insert4V 1 (single4V 0))
      have hsm_eq_Bn : sHom m = B1 * n := by
        apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero (hcf_ne 0) (hcf_ne 1) : C (cf 0 * cf 1) ≠ (0 : R4 K))
        have hinv : C (cf 0 * cf 1) * C (cf 0 * cf 1)⁻¹ = (1 : R4 K) := by
          rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero (hcf_ne 0) (hcf_ne 1)), map_one]
        simp only [n]
        linear_combination hpair - B1 * gv (insert4V 1 (single4V 0)) * hinv
      -- Express `sHom m` using `phi = (B1 * m - u) / b3` where `u = b0 + b1 X 2 + b2 X 3`.
      let m0 : K := m.coeff 0
      let m1 : K := m.coeff (Finsupp.single 1 1)
      let m2 : K := m.coeff (Finsupp.single 2 1)
      let m3 : K := m.coeff (Finsupp.single 3 1)
      have hm_aff : m = C m0 - C b3 * X 0 + C m1 * X 1 + C m2 * X 2 + C m3 * X 3 := by
        have haff := eq_affine_of_totalDegree_le_one (le_of_eq hm_deg)
        rw [Fin.sum_univ_four] at haff
        have hm_x0 : m.coeff (Finsupp.single 0 1) = -b3 := by
          have hq0_c : q.coeff (Finsupp.single 0 1) = 0 := by
            by_contra hne
            have := monomial_le_degreeOf 0 (mem_support_iff.mpr hne); simp [hq_deg0] at this
          simp [m, AddMonoidAlgebra.coeff_add, hq0_c]
        rw [haff, hm_x0]; simp only [map_neg, m0, m1, m2, m3]; ring
      let u : R4 K := C b0 + C b1 * X 2 + C b2 * X 3
      have hphi_rel : C b3 * phi = B1 * m - u := by
        have h1 : sHom B1 = u + C b3 * phi := by
          rw [hB1_aff]
          simp only [map_add, map_mul, sHom, coe_eval₂Hom, eval₂_C, eval₂_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, u]
        rw [hsB1_fac] at h1; linear_combination -h1
      let a : K := m3 * b3⁻¹
      let rem : R4 K := C m0 + C m1 * X 2 + C m2 * X 3 - C b3 * X 1 - C a * u
      have hsm_split : sHom m = C a * B1 * m + rem := by
        apply mul_left_cancel₀ (by simp [hb3] : C b3 ≠ (0 : R4 K))
        have hba : C b3 * C a = (C m3 : R4 K) := by
          rw [← map_mul]; congr 1; simp [a]; field_simp [hb3]
        have hs_m : sHom m = C m0 - C b3 * X 1 + C m1 * X 2 + C m2 * X 3 + C m3 * phi := by
          rw [hm_aff]
          simp only [map_add, map_sub, map_mul, sHom, coe_eval₂Hom, eval₂_C, eval₂_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
        rw [hs_m]; simp only [rem]
        linear_combination C m3 * hphi_rel - (B1 * m - u) * hba
      have hrem_deg : rem.totalDegree ≤ 1 := by
        have hu_deg : u.totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
            ((totalDegree_C_mul_le _ _).trans (by simp)))) ((totalDegree_C_mul_le _ _).trans (by simp)))
        refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_C_mul_le _ _).trans hu_deg))
        refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_C_mul_le _ _).trans (by simp)))
        exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
          ((totalDegree_C_mul_le _ _).trans (by simp)))) ((totalDegree_C_mul_le _ _).trans (by simp)))
      have hB1_dvd_rem : B1 ∣ rem := ⟨n - C a * m, by linear_combination hsm_eq_Bn - hsm_split⟩
      obtain ⟨k, hk_eq⟩ : ∃ k : K, rem = C k * B1 := by
        obtain ⟨w, hw⟩ := hB1_dvd_rem
        by_cases hw0 : w = 0
        · exact ⟨0, by simp [hw, hw0]⟩
        · have h1 := totalDegree_mul_eq hB1_ne hw0
          rw [← hw, hB1_deg] at h1
          obtain ⟨k, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp (show w.totalDegree = 0 by omega)
          exact ⟨k, by rw [hw, mul_comm]⟩
      have hn_eq : n = C a * m + C k := by
        apply mul_left_cancel₀ hB1_ne
        linear_combination -hsm_eq_Bn + hsm_split + hk_eq
      -- Triple identity gives `B1 ∣ sHom n = C a * B1 * n + C k`, hence `B1 ∣ C k`, so `k = 0`.
      have hfj012 := hgv_fj (insert4V 1 (single4V 0)) 2 (by decide)
      have hg01 : gv (insert4V 1 (single4V 0)) = C (cf 0 * cf 1) * n := by
        simp only [n, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (mul_ne_zero (hcf_ne 0) (hcf_ne 1)),
          map_one, one_mul]
      rw [hg01, hgm 2, map_mul, hsC, hsB1_fac] at hfj012
      have hB1_dvd_sn : B1 ∣ sHom n := by
        have h1 : C (cf 0 * cf 1 * cf 2) * sHom n = B1 * gv (insert4V 2 (insert4V 1 (single4V 0))) := by
          apply mul_left_cancel₀ hm_ne
          simp only [map_mul] at hfj012 ⊢; linear_combination hfj012
        refine ⟨C (cf 0 * cf 1 * cf 2)⁻¹ * gv (insert4V 2 (insert4V 1 (single4V 0))), ?_⟩
        apply mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero (mul_ne_zero (hcf_ne 0) (hcf_ne 1)) (hcf_ne 2) :
            C (cf 0 * cf 1 * cf 2) ≠ (0 : R4 K))
        have hinv : C (cf 0 * cf 1 * cf 2) * C (cf 0 * cf 1 * cf 2)⁻¹ = (1 : R4 K) := by
          rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (hcf_ne 0) (hcf_ne 1)) (hcf_ne 2)),
            map_one]
        linear_combination h1 - B1 * gv (insert4V 2 (insert4V 1 (single4V 0))) * hinv
      have hsn_eq : sHom n = C a * B1 * n + C k := by
        conv_lhs => rw [hn_eq]
        rw [map_add, map_mul, hsC, hsC, hsm_eq_Bn]; ring
      have hB1_dvd_Ck : B1 ∣ C k := by
        obtain ⟨w, hw⟩ := hB1_dvd_sn
        exact ⟨w - C a * n, by linear_combination hw - hsn_eq⟩
      have hk0 : k = 0 := by
        by_contra hkne
        exact hB1_irr.not_isUnit (isUnit_of_dvd_unit hB1_dvd_Ck (isUnit_mvPolynomial_iff.mpr ⟨k, hkne, rfl⟩))
      have hsm_sB1 : sHom m = sHom (C a * B1) := by
        rw [map_mul, hsC, hsB1_fac, hsm_eq_Bn, hn_eq, hk0, map_zero, add_zero]; ring
      have hm_eq_aB1 : m = C a * B1 := hs_inj hsm_sB1
      have hle : (C a * B1).degreeOf 0 ≤ 0 := (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_C, hB1_deg0])
      rw [← hm_eq_aB1, hm_deg0] at hle; omega
    · -- `(true, false)`: all `gv (single4V n) = C (cf n) * B1`, so all `gv v = C d * B1`, contradicting `gv top4V = 1`.
      have hgB (n : Fin 4) : gv (single4V n) = C (cf n) * B1 := by
        obtain ⟨ha, he⟩ := hall_eq_type n 0
        simpa [ha, he, ha0, he0] using hgv_fac n
      have hall_B1 : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k → k ≥ 1 →
          ∃ d : K, d ≠ 0 ∧ gv v = C d * B1 := by
        intro k; induction k with
        | zero => intro _ _ hk; omega
        | succ k ih =>
          intro v hv _
          rcases k with _ | k
          · obtain ⟨n, rfl⟩ := exists_single4V_w1 v hv; exact ⟨cf n, hcf_ne n, hgB n⟩
          · obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
              by_contra hnone; push Not at hnone
              have h0 : v = bot4V := by funext i; exact Bool.eq_false_iff.mpr (hnone i)
              rw [h0] at hv
              have h0w : weight bot4V = 0 := by decide
              omega
            let u : Vertex 4 := Function.update v n false
            have hun : u n = false := by simp [u]
            have hins : insert4V n u = v := by
              funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
            have huw : weight u = k + 1 := by
              have hset : Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true) =
                  insert n (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hi : i = n
                · subst hi; simp [insert4V]
                · simp [insert4V, hi]
              have h1 : weight (insert4V n u) = weight u + 1 := by
                change (Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true)).card =
                  (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)).card + 1
                rw [hset, Finset.card_insert_of_notMem (by simp [hun])]
              rw [hins, hv] at h1; omega
            obtain ⟨du, hdu, hgu⟩ := ih u huw (by omega)
            have hfj := hgv_fj u n hun
            rw [hins, hgu, hgB n, map_mul, hsC] at hfj
            have hgv' : gv v = C (du * cf n) * B1 := by
              apply mul_left_cancel₀ hsB1_ne_0
              rw [← hfj, map_mul]; ring
            exact ⟨du * cf n, mul_ne_zero hdu (hcf_ne n), hgv'⟩
      obtain ⟨d, hd, htop⟩ := hall_B1 4 top4V (by decide) (by omega)
      rw [hgv_top] at htop
      have h1 := totalDegree_mul_eq (by simp [hd] : C d ≠ (0 : R4 K)) hB1_ne
      rw [← htop, totalDegree_one, totalDegree_C, zero_add, hB1_deg] at h1
      exact zero_ne_one h1
    · -- `(true, true)`: all `gv (single4V n) = C (cf n) * sHom B1`.
      exact hno_all_sB1 cf hcf_ne fun n ↦ by
        obtain ⟨ha, he⟩ := hall_eq_type n 0
        have := hgv_fac n
        simp only [ha, he, ha0, he0, ↓reduceIte] at this
        rw [this, hsB1_fac, mul_assoc]
  · -- Section 1.1: `sHom B1` is irreducible!
    have hsB1_irr : Irreducible (sHom B1) := by
      by_cases hb3 : b3 = 0
      · have hsB1' : sHom B1 = C b0 + C b1 * X 2 + C b2 * X 3 := by
          rw [hsB1_eq]; dsimp only [r]; rw [hb3, map_zero]; ring
        have hle : (sHom B1).totalDegree ≤ 1 := by
          rw [hsB1']
          exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
            ((totalDegree_C_mul_le _ _).trans (by simp)))) ((totalDegree_C_mul_le _ _).trans (by simp)))
        exact irreducible_of_totalDegree_eq_one (by omega)
      · have hndvd : ¬ B1 ∣ r := fun hd ↦ hred ⟨hb3, hd⟩
        -- `sHom B1 = (-b3 B1) * X 0 + r` has `degreeOf 0 = 1` and coprime coefficients in `X 0`.
        have hdeg0 : (sHom B1).degreeOf 0 = 1 := by
          rw [hsB1_eq]
          have h1 : (-C b3 * B1 * X 0 : R4 K).degreeOf 0 = 1 := by
            rw [degreeOf_mul_eq (mul_ne_zero (by rw [← map_neg]; simp [hb3]) hB1_ne) (X_ne_zero 0),
              degreeOf_mul_eq (by rw [← map_neg]; simp [hb3]) hB1_ne, ← map_neg, degreeOf_C,
              hB1_deg0, degreeOf_X]; simp
          have hle := (degreeOf_add_le 0 _ r).trans (max_le (le_of_eq h1) (by omega))
          have hge : 1 ≤ (-C b3 * B1 * X 0 + r).degreeOf 0 := by
            by_contra hlt
            have h0 : (-C b3 * B1 * X 0 + r).degreeOf 0 = 0 := by omega
            have : (-C b3 * B1 * X 0 : R4 K).degreeOf 0 ≤ 0 := by
              have : (-C b3 * B1 * X 0 : R4 K) = (-C b3 * B1 * X 0 + r) - r := by ring
              rw [this]; exact (degreeOf_sub_le 0 _ _).trans (max_le (by omega) (by omega))
            omega
          omega
        refine ⟨fun hu ↦ hsB1_deg_ne0 (by
          obtain ⟨c, _, heq⟩ := isUnit_mvPolynomial_iff.mp hu; rw [heq, totalDegree_C]), ?_⟩
        intro a b hab
        have ha_ne : a ≠ 0 := fun h0 ↦ hsB1_ne_0 (by rw [hab, h0, zero_mul])
        have hb_ne : b ≠ 0 := fun h0 ↦ hsB1_ne_0 (by rw [hab, h0, mul_zero])
        have hsum0 := degreeOf_mul_eq ha_ne hb_ne (n := (0 : Fin 4))
        rw [← hab, hdeg0] at hsum0
        -- One of `a, b` has `degreeOf 0 = 0`; any factor of `degreeOf 0 = 0` divides both `-b3 B1` and `r`.
        have hfac_unit (u v : R4 K) (huv : sHom B1 = u * v) (hu0 : u.degreeOf 0 = 0) : IsUnit u := by
          have hv_ne : v ≠ 0 := fun h0 ↦ hsB1_ne_0 (by rw [huv, h0, mul_zero])
          let ev0 : R4 K →+* R4 K := eval₂Hom C ![0, X 1, X 2, X 3]
          let v0 : R4 K := ev0 v
          let v1 : R4 K := pderiv 0 v
          have hev0_fix : ∀ p : R4 K, p.degreeOf 0 = 0 → ev0 p = p := by
            intro p hp
            conv_lhs => rw [p.as_sum]
            conv_rhs => rw [p.as_sum]
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro s hs
            have hs0 : s 0 = 0 := by
              have := monomial_le_degreeOf 0 hs; omega
            rw [coe_eval₂Hom, eval₂_monomial, monomial_eq]
            congr 1
            rw [Finsupp.prod, Finsupp.prod]
            apply Finset.prod_congr rfl
            intro i hi
            fin_cases i
            · exact False.elim (Finsupp.mem_support_iff.mp hi hs0)
            · simp
            · simp
            · simp
          have hu_ev : ev0 u = u := hev0_fix u hu0
          have hu_p0 : pderiv (0 : Fin 4) u = 0 := by
            apply pderiv_eq_zero_of_notMem_vars; intro hm
            exact (mem_vars_iff_degreeOf_ne_zero.mp hm) hu0
          have hu_dvd_B1 : u ∣ B1 := by
            have hp0 := congrArg (pderiv (0 : Fin 4)) huv
            rw [Derivation.leibniz, hu_p0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hp0
            have hsb0 : pderiv (0 : Fin 4) (sHom B1) = -C b3 * B1 := by
              have hp0_B1 : pderiv (0 : Fin 4) B1 = 0 :=
                pderiv_eq_zero_of_notMem_vars (by intro hm; obtain ⟨i, _, hi⟩ := mem_vars_rename Fin.succ _ hm; exact Fin.succ_ne_zero i hi)
              have hp0_r : pderiv (0 : Fin 4) r = 0 := by
                apply pderiv_eq_zero_of_notMem_vars; intro hm
                exact (mem_vars_iff_degreeOf_ne_zero.mp hm) hr_deg0
              rw [hsB1_eq, map_add, hp0_r, add_zero, Derivation.leibniz, Derivation.leibniz,
                map_neg, pderiv_C, hp0_B1, pderiv_X]
              simp
            rw [hsb0] at hp0
            exact ⟨-C b3⁻¹ * v1, by
              apply mul_left_cancel₀ (by simp [hb3] : C b3 ≠ (0 : R4 K))
              have hinv : C b3 * C b3⁻¹ = (1 : R4 K) := by rw [← map_mul, mul_inv_cancel₀ hb3, map_one]
              linear_combination -hp0 + u * v1 * hinv⟩
          have hu_dvd_r : u ∣ r := by
            have hev := congrArg ev0 huv
            rw [map_mul, hu_ev] at hev
            have hr_ev : ev0 (sHom B1) = r := by
              rw [hsB1_eq, map_add, map_mul]
              have hX0 : ev0 (X 0) = 0 := by simp [ev0]
              rw [hX0, mul_zero, zero_add]
              exact hev0_fix r hr_deg0
            rw [hr_ev] at hev
            exact ⟨v0, hev⟩
          by_contra hnu
          have hassoc : Associated u B1 := assoc_of_dvd_irr hB1_irr hnu hu_dvd_B1
          exact hndvd (hassoc.symm.dvd.trans hu_dvd_r)
        rcases (show a.degreeOf 0 = 0 ∨ b.degreeOf 0 = 0 by omega) with ha0 | hb0
        · exact Or.inl (hfac_unit a b hab ha0)
        · exact Or.inr (hfac_unit b a (hab.trans (mul_comm a b)) hb0)
    -- Now `sHom B1` is irreducible, so every `gv (single4V n)` is `C c` or `C c * sHom B1`.
    have hsing_dich (n : Fin 4) :
        (∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c) ∨
        (∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c * sHom B1) := by
      have hdvd : gv (single4V n) ∣ sHom B1 := ⟨sHom (gv (lagW3 n)), (hgv_comp n).symm⟩
      by_cases hu : IsUnit (gv (single4V n))
      · left; exact isUnit_mvPolynomial_iff.mp hu
      · right
        obtain ⟨c, hc_ne, heq⟩ := associated_iff_exists_C_mul.mp
          (assoc_of_dvd_irr hsB1_irr hu hdvd).symm
        exact ⟨c, hc_ne, heq⟩
    have hno_mix (i j : Fin 4) {ci cj : K} (hci : ci ≠ 0) (hcj : cj ≠ 0)
        (hi : gv (single4V i) = C ci) (hj : gv (single4V j) = C cj * sHom B1) : False := by
      have hinv := hgv_inv i j
      rw [hi, hj, map_mul] at hinv
      have hC1 : sHom (C ci) = C ci := by simp [sHom]
      have hC2 : sHom (C cj) = C cj := by simp [sHom]
      rw [hC1, hC2] at hinv
      have hmul : C (ci * cj) * sHom B1 = C (ci * cj) * sHom (sHom B1) := by
        simp only [map_mul]; linear_combination hinv
      have hs2 : sHom (sHom B1) = sHom B1 :=
        (mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero hci hcj) hmul).symm
      exact hsB1_ne_C_mul_B1 1 (by rw [map_one, one_mul]; exact hs_inj hs2)
    rcases hsing_dich 0 with ⟨c0, hc0, h0⟩ | ⟨c0, hc0, h0⟩
    · have hall (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c := by
        rcases hsing_dich n with h1 | ⟨cn, hcn, hn⟩
        · exact h1
        · exact False.elim (hno_mix 0 n hc0 hcn h0 hn)
      choose cf hcf hg using hall
      exact hno_all_const cf hcf hg
    · have hall (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c * sHom B1 := by
        rcases hsing_dich n with ⟨cn, hcn, hn⟩ | h2
        · exact False.elim (hno_mix n 0 hcn hc0 hn h0)
        · exact h2
      choose cf hcf hg using hall
      exact hno_all_sB1 cf hcf hg

/-- Exclusion of `(layerDisc P).totalDegree = 1` when `layerAlpha P = 0`, using `hcRev` for the
`deg β = 0, deg γ = 1` orientation. -/
theorem false_of_layerDisc_deg_one_alpha_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hdeg : (layerDisc P).totalDegree = 1) (hα : layerAlpha P = 0) : False := by
  have hdisc_eq : layerDisc P = -(layerBeta P * layerGamma P) := by simp [layerDisc, hα]
  have hβ_ne : layerBeta P ≠ 0 := by
    intro h0; rw [hdisc_eq, h0, zero_mul, neg_zero, totalDegree_zero] at hdeg; exact zero_ne_one hdeg
  have hγ_ne : layerGamma P ≠ 0 := by
    intro h0; rw [hdisc_eq, h0, mul_zero, neg_zero, totalDegree_zero] at hdeg; exact zero_ne_one hdeg
  have hsum : (layerBeta P).totalDegree + (layerGamma P).totalDegree = 1 := by
    rw [← totalDegree_mul_eq hβ_ne hγ_ne, ← totalDegree_neg, ← hdisc_eq, hdeg]
  have hcases : ((layerBeta P).totalDegree = 1 ∧ (layerGamma P).totalDegree = 0) ∨
      ((layerBeta P).totalDegree = 0 ∧ (layerGamma P).totalDegree = 1) := by omega
  rcases hcases with ⟨hβ1, hγ0⟩ | ⟨hβ0, hγ1⟩
  · obtain ⟨g, hg_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hγ0
    have hg_ne : g ≠ 0 := by intro h0; apply hγ_ne; rw [hg_eq, h0, map_zero]
    let P' : MvPolynomial (Vertex 4) K := C g⁻¹ * P
    refine false_of_layerDisc_deg_one_alpha_zero_gamma_one (isQuadric_C_mul hQ _)
      (consistent5_C_mul (inv_ne_zero hg_ne) hc) ?_ ?_ ?_
    · rw [layerAlpha_C_mul, hα, mul_zero]
    · rw [layerGamma_C_mul, hg_eq, ← map_mul, inv_mul_cancel₀ hg_ne, map_one]
    · rw [layerBeta_C_mul, totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact inv_ne_zero hg_ne) hβ_ne,
        totalDegree_C, zero_add, hβ1]
  · -- Reduce `deg β = 0, deg γ = 1` to the first orientation on `complementPoly P` using `hcRev`.
    obtain ⟨b, hb_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hβ0
    have hb_ne : b ≠ 0 := by intro h0; apply hβ_ne; rw [hb_eq, h0, map_zero]
    let Q := complementPoly P
    let Q' : MvPolynomial (Vertex 4) K := C b⁻¹ * Q
    have hQ_quad : IsQuadric Q := isQuadric_complementPoly hQ
    have hQ_α : layerAlpha Q = 0 := by rw [layerAlpha_complementPoly, hα]
    have hQ_γ : layerGamma Q = C b := by rw [layerGamma_complementPoly, hb_eq, rename_C]
    have hQ_βdeg : (layerBeta Q).totalDegree = 1 := by
      rw [layerBeta_complementPoly, totalDegree_rename_of_injective Fin.rev_injective, hγ1]
    have hQ_βne : layerBeta Q ≠ 0 := by
      intro h0; rw [h0, totalDegree_zero] at hQ_βdeg; exact zero_ne_one hQ_βdeg
    refine false_of_layerDisc_deg_one_alpha_zero_gamma_one (isQuadric_C_mul hQ_quad _)
      (consistent5_C_mul (inv_ne_zero hb_ne) hcRev) ?_ ?_ ?_
    · rw [layerAlpha_C_mul, hQ_α, mul_zero]
    · rw [layerGamma_C_mul, hQ_γ, ← map_mul, inv_mul_cancel₀ hb_ne, map_one]
    · rw [layerBeta_C_mul, totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact inv_ne_zero hb_ne) hQ_βne,
        totalDegree_C, zero_add, hQ_βdeg]

/-- Combined linear discriminant exclusion: `(layerDisc P).totalDegree = 1 → False`. -/
theorem false_of_layerDisc_deg_one [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hdeg : (layerDisc P).totalDegree = 1) : False := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_cases hα : layerAlpha P = 0
  · exact false_of_layerDisc_deg_one_alpha_zero hQ hc hcRev hdeg hα
  · exact false_of_layerDisc_deg_one_alpha_ne_zero hQ hc hdeg hα

end LinearDiscriminant

end IntegrableSystems.BHCC.Quadric
