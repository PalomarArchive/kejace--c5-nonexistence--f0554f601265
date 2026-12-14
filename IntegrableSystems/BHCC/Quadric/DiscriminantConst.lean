module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet

/-!
# O1 Constant Nonzero Discriminant Branch (`deg Δ = 0, Δ ≠ 0`)

Formalizes `docs/conjectures/o1-constant-discriminant-reduction.md`:
- When `layerDisc P` is a nonzero constant and `layerAlpha P ≠ 0`, derive `False`
  (the layer chain rule gives `β₁ γ₃ = 16 α²`, whereas `N_{ij} = c² E²` modulo `D`
  forces `E` modulo `D` to be constant, giving `β₁ γ₃ = α²`, contradicting `CharZero K`).
- When `layerDisc P` is a nonzero constant and `layerAlpha P = 0`, prove
  `HasRegularPropGradPair P` (all 16 layer gradients restricted to the zero locus are
  nonzero constants, yielding an equal-gradient consecutive pair at `x₁ = x₂ = x₃ = x₄ = 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open MvPolynomial
open IntegrableSystems.Cube

section ConstantDiscriminant

variable {K : Type*} [Field K]

private theorem numN_C_mul' (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN P (C c * G) = C c * numN P G := by
  simp only [numN, eval₂_mul, eval₂_C, coeff_C_mul, map_mul]
  ring

private theorem numN'_C_mul' (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN' P (C c * G) = C c * numN' P G := by
  simp only [numN', eval₂_mul, eval₂_C, coeff_C_mul, map_mul]
  ring

private theorem totalDegree_add_C_mul_le {σ : Type*} {G H : MvPolynomial σ K}
    (hG : G.totalDegree ≤ 1) (hH : H.totalDegree ≤ 1) (c : K) :
    (G + C c * H).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le hG ((totalDegree_C_mul_le _ _).trans hH))

private theorem exists_single4V_w1 (v : Vertex 4) (hv : weight v = 1) :
    ∃ n : Fin 4, v = single4V n := by
  have hcard : (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)).card = 1 := hv
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard
  refine ⟨n, ?_⟩
  funext i
  have hm : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) ↔ i = n := by
    rw [hn]; simp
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
        Finset.univ.filter (fun i : Fin 4 ↦ v i = false) := by
      ext i; simp
    rw [hflt, h4] at hsum
    change (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)).card = 3 at hv
    omega
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard
  refine ⟨n, ?_⟩
  funext i
  have hm : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = false) ↔ i = n := by
    rw [hn]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  by_cases hi : i = n
  · subst hi; simp [lagW3, hm.mpr rfl]
  · have ht : v i = true := by
      cases hvi : v i
      · exact False.elim (hi (hm.mp hvi))
      · rfl
    simp [lagW3, top4V, hi, ht]

private theorem exists_pair_w2 (v : Vertex 4) (hv : weight v = 2) :
    ∃ i j : Fin 4, i ≠ j ∧ v = insert4V j (single4V i) := by
  have hcard : (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)).card = 2 := hv
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hcard
  refine ⟨i, j, hij, ?_⟩
  funext k
  have hm : k ∈ Finset.univ.filter (fun t : Fin 4 ↦ v t = true) ↔ k = i ∨ k = j := by
    rw [hs]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  by_cases hkj : k = j
  · subst hkj; simp [insert4V, hm.mpr (Or.inr rfl)]
  · by_cases hki : k = i
    · subst hki; simp [insert4V, single4V, hkj, hm.mpr (Or.inl rfl)]
    · have hf : v k = false := Bool.eq_false_iff.mpr fun h ↦ by
        rcases hm.mp h with rfl | rfl <;> contradiction
      simp [insert4V, single4V, bot4V, hkj, hki, hf]

private theorem pderiv_layerPoly_weight1 {P : MvPolynomial (Vertex 4) K} :
    pderiv 1 (layerPoly P) = ∑ n : Fin 4, layerGrad P (single4V n) := by
  rw [pderiv_layerPoly P 1]
  have hfilt :
      Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
        Finset.univ.image single4V := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      have hw : weight v = 1 := congrArg Fin.val hv
      obtain ⟨n, rfl⟩ := exists_single4V_w1 v hw
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact Fin.ext (weight_single4V n)
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij
  by_contra hne
  have := congrFun hij i
  simp [single4V, bot4V, hne] at this

private theorem pderiv_layerPoly_weight3 {P : MvPolynomial (Vertex 4) K} :
    pderiv 3 (layerPoly P) = ∑ n : Fin 4, layerGrad P (lagW3 n) := by
  rw [pderiv_layerPoly P 3]
  have hfilt :
      Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
        Finset.univ.image lagW3 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      have hw : weight v = 3 := congrArg Fin.val hv
      obtain ⟨n, rfl⟩ := exists_lagW3_w3 v hw
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact Fin.ext (weight_lagW3 n)
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij
  by_contra hne
  have := congrFun hij i
  simp [lagW3, top4V, hne] at this

private theorem pderiv_0_mid (q : MvPolynomial (Fin 3) K) :
    pderiv (0 : Fin 5) (rename midToFin5 q) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨i, _, hi⟩ := mem_vars_rename midToFin5 q hm
  fin_cases i <;> simp [midToFin5] at hi

private theorem pderiv_4_mid (q : MvPolynomial (Fin 3) K) :
    pderiv (4 : Fin 5) (rename midToFin5 q) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨i, _, hi⟩ := mem_vars_rename midToFin5 q hm
  fin_cases i <;> simp [midToFin5] at hi

private theorem pderiv_1_mid (q : MvPolynomial (Fin 3) K) :
    pderiv (1 : Fin 5) (rename midToFin5 q) = rename midToFin5 (pderiv 0 q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, rename_X, Derivation.leibniz, hf, pderiv_X, smul_eq_mul]
    fin_cases i <;> simp [midToFin5]

private theorem pderiv_3_mid (q : MvPolynomial (Fin 3) K) :
    pderiv (3 : Fin 5) (rename midToFin5 q) = rename midToFin5 (pderiv 2 q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, rename_X, Derivation.leibniz, hf, pderiv_X, smul_eq_mul]
    fin_cases i <;> simp [midToFin5]

private theorem pderiv_0_pderiv_1_layerPoly {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    pderiv 0 (pderiv 1 (layerPoly P)) = C ((layerBeta P).coeff (Finsupp.single 0 1)) := by
  rw [layerPoly_eq_decomp hQ]
  simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, pderiv_1_mid, smul_eq_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add, pderiv_0_mid]
  rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerBeta_le hQ) 0, rename_C]
  simp

private theorem pderiv_4_pderiv_3_layerPoly {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    pderiv 4 (pderiv 3 (layerPoly P)) = C ((layerGamma P).coeff (Finsupp.single 2 1)) := by
  rw [layerPoly_eq_decomp hQ]
  simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, pderiv_3_mid, smul_eq_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add, pderiv_4_mid]
  rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGamma_le hQ) 2, rename_C]
  simp

private theorem pderiv_0_layerGrad_top4V {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    pderiv 0 (layerGrad P top4V) = C (layerAlpha P) := by
  rw [layerGrad_top4V hQ, map_add, Derivation.leibniz, pderiv_C, pderiv_X, pderiv_0_mid]
  simp

private theorem pderiv_4_layerGrad_bot4V {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    pderiv 4 (layerGrad P bot4V) = C (layerAlpha P) := by
  rw [layerGrad_bot4V hQ, map_add, Derivation.leibniz, pderiv_C, pderiv_X, pderiv_4_mid]
  simp

/-- Exclusion when `layerDisc P` is a nonzero constant and `layerAlpha P ≠ 0`. -/
theorem false_of_layerDisc_deg_zero_alpha_ne_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hΔ : layerDisc P ≠ 0) (hdeg : (layerDisc P).totalDegree = 0)
    (hα : layerAlpha P ≠ 0) : False := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨d, hd_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hdeg
  have hd_ne : d ≠ 0 := by intro h0; apply hΔ; rw [hd_eq, h0, map_zero]
  have hΔ0_eq : centreDelta0 P = C d := by simp [centreDelta0, hd_eq]
  have hΔ1_eq : centreDelta1 P = C d := by simp [centreDelta1, hd_eq]
  have hsingle_exists (n : Fin 4) :
      ∃ c : K, c ≠ 0 ∧
        layerGrad P (single4V n) = C c * layerGrad P top4V ∧
        layerGrad P (lagW3 n) = C c⁻¹ * layerGrad P bot4V ∧
        numN P (layerGrad P (single4V n)) = C (-c * d) := by
    have hcomp := numN_complementary hQ hc hΔ n
    rw [hΔ0_eq, hΔ1_eq, ← map_mul] at hcomp
    have hN_ne := numN_ne_zero hQ hc hΔ (single4V n)
    have hN'_ne := numN'_ne_zero hQ hc hΔ (lagW3 n)
    have hsum := totalDegree_mul_eq hN_ne hN'_ne
    rw [hcomp, totalDegree_C] at hsum
    have hdegN : (numN P (layerGrad P (single4V n))).totalDegree = 0 := by omega
    have hdegN' : (numN' P (layerGrad P (lagW3 n))).totalDegree = 0 := by omega
    obtain ⟨u, hu_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hdegN
    obtain ⟨v, hv_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hdegN'
    have huv : u * v = d * d := by
      have h1 : (C (u * v) : R4 K) = C (d * d) := by rw [map_mul, ← hu_eq, ← hv_eq, hcomp]
      exact C_injective _ _ h1
    have hu_ne : u ≠ 0 := by intro h0; apply hN_ne; rw [hu_eq, h0, map_zero]
    set c : K := -u / d
    have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu_ne) hd_ne
    have hu_val : u = -c * d := by simp [c]; field_simp [hd_ne]
    have hG_sing : layerGrad P (single4V n) = C c * layerGrad P top4V := by
      have hN0 : numN P (layerGrad P (single4V n) + C (-c) * layerGrad P top4V) = 0 := by
        rw [numN_add, numN_C_mul', hu_eq, hu_val, numN_top4V hQ, hΔ0_eq]
        simp only [map_neg, map_mul]; ring
      have h0 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) (totalDegree_layerGrad_le hQ _) _)
        hN0
      rw [map_neg, neg_mul] at h0
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
    have hG_lag : layerGrad P (lagW3 n) = C c⁻¹ * layerGrad P bot4V := by
      have hv_val : v = -c⁻¹ * d := by
        rw [hu_val] at huv
        have h2 : (-c) * v = d := by
          apply mul_right_cancel₀ hd_ne
          linear_combination huv
        field_simp [hc_ne]
        linear_combination -h2
      have hN'0 : numN' P (layerGrad P (lagW3 n) + C (-c⁻¹) * layerGrad P bot4V) = 0 := by
        rw [numN'_add, numN'_C_mul', hv_eq, hv_val, numN'_bot4V hQ, hΔ1_eq]
        simp only [map_neg, map_mul]; ring
      have h0 := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα
        (totalDegree_add_C_mul_le (totalDegree_layerGrad_le hQ _) (totalDegree_layerGrad_le hQ _) _)
        hN'0
      rw [map_neg, neg_mul] at h0
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
    exact ⟨c, hc_ne, hG_sing, hG_lag, by rw [hu_eq, hu_val]⟩
  choose cf hcf_ne hG_sing hG_lag hN_sing using hsingle_exists
  have hr_eq (n : Fin 4) : rCoeff P n = (cf n)⁻¹ * layerAlpha P := by
    have hp := congrArg (pderiv (4 : Fin 5)) (hG_lag n)
    rw [pderiv_4_layerGrad_lagW3 hQ n, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, pderiv_4_layerGrad_bot4V hQ, ← map_mul] at hp
    exact C_injective _ _ hp
  have hcf_const (a b : Fin 4) : cf a = cf b := by
    have hmob := exact_upper_mobius hQ hc hΔ a b
    have hNa : numN P (layerGrad P (lagW3 a)) = C (cf a)⁻¹ * centreD P ^ 2 := by
      rw [hG_lag a, numN_C_mul', numN_bot4V hQ]
    have hNb : numN P (layerGrad P (lagW3 b)) = C (cf b)⁻¹ * centreD P ^ 2 := by
      rw [hG_lag b, numN_C_mul', numN_bot4V hQ]
    rw [hNa, hNb, hr_eq a, hr_eq b] at hmob
    have hrhs :
        C ((cf b)⁻¹ * layerAlpha P) * (C (cf a)⁻¹ * centreD P ^ 2) -
          C ((cf a)⁻¹ * layerAlpha P) * (C (cf b)⁻¹ * centreD P ^ 2) = 0 := by
      simp only [map_mul]; ring
    rw [hrhs] at hmob
    have hED : centreE P * centreD P ≠ 0 := mul_ne_zero (centreE_ne_zero hΔ) (centreD_ne_zero hΔ)
    have hC0 : C ((cf a)⁻¹ * layerAlpha P - (cf b)⁻¹ * layerAlpha P) = (0 : R4 K) :=
      (mul_eq_zero.mp hmob).resolve_left hED
    have hsub : ((cf a)⁻¹ - (cf b)⁻¹) * layerAlpha P = 0 := by
      have := C_eq_zero.mp hC0
      linear_combination this
    have hinv : (cf a)⁻¹ = (cf b)⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hα)
    exact inv_injective hinv
  set c : K := cf 0
  have hc_ne : c ≠ 0 := hcf_ne 0
  have hG_sing' (n : Fin 4) : layerGrad P (single4V n) = C c * layerGrad P top4V := by
    rw [hG_sing n, hcf_const n 0]
  have hG_lag' (n : Fin 4) : layerGrad P (lagW3 n) = C c⁻¹ * layerGrad P bot4V := by
    rw [hG_lag n, hcf_const n 0]
  -- Chain rule gives `β₁ = 4 c α` and `γ₃ = 4 c⁻¹ α`, hence `β₁ γ₃ = 16 α²`.
  have hβ1 : (layerBeta P).coeff (Finsupp.single 0 1) = 4 * c * layerAlpha P := by
    have h1 := pderiv_0_pderiv_1_layerPoly hQ
    rw [pderiv_layerPoly_weight1, map_sum] at h1
    have hterm (n : Fin 4) : pderiv 0 (layerGrad P (single4V n)) = C (c * layerAlpha P) := by
      rw [hG_sing' n, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        pderiv_0_layerGrad_top4V hQ, ← map_mul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (C (4 * c * layerAlpha P) : MvPolynomial (Fin 5) K) =
        C ((layerBeta P).coeff (Finsupp.single 0 1)) := by
      simpa only [map_mul, map_ofNat, Nat.cast_ofNat, mul_assoc] using h1
    exact (C_injective _ _ h2).symm
  have hγ3 : (layerGamma P).coeff (Finsupp.single 2 1) = 4 * c⁻¹ * layerAlpha P := by
    have h1 := pderiv_4_pderiv_3_layerPoly hQ
    rw [pderiv_layerPoly_weight3, map_sum] at h1
    have hterm (n : Fin 4) : pderiv 4 (layerGrad P (lagW3 n)) = C (c⁻¹ * layerAlpha P) := by
      rw [hG_lag' n, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        pderiv_4_layerGrad_bot4V hQ, ← map_mul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (C (4 * c⁻¹ * layerAlpha P) : MvPolynomial (Fin 5) K) =
        C ((layerGamma P).coeff (Finsupp.single 2 1)) := by
      simpa only [map_mul, map_ofNat, Nat.cast_ofNat, mul_assoc] using h1
    exact (C_injective _ _ h2).symm
  -- First-jet identity at `(single4V 0, 1)` gives `N_{01} = c² E²`.
  have h01 : numN P (layerGrad P (insert4V 1 (single4V 0))) = C (c ^ 2) * centreE P ^ 2 := by
    have hfj := numN_first_jet hQ hc hΔ (single4V 0) 1 (by decide)
    rw [hG_sing' 0, numN'_C_mul', numN'_top4V hQ, hN_sing 1, hcf_const 1 0, hΔ1_eq] at hfj
    have hCd : C (-d) ≠ (0 : R4 K) := by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hd_ne
    apply mul_left_cancel₀ hCd
    have : C (-d) * numN P (layerGrad P (insert4V 1 (single4V 0))) =
        -C d * numN P (layerGrad P (insert4V 1 (single4V 0))) := by simp [map_neg]
    rw [this, ← hfj]
    simp only [map_mul, map_neg, map_pow]; ring
  -- Substitute `x₃ = -β(x₀,x₁,x₂)/α` to reduce modulo `D`.
  let φ : R4 K →+* MvPolynomial (Fin 3) K :=
    eval₂Hom C ![X 0, X 1, X 2, -C (layerAlpha P)⁻¹ * layerBeta P]
  have hφ_cast (q : MvPolynomial (Fin 3) K) : φ (rename Fin.castSucc q) = q := by
    rw [coe_eval₂Hom, eval₂_rename]
    conv_rhs => rw [← eval₂_C_X q]
    congr 1; funext i; fin_cases i <;> rfl
  have hφ_D : φ (centreD P) = 0 := by
    rw [centreD, map_add, map_mul, hφ_cast]
    simp only [φ, coe_eval₂Hom, eval₂_C, eval₂_X, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have hα_inv : C (layerAlpha P) * C (layerAlpha P)⁻¹ = (1 : MvPolynomial (Fin 3) K) := by
      rw [← map_mul, mul_inv_cancel₀ hα, map_one]
    linear_combination -layerBeta P * hα_inv
  have hφ_Psi : φ (centrePsiNum P) = C (-(layerAlpha P)⁻¹ * d) := by
    rw [centrePsiNum, map_neg, map_add, map_mul, hφ_cast, hφ_cast]
    simp only [φ, coe_eval₂Hom, eval₂_X, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have hdisc : C (layerAlpha P) * layerDelta P - layerBeta P * layerGamma P = C d := by
      simpa [layerDisc] using hd_eq
    have hα_inv : C (layerAlpha P) * C (layerAlpha P)⁻¹ = (1 : MvPolynomial (Fin 3) K) := by
      rw [← map_mul, mul_inv_cancel₀ hα, map_one]
    simp only [map_mul, map_neg]
    linear_combination -C (layerAlpha P)⁻¹ * hdisc + layerDelta P * hα_inv
  have hφ_numN (G : MvPolynomial (Fin 5) K) :
      φ (numN P G) = C (G.coeff (Finsupp.single 0 1) * (-(layerAlpha P)⁻¹ * d)) := by
    rw [numN, map_add, map_mul, map_mul, hφ_D, zero_mul, zero_add, hφ_Psi]
    simp only [φ, coe_eval₂Hom, eval₂_C, ← map_mul]
  have hφ_E2 : C ((layerGrad P (insert4V 1 (single4V 0))).coeff (Finsupp.single 0 1) *
      (-(layerAlpha P)⁻¹ * d)) = C (c ^ 2) * φ (centreE P) ^ 2 := by
    have h1 := congrArg φ h01
    rw [hφ_numN, φ.map_mul, φ.map_pow] at h1
    have hφC : φ (C (c ^ 2)) = C (c ^ 2) := by simp [φ]
    rw [hφC] at h1
    exact h1
  have hdegE : (φ (centreE P)).totalDegree = 0 := by
    by_cases hE0 : φ (centreE P) = 0
    · simp [hE0]
    · have hc2 : C (c ^ 2) ≠ (0 : MvPolynomial (Fin 3) K) := by
        rw [ne_eq, C_eq_zero]; exact pow_ne_zero 2 hc_ne
      have h1 := totalDegree_mul_eq hc2 (pow_ne_zero 2 hE0)
      rw [← hφ_E2, totalDegree_C, totalDegree_C, zero_add, sq, totalDegree_mul_eq hE0 hE0] at h1
      omega
  -- The `X 0`-coefficient of `φ (centreE P)` is `α - γ₃ α⁻¹ β₁ = 0`.
  have hE_coeff0 : (φ (centreE P)).coeff (Finsupp.single 0 1) =
      layerAlpha P - (layerGamma P).coeff (Finsupp.single 2 1) * (layerAlpha P)⁻¹ *
        (layerBeta P).coeff (Finsupp.single 0 1) := by
    rw [centreE, map_add, map_mul]
    have hγ_aff := eq_affine_of_totalDegree_le_one (totalDegree_layerGamma_le hQ)
    conv_lhs => rw [hγ_aff, Fin.sum_univ_three]
    simp only [map_add, map_mul, rename_C, rename_X, φ, coe_eval₂Hom, eval₂_C, eval₂_X,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hs2' : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    rw [hs2']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_C]
    have h01' : (Finsupp.single (1 : Fin 3) (1 : ℕ)) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this
    have h02' : (Finsupp.single (2 : Fin 3) (1 : ℕ)) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this
    have h00' : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this
    simp only [↓reduceIte, h01', h02', h00', mul_zero, add_zero, zero_add, mul_one]
    rw [← map_neg, coeff_C_mul]
    ring
  obtain ⟨e0, he0⟩ := totalDegree_eq_zero_iff_exists_C.mp hdegE
  have hE0_zero : (φ (centreE P)).coeff (Finsupp.single 0 1) = 0 := by
    rw [he0, coeff_C]
    have h00' : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this
    simp [h00']
  rw [hE0_zero, hβ1, hγ3] at hE_coeff0
  have h15 : (15 : K) * layerAlpha P = 0 := by
    have h1 : (4 * c⁻¹ * layerAlpha P) * (layerAlpha P)⁻¹ * (4 * c * layerAlpha P) =
        16 * layerAlpha P := by
      field_simp [hc_ne, hα]; ring
    rw [h1] at hE_coeff0
    linear_combination hE_coeff0
  have h15_ne : (15 : K) ≠ 0 := by norm_num
  exact hα ((mul_eq_zero.mp h15).resolve_left h15_ne)

/-- Reduction when `layerDisc P` is a nonzero constant and `layerAlpha P = 0`:
all 16 layer gradients on the zero locus are nonzero constants, giving an equal-gradient
regular layered pair at `x₁ = x₂ = x₃ = x₄ = 0`. -/
theorem exists_regularPropGradPair_of_layerDisc_deg_zero_alpha_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hΔ : layerDisc P ≠ 0) (hdeg : (layerDisc P).totalDegree = 0)
    (hα : layerAlpha P = 0) :
    HasRegularPropGradPair P := by
  obtain ⟨d, hd_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hdeg
  have hd_ne : d ≠ 0 := by intro h0; apply hΔ; rw [hd_eq, h0, map_zero]
  have hdisc_eq : -(layerBeta P * layerGamma P) = C d := by
    have h := hd_eq
    simp only [layerDisc, hα, map_zero, zero_mul, zero_sub] at h
    exact h
  have hβ_ne : layerBeta P ≠ 0 := by
    intro h0; rw [h0, zero_mul, neg_zero] at hdisc_eq; exact hd_ne (C_eq_zero.mp hdisc_eq.symm)
  have hγ_ne : layerGamma P ≠ 0 := by
    intro h0; rw [h0, mul_zero, neg_zero] at hdisc_eq; exact hd_ne (C_eq_zero.mp hdisc_eq.symm)
  have hdeg_bg : (layerBeta P).totalDegree + (layerGamma P).totalDegree = 0 := by
    rw [← totalDegree_mul_eq hβ_ne hγ_ne]
    have hmul : layerBeta P * layerGamma P = C (-d) := by
      rw [map_neg]; linear_combination -hdisc_eq
    rw [hmul, totalDegree_C]
  obtain ⟨b, hb_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp (show (layerBeta P).totalDegree = 0 by omega)
  obtain ⟨g, hg_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp (show (layerGamma P).totalDegree = 0 by omega)
  have hb_ne : b ≠ 0 := by intro h0; apply hβ_ne; rw [hb_eq, h0, map_zero]
  have hg_ne : g ≠ 0 := by intro h0; apply hγ_ne; rw [hg_eq, h0, map_zero]
  have hD_eq : centreD P = C b := by simp [centreD, hα, hb_eq]
  have hE_eq : centreE P = C g := by simp [centreE, hα, hg_eq]
  have hΔ0_eq : centreDelta0 P = C d := by simp [centreDelta0, hd_eq]
  have hΔ1_eq : centreDelta1 P = C d := by simp [centreDelta1, hd_eq]
  have hbg_d : -(b * g) = d := by
    have : (C (-(b * g)) : MvPolynomial (Fin 3) K) = C d := by
      simpa only [hb_eq, hg_eq, map_neg, map_mul] using hdisc_eq
    exact C_injective _ _ this
  -- Transfer of constancy between `numN` and `numN'` via `layerShift`.
  have hshift_const {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) (c : K) :
      numN P G = C (b * c) ↔ numN' P G = C (g * c) := by
    have hls := layerShift_numN_div_D hΔ hG
    rw [hD_eq, hE_eq] at hls
    have hbF : toFF4 (C b) ≠ (0 : FF4 K) :=
      (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact hb_ne)
    have hgF : toFF4 (C g) ≠ (0 : FF4 K) :=
      (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, C_eq_zero]; exact hg_ne)
    have hls_c : layerShift hΔ (toFF4 (C c)) = toFF4 (C c) := by
      rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom, eval₂_C]; rfl
    constructor
    · intro hN
      rw [hN, map_mul, map_mul, mul_div_cancel_left₀ _ hbF, hls_c] at hls
      have h1 : toFF4 (numN' P G) = toFF4 (C (g * c)) := by
        rw [map_mul, map_mul]
        exact ((eq_div_iff hgF).mp hls).symm.trans (mul_comm _ _)
      exact toFF4_injective h1
    · intro hN'
      rw [hN', map_mul, map_mul, mul_div_cancel_left₀ _ hgF, ← hls_c] at hls
      have h2 := (layerShift hΔ).injective hls
      have h1 : toFF4 (numN P G) = toFF4 (C (b * c)) := by
        rw [map_mul, map_mul]
        exact ((div_eq_iff hbF).mp h2).trans (mul_comm _ _)
      exact toFF4_injective h1
  -- Show every `numN P (layerGrad P v)` is a nonzero constant `C (b * c_v)`.
  have hsingle_const (n : Fin 4) :
      ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (single4V n)) = C (b * c) := by
    have hcomp := numN_complementary hQ hc hΔ n
    rw [hΔ0_eq, hΔ1_eq, ← map_mul] at hcomp
    have hN_ne := numN_ne_zero hQ hc hΔ (single4V n)
    have hN'_ne := numN'_ne_zero hQ hc hΔ (lagW3 n)
    have hsum := totalDegree_mul_eq hN_ne hN'_ne
    rw [hcomp, totalDegree_C] at hsum
    have hdeg0 : (numN P (layerGrad P (single4V n))).totalDegree = 0 := by omega
    obtain ⟨u, hu_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hdeg0
    have hu_ne : u ≠ 0 := by intro h0; apply hN_ne; rw [hu_eq, h0, map_zero]
    exact ⟨u / b, div_ne_zero hu_ne hb_ne, by rw [hu_eq, mul_div_cancel₀ _ hb_ne]⟩
  have hlag_const (n : Fin 4) :
      ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P (lagW3 n)) = C (b * c) := by
    have hcomp := numN_complementary hQ hc hΔ n
    rw [hΔ0_eq, hΔ1_eq, ← map_mul] at hcomp
    have hN_ne := numN_ne_zero hQ hc hΔ (single4V n)
    have hN'_ne := numN'_ne_zero hQ hc hΔ (lagW3 n)
    have hsum := totalDegree_mul_eq hN_ne hN'_ne
    rw [hcomp, totalDegree_C] at hsum
    have hdeg0 : (numN' P (layerGrad P (lagW3 n))).totalDegree = 0 := by omega
    obtain ⟨v, hv_eq⟩ := totalDegree_eq_zero_iff_exists_C.mp hdeg0
    have hv_ne : v ≠ 0 := by intro h0; apply hN'_ne; rw [hv_eq, h0, map_zero]
    refine ⟨v / g, div_ne_zero hv_ne hg_ne, (hshift_const (totalDegree_layerGrad_le hQ _) _).mpr ?_⟩
    rw [hv_eq, mul_div_cancel₀ _ hg_ne]
  have hall_const (v : Vertex 4) :
      ∃ c : K, c ≠ 0 ∧
        numN P (layerGrad P v) = C (b * c) ∧
        numN' P (layerGrad P v) = C (g * c) := by
    suffices h1 : ∃ c : K, c ≠ 0 ∧ numN P (layerGrad P v) = C (b * c) by
      obtain ⟨c, hc_ne, hN⟩ := h1
      exact ⟨c, hc_ne, hN, (hshift_const (totalDegree_layerGrad_le hQ v) c).mp hN⟩
    have hle : weight v ≤ 4 := (Finset.card_filter_le _ _).trans (by decide)
    rcases Nat.le_succ_iff.mp hle with hle3 | hw4
    · rcases Nat.le_succ_iff.mp hle3 with hle2 | hw3
      · rcases Nat.le_succ_iff.mp hle2 with hle1 | hw2
        · rcases Nat.le_succ_iff.mp hle1 with hw0 | hw1
          · have hv0 : v = bot4V :=
              (weightFin5_eq_zero_iff v).mp (Fin.ext (Nat.eq_zero_of_le_zero hw0))
            subst hv0
            exact ⟨b, hb_ne, by rw [numN_bot4V hQ, hD_eq, sq, map_mul]⟩
          · obtain ⟨n, rfl⟩ := exists_single4V_w1 v hw1
            exact hsingle_const n
        · obtain ⟨i, j, hij, rfl⟩ := exists_pair_w2 v hw2
          obtain ⟨ci, hci_ne, hNi⟩ := hsingle_const i
          obtain ⟨cj, hcj_ne, hNj⟩ := hsingle_const j
          have hNi' := (hshift_const (totalDegree_layerGrad_le hQ _) ci).mp hNi
          have hfj := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, hij.symm])
          rw [hNi', hNj, hΔ1_eq] at hfj
          have hCd : C (-d) ≠ (0 : R4 K) := by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hd_ne
          have hNij : numN P (layerGrad P (insert4V j (single4V i))) = C (b * (ci * cj / b)) := by
            apply mul_left_cancel₀ hCd
            have hl : C (-d) * numN P (layerGrad P (insert4V j (single4V i))) =
                -C d * numN P (layerGrad P (insert4V j (single4V i))) := by simp [map_neg]
            rw [hl, ← hfj, ← hbg_d, mul_div_cancel₀ _ hb_ne]
            simp only [map_mul, map_neg]; ring
          exact ⟨ci * cj / b, div_ne_zero (mul_ne_zero hci_ne hcj_ne) hb_ne, hNij⟩
      · obtain ⟨n, rfl⟩ := exists_lagW3_w3 v hw3
        exact hlag_const n
    · have hv4 : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw4)
      subst hv4
      exact ⟨g, hg_ne, by rw [numN_top4V hQ, hΔ0_eq, ← hbg_d, ← map_neg, neg_neg]⟩
  -- Evaluate at `y = (0, 0, 0, 0)` with `x₀ = -δ(0)/b` and `x₅ = -δ(0)/g`.
  let d0 : K := (layerDelta P).coeff 0
  let x : Fin 6 → K := ![-d0 / b, 0, 0, 0, 0, -d0 / g]
  have hmid0 (q : MvPolynomial (Fin 3) K) :
      eval ![(-d0 / b : K), 0, 0, 0, 0] (rename midToFin5 q) = q.coeff 0 := by
    rw [eval_rename]
    have h0 : (![-d0 / b, 0, 0, 0, 0] : Fin 5 → K) ∘ midToFin5 = 0 := by
      funext i; fin_cases i <;> rfl
    rw [h0, eval_zero, constantCoeff_eq]
  have hmid1 (q : MvPolynomial (Fin 3) K) :
      eval ![0, 0, 0, 0, (-d0 / g : K)] (rename midToFin5 q) = q.coeff 0 := by
    rw [eval_rename]
    have h0 : (![0, 0, 0, 0, -d0 / g] : Fin 5 → K) ∘ midToFin5 = 0 := by
      funext i; fin_cases i <;> rfl
    rw [h0, eval_zero, constantCoeff_eq]
  have hF0 : eval ![x 0, x 1, x 2, x 3, x 4] (layerPoly P) = 0 := by
    change eval ![-d0 / b, 0, 0, 0, 0] (layerPoly P) = 0
    rw [layerPoly_eq_decomp hQ]
    simp only [map_add, map_mul, eval_C, eval_X, hmid0, hα, hb_eq, hg_eq, coeff_C, ite_true]
    change 0 * (-d0 / b) * 0 + b * (-d0 / b) + g * 0 + d0 = 0
    field_simp [hb_ne]; ring
  have hF1 : eval ![x 1, x 2, x 3, x 4, x 5] (layerPoly P) = 0 := by
    change eval ![0, 0, 0, 0, -d0 / g] (layerPoly P) = 0
    rw [layerPoly_eq_decomp hQ]
    simp only [map_add, map_mul, eval_C, eval_X, hmid1, hα, hb_eq, hg_eq, coeff_C, ite_true]
    change 0 * 0 * (-d0 / g) + b * 0 + g * (-d0 / g) + d0 = 0
    field_simp [hg_ne]; ring
  have hev_low (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
      b * eval ![x 0, x 1, x 2, x 3, x 4] G = eval (0 : Fin 4 → K) (numN P G) := by
    have hsplit := totalDegree_le_one_eq_add_C_mul_X hG
    have htail :
        eval ![-d0 / b, 0, 0, 0, 0] (rename Fin.succ (eval₂ C (Fin.cons 0 X) G)) =
          eval (0 : Fin 4 → K) (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) := by
      rw [eval_rename]
      have hL : eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ) (eval₂ C (Fin.cons 0 X) G) =
          eval₂ ((eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ)).comp C)
            (eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ) ∘ Fin.cons 0 X) G :=
        hom_eval₂ G C (eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ)) (Fin.cons 0 X)
      have hR : eval (0 : Fin 4 → K) (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) =
          eval₂ ((eval (0 : Fin 4 → K)).comp C)
            (eval (0 : Fin 4 → K) ∘ (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K)) G :=
        hom_eval₂ G C (eval (0 : Fin 4 → K)) _
      rw [hL, hR]
      congr 1
      · ext c; simp
      · funext i; fin_cases i
        · change eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ) 0 = eval 0 0; simp
        · change eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ) (X 0) = eval 0 (X 0); simp
        · change eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ) (X 1) = eval 0 (X 1); simp
        · change eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ) (X 2) = eval 0 (X 2); simp
        · change eval (![-d0 / b, 0, 0, 0, 0] ∘ Fin.succ) (X 3) = eval 0 (X 3); simp
    have hpsi0 : eval (0 : Fin 4 → K) (centrePsiNum P) = -d0 := by
      simp only [centrePsiNum, map_neg, map_add, map_mul, eval_X, Pi.zero_apply, mul_zero,
        zero_add, eval_rename]
      have h0 : ((0 : Fin 4 → K) ∘ Fin.castSucc) = 0 := by funext i; rfl
      rw [h0, eval_zero, constantCoeff_eq]
    change b * eval ![-d0 / b, 0, 0, 0, 0] G = eval (0 : Fin 4 → K) (numN P G)
    conv_lhs => rw [hsplit]
    rw [map_add, map_mul, eval_C, eval_X, htail]
    simp only [numN, map_add, map_mul, eval_C, hD_eq, hpsi0]
    change b * (eval 0 (eval₂ C ![0, X 0, X 1, X 2, X 3] G) + G.coeff (Finsupp.single 0 1) * (-d0 / b)) = _
    field_simp [hb_ne]
  have hev_up (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
      g * eval ![x 1, x 2, x 3, x 4, x 5] G = eval (0 : Fin 4 → K) (numN' P G) := by
    have hsplit := totalDegree_le_one_eq_add_C_mul_X_last hG
    have htail :
        eval ![0, 0, 0, 0, -d0 / g] (rename Fin.castSucc (eval₂ C (Fin.snoc X 0) G)) =
          eval (0 : Fin 4 → K) (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) := by
      rw [eval_rename]
      have hL : eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc) (eval₂ C (Fin.snoc X 0) G) =
          eval₂ ((eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc)).comp C)
            (eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc) ∘ Fin.snoc X 0) G :=
        hom_eval₂ G C (eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc)) (Fin.snoc X 0)
      have hR : eval (0 : Fin 4 → K) (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) =
          eval₂ ((eval (0 : Fin 4 → K)).comp C)
            (eval (0 : Fin 4 → K) ∘ (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K)) G :=
        hom_eval₂ G C (eval (0 : Fin 4 → K)) _
      rw [hL, hR]
      congr 1
      · ext c; simp
      · funext i; fin_cases i
        · change eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc) (X 0) = eval 0 (X 0); simp
        · change eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc) (X 1) = eval 0 (X 1); simp
        · change eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc) (X 2) = eval 0 (X 2); simp
        · change eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc) (X 3) = eval 0 (X 3); simp
        · change eval (![0, 0, 0, 0, -d0 / g] ∘ Fin.castSucc) 0 = eval 0 0; simp
    have hphi0 : eval (0 : Fin 4 → K) (centrePhiNum P) = -d0 := by
      simp only [centrePhiNum, map_neg, map_add, map_mul, eval_X, Pi.zero_apply, mul_zero,
        zero_add, eval_rename]
      have h0 : ((0 : Fin 4 → K) ∘ Fin.succ) = 0 := by funext i; rfl
      rw [h0, eval_zero, constantCoeff_eq]
    change g * eval ![0, 0, 0, 0, -d0 / g] G = eval (0 : Fin 4 → K) (numN' P G)
    conv_lhs => rw [hsplit]
    rw [map_add, map_mul, eval_C, eval_X, htail]
    have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
    rw [hlast]
    simp only [numN', map_add, map_mul, eval_C, hE_eq, hphi0]
    change g * (eval 0 (eval₂ C ![X 0, X 1, X 2, X 3, 0] G) + G.coeff (Finsupp.single 4 1) * (-d0 / g)) = _
    field_simp [hg_ne]
  have hval_eq (v : Vertex 4) :
      eval ![x 1, x 2, x 3, x 4, x 5] (layerGrad P v) =
        eval ![x 0, x 1, x 2, x 3, x 4] (layerGrad P v) ∧
      eval ![x 0, x 1, x 2, x 3, x 4] (layerGrad P v) ≠ 0 := by
    obtain ⟨c, hc_ne, hN, hN'⟩ := hall_const v
    have h1 := hev_low (layerGrad P v) (totalDegree_layerGrad_le hQ v)
    rw [hN, eval_C] at h1
    have hv0 : eval ![x 0, x 1, x 2, x 3, x 4] (layerGrad P v) = c := mul_left_cancel₀ hb_ne h1
    have h2 := hev_up (layerGrad P v) (totalDegree_layerGrad_le hQ v)
    rw [hN', eval_C] at h2
    have hv1 : eval ![x 1, x 2, x 3, x 4, x 5] (layerGrad P v) = c := mul_left_cancel₀ hg_ne h2
    exact ⟨hv1.trans hv0.symm, hv0 ▸ hc_ne⟩
  exact hasRegularPropGradPair_of_layer x hF0 hF1
    (hval_eq top4V).2
    (by rw [(hval_eq top4V).1]; exact (hval_eq top4V).2)
    ⟨1, fun v ↦ by rw [one_mul]; exact (hval_eq v).1⟩

/-- Combined constant nonzero discriminant branch: `deg Δ = 0, Δ ≠ 0 → HasRegularPropGradPair P`. -/
theorem exists_regularPropGradPair_of_layerDisc_deg_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hΔ : layerDisc P ≠ 0) (hdeg : (layerDisc P).totalDegree = 0) :
    HasRegularPropGradPair P := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_cases hα : layerAlpha P = 0
  · exact exists_regularPropGradPair_of_layerDisc_deg_zero_alpha_zero hQ hc hΔ hdeg hα
  · exact False.elim (false_of_layerDisc_deg_zero_alpha_ne_zero hQ hc hΔ hdeg hα)

end ConstantDiscriminant

end IntegrableSystems.BHCC.Quadric
