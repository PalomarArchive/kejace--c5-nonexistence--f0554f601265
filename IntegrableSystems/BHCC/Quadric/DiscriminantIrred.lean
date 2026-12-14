module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Irreducible quadratic layer-discriminant exclusion

This module proves that no consistent multiaffine quadric `P` over an algebraically closed field
of characteristic zero can have an irreducible Hamming-layer discriminant `layerDisc P` of total
degree two (`false_of_layerDisc_deg_two_irreducible`).

The proof follows:
* Lemma 4 (`layerAlpha P ≠ 0`, normalization `layerAlpha P = 1`, irreducibility and
  non-association of `centreDelta0 P` and `centreDelta1 P`),
* Proposition 5 (constant character `layerGrad P v = C (charProd c v) * l (weightFin5 v)`),
* Lemma 6 and Proposition 7 (elementary `centreDelta1`-adic valuation count forcing
  `centreE P = C γ₃ * centreD P` with `γ₃ ≠ 0`),
* Proposition 8 and the exact upper two-face Möbius identity (`exact_upper_mobius`), giving
  character equality `c 0 = c 1 = c 2 = c 3` and the chain-rule contradiction `15 = 0` in
  characteristic zero.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

/-! ## 1. Elementary polynomial helpers and Lemma 4 -/

section IrredHelpers

variable {K : Type*} [Field K]

private theorem totalDegree_pow_eq {σ : Type*} {p : MvPolynomial σ K} (hp : p ≠ 0) (k : ℕ) :
    (p ^ k).totalDegree = k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_eq (pow_ne_zero k hp) hp, ih, Nat.succ_mul]

private theorem pderiv_comm' {σ : Type*} (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext d
  simp only [coeff_pderiv]
  have hadd : d + Finsupp.single i 1 + Finsupp.single j 1 =
      d + Finsupp.single j 1 + Finsupp.single i 1 := by
    rw [add_assoc, add_comm (Finsupp.single i 1), ← add_assoc]
  rw [hadd]
  by_cases hij : i = j
  · subst hij; ring
  · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    ring

private theorem eval₂_eq_of_vars_agree {σ S : Type*} [CommSemiring S]
    (f : K →+* S) (g₁ g₂ : σ → S) (p : MvPolynomial σ K)
    (h : ∀ i, p.degreeOf i ≠ 0 → g₁ i = g₂ i) :
    eval₂ f g₁ p = eval₂ f g₂ p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi ↦ ?_
  have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hdeg : p.degreeOf i ≠ 0 := by
    have hle := monomial_le_degreeOf i hm
    omega
  rw [h i hdeg]

private theorem exists_rename_castSucc_of_degreeOf_last_eq_zero {p : R4 K}
    (h : p.degreeOf 3 = 0) :
    ∃ q : MvPolynomial (Fin 3) K, p = rename Fin.castSucc q := by
  refine ⟨eval₂ C ![X 0, X 1, X 2, 0] p, ?_⟩
  symm
  rw [rename_eq_eval₂]
  let φ : MvPolynomial (Fin 3) K →+* R4 K :=
    eval₂Hom C (X ∘ (Fin.castSucc : Fin 3 → Fin 4))
  have hhom := hom_eval₂ p C φ ![X 0, X 1, X 2, 0]
  change φ (eval₂ C ![X 0, X 1, X 2, 0] p) = p
  rw [hhom]
  have hc : φ.comp C = (C : K →+* R4 K) := by ext c; simp [φ]
  rw [hc]
  refine (eval₂_eq_of_vars_agree C _ X p fun i hi ↦ ?_).trans (eval₂_C_X p)
  fin_cases i
  · simp [φ]
  · simp [φ]
  · simp [φ]
  · exact absurd h hi

private theorem exists_rename_succ_of_degreeOf_zero_eq_zero {p : R4 K}
    (h : p.degreeOf 0 = 0) :
    ∃ q : MvPolynomial (Fin 3) K, p = rename Fin.succ q := by
  refine ⟨eval₂ C ![0, X 0, X 1, X 2] p, ?_⟩
  symm
  rw [rename_eq_eval₂]
  let φ : MvPolynomial (Fin 3) K →+* R4 K :=
    eval₂Hom C (X ∘ (Fin.succ : Fin 3 → Fin 4))
  have hhom := hom_eval₂ p C φ ![0, X 0, X 1, X 2]
  change φ (eval₂ C ![0, X 0, X 1, X 2] p) = p
  rw [hhom]
  have hc : φ.comp C = (C : K →+* R4 K) := by ext c; simp [φ]
  rw [hc]
  refine (eval₂_eq_of_vars_agree C _ X p fun i hi ↦ ?_).trans (eval₂_C_X p)
  fin_cases i
  · exact absurd h hi
  · simp [φ]
  · simp [φ]
  · simp [φ]

private theorem irreducible_rename_castSucc {q : MvPolynomial (Fin 3) K} (hq : Irreducible q) :
    Irreducible (rename Fin.castSucc q) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : rename Fin.castSucc q ≠ 0 :=
    mt (rename_eq_zero_iff_of_injective q (Fin.castSucc_injective 3)).mp hq0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c, hc, hce⟩ := isUnit_mvPolynomial_iff.mp hu
    have hq_eq : q = C c := by
      apply rename_injective _ (Fin.castSucc_injective 3)
      rw [hce, rename_C]
    exact hq.not_isUnit (isUnit_mvPolynomial_iff.mpr ⟨c, hc, hq_eq⟩)
  · intro a b hab
    have ha0 : a ≠ 0 := fun h0 ↦ hr0 (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hr0 (by rw [hab, h0, mul_zero])
    have hdeg3 : (rename Fin.castSucc q).degreeOf 3 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc q (fun i ↦ Fin.ne_of_lt i.is_lt)
    rw [hab, degreeOf_mul_eq ha0 hb0] at hdeg3
    obtain ⟨a₀, rfl⟩ := exists_rename_castSucc_of_degreeOf_last_eq_zero
      (Nat.eq_zero_of_add_eq_zero_right hdeg3)
    obtain ⟨b₀, rfl⟩ := exists_rename_castSucc_of_degreeOf_last_eq_zero
      (Nat.eq_zero_of_add_eq_zero_left hdeg3)
    rw [← map_mul] at hab
    have hqab : q = a₀ * b₀ := rename_injective _ (Fin.castSucc_injective 3) hab
    rcases hq.isUnit_or_isUnit hqab with ha | hb
    · exact Or.inl (ha.map (rename Fin.castSucc))
    · exact Or.inr (hb.map (rename Fin.castSucc))

private theorem irreducible_rename_succ {q : MvPolynomial (Fin 3) K} (hq : Irreducible q) :
    Irreducible (rename Fin.succ q) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : rename Fin.succ q ≠ 0 :=
    mt (rename_eq_zero_iff_of_injective q (Fin.succ_injective 3)).mp hq0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c, hc, hce⟩ := isUnit_mvPolynomial_iff.mp hu
    have hq_eq : q = C c := by
      apply rename_injective _ (Fin.succ_injective 3)
      rw [hce, rename_C]
    exact hq.not_isUnit (isUnit_mvPolynomial_iff.mpr ⟨c, hc, hq_eq⟩)
  · intro a b hab
    have ha0 : a ≠ 0 := fun h0 ↦ hr0 (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hr0 (by rw [hab, h0, mul_zero])
    have hdeg0 : (rename Fin.succ q).degreeOf 0 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.succ q (fun i ↦ Fin.succ_ne_zero i)
    rw [hab, degreeOf_mul_eq ha0 hb0] at hdeg0
    obtain ⟨a₀, rfl⟩ := exists_rename_succ_of_degreeOf_zero_eq_zero
      (Nat.eq_zero_of_add_eq_zero_right hdeg0)
    obtain ⟨b₀, rfl⟩ := exists_rename_succ_of_degreeOf_zero_eq_zero
      (Nat.eq_zero_of_add_eq_zero_left hdeg0)
    rw [← map_mul] at hab
    have hqab : q = a₀ * b₀ := rename_injective _ (Fin.succ_injective 3) hab
    rcases hq.isUnit_or_isUnit hqab with ha | hb
    · exact Or.inl (ha.map (rename Fin.succ))
    · exact Or.inr (hb.map (rename Fin.succ))

private theorem not_associated_rename_castSucc_succ [IsAlgClosed K]
    {q : MvPolynomial (Fin 3) K} (hdeg : q.totalDegree = 2) (hirr : Irreducible q) :
    ¬ Associated (rename Fin.castSucc q) (rename Fin.succ q) := by
  intro hassoc
  obtain ⟨c, hc, heq⟩ := associated_iff_exists_C_mul.mp hassoc
  have hq0 : q ≠ 0 := hirr.ne_zero
  have hcs0 : rename Fin.castSucc q ≠ 0 :=
    mt (rename_eq_zero_iff_of_injective q (Fin.castSucc_injective 3)).mp hq0
  have hd0 : q.degreeOf 0 = 0 := by
    have h1 : (rename Fin.succ q).degreeOf 0 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.succ q (fun i ↦ Fin.succ_ne_zero i)
    rw [heq, degreeOf_mul_eq (by simp [hc]) hcs0, degreeOf_C, zero_add] at h1
    have h2 := degreeOf_rename_of_injective (p := q) (Fin.castSucc_injective 3) (0 : Fin 3)
    exact h2.symm.trans h1
  have hd2 : q.degreeOf 2 = 0 := by
    have h1 : (rename Fin.castSucc q).degreeOf 3 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc q (fun i ↦ Fin.ne_of_lt i.is_lt)
    have h3 : (rename Fin.succ q).degreeOf 3 = 0 := by
      rw [heq, degreeOf_mul_eq (by simp [hc]) hcs0, degreeOf_C, zero_add, h1]
    have h2 := degreeOf_rename_of_injective (p := q) (Fin.succ_injective 3) (2 : Fin 3)
    exact h2.symm.trans h3
  let f : Polynomial K := eval₂ Polynomial.C ![0, Polynomial.X, 0] q
  have hf_eq : Polynomial.eval₂ C (X 1 : MvPolynomial (Fin 3) K) f = q := by
    have hcomp := hom_eval₂ q Polynomial.C (Polynomial.eval₂RingHom C (X 1 : MvPolynomial (Fin 3) K))
      ![0, Polynomial.X, 0]
    change Polynomial.eval₂ C (X 1 : MvPolynomial (Fin 3) K) f = _ at hcomp
    rw [hcomp]
    have hc1 : (Polynomial.eval₂RingHom C (X 1 : MvPolynomial (Fin 3) K)).comp Polynomial.C = C := by
      ext a; simp
    rw [hc1]
    refine (eval₂_eq_of_vars_agree C _ X q fun i hi ↦ ?_).trans (eval₂_C_X q)
    fin_cases i
    · exact absurd hd0 hi
    · simp
    · exact absurd hd2 hi
  have hf_deg : f.degree ≠ 0 := by
    intro h0
    have hfC := Polynomial.eq_C_of_degree_eq_zero h0
    rw [hfC, Polynomial.eval₂_C] at hf_eq
    rw [← hf_eq, totalDegree_C] at hdeg
    exact absurd hdeg (by decide)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hf_deg
  obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hqfac : q = (X 1 - C r) * Polynomial.eval₂ C (X 1) g := by
    rw [← hf_eq, hfg, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
  have hlin_deg : (X 1 - C r : MvPolynomial (Fin 3) K).totalDegree = 1 := by
    apply le_antisymm
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    · have hmem : Finsupp.single (1 : Fin 3) 1 ∈ (X 1 - C r : MvPolynomial (Fin 3) K).support := by
        rw [mem_support_iff, coeff_sub, coeff_X, coeff_C]
        have hne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 :=
          Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
        simp [hne]
      simpa using le_totalDegree hmem
  have hlin_nu : ¬ IsUnit (X 1 - C r : MvPolynomial (Fin 3) K) := by
    intro hu
    obtain ⟨a, _, ha⟩ := isUnit_mvPolynomial_iff.mp hu
    rw [ha, totalDegree_C] at hlin_deg
    exact absurd hlin_deg (by decide)
  have hq1_ne : (X 1 - C r : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 ↦ by simp [h0] at hlin_deg
  have hq2_ne : Polynomial.eval₂ C (X 1 : MvPolynomial (Fin 3) K) g ≠ 0 := fun h0 ↦
    hq0 (by rw [hqfac, h0, mul_zero])
  have hq2_deg : (Polynomial.eval₂ C (X 1 : MvPolynomial (Fin 3) K) g).totalDegree = 1 := by
    have hd := congrArg MvPolynomial.totalDegree hqfac
    rw [hdeg, totalDegree_mul_eq hq1_ne hq2_ne, hlin_deg] at hd
    omega
  have hq2_nu : ¬ IsUnit (Polynomial.eval₂ C (X 1 : MvPolynomial (Fin 3) K) g) := by
    intro hu
    obtain ⟨a, _, ha⟩ := isUnit_mvPolynomial_iff.mp hu
    rw [ha, totalDegree_C] at hq2_deg
    exact absurd hq2_deg (by decide)
  rcases hirr.isUnit_or_isUnit hqfac with hu1 | hu2
  · exact hlin_nu hu1
  · exact hq2_nu hu2

private theorem layerAlpha_ne_zero_of_layerDisc_deg_two_irred
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hdeg : (layerDisc P).totalDegree = 2) (hirr : Irreducible (layerDisc P)) :
    layerAlpha P ≠ 0 := by
  intro hα
  have hΔ_eq : layerDisc P = (-layerBeta P) * layerGamma P := by
    simp [layerDisc, hα]
  have hΔ0 : layerDisc P ≠ 0 := hirr.ne_zero
  have hβ0 : -layerBeta P ≠ 0 := fun h0 ↦ hΔ0 (by rw [hΔ_eq, h0, zero_mul])
  have hγ0 : layerGamma P ≠ 0 := fun h0 ↦ hΔ0 (by rw [hΔ_eq, h0, mul_zero])
  have hd := congrArg MvPolynomial.totalDegree hΔ_eq
  rw [hdeg, totalDegree_mul_eq hβ0 hγ0, totalDegree_neg] at hd
  have hβle := totalDegree_layerBeta_le hQ
  have hγle := totalDegree_layerGamma_le hQ
  have hβ1 : (-layerBeta P).totalDegree = 1 := by rw [totalDegree_neg]; omega
  have hγ1 : (layerGamma P).totalDegree = 1 := by omega
  rcases hirr.isUnit_or_isUnit hΔ_eq with hu | hu
  · obtain ⟨c, _, hc⟩ := isUnit_mvPolynomial_iff.mp hu
    rw [hc, totalDegree_C] at hβ1; exact absurd hβ1 (by decide)
  · obtain ⟨c, _, hc⟩ := isUnit_mvPolynomial_iff.mp hu
    rw [hc, totalDegree_C] at hγ1; exact absurd hγ1 (by decide)

private theorem totalDegree_centreD_eq_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1) :
    (centreD P).totalDegree = 1 := by
  apply le_antisymm (totalDegree_centreD_le hQ)
  have hc : (centreD P).coeff (Finsupp.single 3 1) = 1 := by
    rw [centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
      coeff_rename_single_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)]
    simp
  have hmem : Finsupp.single (3 : Fin 4) 1 ∈ (centreD P).support :=
    mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
  simpa using le_totalDegree hmem

private theorem totalDegree_centreE_eq_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1) :
    (centreE P).totalDegree = 1 := by
  apply le_antisymm (totalDegree_centreE_le hQ)
  have hc : (centreE P).coeff (Finsupp.single 0 1) = 1 := by
    rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
      coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]
    simp
  have hmem : Finsupp.single (0 : Fin 4) 1 ∈ (centreE P).support :=
    mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
  simpa using le_totalDegree hmem

private theorem not_dvd_of_totalDegree_lt {σ : Type*} {p q : MvPolynomial σ K}
    (hq : q ≠ 0) (hlt : q.totalDegree < p.totalDegree) : ¬ p ∣ q := by
  rintro ⟨r, rfl⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hq (by simp [h0])
  have hr0 : r ≠ 0 := fun h0 ↦ hq (by simp [h0])
  rw [totalDegree_mul_eq hp0 hr0] at hlt
  omega

private theorem not_dvd_of_irreducible_of_totalDegree_ne {σ : Type*} {p q : MvPolynomial σ K}
    (hp : p.totalDegree ≠ 0) (hq : Irreducible q) (hne : p.totalDegree ≠ q.totalDegree) :
    ¬ p ∣ q := by
  rintro ⟨r, hr⟩
  have hq0 : q ≠ 0 := hq.ne_zero
  have hp0 : p ≠ 0 := fun h0 ↦ hq0 (by rw [hr, h0, zero_mul])
  have hr0 : r ≠ 0 := fun h0 ↦ hq0 (by rw [hr, h0, mul_zero])
  rcases hq.isUnit_or_isUnit hr with hpu | hru
  · obtain ⟨c, _, rfl⟩ := isUnit_mvPolynomial_iff.mp hpu
    simp at hp
  · obtain ⟨c, hc, rfl⟩ := isUnit_mvPolynomial_iff.mp hru
    have hd := congrArg MvPolynomial.totalDegree hr
    rw [totalDegree_mul_eq hp0 (by simp [hc]), totalDegree_C, add_zero] at hd
    exact hne hd.symm

end IrredHelpers

/-! ## 2. Proposition 5: constant character on all 16 layer gradients -/

section ConstantCharacter

variable {K : Type*} [Field K]

/-- Character monomial `c^v = ∏_{v i = true} c i`. -/
private def charProd (c : Fin 4 → K) (v : Vertex 4) : K :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ v i = true), c i

private theorem charProd_ne_zero {c : Fin 4 → K} (hc : ∀ i, c i ≠ 0) (v : Vertex 4) :
    charProd c v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i

private theorem charProd_bot4V (c : Fin 4 → K) : charProd c bot4V = 1 := by
  have h : Finset.univ.filter (fun i : Fin 4 ↦ bot4V i = true) = ∅ := by decide
  simp [charProd, h]

private theorem charProd_single4V (c : Fin 4 → K) (n : Fin 4) :
    charProd c (single4V n) = c n := by
  have h : Finset.univ.filter (fun i : Fin 4 ↦ single4V n i = true) = {n} := by
    revert n; decide
  simp [charProd, h]

private theorem charProd_insert4V (c : Fin 4 → K) (n : Fin 4) (v : Vertex 4) (hvn : v n = false) :
    charProd c (insert4V n v) = c n * charProd c v := by
  have hmem : n ∉ Finset.univ.filter (fun i : Fin 4 ↦ v i = true) := by
    simp [hvn]
  have heq : Finset.univ.filter (fun i : Fin 4 ↦ insert4V n v i = true) =
      insert n (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, insert4V]
    by_cases hin : i = n
    · subst hin; simp [Function.update]
    · simp [Function.update, hin]
  rw [charProd, heq, Finset.prod_insert hmem, charProd]

private theorem charProd_lagW3_mul (c : Fin 4 → K) (n : Fin 4) :
    c n * charProd c (lagW3 n) = charProd c top4V := by
  rw [← charProd_insert4V c n (lagW3 n) (lagW3_apply_self n), insert4V_lagW3]

private theorem exists_weight2_decomp (v : Vertex 4) (hw : weight v = 2) :
    ∃ i j : Fin 4, i ≠ j ∧ v = insert4V j (single4V i) := by
  revert v hw; decide

private theorem exists_weight3_decomp (v : Vertex 4) (hw : weight v = 3) :
    ∃ n : Fin 4, v = lagW3 n := by
  revert v hw; decide

private theorem exists_weight1_decomp (v : Vertex 4) (hw : weight v = 1) :
    ∃ n : Fin 4, v = single4V n := by
  revert v hw; decide

private theorem pair_eq_insert4V (i j : Fin 4) (hij : i ≠ j) :
    single4V i j = false := by
  simp [single4V, bot4V, hij.symm]

private theorem lagW3_eq_insert4V_pair (n : Fin 4) :
    ∃ i j m : Fin 4, i ≠ j ∧ m ≠ i ∧ m ≠ j ∧
      lagW3 n = insert4V m (insert4V j (single4V i)) := by
  revert n; decide

private theorem insert4V_pair_comm3 (i j m : Fin 4) :
    insert4V m (insert4V j (single4V i)) = insert4V j (insert4V m (single4V i)) := by
  revert i j m; decide

private structure CharData (P : MvPolynomial (Vertex 4) K) where
  c : Fin 4 → K
  hc : ∀ i, c i ≠ 0
  l : Fin 5 → MvPolynomial (Fin 5) K
  L : Fin 5 → R4 K
  hl_deg : ∀ k, (l k).totalDegree ≤ 1
  hG : ∀ v : Vertex 4, layerGrad P v = C (charProd c v) * l (weightFin5 v)
  hl0 : l 0 = layerGrad P bot4V
  hl4 : l 4 = C (charProd c top4V)⁻¹ * layerGrad P top4V
  hL0 : L 0 = centreD P ^ 2
  hL1 : L 1 = centreDelta1 P
  hL4 : L 4 = - C (charProd c top4V)⁻¹ * centreDelta0 P
  hL_ne : ∀ k, L k ≠ 0
  hNl : ∀ k, numN P (l k) = L k
  hN'l : ∀ k : Fin 4, numN' P (l k.castSucc) = - L k.succ
  hm_ne : (l 1).coeff (Finsupp.single 0 1) ≠ 0

private theorem prop5_charData [IsAlgClosed K] [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc5 : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 2)
    (hirr : Irreducible (layerDisc P)) :
    Nonempty (CharData P) := by
  have hΔ : layerDisc P ≠ 0 := hirr.ne_zero
  have hα_ne : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hirr0 : Irreducible (centreDelta0 P) := irreducible_rename_castSucc hirr
  have hirr1 : Irreducible (centreDelta1 P) := irreducible_rename_succ hirr
  have hp0 : Prime (centreDelta0 P) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr0
  have hdeg0 : (centreDelta0 P).totalDegree = 2 := by
    rw [centreDelta0, totalDegree_rename_of_injective (Fin.castSucc_injective 3), hdeg]
  have hdeg1 : (centreDelta1 P).totalDegree = 2 := by
    rw [centreDelta1, totalDegree_rename_of_injective (Fin.succ_injective 3), hdeg]
  have hna : ¬ Associated (centreDelta0 P) (centreDelta1 P) :=
    not_associated_rename_castSucc_succ hdeg hirr
  have hdegD : (centreD P).totalDegree = 1 := totalDegree_centreD_eq_one hQ hα
  have hdegE : (centreE P).totalDegree = 1 := totalDegree_centreE_eq_one hQ hα
  have hpE : Prime (centreE P) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_totalDegree_eq_one hdegE)
  have hE_ne : centreE P ≠ 0 := centreE_ne_zero hΔ
  have hΔ0_ne : centreDelta0 P ≠ 0 := centreDelta0_ne_zero hΔ
  have hΔ1_ne : centreDelta1 P ≠ 0 := centreDelta1_ne_zero hΔ
  -- Step 1: N_{single4V n} = C (c n) * Δ₁ for every n
  have hstep1 : ∀ n : Fin 4, ∃ cn : K, cn ≠ 0 ∧
      numN P (layerGrad P (single4V n)) = C cn * centreDelta1 P := by
    intro n
    have hcomp := numN_complementary hQ hc5 hΔ n
    have hNn_ne : numN P (layerGrad P (single4V n)) ≠ 0 := numN_ne_zero hQ hc5 hΔ (single4V n)
    have hN'l_ne : numN' P (layerGrad P (lagW3 n)) ≠ 0 := numN'_ne_zero hQ hc5 hΔ (lagW3 n)
    have hNn_le : (numN P (layerGrad P (single4V n))).totalDegree ≤ 2 :=
      totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ _)
    have hN'l_le : (numN' P (layerGrad P (lagW3 n))).totalDegree ≤ 2 :=
      totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ _)
    have hsum := congrArg MvPolynomial.totalDegree hcomp
    rw [totalDegree_mul_eq hNn_ne hN'l_ne, totalDegree_mul_eq hΔ0_ne hΔ1_ne, hdeg0, hdeg1] at hsum
    have hNn_deg : (numN P (layerGrad P (single4V n))).totalDegree = 2 := by omega
    have hN'l_deg : (numN' P (layerGrad P (lagW3 n))).totalDegree = 2 := by omega
    have hdvd0 : centreDelta0 P ∣ numN P (layerGrad P (single4V n)) *
        numN' P (layerGrad P (lagW3 n)) := ⟨centreDelta1 P, hcomp⟩
    rcases hp0.dvd_or_dvd hdvd0 with h0n | h0l
    · exfalso
      obtain ⟨q, hq⟩ := h0n
      have hq_ne : q ≠ 0 := fun h0 ↦ hNn_ne (by rw [hq, h0, mul_zero])
      have hqd : q.totalDegree = 0 := by
        have hd := congrArg MvPolynomial.totalDegree hq
        rw [hNn_deg, totalDegree_mul_eq hΔ0_ne hq_ne, hdeg0] at hd
        omega
      obtain ⟨k, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hqd
      have hk_ne : k ≠ 0 := fun h0 ↦ hq_ne (by simp [h0])
      let G := layerGrad P (single4V n) + C k * layerGrad P top4V
      have hG_deg : G.totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (totalDegree_layerGrad_le hQ _)
          ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)))
      have hNG : numN P G = 0 := by
        rw [numN_add, numN_C_mul_arg, hq, numN_top4V hQ]; ring
      have hG0 : G = 0 := numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne hG_deg hNG
      have hGn_eq : layerGrad P (single4V n) = C (-k) * layerGrad P top4V := by
        have : layerGrad P (single4V n) = -(C k * layerGrad P top4V) :=
          eq_neg_of_add_eq_zero_left hG0
        rw [this, map_neg]; ring
      have hN'n : numN' P (layerGrad P (single4V n)) = C (-k) * centreE P ^ 2 := by
        rw [hGn_eq, numN'_C_mul_arg, numN'_top4V hQ]
      let j : Fin 4 := if n = 0 then 1 else 0
      have hjn : j ≠ n := by
        by_cases hn : n = 0
        · subst hn; decide
        · simp [j, hn, Ne.symm hn]
      have hfj1 := numN_first_jet hQ hc5 hΔ (single4V n) j (pair_eq_insert4V n j hjn.symm)
      rw [hN'n] at hfj1
      have hE_nd_Δ1 : ¬ centreE P ∣ centreDelta1 P :=
        not_dvd_of_irreducible_of_totalDegree_ne (by omega) hirr1 (by omega)
      have hE_dvd1 : centreE P ∣ numN P (layerGrad P (insert4V j (single4V n))) := by
        have h1 : centreE P ∣ centreDelta1 P * numN P (layerGrad P (insert4V j (single4V n))) := by
          refine ⟨-(C (-k) * centreE P * numN P (layerGrad P (single4V j))), ?_⟩
          linear_combination hfj1
        exact (hpE.dvd_or_dvd h1).resolve_left hE_nd_Δ1
      obtain ⟨r₁, hr₁⟩ := hE_dvd1
      have hE_dvd2 : centreE P ∣ r₁ := by
        have h1 : centreE P ∣ centreDelta1 P * r₁ := by
          refine ⟨-(C (-k) * numN P (layerGrad P (single4V j))), ?_⟩
          apply mul_left_cancel₀ hE_ne
          rw [hr₁] at hfj1
          linear_combination hfj1
        exact (hpE.dvd_or_dvd h1).resolve_left hE_nd_Δ1
      obtain ⟨r₂, rfl⟩ := hE_dvd2
      have hNnj_eq : numN P (layerGrad P (insert4V j (single4V n))) = centreE P ^ 2 * r₂ := by
        rw [hr₁]; ring
      have hNnj_ne : numN P (layerGrad P (insert4V j (single4V n))) ≠ 0 :=
        numN_ne_zero hQ hc5 hΔ _
      have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ hNnj_ne (by rw [hNnj_eq, h0, mul_zero])
      have hr₂_deg : r₂.totalDegree = 0 := by
        have hle := totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ (insert4V j (single4V n)))
        rw [hNnj_eq, totalDegree_mul_eq (pow_ne_zero 2 hE_ne) hr₂_ne,
          totalDegree_pow_eq hE_ne, hdegE] at hle
        omega
      obtain ⟨k₂, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hr₂_deg
      have hk₂_ne : k₂ ≠ 0 := fun h0 ↦ hr₂_ne (by simp [h0])
      have hfj2 := numN_first_jet hQ hc5 hΔ (single4V j) n (pair_eq_insert4V j n hjn)
      rw [insert4V_single4V_comm j n, hNnj_eq, hq] at hfj2
      have hΔ0_dvd : centreDelta0 P ∣ centreDelta1 P * (centreE P ^ 2 * C k₂) := by
        refine ⟨-(numN' P (layerGrad P (single4V j)) * C k), ?_⟩
        linear_combination hfj2
      rcases hp0.dvd_or_dvd hΔ0_dvd with hd1 | hd2
      · obtain ⟨u, hu⟩ := hd1
        rcases hirr1.isUnit_or_isUnit hu with h0u | huu
        · exact hirr0.not_isUnit h0u
        · exact hna ⟨huu.unit, hu.symm⟩
      · rcases hp0.dvd_or_dvd hd2 with hdE2 | hdC
        · have hdE : centreDelta0 P ∣ centreE P := hp0.dvd_of_dvd_pow hdE2
          exact not_dvd_of_totalDegree_lt hE_ne (by omega) hdE
        · exact not_dvd_of_totalDegree_lt (by simp [hk₂_ne]) (by simp [hdeg0]) hdC
    · obtain ⟨q, hq⟩ := h0l
      have hq_ne : q ≠ 0 := fun h0 ↦ hN'l_ne (by rw [hq, h0, mul_zero])
      have hqd : q.totalDegree = 0 := by
        have hd := congrArg MvPolynomial.totalDegree hq
        rw [hN'l_deg, totalDegree_mul_eq hΔ0_ne hq_ne, hdeg0] at hd
        omega
      obtain ⟨k', rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hqd
      have hk'_ne : k' ≠ 0 := fun h0 ↦ hq_ne (by simp [h0])
      rw [hq] at hcomp
      have h1 : numN P (layerGrad P (single4V n)) * C k' = centreDelta1 P := by
        apply mul_left_cancel₀ hΔ0_ne
        linear_combination hcomp
      refine ⟨k'⁻¹, inv_ne_zero hk'_ne, ?_⟩
      have hinv : C k' * C k'⁻¹ = (1 : R4 K) := by
        rw [← map_mul, mul_inv_cancel₀ hk'_ne, map_one]
      linear_combination C k'⁻¹ * h1 - numN P (layerGrad P (single4V n)) * hinv
  choose c hc hNn_eq using hstep1
  -- Step 2: define L : Fin 5 → R4 K
  let L2 : R4 K := - C (c 0)⁻¹ * numN' P (layerGrad P (single4V 0))
  let L3 : R4 K := - C (c 0 * c 1)⁻¹ * numN' P (layerGrad P (insert4V 1 (single4V 0)))
  let L4 : R4 K := - C (charProd c top4V)⁻¹ * centreDelta0 P
  let L : Fin 5 → R4 K := ![centreD P ^ 2, centreDelta1 P, L2, L3, L4]
  have hN'_single : ∀ i : Fin 4, numN' P (layerGrad P (single4V i)) = - C (c i) * L2 := by
    intro i
    have hinv := numN_singleton_ratio_inv hQ hc5 hΔ i 0
    rw [hNn_eq 0, hNn_eq i] at hinv
    have h1 : numN' P (layerGrad P (single4V i)) * C (c 0) =
        numN' P (layerGrad P (single4V 0)) * C (c i) := by
      apply mul_left_cancel₀ hΔ1_ne
      linear_combination hinv
    have h2 := congrArg (· * C (c 0)⁻¹) h1
    simp only [mul_assoc, ← map_mul, mul_inv_cancel₀ (hc 0), map_one, mul_one] at h2
    rw [h2]
    dsimp only [L2]
    rw [map_mul]; ring
  have hN_pair : ∀ i j : Fin 4, i ≠ j →
      numN P (layerGrad P (insert4V j (single4V i))) = C (c i * c j) * L2 := by
    intro i j hij
    have hfj := numN_first_jet hQ hc5 hΔ (single4V i) j (pair_eq_insert4V i j hij)
    rw [hN'_single i, hNn_eq j] at hfj
    apply mul_left_cancel₀ (neg_ne_zero.mpr hΔ1_ne)
    rw [map_mul]
    linear_combination -hfj
  have hN'_pair_adj : ∀ i j m : Fin 4, i ≠ j → m ≠ i → m ≠ j →
      C (c i * c j)⁻¹ * numN' P (layerGrad P (insert4V j (single4V i))) =
        C (c i * c m)⁻¹ * numN' P (layerGrad P (insert4V m (single4V i))) := by
    intro i j m hij hmi hmj
    have h1 := numN_first_jet hQ hc5 hΔ (insert4V j (single4V i)) m
      (by simp [insert4V, single4V, bot4V, hmi, hmj])
    have h2 := numN_first_jet hQ hc5 hΔ (insert4V m (single4V i)) j
      (by simp [insert4V, single4V, bot4V, hij.symm, hmj.symm])
    rw [hNn_eq m] at h1
    rw [hNn_eq j, insert4V_pair_comm3 i m j] at h2
    have h3 : numN' P (layerGrad P (insert4V j (single4V i))) * C (c m) =
        numN' P (layerGrad P (insert4V m (single4V i))) * C (c j) := by
      apply mul_left_cancel₀ hΔ1_ne
      linear_combination h1 - h2
    have h4 := congrArg (C (c i * c j * c m)⁻¹ * ·) h3
    have hci : c i ≠ 0 := hc i
    have hcj : c j ≠ 0 := hc j
    have hcm : c m ≠ 0 := hc m
    have hL : C (c i * c j * c m)⁻¹ * (numN' P (layerGrad P (insert4V j (single4V i))) * C (c m)) =
        C (c i * c j)⁻¹ * numN' P (layerGrad P (insert4V j (single4V i))) := by
      have : (c i * c j * c m)⁻¹ * c m = (c i * c j)⁻¹ := by field_simp [hci, hcj, hcm]
      calc C (c i * c j * c m)⁻¹ * (numN' P (layerGrad P (insert4V j (single4V i))) * C (c m))
          = C ((c i * c j * c m)⁻¹ * c m) * numN' P (layerGrad P (insert4V j (single4V i))) := by
              rw [map_mul]; ring
        _ = C (c i * c j)⁻¹ * numN' P (layerGrad P (insert4V j (single4V i))) := by rw [this]
    have hR : C (c i * c j * c m)⁻¹ * (numN' P (layerGrad P (insert4V m (single4V i))) * C (c j)) =
        C (c i * c m)⁻¹ * numN' P (layerGrad P (insert4V m (single4V i))) := by
      have : (c i * c j * c m)⁻¹ * c j = (c i * c m)⁻¹ := by field_simp [hci, hcj, hcm]
      calc C (c i * c j * c m)⁻¹ * (numN' P (layerGrad P (insert4V m (single4V i))) * C (c j))
          = C ((c i * c j * c m)⁻¹ * c j) * numN' P (layerGrad P (insert4V m (single4V i))) := by
              rw [map_mul]; ring
        _ = C (c i * c m)⁻¹ * numN' P (layerGrad P (insert4V m (single4V i))) := by rw [this]
    rw [hL, hR] at h4
    exact h4
  have hN'_pair : ∀ i j : Fin 4, i ≠ j →
      numN' P (layerGrad P (insert4V j (single4V i))) = - C (c i * c j) * L3 := by
    have hbase : ∀ i j : Fin 4, i ≠ j →
        C (c i * c j)⁻¹ * numN' P (layerGrad P (insert4V j (single4V i))) = - L3 := by
      have hsymm : ∀ a b : Fin 4,
          C (c a * c b)⁻¹ * numN' P (layerGrad P (insert4V b (single4V a))) = - L3 →
          C (c b * c a)⁻¹ * numN' P (layerGrad P (insert4V a (single4V b))) = - L3 := by
        intro a b h
        rw [mul_comm (c b), insert4V_single4V_comm]
        exact h
      have h01 : C (c 0 * c 1)⁻¹ * numN' P (layerGrad P (insert4V 1 (single4V 0))) = - L3 := by
        simp [L3]
      have h02 : C (c 0 * c 2)⁻¹ * numN' P (layerGrad P (insert4V 2 (single4V 0))) = - L3 :=
        (hN'_pair_adj 0 2 1 (by decide) (by decide) (by decide)).trans h01
      have h03 : C (c 0 * c 3)⁻¹ * numN' P (layerGrad P (insert4V 3 (single4V 0))) = - L3 :=
        (hN'_pair_adj 0 3 1 (by decide) (by decide) (by decide)).trans h01
      have h10 := hsymm 0 1 h01
      have h12 : C (c 1 * c 2)⁻¹ * numN' P (layerGrad P (insert4V 2 (single4V 1))) = - L3 :=
        (hN'_pair_adj 1 2 0 (by decide) (by decide) (by decide)).trans h10
      have h13 : C (c 1 * c 3)⁻¹ * numN' P (layerGrad P (insert4V 3 (single4V 1))) = - L3 :=
        (hN'_pair_adj 1 3 0 (by decide) (by decide) (by decide)).trans h10
      have h20 := hsymm 0 2 h02
      have h23 : C (c 2 * c 3)⁻¹ * numN' P (layerGrad P (insert4V 3 (single4V 2))) = - L3 :=
        (hN'_pair_adj 2 3 0 (by decide) (by decide) (by decide)).trans h20
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
      · exact absurd rfl hij
      · exact h01
      · exact h02
      · exact h03
      · exact h10
      · exact absurd rfl hij
      · exact h12
      · exact h13
      · exact h20
      · exact hsymm 1 2 h12
      · exact absurd rfl hij
      · exact h23
      · exact hsymm 0 3 h03
      · exact hsymm 1 3 h13
      · exact hsymm 2 3 h23
      · exact absurd rfl hij
    intro i j hij
    have h := congrArg (C (c i * c j) * ·) (hbase i j hij)
    have hne : c i * c j ≠ 0 := mul_ne_zero (hc i) (hc j)
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul] at h
    rw [h]; ring
  have hN_lagW3 : ∀ n : Fin 4,
      numN P (layerGrad P (lagW3 n)) = C (charProd c (lagW3 n)) * L3 := by
    intro n
    obtain ⟨i, j, m, hij, hmi, hmj, hlag⟩ := lagW3_eq_insert4V_pair n
    have hfj := numN_first_jet hQ hc5 hΔ (insert4V j (single4V i)) m
      (by simp [insert4V, single4V, bot4V, hmi, hmj])
    rw [hN'_pair i j hij, hNn_eq m, ← hlag, map_mul] at hfj
    have hcp : charProd c (lagW3 n) = c i * c j * c m := by
      rw [hlag, charProd_insert4V c m _ (by simp [insert4V, single4V, bot4V, hmi, hmj]),
        charProd_insert4V c j _ (pair_eq_insert4V i j hij), charProd_single4V]
      ring
    apply mul_left_cancel₀ (neg_ne_zero.mpr hΔ1_ne)
    rw [hcp, map_mul, map_mul]
    linear_combination -hfj
  have hN'_lagW3 : ∀ n : Fin 4,
      numN' P (layerGrad P (lagW3 n)) = - C (charProd c (lagW3 n)) * L4 := by
    intro n
    have hcomp := numN_complementary hQ hc5 hΔ n
    rw [hNn_eq n] at hcomp
    have h1 : C (c n) * numN' P (layerGrad P (lagW3 n)) = centreDelta0 P := by
      apply mul_left_cancel₀ hΔ1_ne
      linear_combination hcomp
    have htop := charProd_lagW3_mul c n
    have hcn : c n ≠ 0 := hc n
    have hinv : charProd c (lagW3 n) * (charProd c top4V)⁻¹ = (c n)⁻¹ := by
      rw [← htop]; field_simp [hcn, charProd_ne_zero hc (lagW3 n)]
    have h2 := congrArg (C (c n)⁻¹ * ·) h1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcn, map_one, one_mul] at h2
    dsimp only [L4]
    rw [h2, ← hinv, map_mul]; ring
  have hL4_eq : L 4 = L4 := rfl
  -- Unified N_v and N'_v formulas
  have hN_all : ∀ v : Vertex 4, numN P (layerGrad P v) = C (charProd c v) * L (weightFin5 v) := by
    intro v
    have hle := Cube.CountingCompletion.weight_le v
    rcases Nat.le_succ_iff.mp hle with hle3 | hw4
    · rcases Nat.le_succ_iff.mp hle3 with hle2 | hw3
      · rcases Nat.le_succ_iff.mp hle2 with hle1 | hw2
        · rcases Nat.le_succ_iff.mp hle1 with hw0 | hw1
          · have hv : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext (Nat.eq_zero_of_le_zero hw0))
            subst hv; simp [charProd_bot4V, L, numN_bot4V hQ]
          · obtain ⟨n, rfl⟩ := exists_weight1_decomp v hw1
            simp [charProd_single4V, weightFin5_single4V, L, hNn_eq n]
        · obtain ⟨i, j, hij, rfl⟩ := exists_weight2_decomp v hw2
          have hwv : weightFin5 (insert4V j (single4V i)) = 2 := Fin.ext hw2
          rw [hwv, charProd_insert4V c j _ (pair_eq_insert4V i j hij), charProd_single4V,
            mul_comm (c j), hN_pair i j hij]; rfl
      · obtain ⟨n, rfl⟩ := exists_weight3_decomp v hw3
        rw [weightFin5_lagW3, hN_lagW3 n]; rfl
    · have hv : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw4)
      subst hv
      rw [weightFin5_top4V, hL4_eq, numN_top4V hQ]
      dsimp only [L4]
      have hctop : charProd c top4V ≠ 0 := charProd_ne_zero hc top4V
      have hinv : C (charProd c top4V) * C (charProd c top4V)⁻¹ = (1 : R4 K) := by
        rw [← map_mul, mul_inv_cancel₀ hctop, map_one]
      linear_combination centreDelta0 P * hinv
  have hN'_all : ∀ v : Vertex 4, ∀ hv : weight v < 4,
      numN' P (layerGrad P v) = - C (charProd c v) * L ⟨weight v + 1, Nat.succ_lt_succ hv⟩ := by
    intro v hv
    have hle3 : weight v ≤ 3 := Nat.lt_succ_iff.mp hv
    rcases Nat.le_succ_iff.mp hle3 with hle2 | hw3
    · rcases Nat.le_succ_iff.mp hle2 with hle1 | hw2
      · rcases Nat.le_succ_iff.mp hle1 with hw0 | hw1
        · have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext (Nat.eq_zero_of_le_zero hw0))
          subst hv0
          have hwv : weight (bot4V : Vertex 4) = 0 := by decide
          simp [charProd_bot4V, hwv, L, numN'_bot4V hQ]
        · obtain ⟨n, rfl⟩ := exists_weight1_decomp v hw1
          have hwv : weight (single4V n) = 1 := weight_single4V n
          simp only [charProd_single4V, hwv, hN'_single n]; rfl
      · obtain ⟨i, j, hij, rfl⟩ := exists_weight2_decomp v hw2
        simp only [hw2, charProd_insert4V c j _ (pair_eq_insert4V i j hij), charProd_single4V,
          mul_comm (c j), hN'_pair i j hij]; rfl
    · obtain ⟨n, rfl⟩ := exists_weight3_decomp v hw3
      have hwv : weight (lagW3 n) = 3 := weight_lagW3 n
      simp only [hwv, hN'_lagW3 n]; rfl
  -- Step 3: define l : Fin 5 → MvPolynomial (Fin 5) K
  let rep : Fin 5 → Vertex 4 :=
    ![bot4V, single4V 0, insert4V 1 (single4V 0), lagW3 0, top4V]
  have hrep_w : ∀ k : Fin 5, weightFin5 (rep k) = k := by
    intro k; fin_cases k <;> decide
  let l : Fin 5 → MvPolynomial (Fin 5) K :=
    fun k ↦ C (charProd c (rep k))⁻¹ * layerGrad P (rep k)
  have hl_deg : ∀ k, (l k).totalDegree ≤ 1 := fun k ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
  have hNl : ∀ k, numN P (l k) = L k := by
    intro k
    rw [numN_C_mul_arg, hN_all (rep k), hrep_w k, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (charProd_ne_zero hc _), map_one, one_mul]
  have hG : ∀ v : Vertex 4, layerGrad P v = C (charProd c v) * l (weightFin5 v) := by
    intro v
    have hdiff_deg : (layerGrad P v - C (charProd c v) * l (weightFin5 v)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans (hl_deg _)))
    have hdiff_N : numN P (layerGrad P v - C (charProd c v) * l (weightFin5 v)) = 0 := by
      rw [numN_sub, numN_C_mul_arg, hN_all v, hNl (weightFin5 v), sub_self]
    exact sub_eq_zero.mp (numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne hdiff_deg hdiff_N)
  have hN'l : ∀ k : Fin 4, numN' P (l k.castSucc) = - L k.succ := by
    intro k
    have hw : weight (rep k.castSucc) = k.val := congrArg Fin.val (hrep_w k.castSucc)
    have hlt : weight (rep k.castSucc) < 4 := by omega
    rw [numN'_C_mul_arg, hN'_all (rep k.castSucc) hlt]
    have hidx : (⟨weight (rep k.castSucc) + 1, Nat.succ_lt_succ hlt⟩ : Fin 5) = k.succ := by
      ext; exact congrArg Nat.succ hw
    rw [hidx]
    have hinv : C (charProd c (rep k.castSucc))⁻¹ * C (charProd c (rep k.castSucc)) = (1 : R4 K) := by
      rw [← map_mul, inv_mul_cancel₀ (charProd_ne_zero hc _), map_one]
    linear_combination -(L k.succ) * hinv
  have hL_ne : ∀ k, L k ≠ 0 := by
    intro k
    rw [← hNl k, numN_C_mul_arg]
    exact mul_ne_zero (by simp [inv_ne_zero (charProd_ne_zero hc _)]) (numN_ne_zero hQ hc5 hΔ _)
  -- Step 4: m = (l 1).coeff (single 0 1) ≠ 0
  have hm_ne : (l 1).coeff (Finsupp.single 0 1) ≠ 0 := by
    intro hm0
    have h1 := hNl 1
    simp only [L, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [numN, hm0, map_zero, zero_mul, add_zero] at h1
    have hdvd : centreD P ∣ centreDelta1 P := ⟨_, h1.symm⟩
    exact not_dvd_of_irreducible_of_totalDegree_ne (by omega) hirr1 (by omega) hdvd
  refine ⟨{
    c := c
    hc := hc
    l := l
    L := L
    hl_deg := hl_deg
    hG := hG
    hl0 := by simp [l, rep, charProd_bot4V]
    hl4 := by rfl
    hL0 := rfl
    hL1 := rfl
    hL4 := rfl
    hL_ne := hL_ne
    hNl := hNl
    hN'l := hN'l
    hm_ne := hm_ne
  }⟩

end ConstantCharacter

/-! ## 3. Elementary `p`-adic valuation, valuation ring `InO`, and maximal ideal `InM` -/

section PrimeValuation

open Classical

variable {K : Type*} [Field K]

private theorem exists_not_pow_dvd {p a : R4 K} (hp : 0 < p.totalDegree) (ha : a ≠ 0) :
    ∃ k : ℕ, ¬ (p ^ (k + 1) ∣ a) := by
  refine ⟨a.totalDegree, fun ⟨q, hq⟩ ↦ ?_⟩
  have hq0 : q ≠ 0 := fun h0 ↦ ha (by rw [hq, h0, mul_zero])
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  have hd := congrArg MvPolynomial.totalDegree hq
  rw [totalDegree_mul_eq (pow_ne_zero _ hp0) hq0, totalDegree_pow_eq hp0] at hd
  have : a.totalDegree + 1 ≤ (a.totalDegree + 1) * p.totalDegree := Nat.le_mul_of_pos_right _ hp
  omega

/-- Largest `k : ℕ` with `p ^ k ∣ a` for nonzero `a : R4 K` (and `0` for `a = 0`). -/
private def natVal (p : R4 K) (hp : 0 < p.totalDegree) (a : R4 K) : ℕ :=
  if h : a = 0 then 0 else Nat.find (exists_not_pow_dvd hp h)

private theorem pow_natVal_dvd {p : R4 K} (hp : 0 < p.totalDegree) {a : R4 K} (ha : a ≠ 0) :
    p ^ natVal p hp a ∣ a := by
  rw [natVal, dite_eq_right ha]
  cases hk : Nat.find (exists_not_pow_dvd hp ha) with
  | zero => simp
  | succ k =>
    have hmin := Nat.find_min (exists_not_pow_dvd hp ha) (by omega : k < Nat.find _)
    push Not at hmin
    exact hmin

private theorem not_pow_succ_natVal_dvd {p : R4 K} (hp : 0 < p.totalDegree) {a : R4 K}
    (ha : a ≠ 0) :
    ¬ (p ^ (natVal p hp a + 1) ∣ a) := by
  rw [natVal, dite_eq_right ha]
  exact Nat.find_spec (exists_not_pow_dvd hp ha)

private theorem natVal_eq_of_dvd_of_not_dvd {p : R4 K} (hp : 0 < p.totalDegree)
    {a : R4 K} (ha : a ≠ 0) {k : ℕ} (h1 : p ^ k ∣ a) (h2 : ¬ p ^ (k + 1) ∣ a) :
    natVal p hp a = k := by
  have hdvd := pow_natVal_dvd hp ha
  have hndvd := not_pow_succ_natVal_dvd hp ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hndvd ((pow_dvd_pow p hlt).trans h1)
  · exact h2 ((pow_dvd_pow p hgt).trans hdvd)

private theorem exists_pow_natVal_mul {p : R4 K} (hp_deg : 0 < p.totalDegree)
    {a : R4 K} (ha : a ≠ 0) :
    ∃ a' : R4 K, a = p ^ natVal p hp_deg a * a' ∧ ¬ p ∣ a' := by
  set m := natVal p hp_deg a
  obtain ⟨a', ha'⟩ := pow_natVal_dvd hp_deg ha
  refine ⟨a', ha', fun ⟨r, hr⟩ ↦ not_pow_succ_natVal_dvd hp_deg ha ?_⟩
  refine ⟨r, ?_⟩
  calc a = p ^ m * a' := ha'
    _ = p ^ m * (p * r) := by rw [hr]
    _ = p ^ (m + 1) * r := by rw [pow_succ]; ring

private theorem natVal_mul {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {a b : R4 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    natVal p hp_deg (a * b) = natVal p hp_deg a + natVal p hp_deg b := by
  set m := natVal p hp_deg a
  set n := natVal p hp_deg b
  obtain ⟨a', ha', hnda⟩ := exists_pow_natVal_mul hp_deg ha
  obtain ⟨b', hb', hndb⟩ := exists_pow_natVal_mul hp_deg hb
  refine natVal_eq_of_dvd_of_not_dvd hp_deg (mul_ne_zero ha hb) ?_ ?_
  · refine ⟨a' * b', ?_⟩
    calc a * b = (p ^ m * a') * (p ^ n * b') := by rw [← ha', ← hb']
      _ = p ^ (m + n) * (a' * b') := by rw [pow_add]; ring
  · rintro ⟨r, hr⟩
    have hp_ne : p ≠ 0 := hp.ne_zero
    have heq : p ^ (m + n) * (a' * b') = p ^ (m + n) * (p * r) := by
      calc p ^ (m + n) * (a' * b')
          = (p ^ m * a') * (p ^ n * b') := by rw [pow_add]; ring
        _ = a * b := by rw [← ha', ← hb']
        _ = p ^ (m + n + 1) * r := hr
        _ = p ^ (m + n) * (p * r) := by rw [pow_succ]; ring
    have hd : p ∣ a' * b' := ⟨r, mul_left_cancel₀ (pow_ne_zero _ hp_ne) heq⟩
    exact (hp.dvd_or_dvd hd).elim hnda hndb

private theorem natVal_eq_zero_of_not_dvd {p : R4 K} (hp_deg : 0 < p.totalDegree)
    {a : R4 K} (ha : a ≠ 0) (hnd : ¬ p ∣ a) :
    natVal p hp_deg a = 0 :=
  natVal_eq_of_dvd_of_not_dvd hp_deg ha (by simp) (by simpa using hnd)

private theorem natVal_self {p : R4 K} (hp_deg : 0 < p.totalDegree) :
    natVal p hp_deg p = 1 := by
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp_deg
  refine natVal_eq_of_dvd_of_not_dvd hp_deg hp0 (by simp) ?_
  refine not_dvd_of_totalDegree_lt hp0 ?_
  rw [totalDegree_pow_eq hp0]; omega

private theorem natVal_add_ge_min {p : R4 K} (hp_deg : 0 < p.totalDegree)
    {a b : R4 K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (natVal p hp_deg a) (natVal p hp_deg b) ≤ natVal p hp_deg (a + b) := by
  have hd : p ^ min (natVal p hp_deg a) (natVal p hp_deg b) ∣ a + b :=
    dvd_add ((pow_dvd_pow p (min_le_left _ _)).trans (pow_natVal_dvd hp_deg ha))
      ((pow_dvd_pow p (min_le_right _ _)).trans (pow_natVal_dvd hp_deg hb))
  by_contra hlt
  have hgt : natVal p hp_deg (a + b) + 1 ≤ min (natVal p hp_deg a) (natVal p hp_deg b) := by omega
  exact not_pow_succ_natVal_dvd hp_deg hab ((pow_dvd_pow p hgt).trans hd)

/-- Integer `p`-adic valuation on `FF4 K` (returns `0` on `0`). -/
private def intVal (p : R4 K) (hp_deg : 0 < p.totalDegree) (f : FF4 K) : ℤ :=
  if f = 0 then 0
  else
    let h := IsFractionRing.div_surjective (A := R4 K) f
    let a : R4 K := Classical.choose h
    let b : R4 K := Classical.choose (Classical.choose_spec h)
    (natVal p hp_deg a : ℤ) - (natVal p hp_deg b : ℤ)

private theorem intVal_div_toFF4 {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {a b : R4 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    intVal p hp_deg (toFF4 a / toFF4 b) = (natVal p hp_deg a : ℤ) - (natVal p hp_deg b : ℤ) := by
  have hf : toFF4 a / toFF4 b ≠ 0 :=
    div_ne_zero ((toFF4_ne_zero_iff _).mpr ha) ((toFF4_ne_zero_iff _).mpr hb)
  rw [intVal, ite_eq_right hf]
  dsimp only
  set c : R4 K := Classical.choose (IsFractionRing.div_surjective (A := R4 K) (toFF4 a / toFF4 b))
  set d : R4 K := Classical.choose
    (Classical.choose_spec (IsFractionRing.div_surjective (A := R4 K) (toFF4 a / toFF4 b)))
  have hspec := Classical.choose_spec
    (Classical.choose_spec (IsFractionRing.div_surjective (A := R4 K) (toFF4 a / toFF4 b)))
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hspec.1
  have hcd : toFF4 c / toFF4 d = toFF4 a / toFF4 b := hspec.2
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, map_zero, zero_div] at hcd; exact hf hcd.symm
  have hmul_ff : toFF4 (c * b) = toFF4 (a * d) := by
    simp only [map_mul]
    exact (div_eq_div_iff ((toFF4_ne_zero_iff _).mpr hd_ne) ((toFF4_ne_zero_iff _).mpr hb)).mp hcd
  have hmul : c * b = a * d := toFF4_injective hmul_ff
  have hv := congrArg (natVal p hp_deg) hmul
  rw [natVal_mul hp hp_deg hc_ne hb, natVal_mul hp hp_deg ha hd_ne] at hv
  change (natVal p hp_deg c : ℤ) - (natVal p hp_deg d : ℤ) =
    (natVal p hp_deg a : ℤ) - (natVal p hp_deg b : ℤ)
  omega

private theorem intVal_toFF4 {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {a : R4 K} (ha : a ≠ 0) :
    intVal p hp_deg (toFF4 a) = (natVal p hp_deg a : ℤ) := by
  have h1 : toFF4 a = toFF4 a / toFF4 (1 : R4 K) := by simp
  rw [h1, intVal_div_toFF4 hp hp_deg ha one_ne_zero,
    natVal_eq_zero_of_not_dvd hp_deg one_ne_zero (fun hd ↦ hp.not_isUnit (isUnit_of_dvd_one hd))]
  simp

private theorem intVal_constFF4 {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {c : K} (hc : c ≠ 0) :
    intVal p hp_deg (constFF4 c) = 0 := by
  change intVal p hp_deg (toFF4 (C c)) = 0
  rw [intVal_toFF4 hp hp_deg (by simp [hc]),
    natVal_eq_zero_of_not_dvd hp_deg (by simp [hc])
      (not_dvd_of_totalDegree_lt (by simp [hc]) (by simp [hp_deg]))]
  rfl

private theorem intVal_neg {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f : FF4 K} (hf : f ≠ 0) :
    intVal p hp_deg (-f) = intVal p hp_deg f := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R4 K) f
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hfeq : f = toFF4 a / toFF4 b := hab.symm
  have ha : a ≠ 0 := fun h0 ↦ hf (by rw [hfeq, h0, map_zero, zero_div])
  rw [hfeq, ← neg_div, ← map_neg, intVal_div_toFF4 hp hp_deg (neg_ne_zero.mpr ha) hb,
    intVal_div_toFF4 hp hp_deg ha hb]
  have hneg : natVal p hp_deg (-a) = natVal p hp_deg a := by
    refine natVal_eq_of_dvd_of_not_dvd hp_deg (neg_ne_zero.mpr ha)
      (dvd_neg.mpr (pow_natVal_dvd hp_deg ha))
      (fun hd ↦ not_pow_succ_natVal_dvd hp_deg ha (dvd_neg.mp hd))
  rw [hneg]

private theorem intVal_mul {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f g : FF4 K} (hf : f ≠ 0) (hg : g ≠ 0) :
    intVal p hp_deg (f * g) = intVal p hp_deg f + intVal p hp_deg g := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R4 K) f
  obtain ⟨c, d, hd_mem, hcd⟩ := IsFractionRing.div_surjective (A := R4 K) g
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have hfeq : f = toFF4 a / toFF4 b := hab.symm
  have hgeq : g = toFF4 c / toFF4 d := hcd.symm
  have ha : a ≠ 0 := fun h0 ↦ hf (by rw [hfeq, h0, map_zero, zero_div])
  have hc : c ≠ 0 := fun h0 ↦ hg (by rw [hgeq, h0, map_zero, zero_div])
  rw [hfeq, hgeq, div_mul_div_comm, ← map_mul, ← map_mul,
    intVal_div_toFF4 hp hp_deg (mul_ne_zero ha hc) (mul_ne_zero hb hd),
    intVal_div_toFF4 hp hp_deg ha hb, intVal_div_toFF4 hp hp_deg hc hd,
    natVal_mul hp hp_deg ha hc, natVal_mul hp hp_deg hb hd]
  omega

private theorem intVal_div {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f g : FF4 K} (hf : f ≠ 0) (hg : g ≠ 0) :
    intVal p hp_deg (f / g) = intVal p hp_deg f - intVal p hp_deg g := by
  have h := intVal_mul hp hp_deg (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ f hg] at h
  omega

private theorem intVal_add_ge_min {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f g : FF4 K} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (intVal p hp_deg f) (intVal p hp_deg g) ≤ intVal p hp_deg (f + g) := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R4 K) f
  obtain ⟨c, d, hd_mem, hcd⟩ := IsFractionRing.div_surjective (A := R4 K) g
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have hfeq : f = toFF4 a / toFF4 b := hab.symm
  have hgeq : g = toFF4 c / toFF4 d := hcd.symm
  have ha : a ≠ 0 := fun h0 ↦ hf (by rw [hfeq, h0, map_zero, zero_div])
  have hc : c ≠ 0 := fun h0 ↦ hg (by rw [hgeq, h0, map_zero, zero_div])
  have hbF : toFF4 b ≠ 0 := (toFF4_ne_zero_iff _).mpr hb
  have hdF : toFF4 d ≠ 0 := (toFF4_ne_zero_iff _).mpr hd
  have hsum : toFF4 a / toFF4 b + toFF4 c / toFF4 d =
      toFF4 (a * d + c * b) / toFF4 (b * d) := by
    simp only [map_add, map_mul]
    field_simp [hbF, hdF]
  have hnum_ne : a * d + c * b ≠ 0 := by
    intro h0; apply hfg; rw [hfeq, hgeq, hsum, h0, map_zero, zero_div]
  rw [hfeq, hgeq, hsum, intVal_div_toFF4 hp hp_deg hnum_ne (mul_ne_zero hb hd),
    intVal_div_toFF4 hp hp_deg ha hb, intVal_div_toFF4 hp hp_deg hc hd,
    natVal_mul hp hp_deg hb hd]
  have hm := natVal_add_ge_min hp_deg (mul_ne_zero ha hd) (mul_ne_zero hc hb) hnum_ne
  rw [natVal_mul hp hp_deg ha hd, natVal_mul hp hp_deg hc hb] at hm
  omega

private theorem intVal_add_eq_of_lt {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f g : FF4 K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hlt : intVal p hp_deg f < intVal p hp_deg g) :
    f + g ≠ 0 ∧ intVal p hp_deg (f + g) = intVal p hp_deg f := by
  have hfg : f + g ≠ 0 := by
    intro h0
    have hfe : f = -g := eq_neg_of_add_eq_zero_left h0
    rw [hfe, intVal_neg hp hp_deg hg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hfg, le_antisymm ?_ ?_⟩
  · by_contra hgt
    have h1 : intVal p hp_deg f < intVal p hp_deg (f + g) := by omega
    have h2 := intVal_add_ge_min hp hp_deg hfg (neg_ne_zero.mpr hg) (by simpa using hf)
    rw [add_neg_cancel_right, intVal_neg hp hp_deg hg] at h2
    omega
  · have h := intVal_add_ge_min hp hp_deg hf hg hfg
    omega

/-- The valuation ring `O_p ⊂ FF4 K`: fractions with denominator not divisible by `p`. -/
private def InO (p : R4 K) (f : FF4 K) : Prop :=
  ∃ a b : R4 K, b ≠ 0 ∧ ¬ p ∣ b ∧ f = toFF4 a / toFF4 b

/-- The maximal ideal `m_p ⊂ O_p`: fractions with numerator divisible by `p` and denominator not. -/
private def InM (p : R4 K) (f : FF4 K) : Prop :=
  ∃ a b : R4 K, b ≠ 0 ∧ ¬ p ∣ b ∧ p ∣ a ∧ f = toFF4 a / toFF4 b

private theorem inO_toFF4 (p a : R4 K) (hp : Prime p) : InO p (toFF4 a) :=
  ⟨a, 1, one_ne_zero, fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩

private theorem inO_constFF4 (p : R4 K) (hp : Prime p) (c : K) : InO p (constFF4 c) :=
  inO_toFF4 p (C c) hp

private theorem inO_zero (p : R4 K) (hp : Prime p) : InO p 0 := by
  simpa using inO_toFF4 p 0 hp

private theorem inM_zero (p : R4 K) (hp : Prime p) : InM p 0 :=
  ⟨0, 1, one_ne_zero, fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h), dvd_zero p, by simp⟩

private theorem inM_imp_inO {p : R4 K} {f : FF4 K} (h : InM p f) : InO p f :=
  let ⟨a, b, hb, hnd, _, heq⟩ := h; ⟨a, b, hb, hnd, heq⟩

private theorem inO_add {p : R4 K} (hp : Prime p) {f g : FF4 K}
    (hf : InO p f) (hg : InO p g) : InO p (f + g) := by
  rcases hf with ⟨a, b, hb, hnb, rfl⟩
  rcases hg with ⟨c, d, hd, hnd, rfl⟩
  refine ⟨a * d + c * b, b * d, mul_ne_zero hb hd,
    fun h ↦ (hp.dvd_or_dvd h).elim hnb hnd, ?_⟩
  simp only [map_add, map_mul]
  field_simp [(toFF4_ne_zero_iff _).mpr hb, (toFF4_ne_zero_iff _).mpr hd]

private theorem inO_neg {p : R4 K} {f : FF4 K} (hf : InO p f) : InO p (-f) := by
  rcases hf with ⟨a, b, hb, hnb, rfl⟩
  exact ⟨-a, b, hb, hnb, by rw [map_neg, neg_div]⟩

private theorem inO_sub {p : R4 K} (hp : Prime p) {f g : FF4 K}
    (hf : InO p f) (hg : InO p g) : InO p (f - g) := by
  rw [sub_eq_add_neg]; exact inO_add hp hf (inO_neg hg)

private theorem inO_mul {p : R4 K} (hp : Prime p) {f g : FF4 K}
    (hf : InO p f) (hg : InO p g) : InO p (f * g) := by
  rcases hf with ⟨a, b, hb, hnb, rfl⟩
  rcases hg with ⟨c, d, hd, hnd, rfl⟩
  exact ⟨a * c, b * d, mul_ne_zero hb hd, fun h ↦ (hp.dvd_or_dvd h).elim hnb hnd, by
    rw [map_mul, map_mul, div_mul_div_comm]⟩

private theorem inM_add {p : R4 K} (hp : Prime p) {f g : FF4 K}
    (hf : InM p f) (hg : InM p g) : InM p (f + g) := by
  rcases hf with ⟨a, b, hb, hnb, hpa, rfl⟩
  rcases hg with ⟨c, d, hd, hnd, hpc, rfl⟩
  refine ⟨a * d + c * b, b * d, mul_ne_zero hb hd,
    fun h ↦ (hp.dvd_or_dvd h).elim hnb hnd,
    dvd_add (dvd_mul_of_dvd_left hpa d) (dvd_mul_of_dvd_left hpc b), ?_⟩
  simp only [map_add, map_mul]
  field_simp [(toFF4_ne_zero_iff _).mpr hb, (toFF4_ne_zero_iff _).mpr hd]

private theorem inM_neg {p : R4 K} {f : FF4 K} (hf : InM p f) : InM p (-f) := by
  rcases hf with ⟨a, b, hb, hnb, hpa, rfl⟩
  exact ⟨-a, b, hb, hnb, dvd_neg.mpr hpa, by rw [map_neg, neg_div]⟩

private theorem inM_sub {p : R4 K} (hp : Prime p) {f g : FF4 K}
    (hf : InM p f) (hg : InM p g) : InM p (f - g) := by
  rw [sub_eq_add_neg]; exact inM_add hp hf (inM_neg hg)

private theorem inM_mul_left {p : R4 K} (hp : Prime p) {f g : FF4 K}
    (hf : InO p f) (hg : InM p g) : InM p (f * g) := by
  rcases hf with ⟨a, b, hb, hnb, rfl⟩
  rcases hg with ⟨c, d, hd, hnd, hpc, rfl⟩
  exact ⟨a * c, b * d, mul_ne_zero hb hd, fun h ↦ (hp.dvd_or_dvd h).elim hnb hnd,
    dvd_mul_of_dvd_right hpc a, by rw [map_mul, map_mul, div_mul_div_comm]⟩

private theorem inO_eval₂ {σ : Type*} {p : R4 K} (hp : Prime p)
    {x : σ → FF4 K} (hx : ∀ i, InO p (x i)) (q : MvPolynomial σ K) :
    InO p (eval₂ constFF4 x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using inO_constFF4 p hp a
  | add q₁ q₂ h₁ h₂ => rw [eval₂_add]; exact inO_add hp h₁ h₂
  | mul_X q i ih => rw [eval₂_mul, eval₂_X]; exact inO_mul hp ih (hx i)

private theorem inM_eval₂_sub {σ : Type*} {p : R4 K} (hp : Prime p)
    {x y : σ → FF4 K} (hx : ∀ i, InO p (x i)) (hy : ∀ i, InO p (y i))
    (hxy : ∀ i, InM p (x i - y i)) (q : MvPolynomial σ K) :
    InM p (eval₂ constFF4 x q - eval₂ constFF4 y q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using inM_zero p hp
  | add q₁ q₂ h₁ h₂ =>
    rw [eval₂_add, eval₂_add, show eval₂ constFF4 x q₁ + eval₂ constFF4 x q₂ -
      (eval₂ constFF4 y q₁ + eval₂ constFF4 y q₂) =
      (eval₂ constFF4 x q₁ - eval₂ constFF4 y q₁) +
        (eval₂ constFF4 x q₂ - eval₂ constFF4 y q₂) by ring]
    exact inM_add hp h₁ h₂
  | mul_X q i ih =>
    rw [eval₂_mul, eval₂_X, eval₂_mul, eval₂_X,
      show eval₂ constFF4 x q * x i - eval₂ constFF4 y q * y i =
        (eval₂ constFF4 x q - eval₂ constFF4 y q) * x i +
          eval₂ constFF4 y q * (x i - y i) by ring]
    exact inM_add hp (by rw [mul_comm]; exact inM_mul_left hp (hx i) ih)
      (inM_mul_left hp (inO_eval₂ hp hy q) (hxy i))

private theorem inO_of_intVal_nonneg {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f : FF4 K} (hf : f ≠ 0) (hv : 0 ≤ intVal p hp_deg f) : InO p f := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R4 K) f
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hfeq : f = toFF4 a / toFF4 b := hab.symm
  have ha : a ≠ 0 := fun h0 ↦ hf (by rw [hfeq, h0, map_zero, zero_div])
  set m := natVal p hp_deg a
  set n := natVal p hp_deg b
  rw [hfeq, intVal_div_toFF4 hp hp_deg ha hb] at hv
  obtain ⟨a', ha', _⟩ := exists_pow_natVal_mul hp_deg ha
  obtain ⟨b', hb', hndb⟩ := exists_pow_natVal_mul hp_deg hb
  have hb'_ne : b' ≠ 0 := fun h0 ↦ hb (by rw [hb', h0, mul_zero])
  have hle : n ≤ m := by omega
  refine ⟨p ^ (m - n) * a', b', hb'_ne, hndb, ?_⟩
  have hpow : p ^ m = p ^ n * p ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hpF : toFF4 (p ^ n) ≠ 0 := (toFF4_ne_zero_iff _).mpr (pow_ne_zero _ hp.ne_zero)
  have ha_eq : toFF4 a = toFF4 (p ^ n) * (toFF4 (p ^ (m - n)) * toFF4 a') := by
    rw [← map_mul, ← map_mul, ← mul_assoc, ← hpow]; exact congrArg toFF4 ha'
  have hb_eq : toFF4 b = toFF4 (p ^ n) * toFF4 b' := by
    rw [← map_mul]; exact congrArg toFF4 hb'
  rw [hfeq, ha_eq, hb_eq, map_mul]
  field_simp [hpF, (toFF4_ne_zero_iff _).mpr hb'_ne]

private theorem inM_of_intVal_pos {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f : FF4 K} (hf : f ≠ 0) (hv : 1 ≤ intVal p hp_deg f) : InM p f := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R4 K) f
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hfeq : f = toFF4 a / toFF4 b := hab.symm
  have ha : a ≠ 0 := fun h0 ↦ hf (by rw [hfeq, h0, map_zero, zero_div])
  set m := natVal p hp_deg a
  set n := natVal p hp_deg b
  rw [hfeq, intVal_div_toFF4 hp hp_deg ha hb] at hv
  obtain ⟨a', ha', _⟩ := exists_pow_natVal_mul hp_deg ha
  obtain ⟨b', hb', hndb⟩ := exists_pow_natVal_mul hp_deg hb
  have hb'_ne : b' ≠ 0 := fun h0 ↦ hb (by rw [hb', h0, mul_zero])
  have hpos : 0 < m - n := by omega
  refine ⟨p ^ (m - n) * a', b', hb'_ne, hndb,
    dvd_mul_of_dvd_left (dvd_pow_self p (Nat.ne_of_gt hpos)) a', ?_⟩
  have hpow : p ^ m = p ^ n * p ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hpF : toFF4 (p ^ n) ≠ 0 := (toFF4_ne_zero_iff _).mpr (pow_ne_zero _ hp.ne_zero)
  have ha_eq : toFF4 a = toFF4 (p ^ n) * (toFF4 (p ^ (m - n)) * toFF4 a') := by
    rw [← map_mul, ← map_mul, ← mul_assoc, ← hpow]; exact congrArg toFF4 ha'
  have hb_eq : toFF4 b = toFF4 (p ^ n) * toFF4 b' := by
    rw [← map_mul]; exact congrArg toFF4 hb'
  rw [hfeq, ha_eq, hb_eq, map_mul]
  field_simp [hpF, (toFF4_ne_zero_iff _).mpr hb'_ne]

private theorem intVal_nonneg_of_inO {p : R4 K} (hp : Prime p) (hp_deg : 0 < p.totalDegree)
    {f : FF4 K} (hf : f ≠ 0) (hO : InO p f) : 0 ≤ intVal p hp_deg f := by
  rcases hO with ⟨a, b, hb, hnb, rfl⟩
  have ha : a ≠ 0 := fun h0 ↦ hf (by simp [h0])
  rw [intVal_div_toFF4 hp hp_deg ha hb, natVal_eq_zero_of_not_dvd hp_deg hb hnb]
  omega

private theorem dvd_of_inM_toFF4 {p r : R4 K} (hp : Prime p) (hM : InM p (toFF4 r)) :
    p ∣ r := by
  rcases hM with ⟨a, b, hb, hnb, hpa, heq⟩
  have hmul : r * b = a := by
    apply toFF4_injective
    rw [map_mul]
    exact (eq_div_iff ((toFF4_ne_zero_iff _).mpr hb)).mp heq
  have hd : p ∣ r * b := by rw [hmul]; exact hpa
  exact (hp.dvd_or_dvd hd).resolve_right hnb

private theorem intVal_eq_zero_of_inM_sub_toFF4 {p r : R4 K} (hp : Prime p)
    (hp_deg : 0 < p.totalDegree) {f : FF4 K}
    (hsub : InM p (f - toFF4 r)) (hnd : ¬ p ∣ r) :
    f ≠ 0 ∧ intVal p hp_deg f = 0 := by
  have hO : InO p f := by
    have := inO_add hp (inM_imp_inO hsub) (inO_toFF4 p r hp)
    simpa using this
  have hnotM : ¬ InM p f := by
    intro hM
    have hMr : InM p (toFF4 r) := by
      have := inM_sub hp hM hsub
      simpa using this
    exact hnd (dvd_of_inM_toFF4 hp hMr)
  have hf : f ≠ 0 := fun h0 ↦ hnotM (h0 ▸ inM_zero p hp)
  refine ⟨hf, le_antisymm ?_ (intVal_nonneg_of_inO hp hp_deg hf hO)⟩
  by_contra hpos
  exact hnotM (inM_of_intVal_pos hp hp_deg hf (by omega))

end PrimeValuation

/-! ## 4. Lemma 6 and Proposition 7: forced resonance `centreE P = C γ₃ * centreD P` -/

section ForcedResonance

variable {K : Type*} [Field K]

private theorem totalDegree_eval₂_le_one {σ τ : Type*} [Fintype σ]
    {g : σ → MvPolynomial τ K} (hg : ∀ i, (g i).totalDegree ≤ 1)
    {q : MvPolynomial σ K} (hq : q.totalDegree ≤ 1) :
    (eval₂ C g q).totalDegree ≤ 1 := by
  rw [eq_affine_of_totalDegree_le_one hq, eval₂_add, eval₂_C, eval₂_sum]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  rw [eval₂_mul, eval₂_C, eval₂_X]
  exact (totalDegree_C_mul_le _ _).trans (hg i)

private def lift3 (g : MvPolynomial (Fin 3) K) : FF4 K :=
  toFF4 (rename Fin.succ g)

private theorem lift3_X (i : Fin 3) : lift3 (X i : MvPolynomial (Fin 3) K) = toFF4 (X i.succ) := by
  simp [lift3]

private theorem lift3_eval (g : MvPolynomial (Fin 3) K) (v : Fin 3 → MvPolynomial (Fin 3) K) :
    eval₂ constFF4 (fun i ↦ lift3 (v i)) g = lift3 (eval₂ C v g) := by
  symm
  change (toFF4.comp (rename Fin.succ).toRingHom) (eval₂ C v g) = _
  rw [hom_eval₂ g C (toFF4.comp (rename Fin.succ).toRingHom) v]
  congr 1
  ext a; simp [constFF4]

private def ubarPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  X 0 + eval₂ C ![X 1, X 2, - layerBeta P] (layerGamma P)

private def Tpoly (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
  eval₂Hom C ![X 1, X 2, - layerBeta P]

private def Tvec (P : MvPolynomial (Vertex 4) K) (n : ℕ) (i : Fin 3) :
    MvPolynomial (Fin 3) K :=
  ((Tpoly P)^[n]) (X i)

private def DminusPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 5) K :=
  X 3 + eval₂ C ![X 0, X 1, X 2] (layerBeta P)

private def orbitX {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (n : ℕ) : FF4 K :=
  ((layerShift hΔ)^[n]) (toFF4 (X 0))

private def orbitTuple5 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (n : ℕ) :
    Fin 5 → FF4 K :=
  fun i ↦ orbitX hΔ (n + i.val)

private def orbitU {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (n : ℕ) : FF4 K :=
  eval₂ constFF4 (orbitTuple5 hΔ n) (layerGrad P top4V)

private def orbitD {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (n : ℕ) : FF4 K :=
  eval₂ constFF4 (orbitTuple5 hΔ n) (layerGrad P bot4V)

private def orbitDelta {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (n : ℕ) : FF4 K :=
  ((layerShift hΔ)^[n]) (toFF4 (centreDelta1 P))

private def orbitLk {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (cd : CharData P) (k : Fin 5) (n : ℕ) : FF4 K :=
  eval₂ constFF4 (orbitTuple5 hΔ n) (cd.l k)

private theorem layerShift_iter_hom {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) : ∃ f : FF4 K →+* FF4 K, (f : FF4 K → FF4 K) = (layerShift hΔ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id _, rfl⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨(layerShift hΔ).toRingHom.comp f, ?_⟩
    funext x; simp [Function.iterate_succ_apply', hf]

private theorem layerShift_iter_const {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) (a : K) : ((layerShift hΔ)^[n]) (constFF4 a) = constFF4 a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, layerShift_const]

private theorem layerShift_iter_mul {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) (x y : FF4 K) :
    ((layerShift hΔ)^[n]) (x * y) = ((layerShift hΔ)^[n]) x * ((layerShift hΔ)^[n]) y := by
  obtain ⟨f, hf⟩ := layerShift_iter_hom hΔ n; rw [← hf, map_mul]

private theorem layerShift_iter_neg {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) (x : FF4 K) : ((layerShift hΔ)^[n]) (-x) = - ((layerShift hΔ)^[n]) x := by
  obtain ⟨f, hf⟩ := layerShift_iter_hom hΔ n; rw [← hf, map_neg]

private theorem layerShift_iter_div {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) (x y : FF4 K) :
    ((layerShift hΔ)^[n]) (x / y) = ((layerShift hΔ)^[n]) x / ((layerShift hΔ)^[n]) y := by
  obtain ⟨f, hf⟩ := layerShift_iter_hom hΔ n; rw [← hf, map_div₀]

private theorem layerShift_iter_ne {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) {x : FF4 K} (hx : x ≠ 0) : ((layerShift hΔ)^[n]) x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun h0 ↦ ih ((layerShift hΔ).injective (by rw [h0, map_zero]))

private theorem orbitX_0 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    orbitX hΔ 0 = toFF4 (X 0) := rfl

private theorem orbitX_1 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    orbitX hΔ 1 = toFF4 (X 1) := by
  simp [orbitX, layerShift_toFF4, shiftPolyHom]

private theorem orbitX_2 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    orbitX hΔ 2 = toFF4 (X 2) := by
  change layerShift hΔ (orbitX hΔ 1) = toFF4 (X 2)
  rw [orbitX_1]; simp [layerShift_toFF4, shiftPolyHom]

private theorem orbitX_3 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    orbitX hΔ 3 = toFF4 (X 3) := by
  change layerShift hΔ (orbitX hΔ 2) = toFF4 (X 3)
  rw [orbitX_2]; simp [layerShift_toFF4, shiftPolyHom]

private theorem orbitX_4 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    orbitX hΔ 4 = centrePhi P := by
  change layerShift hΔ (orbitX hΔ 3) = centrePhi P
  rw [orbitX_3]; simp [layerShift_toFF4, shiftPolyHom]

private theorem orbitTuple5_0 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    orbitTuple5 hΔ 0 = upperTuple P := by
  funext i; fin_cases i
  · exact orbitX_0 hΔ
  · exact orbitX_1 hΔ
  · exact orbitX_2 hΔ
  · exact orbitX_3 hΔ
  · exact orbitX_4 hΔ

private theorem orbitTuple5_iter {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) (i : Fin 5) :
    orbitTuple5 hΔ n i = ((layerShift hΔ)^[n]) (upperTuple P i) := by
  rw [← orbitTuple5_0 hΔ]
  simp only [orbitTuple5, orbitX, zero_add, ← Function.iterate_add_apply]

private theorem eval_orbitTuple5 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (n : ℕ) (G : MvPolynomial (Fin 5) K) :
    eval₂ constFF4 (orbitTuple5 hΔ n) G =
      ((layerShift hΔ)^[n]) (eval₂ constFF4 (upperTuple P) G) := by
  obtain ⟨f, hf⟩ := layerShift_iter_hom hΔ n
  have h := hom_eval₂ G constFF4 f (upperTuple P)
  rw [← hf, h]
  congr 1
  · ext a; rw [RingHom.comp_apply, hf, layerShift_iter_const]
  · funext i; change orbitTuple5 hΔ n i = f (upperTuple P i); rw [hf, orbitTuple5_iter]

private theorem orbitU_0 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) :
    orbitU hΔ 0 = toFF4 (centreE P) := by
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  rw [orbitU, orbitTuple5_0, eval_upperTuple_eq_numN'_div hΔ (totalDegree_layerGrad_le hQ top4V),
    numN'_top4V hQ, map_pow, sq, mul_div_cancel_right₀ _ hE_ne]

private theorem orbitD_0 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) :
    orbitD hΔ 0 = - toFF4 (centreDelta1 P) / toFF4 (centreE P) := by
  rw [orbitD, orbitTuple5_0, eval_upperTuple_eq_numN'_div hΔ (totalDegree_layerGrad_le hQ bot4V),
    numN'_bot4V hQ, map_neg]

private theorem orbitU_ne_zero {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) (n : ℕ) : orbitU hΔ n ≠ 0 := by
  rw [orbitU, eval_orbitTuple5, ← orbitTuple5_0 hΔ]
  exact layerShift_iter_ne hΔ n (by
    rw [← orbitU, orbitU_0 hQ hΔ]; exact (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ))

private theorem orbitD_ne_zero {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) (n : ℕ) : orbitD hΔ n ≠ 0 := by
  rw [orbitD, eval_orbitTuple5, ← orbitTuple5_0 hΔ]
  refine layerShift_iter_ne hΔ n ?_
  rw [← orbitD, orbitD_0 hQ hΔ]
  exact div_ne_zero (neg_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr (centreDelta1_ne_zero hΔ)))
    ((toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ))

private theorem orbitDelta_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (n : ℕ) : orbitDelta hΔ n ≠ 0 :=
  layerShift_iter_ne hΔ n ((toFF4_ne_zero_iff _).mpr (centreDelta1_ne_zero hΔ))

private theorem orbitLk_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (cd : CharData P) (k : Fin 5) (n : ℕ) :
    orbitLk hΔ cd k n ≠ 0 := by
  rw [orbitLk, eval_orbitTuple5]
  refine layerShift_iter_ne hΔ n ?_
  rw [eval_upperTuple_eq_numN'_div hΔ (cd.hl_deg k)]
  have h0 : numN' P (cd.l k) ≠ 0 :=
    mt (numN_eq_zero_iff_numN'_eq_zero hΔ (cd.hl_deg k)).mpr (by rw [cd.hNl k]; exact cd.hL_ne k)
  exact div_ne_zero ((toFF4_ne_zero_iff _).mpr h0) ((toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ))

private theorem orbit_eq_61 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) (n : ℕ) :
    orbitU hΔ n * orbitD hΔ n = - orbitDelta hΔ n := by
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have h0 : orbitU hΔ 0 * orbitD hΔ 0 = - orbitDelta hΔ 0 := by
    rw [orbitU_0 hQ hΔ, orbitD_0 hQ hΔ, mul_div_cancel₀ _ hE_ne]; rfl
  rw [orbitU, orbitD, eval_orbitTuple5, eval_orbitTuple5, ← layerShift_iter_mul, ← orbitTuple5_0 hΔ]
  change ((layerShift hΔ)^[n]) (orbitU hΔ 0 * orbitD hΔ 0) =
    - ((layerShift hΔ)^[n]) (toFF4 (centreDelta1 P))
  rw [h0, layerShift_iter_neg]; rfl

private theorem orbit_eq_62 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) (cd : CharData P) (n : ℕ) :
    orbitLk hΔ cd 1 n * orbitD hΔ n = orbitDelta hΔ (n + 1) := by
  have hD_ne : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hσD : layerShift hΔ (toFF4 (centreD P)) = orbitD hΔ 0 := by
    rw [orbitD_0 hQ hΔ, layerShift_toFF4, shiftPolyHom_centreD hΔ]
  have hlow : eval₂ constFF4 (lowerTuple P) (cd.l 1) * toFF4 (centreD P) =
      toFF4 (centreDelta1 P) := by
    rw [eval_lowerTuple_eq_numN_div hΔ (cd.hl_deg 1), cd.hNl 1, cd.hL1,
      div_mul_cancel₀ _ hD_ne]
  have h0 : orbitLk hΔ cd 1 0 * orbitD hΔ 0 = orbitDelta hΔ 1 := by
    have hs := congrArg (layerShift hΔ) hlow
    rw [map_mul, layerShift_eval_lowerTuple hΔ (cd.l 1), hσD] at hs
    simpa [orbitLk, orbitTuple5_0, orbitDelta] using hs
  rw [orbitLk, orbitD, eval_orbitTuple5, eval_orbitTuple5, ← layerShift_iter_mul, ← orbitTuple5_0 hΔ]
  change ((layerShift hΔ)^[n]) (orbitLk hΔ cd 1 0 * orbitD hΔ 0) =
    ((layerShift hΔ)^[n + 1]) (toFF4 (centreDelta1 P))
  rw [h0, orbitDelta, Function.iterate_one, ← Function.iterate_succ_apply]

private theorem orbit_eq_63 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) (cd : CharData P) (k : Fin 4) (n : ℕ) :
    orbitLk hΔ cd k.castSucc (n + 1) =
      - (orbitD hΔ n / orbitU hΔ (n + 1)) * orbitLk hΔ cd k.succ n := by
  have hD_ne : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hσD : layerShift hΔ (toFF4 (centreD P)) = orbitD hΔ 0 := by
    rw [orbitD_0 hQ hΔ, layerShift_toFF4, shiftPolyHom_centreD hΔ]
  have hσE : layerShift hΔ (toFF4 (centreE P)) = orbitU hΔ 1 := by
    rw [← orbitU_0 hQ hΔ, orbitU, orbitU, eval_orbitTuple5 hΔ 1, eval_orbitTuple5 hΔ 0]; rfl
  have hbase : eval₂ constFF4 (upperTuple P) (cd.l k.castSucc) =
      - (toFF4 (centreD P) / toFF4 (centreE P)) *
        eval₂ constFF4 (lowerTuple P) (cd.l k.succ) := by
    rw [eval_upperTuple_eq_numN'_div hΔ (cd.hl_deg k.castSucc), cd.hN'l k, map_neg,
      eval_lowerTuple_eq_numN_div hΔ (cd.hl_deg k.succ), cd.hNl k.succ]
    field_simp [hD_ne, hE_ne]
  have h0 : ((layerShift hΔ)^[1]) (eval₂ constFF4 (upperTuple P) (cd.l k.castSucc)) =
      - (eval₂ constFF4 (upperTuple P) (layerGrad P bot4V) /
        ((layerShift hΔ)^[1]) (eval₂ constFF4 (upperTuple P) (layerGrad P top4V))) *
        eval₂ constFF4 (upperTuple P) (cd.l k.succ) := by
    have hs := congrArg (layerShift hΔ) hbase
    rw [map_mul, map_neg, map_div₀, hσD, hσE, layerShift_eval_lowerTuple hΔ] at hs
    rw [orbitD, orbitTuple5_0 hΔ, orbitU, eval_orbitTuple5 hΔ 1] at hs
    simpa [Function.iterate_one] using hs
  rw [orbitLk, orbitD, orbitU, orbitLk, eval_orbitTuple5 hΔ, eval_orbitTuple5 hΔ,
    eval_orbitTuple5 hΔ, eval_orbitTuple5 hΔ]
  have hn := congrArg ((layerShift hΔ)^[n]) h0
  rw [layerShift_iter_mul, layerShift_iter_neg, layerShift_iter_div,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply] at hn
  simpa [add_comm] using hn

private theorem orbit_eq_64 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) (cd : CharData P) :
    constFF4 (charProd cd.c top4V) * orbitU hΔ 1 * orbitU hΔ 2 * orbitU hΔ 3 * orbitU hΔ 4 *
        orbitD hΔ 4 =
      orbitU hΔ 0 * orbitD hΔ 0 * orbitD hΔ 1 * orbitD hΔ 2 * orbitD hΔ 3 := by
  have h04 : orbitLk hΔ cd 0 4 = orbitD hΔ 4 := by simp [orbitLk, orbitD, cd.hl0]
  have h40 : orbitLk hΔ cd 4 0 = constFF4 (charProd cd.c top4V)⁻¹ * orbitU hΔ 0 := by
    simp [orbitLk, orbitU, cd.hl4, eval₂_mul, eval₂_C]
  have s3 : orbitLk hΔ cd 0 4 = - (orbitD hΔ 3 / orbitU hΔ 4) * orbitLk hΔ cd 1 3 :=
    orbit_eq_63 hQ hΔ cd 0 3
  have s2 : orbitLk hΔ cd 1 3 = - (orbitD hΔ 2 / orbitU hΔ 3) * orbitLk hΔ cd 2 2 :=
    orbit_eq_63 hQ hΔ cd 1 2
  have s1 : orbitLk hΔ cd 2 2 = - (orbitD hΔ 1 / orbitU hΔ 2) * orbitLk hΔ cd 3 1 :=
    orbit_eq_63 hQ hΔ cd 2 1
  have s0 : orbitLk hΔ cd 3 1 = - (orbitD hΔ 0 / orbitU hΔ 1) * orbitLk hΔ cd 4 0 :=
    orbit_eq_63 hQ hΔ cd 3 0
  have hstep : orbitD hΔ 4 = (orbitD hΔ 3 / orbitU hΔ 4) * (orbitD hΔ 2 / orbitU hΔ 3) *
      (orbitD hΔ 1 / orbitU hΔ 2) * (orbitD hΔ 0 / orbitU hΔ 1) *
      (constFF4 (charProd cd.c top4V)⁻¹ * orbitU hΔ 0) := by
    rw [← h04, s3, s2, s1, s0, h40]; ring
  have hinv : constFF4 (charProd cd.c top4V) * constFF4 (charProd cd.c top4V)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (charProd_ne_zero cd.hc top4V), map_one]
  rw [hstep]
  field_simp [orbitU_ne_zero hQ hΔ 1, orbitU_ne_zero hQ hΔ 2,
    orbitU_ne_zero hQ hΔ 3, orbitU_ne_zero hQ hΔ 4]
  simp only [one_div]
  linear_combination (orbitU hΔ 0 * orbitD hΔ 0 * orbitD hΔ 1 * orbitD hΔ 2 * orbitD hΔ 3) * hinv

private theorem orbitU_formula {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hα : layerAlpha P = 1) (hΔ : layerDisc P ≠ 0) (n : ℕ) :
    orbitU hΔ n = orbitX hΔ n +
      eval₂ constFF4 ![orbitX hΔ (n + 1), orbitX hΔ (n + 2), orbitX hΔ (n + 3)] (layerGamma P) := by
  rw [orbitU, layerGrad_top4V hQ, hα, map_one, one_mul, eval₂_add, eval₂_X, eval₂_rename]
  congr 1
  congr 1; funext i; fin_cases i <;> rfl

private theorem orbitD_formula {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hα : layerAlpha P = 1) (hΔ : layerDisc P ≠ 0) (n : ℕ) :
    orbitD hΔ n = orbitX hΔ (n + 4) +
      eval₂ constFF4 ![orbitX hΔ (n + 1), orbitX hΔ (n + 2), orbitX hΔ (n + 3)] (layerBeta P) := by
  rw [orbitD, layerGrad_bot4V hQ, hα, map_one, one_mul, eval₂_add, eval₂_X, eval₂_rename]
  congr 1
  congr 1; funext i; fin_cases i <;> rfl

private theorem Tpoly_deg {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (g : MvPolynomial (Fin 3) K) (hg : g.totalDegree ≤ 1) :
    (Tpoly P g).totalDegree ≤ 1 :=
  totalDegree_eval₂_le_one (fun i ↦ by
    fin_cases i
    · simp
    · simp
    · simp [totalDegree_neg, totalDegree_layerBeta_le hQ]) hg

private theorem Tpoly_iter_deg {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (n : ℕ) (g : MvPolynomial (Fin 3) K) (hg : g.totalDegree ≤ 1) :
    (((Tpoly P)^[n]) g).totalDegree ≤ 1 := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact Tpoly_deg hQ _ ih

private theorem Tpoly_iter_eval (P : MvPolynomial (Vertex 4) K)
    (n : ℕ) (g : MvPolynomial (Fin 3) K) :
    ((Tpoly P)^[n]) g = eval₂ C (Tvec P n) g := by
  induction n with
  | zero => symm; exact eval₂_C_X g
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h := hom_eval₂ g C (Tpoly P) (Tvec P n)
    rw [h]
    congr 1
    · ext a; simp [Tpoly]
    · funext i; simp [Tvec, Function.iterate_succ_apply']

private theorem Tvec_0 (P : MvPolynomial (Vertex 4) K) (n : ℕ) :
    Tvec P (n + 1) 0 = Tvec P n 1 := by
  simp only [Tvec, Function.iterate_succ_apply]; simp [Tpoly]

private theorem Tvec_1 (P : MvPolynomial (Vertex 4) K) (n : ℕ) :
    Tvec P (n + 1) 1 = Tvec P n 2 := by
  simp only [Tvec, Function.iterate_succ_apply]; simp [Tpoly]

private theorem Tvec_2 (P : MvPolynomial (Vertex 4) K) (n : ℕ) :
    Tvec P (n + 1) 2 = - eval₂ C (Tvec P n) (layerBeta P) := by
  simp only [Tvec, Function.iterate_succ_apply]
  have h2 : Tpoly P (X 2) = - layerBeta P := by simp [Tpoly]
  rw [h2, Tpoly_iter_eval P n (- layerBeta P), eval₂_neg]

private theorem ubarPoly_deg {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    (ubarPoly P).totalDegree ≤ 1 := by
  rw [ubarPoly]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_eval₂_le_one ?_ (totalDegree_layerGamma_le hQ)
  intro i; fin_cases i
  · simp
  · simp
  · simp [totalDegree_neg, totalDegree_layerBeta_le hQ]

private theorem centreE_sub_eq_rename_ubar {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1) :
    centreE P - C ((layerGamma P).coeff (Finsupp.single 2 1)) * centreD P =
      rename Fin.castSucc (ubarPoly P) := by
  have hγ_aff := eq_affine_of_totalDegree_le_one (totalDegree_layerGamma_le hQ)
  have hE_exp : centreE P =
      X 0 + C ((layerGamma P).coeff 0) +
      C ((layerGamma P).coeff (Finsupp.single 0 1)) * X 1 +
      C ((layerGamma P).coeff (Finsupp.single 1 1)) * X 2 +
      C ((layerGamma P).coeff (Finsupp.single 2 1)) * X 3 := by
    rw [centreE, hα, map_one, one_mul]
    nth_rw 1 [hγ_aff]
    rw [Fin.sum_univ_three]
    simp only [map_add, map_mul, rename_C, rename_X]
    have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
    have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
    have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
    rw [hs0, hs1, hs2]; ring
  have hubar_exp : ubarPoly P =
      X 0 + C ((layerGamma P).coeff 0) +
      C ((layerGamma P).coeff (Finsupp.single 0 1)) * X 1 +
      C ((layerGamma P).coeff (Finsupp.single 1 1)) * X 2 -
      C ((layerGamma P).coeff (Finsupp.single 2 1)) * layerBeta P := by
    conv_lhs => rw [ubarPoly]; arg 2; rw [hγ_aff]
    rw [Fin.sum_univ_three]
    simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hE_exp, hubar_exp, centreD, hα, map_one, one_mul]
  simp only [map_sub, map_add, map_mul, rename_C, rename_X]
  have hc0 : Fin.castSucc (0 : Fin 3) = 0 := rfl
  have hc1 : Fin.castSucc (1 : Fin 3) = 1 := rfl
  have hc2 : Fin.castSucc (2 : Fin 3) = 2 := rfl
  rw [hc0, hc1, hc2]; ring

/-- Steps (1)–(4) of Proposition 7: assuming `ubarPoly P ≠ 0`, `l 1` is a linear combination
`C a * layerGrad P bot4V + C b * DminusPoly P` with `b ≠ 0` and `β₁ ≠ 0`, and we record the
initial valuations and congruences. -/
private theorem prop7_steps1to4
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 2)
    (hirr : Irreducible (layerDisc P))
    (cd : CharData P) (hubar_ne : ubarPoly P ≠ 0)
    (hp_deg : 0 < (centreDelta1 P).totalDegree) :
    let p := centreDelta1 P
    intVal p hp_deg (orbitU hirr.ne_zero 0) = 0 ∧
    intVal p hp_deg (orbitD hirr.ne_zero 0) = 1 ∧
    intVal p hp_deg (orbitD hirr.ne_zero 1) = 1 ∧
    InO p (orbitX hirr.ne_zero 4) ∧
    InM p (orbitX hirr.ne_zero 4 - lift3 (- layerBeta P)) ∧
    ∃ a b : K, b ≠ 0 ∧ (layerBeta P).coeff (Finsupp.single 0 1) ≠ 0 ∧
      cd.l 1 = C a * layerGrad P bot4V + C b * DminusPoly P := by
  have hΔ : layerDisc P ≠ 0 := hirr.ne_zero
  set p : R4 K := centreDelta1 P
  have hirr1 : Irreducible p := irreducible_rename_succ hirr
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr1
  have hp_deg2 : p.totalDegree = 2 := by
    change (rename Fin.succ (layerDisc P)).totalDegree = 2
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hdeg]
  have hnot_inM_lift3 {g : MvPolynomial (Fin 3) K} (hg0 : g ≠ 0) (hgd : g.totalDegree ≤ 1) :
      ¬ p ∣ rename Fin.succ g :=
    not_dvd_of_totalDegree_lt
      (mt (rename_eq_zero_iff_of_injective g (Fin.succ_injective 3)).mp hg0)
      (by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hp_deg2]; omega)
  -- Step (1)
  have hvu0 : intVal p hp_deg (orbitU hΔ 0) = 0 := by
    rw [orbitU_0 hQ hΔ, intVal_toFF4 hp hp_deg (centreE_ne_zero hΔ)]
    have hnd : ¬ p ∣ centreE P :=
      not_dvd_of_totalDegree_lt (centreE_ne_zero hΔ)
        (by rw [totalDegree_centreE_eq_one hQ hα, hp_deg2]; omega)
    rw [natVal_eq_zero_of_not_dvd hp_deg (centreE_ne_zero hΔ) hnd]; rfl
  have hvΔ0 : intVal p hp_deg (orbitDelta hΔ 0) = 1 := by
    change intVal p hp_deg (toFF4 p) = 1
    rw [intVal_toFF4 hp hp_deg hp.ne_zero, natVal_self hp_deg]; rfl
  have hvD0 : intVal p hp_deg (orbitD hΔ 0) = 1 := by
    have h := congrArg (intVal p hp_deg) (orbit_eq_61 hQ hΔ 0)
    rw [intVal_mul hp hp_deg (orbitU_ne_zero hQ hΔ 0) (orbitD_ne_zero hQ hΔ 0),
      intVal_neg hp hp_deg (orbitDelta_ne_zero hΔ 0), hvu0, hvΔ0] at h
    omega
  have hMD0 : InM p (orbitD hΔ 0) :=
    inM_of_intVal_pos hp hp_deg (orbitD_ne_zero hQ hΔ 0) (by omega)
  have hx4_congr : InM p (orbitX hΔ 4 - lift3 (- layerBeta P)) := by
    have h := orbitD_formula hQ hα hΔ 0
    have hev : eval₂ constFF4 ![orbitX hΔ 1, orbitX hΔ 2, orbitX hΔ 3] (layerBeta P) =
        lift3 (layerBeta P) := by
      have hfun : (![orbitX hΔ 1, orbitX hΔ 2, orbitX hΔ 3] : Fin 3 → FF4 K) =
          fun i ↦ lift3 (X i) := by
        funext i; fin_cases i <;> simp [lift3, orbitX_1, orbitX_2, orbitX_3]
      rw [hfun, lift3_eval, eval₂_C_X]
    rw [hev] at h
    have hsub : orbitX hΔ 4 - lift3 (- layerBeta P) = orbitD hΔ 0 := by
      have hneg : lift3 (- layerBeta P) = - lift3 (layerBeta P) := by
        simp [lift3]
      rw [hneg]
      linear_combination -h
    rw [hsub]; exact hMD0
  have hx4_inO : InO p (orbitX hΔ 4) := by
    have := inO_add hp (inM_imp_inO hx4_congr) (inO_toFF4 p (rename Fin.succ (- layerBeta P)) hp)
    simpa [lift3] using this
  -- Step (2)
  have hvlk10 : intVal p hp_deg (orbitLk hΔ cd 1 0) = 0 := by
    let q : R4 K := eval₂ C ![X 0, X 1, X 2, X 3, - rename Fin.succ (layerBeta P)] (cd.l 1)
    have hq_deg : q.totalDegree ≤ 1 := by
      refine totalDegree_eval₂_le_one ?_ (cd.hl_deg 1)
      intro i; fin_cases i <;> dsimp only
      · simp
      · simp
      · simp
      · simp
      · change (- rename Fin.succ (layerBeta P)).totalDegree ≤ 1
        rw [totalDegree_neg, totalDegree_rename_of_injective (Fin.succ_injective 3)]
        exact totalDegree_layerBeta_le hQ
    have hq_c0 : q.coeff (Finsupp.single 0 1) = (cd.l 1).coeff (Finsupp.single 0 1) := by
      dsimp only [q]
      conv_lhs => rw [eq_affine_of_totalDegree_le_one (cd.hl_deg 1)]
      rw [eval₂_add, eval₂_C, eval₂_sum, Fin.sum_univ_five]
      simp only [eval₂_mul, eval₂_C, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      have h0ne : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hne1 : (Finsupp.single (1 : Fin 4) 1) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) h; simp at this
      have hne2 : (Finsupp.single (2 : Fin 4) 1) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) h; simp at this
      have hne3 : (Finsupp.single (3 : Fin 4) 1) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) h; simp at this
      have hβ0 : (rename Fin.succ (layerBeta P)).coeff (Finsupp.single 0 1) = 0 :=
        coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
      simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X,
        h0ne, hne1, hne2, hne3, hβ0]
    have hq_ne : q ≠ 0 := fun h0 ↦ cd.hm_ne (by rw [← hq_c0, h0]; simp)
    have hnd : ¬ p ∣ q := not_dvd_of_totalDegree_lt hq_ne (by rw [hp_deg2]; omega)
    have hq_ff : toFF4 q = eval₂ constFF4
        ![toFF4 (X 0), toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), lift3 (- layerBeta P)] (cd.l 1) := by
      dsimp only [q, lift3]
      rw [hom_eval₂ (cd.l 1) C toFF4 _]
      congr 1
      funext i; fin_cases i <;> simp
    have hcongr : InM p (orbitLk hΔ cd 1 0 - toFF4 q) := by
      rw [orbitLk, hq_ff]
      refine inM_eval₂_sub hp ?_ ?_ ?_ (cd.l 1)
      · intro i; fin_cases i <;> dsimp only
        · exact inO_toFF4 p (X 0) hp
        · change InO p (orbitX hΔ 1); rw [orbitX_1]; exact inO_toFF4 p (X 1) hp
        · change InO p (orbitX hΔ 2); rw [orbitX_2]; exact inO_toFF4 p (X 2) hp
        · change InO p (orbitX hΔ 3); rw [orbitX_3]; exact inO_toFF4 p (X 3) hp
        · exact hx4_inO
      · intro i; fin_cases i
        · exact inO_toFF4 p (X 0) hp
        · exact inO_toFF4 p (X 1) hp
        · exact inO_toFF4 p (X 2) hp
        · exact inO_toFF4 p (X 3) hp
        · exact inO_toFF4 p _ hp
      · intro i; fin_cases i <;> dsimp only
        · change InM p (orbitX hΔ 0 - toFF4 (X 0)); rw [orbitX_0, sub_self]; exact inM_zero p hp
        · change InM p (orbitX hΔ 1 - toFF4 (X 1)); rw [orbitX_1, sub_self]; exact inM_zero p hp
        · change InM p (orbitX hΔ 2 - toFF4 (X 2)); rw [orbitX_2, sub_self]; exact inM_zero p hp
        · change InM p (orbitX hΔ 3 - toFF4 (X 3)); rw [orbitX_3, sub_self]; exact inM_zero p hp
        · exact hx4_congr
    exact (intVal_eq_zero_of_inM_sub_toFF4 hp hp_deg hcongr hnd).2
  have hvΔ1 : intVal p hp_deg (orbitDelta hΔ 1) = 1 := by
    have h := congrArg (intVal p hp_deg) (orbit_eq_62 hQ hΔ cd 0)
    rw [intVal_mul hp hp_deg (orbitLk_ne_zero hΔ cd 1 0) (orbitD_ne_zero hQ hΔ 0),
      hvlk10, hvD0, Nat.zero_add] at h
    omega
  -- Step (3)
  have hvu1 : intVal p hp_deg (orbitU hΔ 1) = 0 := by
    have hcongr : InM p (orbitU hΔ 1 - lift3 (ubarPoly P)) := by
      rw [orbitU_formula hQ hα hΔ 1]
      have hub : lift3 (ubarPoly P) =
          lift3 (X 0) + eval₂ constFF4 ![lift3 (X 1), lift3 (X 2), lift3 (- layerBeta P)]
            (layerGamma P) := by
        rw [ubarPoly, show lift3 (X 0 + eval₂ C ![X 1, X 2, - layerBeta P] (layerGamma P)) =
          lift3 (X 0) + lift3 (eval₂ C ![X 1, X 2, - layerBeta P] (layerGamma P)) by
          simp [lift3]]
        congr 1
        rw [← lift3_eval (layerGamma P) ![X 1, X 2, - layerBeta P]]
        congr 1; funext i; fin_cases i <;> rfl
      rw [hub, orbitX_1, lift3_X 0]
      change InM p (toFF4 (X 1) + eval₂ constFF4 ![orbitX hΔ 2, orbitX hΔ 3, orbitX hΔ 4] (layerGamma P) -
        (toFF4 (X 1) + eval₂ constFF4 ![lift3 (X 1), lift3 (X 2), lift3 (- layerBeta P)]
          (layerGamma P)))
      rw [show toFF4 (X 1) + eval₂ constFF4 ![orbitX hΔ 2, orbitX hΔ 3, orbitX hΔ 4] (layerGamma P) -
        (toFF4 (X 1) + eval₂ constFF4 ![lift3 (X 1), lift3 (X 2), lift3 (- layerBeta P)]
          (layerGamma P)) =
        eval₂ constFF4 ![orbitX hΔ 2, orbitX hΔ 3, orbitX hΔ 4] (layerGamma P) -
          eval₂ constFF4 ![lift3 (X 1), lift3 (X 2), lift3 (- layerBeta P)] (layerGamma P) by ring]
      refine inM_eval₂_sub hp ?_ ?_ ?_ (layerGamma P)
      · intro i; fin_cases i <;> dsimp only
        · change InO p (orbitX hΔ 2); rw [orbitX_2]; exact inO_toFF4 p (X 2) hp
        · change InO p (orbitX hΔ 3); rw [orbitX_3]; exact inO_toFF4 p (X 3) hp
        · exact hx4_inO
      · intro i; fin_cases i <;> exact inO_toFF4 p _ hp
      · intro i; fin_cases i <;> dsimp only
        · simp [orbitX_2, lift3, inM_zero p hp]
        · simp [orbitX_3, lift3, inM_zero p hp]
        · exact hx4_congr
    exact (intVal_eq_zero_of_inM_sub_toFF4 hp hp_deg hcongr
      (hnot_inM_lift3 hubar_ne (ubarPoly_deg hQ))).2
  have hvD1 : intVal p hp_deg (orbitD hΔ 1) = 1 := by
    have h := congrArg (intVal p hp_deg) (orbit_eq_61 hQ hΔ 1)
    rw [intVal_mul hp hp_deg (orbitU_ne_zero hQ hΔ 1) (orbitD_ne_zero hQ hΔ 1),
      intVal_neg hp hp_deg (orbitDelta_ne_zero hΔ 1), hvu1, hvΔ1] at h
    omega
  have hx5_congr : InM p (orbitX hΔ 5 - lift3 (Tvec P 2 2)) := by
    have hMD1 : InM p (orbitD hΔ 1) :=
      inM_of_intVal_pos hp hp_deg (orbitD_ne_zero hQ hΔ 1) (by omega)
    have h := orbitD_formula hQ hα hΔ 1
    have hT22 : lift3 (Tvec P 2 2) =
        - eval₂ constFF4 ![lift3 (X 1), lift3 (X 2), lift3 (- layerBeta P)] (layerBeta P) := by
      rw [Tvec_2 P 1, show lift3 (- eval₂ C (Tvec P 1) (layerBeta P)) =
        - lift3 (eval₂ C (Tvec P 1) (layerBeta P)) by simp [lift3], ← lift3_eval]
      congr 2; funext i; fin_cases i <;> simp [Tvec, Tpoly]
    have hsub : orbitX hΔ 5 - lift3 (Tvec P 2 2) =
        orbitD hΔ 1 - (eval₂ constFF4 ![orbitX hΔ 2, orbitX hΔ 3, orbitX hΔ 4] (layerBeta P) -
          eval₂ constFF4 ![lift3 (X 1), lift3 (X 2), lift3 (- layerBeta P)] (layerBeta P)) := by
      rw [hT22]; linear_combination -h
    rw [hsub]
    refine inM_sub hp hMD1 (inM_eval₂_sub hp ?_ ?_ ?_ (layerBeta P))
    · intro i; fin_cases i <;> dsimp only
      · change InO p (orbitX hΔ 2); rw [orbitX_2]; exact inO_toFF4 p (X 2) hp
      · change InO p (orbitX hΔ 3); rw [orbitX_3]; exact inO_toFF4 p (X 3) hp
      · exact hx4_inO
    · intro i; fin_cases i <;> exact inO_toFF4 p _ hp
    · intro i; fin_cases i <;> dsimp only
      · simp [orbitX_2, lift3, inM_zero p hp]
      · simp [orbitX_3, lift3, inM_zero p hp]
      · exact hx4_congr
  have hx5_inO : InO p (orbitX hΔ 5) := by
    have := inO_add hp (inM_imp_inO hx5_congr) (inO_toFF4 p (rename Fin.succ (Tvec P 2 2)) hp)
    simpa [lift3] using this
  -- Step (4)
  have hM_lk11 : InM p (orbitLk hΔ cd 1 1) := by
    have h1 : orbitLk hΔ cd 1 1 = - (orbitD hΔ 0 / orbitU hΔ 1) * orbitLk hΔ cd 2 0 :=
      orbit_eq_63 hQ hΔ cd 1 0
    have hO_lk20 : InO p (orbitLk hΔ cd 2 0) := by
      refine inO_eval₂ hp ?_ (cd.l 2)
      intro i; fin_cases i <;> dsimp only
      · exact inO_toFF4 p (X 0) hp
      · change InO p (orbitX hΔ 1); rw [orbitX_1]; exact inO_toFF4 p (X 1) hp
      · change InO p (orbitX hΔ 2); rw [orbitX_2]; exact inO_toFF4 p (X 2) hp
      · change InO p (orbitX hΔ 3); rw [orbitX_3]; exact inO_toFF4 p (X 3) hp
      · exact hx4_inO
    have hv_lk20 : 0 ≤ intVal p hp_deg (orbitLk hΔ cd 2 0) :=
      intVal_nonneg_of_inO hp hp_deg (orbitLk_ne_zero hΔ cd 2 0) hO_lk20
    have hv_lk11 : 1 ≤ intVal p hp_deg (orbitLk hΔ cd 1 1) := by
      have hv := congrArg (intVal p hp_deg) h1
      rw [intVal_mul hp hp_deg (neg_ne_zero.mpr (div_ne_zero (orbitD_ne_zero hQ hΔ 0)
            (orbitU_ne_zero hQ hΔ 1))) (orbitLk_ne_zero hΔ cd 2 0),
        intVal_neg hp hp_deg (div_ne_zero (orbitD_ne_zero hQ hΔ 0) (orbitU_ne_zero hQ hΔ 1)),
        intVal_div hp hp_deg (orbitD_ne_zero hQ hΔ 0) (orbitU_ne_zero hQ hΔ 1), hvD0, hvu1] at hv
      omega
    exact inM_of_intVal_pos hp hp_deg (orbitLk_ne_zero hΔ cd 1 1) hv_lk11
  let r3 : MvPolynomial (Fin 3) K :=
    eval₂ C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2] (cd.l 1)
  have hr3_deg : r3.totalDegree ≤ 1 := by
    refine totalDegree_eval₂_le_one ?_ (cd.hl_deg 1)
    intro i; fin_cases i
    · simp
    · simp
    · simp
    · simp [totalDegree_neg, totalDegree_layerBeta_le hQ]
    · exact Tpoly_iter_deg hQ 2 (X 2) (by simp)
  have hr3_zero : r3 = 0 := by
    have hr3_ff : lift3 r3 =
        eval₂ constFF4 ![lift3 (X 0), lift3 (X 1), lift3 (X 2), lift3 (- layerBeta P),
          lift3 (Tvec P 2 2)] (cd.l 1) := by
      dsimp only [r3, lift3]
      have hhom := hom_eval₂ (cd.l 1) C (toFF4.comp (rename Fin.succ).toRingHom)
        ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2]
      change (toFF4.comp (rename Fin.succ).toRingHom)
        (eval₂ C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2] (cd.l 1)) = _
      rw [hhom]
      congr 1
      · ext a; simp [constFF4]
      · funext i; fin_cases i <;> rfl
    have hsub : InM p (orbitLk hΔ cd 1 1 - lift3 r3) := by
      rw [orbitLk, hr3_ff]
      refine inM_eval₂_sub hp ?_ ?_ ?_ (cd.l 1)
      · intro i; fin_cases i <;> dsimp only
        · change InO p (orbitX hΔ 1); rw [orbitX_1]; exact inO_toFF4 p (X 1) hp
        · change InO p (orbitX hΔ 2); rw [orbitX_2]; exact inO_toFF4 p (X 2) hp
        · change InO p (orbitX hΔ 3); rw [orbitX_3]; exact inO_toFF4 p (X 3) hp
        · exact hx4_inO
        · exact hx5_inO
      · intro i; fin_cases i <;> exact inO_toFF4 p _ hp
      · intro i; fin_cases i <;> dsimp only
        · simp [orbitTuple5, orbitX_1, lift3, inM_zero p hp]
        · simp [orbitTuple5, orbitX_2, lift3, inM_zero p hp]
        · simp [orbitTuple5, orbitX_3, lift3, inM_zero p hp]
        · exact hx4_congr
        · exact hx5_congr
    have hMr3 : InM p (lift3 r3) := by
      have := inM_sub hp hM_lk11 hsub
      simpa using this
    by_contra hr3_ne
    exact hnot_inM_lift3 hr3_ne hr3_deg (dvd_of_inM_toFF4 hp hMr3)
  have hDminus_deg : (DminusPoly P).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp)
      (totalDegree_eval₂_le_one (fun i ↦ by fin_cases i <;> simp) (totalDegree_layerBeta_le hQ)))
  let a : K := (cd.l 1).coeff (Finsupp.single 4 1)
  let G₁ : MvPolynomial (Fin 5) K := cd.l 1 - C a * layerGrad P bot4V
  let b : K := G₁.coeff (Finsupp.single 3 1)
  let G₂ : MvPolynomial (Fin 5) K := G₁ - C b * DminusPoly P
  have hG₁_deg : G₁.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (cd.hl_deg 1)
      ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ bot4V)))
  have hG₂_deg : G₂.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le hG₁_deg ((totalDegree_C_mul_le _ _).trans hDminus_deg))
  have hDbot_c4 : (layerGrad P bot4V).coeff (Finsupp.single 4 1) = 1 := by
    rw [layerGrad_bot4V hQ, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_X, coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)]
    simp
  let lowEmbed : Fin 3 → Fin 5 := fun i ↦ ⟨i.val, by omega⟩
  have hβ_ren_low : eval₂ C (![X 0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 5) K) (layerBeta P) =
      rename lowEmbed (layerBeta P) := by
    rw [rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
  have hDminus_c4 : (DminusPoly P).coeff (Finsupp.single 4 1) = 0 := by
    have h34 : Finsupp.single (3 : Fin 5) 1 ≠ Finsupp.single 4 1 := by
      intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 3) h; simp at this
    rw [DminusPoly, hβ_ren_low, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
      coeff_rename_single_of_notMem_range lowEmbed _ (fun i ↦ by fin_cases i <;> simp [lowEmbed])]
    simp [h34]
  have hDminus_c3 : (DminusPoly P).coeff (Finsupp.single 3 1) = 1 := by
    rw [DminusPoly, hβ_ren_low, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
      coeff_rename_single_of_notMem_range lowEmbed _ (fun i ↦ by fin_cases i <;> simp [lowEmbed])]
    simp
  have hG₁_c4 : G₁.coeff (Finsupp.single 4 1) = 0 := by
    dsimp only [G₁]; rw [coeff_sub, coeff_C_mul, hDbot_c4, mul_one, sub_self]
  have hG₂_c4 : G₂.coeff (Finsupp.single 4 1) = 0 := by
    dsimp only [G₂]; rw [coeff_sub, coeff_C_mul, hG₁_c4, hDminus_c4, mul_zero, sub_self]
  have hG₂_c3 : G₂.coeff (Finsupp.single 3 1) = 0 := by
    dsimp only [G₂]; rw [coeff_sub, coeff_C_mul, hDminus_c3, mul_one, sub_self]
  have hG₂_eval : eval₂ C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2] G₂ = 0 := by
    have hbot_ev : eval₂ C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2] (layerGrad P bot4V) = 0 := by
      rw [layerGrad_bot4V hQ, hα, map_one, one_mul, eval₂_add, eval₂_X, eval₂_rename]
      have hvec : (![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2] ∘ midToFin5) = Tvec P 1 := by
        funext i; fin_cases i <;> dsimp only <;> simp [midToFin5, Tvec, Tpoly]
      change Tvec P 2 2 +
        eval₂ C (![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2] ∘ midToFin5) (layerBeta P) = 0
      rw [hvec, Tvec_2 P 1]; ring
    have hDm_ev : eval₂ C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2] (DminusPoly P) = 0 := by
      rw [DminusPoly, eval₂_add, eval₂_X, Matrix.cons_val_three]
      have hcomp := hom_eval₂ (layerBeta P) C
        (eval₂Hom C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2]) ![X 0, X 1, X 2]
      change - layerBeta P + eval₂Hom C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2]
        (eval₂ C ![X 0, X 1, X 2] (layerBeta P)) = 0
      rw [hcomp]
      have hc : (eval₂Hom C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2]).comp C = C := by
        ext c; simp
      have hv : (fun i ↦ eval₂Hom C ![X 0, X 1, X 2, - layerBeta P, Tvec P 2 2]
          (![X 0, X 1, X 2] i)) = X := by
        funext i; fin_cases i <;> simp
      rw [hc, hv, eval₂_C_X]; ring
    dsimp only [G₂, G₁]
    rw [eval₂_sub, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, hbot_ev, hDm_ev,
      mul_zero, mul_zero, sub_zero, sub_zero]
    exact hr3_zero
  have hG₂_zero : G₂ = 0 := by
    have hG₂_eq : G₂ = C (G₂.coeff 0) +
        C (G₂.coeff (Finsupp.single 0 1)) * X 0 +
        C (G₂.coeff (Finsupp.single 1 1)) * X 1 +
        C (G₂.coeff (Finsupp.single 2 1)) * X 2 := by
      conv_lhs => rw [eq_affine_of_totalDegree_le_one hG₂_deg]
      rw [Fin.sum_univ_five, hG₂_c3, hG₂_c4]
      simp [add_assoc]
    have h3 : C (G₂.coeff 0) + C (G₂.coeff (Finsupp.single 0 1)) * X 0 +
        C (G₂.coeff (Finsupp.single 1 1)) * X 1 +
        C (G₂.coeff (Finsupp.single 2 1)) * X 2 = (0 : MvPolynomial (Fin 3) K) := by
      rw [hG₂_eq] at hG₂_eval
      simpa [eval₂_add, eval₂_mul, eval₂_C, eval₂_X] using hG₂_eval
    have hc0 : G₂.coeff 0 = 0 := by
      have h := congrArg (fun q : MvPolynomial (Fin 3) K ↦ q.coeff 0) h3
      have hne0 : (Finsupp.single (0 : Fin 3) 1) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have hne1 : (Finsupp.single (1 : Fin 3) 1) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have hne2 : (Finsupp.single (2 : Fin 3) 1) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      simpa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X,
        hne0, hne1, hne2] using h
    have hc1 : G₂.coeff (Finsupp.single 0 1) = 0 := by
      have h := congrArg (fun q : MvPolynomial (Fin 3) K ↦ q.coeff (Finsupp.single 0 1)) h3
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hne1 : (Finsupp.single (1 : Fin 3) 1) ≠ Finsupp.single 0 1 := by
        intro he; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) he; simp at this
      have hne2 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single 0 1 := by
        intro he; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) he; simp at this
      simpa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X,
        hne0, hne1, hne2] using h
    have hc2 : G₂.coeff (Finsupp.single 1 1) = 0 := by
      have h := congrArg (fun q : MvPolynomial (Fin 3) K ↦ q.coeff (Finsupp.single 1 1)) h3
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hne1 : (Finsupp.single (0 : Fin 3) 1) ≠ Finsupp.single 1 1 := by
        intro he; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 1) he; simp at this
      have hne2 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single 1 1 := by
        intro he; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 1) he; simp at this
      simpa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X,
        hne0, hne1, hne2] using h
    have hc3 : G₂.coeff (Finsupp.single 2 1) = 0 := by
      have h := congrArg (fun q : MvPolynomial (Fin 3) K ↦ q.coeff (Finsupp.single 2 1)) h3
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hne1 : (Finsupp.single (0 : Fin 3) 1) ≠ Finsupp.single 2 1 := by
        intro he; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) he; simp at this
      have hne2 : (Finsupp.single (1 : Fin 3) 1) ≠ Finsupp.single 2 1 := by
        intro he; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) he; simp at this
      simpa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X,
        hne0, hne1, hne2] using h
    rw [hG₂_eq, hc0, hc1, hc2, hc3]; simp
  have hl1_eq : cd.l 1 = C a * layerGrad P bot4V + C b * DminusPoly P := by
    have : cd.l 1 - C a * layerGrad P bot4V - C b * DminusPoly P = 0 := hG₂_zero
    linear_combination this
  set β₁ : K := (layerBeta P).coeff (Finsupp.single 0 1)
  have hbβ1 : b * β₁ = (cd.l 1).coeff (Finsupp.single 0 1) := by
    have hbot0 : (layerGrad P bot4V).coeff (Finsupp.single 0 1) = 0 := by
      rw [layerGrad_bot4V hQ, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_X, coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)]
      have h40 : (Finsupp.single (4 : Fin 5) 1) ≠ Finsupp.single 0 1 := by
        intro he; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) he; simp at this
      simp [h40]
    have hDm0 : (DminusPoly P).coeff (Finsupp.single 0 1) = β₁ := by
      have hinj : Injective lowEmbed := fun i j h ↦ Fin.ext (by simpa [lowEmbed] using congrArg Fin.val h)
      have h30 : (Finsupp.single (3 : Fin 5) 1) ≠ Finsupp.single (lowEmbed 0) 1 := by
        intro he; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) he; simp [lowEmbed] at this
      rw [DminusPoly, hβ_ren_low, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        show (0 : Fin 5) = lowEmbed 0 from rfl, coeff_rename_single_of_injective hinj]
      simp [h30, β₁]
    have hc := congrArg (fun q : MvPolynomial (Fin 5) K ↦ q.coeff (Finsupp.single 0 1)) hl1_eq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, hbot0, hDm0,
      mul_zero, zero_add] at hc
    exact hc.symm
  have hb_ne : b ≠ 0 := fun h0 ↦ cd.hm_ne (by rw [← hbβ1, h0, zero_mul])
  have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ cd.hm_ne (by rw [← hbβ1, h0, mul_zero])
  exact ⟨hvu0, hvD0, hvD1, hx4_inO, hx4_congr, a, b, hb_ne, hβ₁_ne, hl1_eq⟩

private theorem Tpoly_injective {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hβ₁_ne : (layerBeta P).coeff (Finsupp.single 0 1) ≠ 0) :
    Injective (Tpoly P) := by
  set β₀ : K := (layerBeta P).coeff 0
  set β₁ : K := (layerBeta P).coeff (Finsupp.single 0 1)
  set β₂ : K := (layerBeta P).coeff (Finsupp.single 1 1)
  set β₃ : K := (layerBeta P).coeff (Finsupp.single 2 1)
  have hβ_exp : layerBeta P = C β₀ + C β₁ * X 0 + C β₂ * X 1 + C β₃ * X 2 := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one (totalDegree_layerBeta_le hQ)]
    rw [Fin.sum_univ_three]; ring
  let Tinv : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
    eval₂Hom C ![- C β₁⁻¹ * (X 2 + C β₀ + C β₂ * X 0 + C β₃ * X 1), X 0, X 1]
  have hcomp : Tinv.comp (Tpoly P) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [Tinv, Tpoly]
    · intro i; fin_cases i
      · simp [Tinv, Tpoly]
      · simp [Tinv, Tpoly]
      · change Tinv (Tpoly P (X 2)) = X 2
        have h1 : Tpoly P (X 2) = - layerBeta P := by simp [Tpoly]
        rw [h1, hβ_exp]
        simp only [Tinv, coe_eval₂Hom, eval₂_neg, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hinv : C β₁ * C β₁⁻¹ = (1 : MvPolynomial (Fin 3) K) := by
          rw [← map_mul, mul_inv_cancel₀ hβ₁_ne, map_one]
        linear_combination (X 2 + C β₀ + C β₂ * X 0 + C β₃ * X 1) * hinv
  intro g₁ g₂ h12
  have hL1 : Tinv (Tpoly P g₁) = g₁ := congrArg (fun f : _ →+* _ ↦ f g₁) hcomp
  have hL2 : Tinv (Tpoly P g₂) = g₂ := congrArg (fun f : _ →+* _ ↦ f g₂) hcomp
  rw [← hL1, h12, hL2]

/-- Step (5) of Proposition 7: induction on `n` proving `intVal p (orbitU hΔ n) = 0` for all `n`. -/
private theorem prop7_step5_orbit
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 2)
    (hirr : Irreducible (layerDisc P))
    (cd : CharData P) (hubar_ne : ubarPoly P ≠ 0)
    (hp_deg : 0 < (centreDelta1 P).totalDegree)
    (hvu0 : intVal (centreDelta1 P) hp_deg (orbitU hirr.ne_zero 0) = 0)
    (hvD0 : intVal (centreDelta1 P) hp_deg (orbitD hirr.ne_zero 0) = 1)
    (hx4_inO : InO (centreDelta1 P) (orbitX hirr.ne_zero 4))
    (hx4_congr : InM (centreDelta1 P) (orbitX hirr.ne_zero 4 - lift3 (- layerBeta P)))
    (hβ₁_ne : (layerBeta P).coeff (Finsupp.single 0 1) ≠ 0) :
    ∀ n : ℕ, intVal (centreDelta1 P) hp_deg (orbitU hirr.ne_zero n) = 0 := by
  have hΔ : layerDisc P ≠ 0 := hirr.ne_zero
  set p : R4 K := centreDelta1 P
  have hirr1 : Irreducible p := irreducible_rename_succ hirr
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr1
  have hp_deg2 : p.totalDegree = 2 := by
    change (rename Fin.succ (layerDisc P)).totalDegree = 2
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hdeg]
  have hnot_inM_lift3 {g : MvPolynomial (Fin 3) K} (hg0 : g ≠ 0) (hgd : g.totalDegree ≤ 1) :
      ¬ p ∣ rename Fin.succ g :=
    not_dvd_of_totalDegree_lt
      (mt (rename_eq_zero_iff_of_injective g (Fin.succ_injective 3)).mp hg0)
      (by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hp_deg2]; omega)
  have hTpoly_inj : Injective (Tpoly P) := Tpoly_injective hQ hβ₁_ne
  have hTiter_ubar_ne (n : ℕ) : ((Tpoly P)^[n]) (ubarPoly P) ≠ 0 := by
    induction n with
    | zero => exact hubar_ne
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun h0 ↦ ih (hTpoly_inj (by rw [h0, map_zero]))
  have hstep5 : ∀ n : ℕ,
      InO p (orbitX hΔ n) ∧
      (∀ i : Fin 3, InO p (orbitX hΔ (n + 1 + i.val)) ∧
        InM p (orbitX hΔ (n + 1 + i.val) - lift3 (Tvec P n i))) ∧
      (InO p (orbitX hΔ (n + 4)) ∧ InM p (orbitX hΔ (n + 4) - lift3 (Tvec P (n + 1) 2))) ∧
      intVal p hp_deg (orbitU hΔ n) = 0 ∧ 1 ≤ intVal p hp_deg (orbitD hΔ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨inO_toFF4 p (X 0) hp, ?_, ⟨hx4_inO, ?_⟩, hvu0, by rw [hvD0]⟩
      · intro i; fin_cases i <;> dsimp only
        · exact ⟨by change InO p (orbitX hΔ 1); rw [orbitX_1]; exact inO_toFF4 p (X 1) hp,
            by simp [Tvec, lift3, orbitX_1, inM_zero p hp]⟩
        · exact ⟨by change InO p (orbitX hΔ 2); rw [orbitX_2]; exact inO_toFF4 p (X 2) hp,
            by simp [Tvec, lift3, orbitX_2, inM_zero p hp]⟩
        · exact ⟨by change InO p (orbitX hΔ 3); rw [orbitX_3]; exact inO_toFF4 p (X 3) hp,
            by simp [Tvec, lift3, orbitX_3, inM_zero p hp]⟩
      · simpa [Tvec, Tpoly] using hx4_congr
    | succ n ih =>
      rcases ih with ⟨hO_xn, hmid, ⟨hO_x4, hM_x4⟩, _, hD_ge⟩
      have hmid_next : ∀ i : Fin 3,
          InO p (orbitX hΔ (n + 2 + i.val)) ∧
            InM p (orbitX hΔ (n + 2 + i.val) - lift3 (Tvec P (n + 1) i)) := by
        intro i; fin_cases i <;> dsimp only
        · simpa [Tvec_0 P n, Nat.add_assoc] using hmid 1
        · simpa [Tvec_1 P n, Nat.add_assoc] using hmid 2
        · simpa [Nat.add_assoc] using And.intro hO_x4 hM_x4
      have hvu_next : intVal p hp_deg (orbitU hΔ (n + 1)) = 0 := by
        have hcongr : InM p (orbitU hΔ (n + 1) - lift3 (((Tpoly P)^[n]) (ubarPoly P))) := by
          rw [orbitU_formula hQ hα hΔ (n + 1), Tpoly_iter_eval P n (ubarPoly P)]
          have hub_eval : lift3 (eval₂ C (Tvec P n) (ubarPoly P)) =
              lift3 (Tvec P n 0) + eval₂ constFF4
                ![lift3 (Tvec P n 1), lift3 (Tvec P n 2), lift3 (Tvec P (n + 1) 2)]
                (layerGamma P) := by
            rw [ubarPoly, eval₂_add, eval₂_X, show lift3 (Tvec P n 0 +
                eval₂ C (Tvec P n) (eval₂ C ![X 1, X 2, - layerBeta P] (layerGamma P))) =
              lift3 (Tvec P n 0) + lift3 (eval₂ C (Tvec P n)
                (eval₂ C ![X 1, X 2, - layerBeta P] (layerGamma P))) by simp [lift3]]
            congr 1
            have hcomp := hom_eval₂ (layerGamma P) C (eval₂Hom C (Tvec P n))
              ![X 1, X 2, - layerBeta P]
            change lift3 (eval₂Hom C (Tvec P n)
              (eval₂ C ![X 1, X 2, - layerBeta P] (layerGamma P))) = _
            rw [hcomp]
            have hc : (eval₂Hom C (Tvec P n)).comp C = C := by ext c; simp
            rw [hc, ← lift3_eval]
            congr 1; funext i; fin_cases i
            · change lift3 (eval₂ C (Tvec P n) (X 1)) = lift3 (Tvec P n 1); rw [eval₂_X]
            · change lift3 (eval₂ C (Tvec P n) (X 2)) = lift3 (Tvec P n 2); rw [eval₂_X]
            · change lift3 (eval₂ C (Tvec P n) (- layerBeta P)) = lift3 (Tvec P (n + 1) 2)
              rw [eval₂_neg, Tvec_2 P n]
          rw [hub_eval]
          rw [show orbitX hΔ (n + 1) +
              eval₂ constFF4 ![orbitX hΔ (n + 2), orbitX hΔ (n + 3), orbitX hΔ (n + 4)] (layerGamma P) -
            (lift3 (Tvec P n 0) +
              eval₂ constFF4 ![lift3 (Tvec P n 1), lift3 (Tvec P n 2), lift3 (Tvec P (n + 1) 2)]
                (layerGamma P)) =
            (orbitX hΔ (n + 1) - lift3 (Tvec P n 0)) +
              (eval₂ constFF4 ![orbitX hΔ (n + 2), orbitX hΔ (n + 3), orbitX hΔ (n + 4)] (layerGamma P) -
                eval₂ constFF4 ![lift3 (Tvec P n 1), lift3 (Tvec P n 2), lift3 (Tvec P (n + 1) 2)]
                  (layerGamma P)) by ring]
          refine inM_add hp (by simpa using (hmid 0).2) (inM_eval₂_sub hp ?_ ?_ ?_ (layerGamma P))
          · intro i; fin_cases i <;> dsimp only
            · exact (hmid 1).1
            · exact (hmid 2).1
            · exact hO_x4
          · intro i; fin_cases i <;> exact inO_toFF4 p _ hp
          · intro i; fin_cases i <;> dsimp only
            · exact (hmid 1).2
            · exact (hmid 2).2
            · exact hM_x4
        exact (intVal_eq_zero_of_inM_sub_toFF4 hp hp_deg hcongr
          (hnot_inM_lift3 (hTiter_ubar_ne n) (Tpoly_iter_deg hQ n (ubarPoly P) (ubarPoly_deg hQ)))).2
      have hO_lk1n : InO p (orbitLk hΔ cd 1 n) := by
        refine inO_eval₂ hp ?_ (cd.l 1)
        intro i; fin_cases i <;> dsimp only
        · exact hO_xn
        · exact (hmid 0).1
        · exact (hmid 1).1
        · exact (hmid 2).1
        · exact hO_x4
      have hv_lk1n : 0 ≤ intVal p hp_deg (orbitLk hΔ cd 1 n) :=
        intVal_nonneg_of_inO hp hp_deg (orbitLk_ne_zero hΔ cd 1 n) hO_lk1n
      have hvΔ_next : 1 ≤ intVal p hp_deg (orbitDelta hΔ (n + 1)) := by
        have h := congrArg (intVal p hp_deg) (orbit_eq_62 hQ hΔ cd n)
        rw [intVal_mul hp hp_deg (orbitLk_ne_zero hΔ cd 1 n) (orbitD_ne_zero hQ hΔ n)] at h
        omega
      have hvD_next : 1 ≤ intVal p hp_deg (orbitD hΔ (n + 1)) := by
        have h := congrArg (intVal p hp_deg) (orbit_eq_61 hQ hΔ (n + 1))
        rw [intVal_mul hp hp_deg (orbitU_ne_zero hQ hΔ (n + 1)) (orbitD_ne_zero hQ hΔ (n + 1)),
          intVal_neg hp hp_deg (orbitDelta_ne_zero hΔ (n + 1)), hvu_next] at h
        omega
      have hMD_next : InM p (orbitD hΔ (n + 1)) :=
        inM_of_intVal_pos hp hp_deg (orbitD_ne_zero hQ hΔ (n + 1)) hvD_next
      have hx5_next_M : InM p (orbitX hΔ (n + 5) - lift3 (Tvec P (n + 2) 2)) := by
        have h := orbitD_formula hQ hα hΔ (n + 1)
        have hT2 : lift3 (Tvec P (n + 2) 2) =
            - eval₂ constFF4 (fun i ↦ lift3 (Tvec P (n + 1) i)) (layerBeta P) := by
          rw [Tvec_2 P (n + 1), show lift3 (- eval₂ C (Tvec P (n + 1)) (layerBeta P)) =
            - lift3 (eval₂ C (Tvec P (n + 1)) (layerBeta P)) by simp [lift3], ← lift3_eval]
        have hsub : orbitX hΔ (n + 5) - lift3 (Tvec P (n + 2) 2) =
            orbitD hΔ (n + 1) -
              (eval₂ constFF4 ![orbitX hΔ (n + 2), orbitX hΔ (n + 3), orbitX hΔ (n + 4)] (layerBeta P) -
                eval₂ constFF4 (fun i ↦ lift3 (Tvec P (n + 1) i)) (layerBeta P)) := by
          rw [hT2]; linear_combination -h
        rw [hsub]
        refine inM_sub hp hMD_next (inM_eval₂_sub hp ?_ ?_ ?_ (layerBeta P))
        · intro i; fin_cases i <;> dsimp only
          · exact (hmid_next 0).1
          · exact (hmid_next 1).1
          · exact (hmid_next 2).1
        · intro i; exact inO_toFF4 p _ hp
        · intro i; fin_cases i <;> dsimp only
          · exact (hmid_next 0).2
          · exact (hmid_next 1).2
          · exact (hmid_next 2).2
      have hx5_next_O : InO p (orbitX hΔ (n + 5)) := by
        have := inO_add hp (inM_imp_inO hx5_next_M)
          (inO_toFF4 p (rename Fin.succ (Tvec P (n + 2) 2)) hp)
        simpa [lift3] using this
      refine ⟨(hmid 0).1, hmid_next, ⟨hx5_next_O, hx5_next_M⟩, hvu_next, hvD_next⟩
  exact fun n ↦ (hstep5 n).2.2.2.1

private theorem prop7_resonance
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 2)
    (hirr : Irreducible (layerDisc P))
    (cd : CharData P) :
    let γ₃ : K := (layerGamma P).coeff (Finsupp.single 2 1)
    γ₃ ≠ 0 ∧ centreE P = C γ₃ * centreD P := by
  have hΔ : layerDisc P ≠ 0 := hirr.ne_zero
  set γ₃ : K := (layerGamma P).coeff (Finsupp.single 2 1)
  have hubar_eq := centreE_sub_eq_rename_ubar hQ hα
  suffices hubar0 : ubarPoly P = 0 by
    have hE_eq : centreE P = C γ₃ * centreD P := by
      rw [hubar0, map_zero] at hubar_eq
      exact sub_eq_zero.mp hubar_eq
    have hγ₃_ne : γ₃ ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hE_eq
      exact centreE_ne_zero hΔ hE_eq
    exact ⟨hγ₃_ne, hE_eq⟩
  by_contra hubar_ne
  set p : R4 K := centreDelta1 P
  have hirr1 : Irreducible p := irreducible_rename_succ hirr
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr1
  have hp_deg2 : p.totalDegree = 2 := by
    change (rename Fin.succ (layerDisc P)).totalDegree = 2
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hdeg]
  have hp_deg : 0 < p.totalDegree := by omega
  obtain ⟨hvu0, hvD0, hvD1, hx4_inO, hx4_congr, a, b, hb_ne, hβ₁_ne, hl1_eq⟩ :=
    prop7_steps1to4 hQ hα hdeg hirr cd hubar_ne hp_deg
  have hvD0' : intVal p hp_deg (orbitD hΔ 0) = 1 := hvD0
  have hvD1' : intVal p hp_deg (orbitD hΔ 1) = 1 := hvD1
  have hvu_all : ∀ n : ℕ, intVal p hp_deg (orbitU hΔ n) = 0 :=
    prop7_step5_orbit hQ hα hdeg hirr cd hubar_ne hp_deg hvu0 hvD0 hx4_inO hx4_congr hβ₁_ne
  -- Step (6): three-term valuation recurrence
  have hlk1_rec (n : ℕ) :
      orbitLk hΔ cd 1 (n + 1) = constFF4 a * orbitD hΔ (n + 1) + constFF4 b * orbitD hΔ n := by
    rw [orbitLk, hl1_eq, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C]
    congr 1
    congr 1
    rw [DminusPoly, eval₂_add, eval₂_X, orbitD_formula hQ hα hΔ n]
    congr 1
    have hcomp := hom_eval₂ (layerBeta P) C (eval₂Hom constFF4 (orbitTuple5 hΔ (n + 1)))
      ![X 0, X 1, X 2]
    change eval₂Hom constFF4 (orbitTuple5 hΔ (n + 1)) (eval₂ C ![X 0, X 1, X 2] (layerBeta P)) = _
    rw [hcomp]
    congr 1
    · ext c; simp
    · funext i; fin_cases i <;> simp [orbitTuple5]
  have hd_rec (n : ℕ) :
      intVal p hp_deg (orbitD hΔ (n + 2)) =
        intVal p hp_deg (orbitD hΔ (n + 1)) +
          intVal p hp_deg (constFF4 a * orbitD hΔ (n + 1) + constFF4 b * orbitD hΔ n) := by
    have h1 := congrArg (intVal p hp_deg) (orbit_eq_61 hQ hΔ (n + 2))
    rw [intVal_mul hp hp_deg (orbitU_ne_zero hQ hΔ (n + 2)) (orbitD_ne_zero hQ hΔ (n + 2)),
      intVal_neg hp hp_deg (orbitDelta_ne_zero hΔ (n + 2)), hvu_all (n + 2)] at h1
    have h2 := congrArg (intVal p hp_deg) (orbit_eq_62 hQ hΔ cd (n + 1))
    rw [intVal_mul hp hp_deg (orbitLk_ne_zero hΔ cd 1 (n + 1)) (orbitD_ne_zero hQ hΔ (n + 1)),
      hlk1_rec n, show n + 1 + 1 = n + 2 by omega] at h2
    omega
  have hcF_ne {x : K} (hx : x ≠ 0) : constFF4 x ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (by simp [hx])
  have hvbD (n : ℕ) : intVal p hp_deg (constFF4 b * orbitD hΔ n) = intVal p hp_deg (orbitD hΔ n) := by
    rw [intVal_mul hp hp_deg (hcF_ne hb_ne) (orbitD_ne_zero hQ hΔ n),
      intVal_constFF4 hp hp_deg hb_ne, zero_add]
  have hvaD_eq (n : ℕ) (ha : a ≠ 0) :
      intVal p hp_deg (constFF4 a * orbitD hΔ n) = intVal p hp_deg (orbitD hΔ n) := by
    rw [intVal_mul hp hp_deg (hcF_ne ha) (orbitD_ne_zero hQ hΔ n),
      intVal_constFF4 hp hp_deg ha, zero_add]
  have hlin_val_of_lt (n : ℕ)
      (hlt : intVal p hp_deg (orbitD hΔ n) < intVal p hp_deg (orbitD hΔ (n + 1))) :
      intVal p hp_deg (constFF4 a * orbitD hΔ (n + 1) + constFF4 b * orbitD hΔ n) =
        intVal p hp_deg (orbitD hΔ n) := by
    by_cases ha : a = 0
    · rw [ha, map_zero, zero_mul, zero_add, hvbD n]
    · rw [add_comm]
      have h1 := intVal_add_eq_of_lt hp hp_deg
        (mul_ne_zero (hcF_ne hb_ne) (orbitD_ne_zero hQ hΔ n))
        (mul_ne_zero (hcF_ne ha) (orbitD_ne_zero hQ hΔ (n + 1)))
        (by rw [hvbD n, hvaD_eq (n + 1) ha]; exact hlt)
      rw [h1.2, hvbD n]
  have hd2_ge : 2 ≤ intVal p hp_deg (orbitD hΔ 2) := by
    have hr : intVal p hp_deg (orbitD hΔ 2) =
        intVal p hp_deg (orbitD hΔ 1) +
          intVal p hp_deg (constFF4 a * orbitD hΔ 1 + constFF4 b * orbitD hΔ 0) := hd_rec 0
    have hsum_ge : 1 ≤ intVal p hp_deg (constFF4 a * orbitD hΔ 1 + constFF4 b * orbitD hΔ 0) := by
      by_cases ha : a = 0
      · rw [ha, map_zero, zero_mul, zero_add, hvbD 0, hvD0']
      · have hne : constFF4 a * orbitD hΔ 1 + constFF4 b * orbitD hΔ 0 ≠ 0 := by
          rw [← hlk1_rec 0]; exact orbitLk_ne_zero hΔ cd 1 1
        have hm := intVal_add_ge_min hp hp_deg
          (mul_ne_zero (hcF_ne ha) (orbitD_ne_zero hQ hΔ 1))
          (mul_ne_zero (hcF_ne hb_ne) (orbitD_ne_zero hQ hΔ 0))
          hne
        rw [hvaD_eq 1 ha, hvbD 0, hvD1', hvD0'] at hm
        omega
    omega
  have hd3_eq : intVal p hp_deg (orbitD hΔ 3) = intVal p hp_deg (orbitD hΔ 2) + 1 := by
    have hlt : intVal p hp_deg (orbitD hΔ 1) < intVal p hp_deg (orbitD hΔ 2) := by omega
    have hr : intVal p hp_deg (orbitD hΔ 3) =
        intVal p hp_deg (orbitD hΔ 2) +
          intVal p hp_deg (constFF4 a * orbitD hΔ 2 + constFF4 b * orbitD hΔ 1) := hd_rec 1
    rw [hr, hlin_val_of_lt 1 hlt, hvD1']
  have hd4_eq : intVal p hp_deg (orbitD hΔ 4) = 2 * intVal p hp_deg (orbitD hΔ 2) + 1 := by
    have hlt : intVal p hp_deg (orbitD hΔ 2) < intVal p hp_deg (orbitD hΔ 3) := by omega
    have hr : intVal p hp_deg (orbitD hΔ 4) =
        intVal p hp_deg (orbitD hΔ 3) +
          intVal p hp_deg (constFF4 a * orbitD hΔ 3 + constFF4 b * orbitD hΔ 2) := hd_rec 2
    rw [hr, hlin_val_of_lt 2 hlt, hd3_eq]
    omega
  -- Step (7): compare with (6.4)
  have hd4_eq' : intVal p hp_deg (orbitD hΔ 4) = 2 * intVal p hp_deg (orbitD hΔ 2) + 3 := by
    have h := congrArg (intVal p hp_deg) (orbit_eq_64 hQ hΔ cd)
    have hctop : constFF4 (charProd cd.c top4V) ≠ 0 :=
      (toFF4_ne_zero_iff _).mpr (by simp [charProd_ne_zero cd.hc top4V])
    have hL1 : constFF4 (charProd cd.c top4V) * orbitU hΔ 1 ≠ 0 :=
      mul_ne_zero hctop (orbitU_ne_zero hQ hΔ 1)
    have hL2 : constFF4 (charProd cd.c top4V) * orbitU hΔ 1 * orbitU hΔ 2 ≠ 0 :=
      mul_ne_zero hL1 (orbitU_ne_zero hQ hΔ 2)
    have hL3 : constFF4 (charProd cd.c top4V) * orbitU hΔ 1 * orbitU hΔ 2 * orbitU hΔ 3 ≠ 0 :=
      mul_ne_zero hL2 (orbitU_ne_zero hQ hΔ 3)
    have hL4 : constFF4 (charProd cd.c top4V) * orbitU hΔ 1 * orbitU hΔ 2 * orbitU hΔ 3 *
        orbitU hΔ 4 ≠ 0 := mul_ne_zero hL3 (orbitU_ne_zero hQ hΔ 4)
    have hR1 : orbitU hΔ 0 * orbitD hΔ 0 ≠ 0 :=
      mul_ne_zero (orbitU_ne_zero hQ hΔ 0) (orbitD_ne_zero hQ hΔ 0)
    have hR2 : orbitU hΔ 0 * orbitD hΔ 0 * orbitD hΔ 1 ≠ 0 :=
      mul_ne_zero hR1 (orbitD_ne_zero hQ hΔ 1)
    have hR3 : orbitU hΔ 0 * orbitD hΔ 0 * orbitD hΔ 1 * orbitD hΔ 2 ≠ 0 :=
      mul_ne_zero hR2 (orbitD_ne_zero hQ hΔ 2)
    rw [intVal_mul hp hp_deg hL4 (orbitD_ne_zero hQ hΔ 4),
      intVal_mul hp hp_deg hL3 (orbitU_ne_zero hQ hΔ 4),
      intVal_mul hp hp_deg hL2 (orbitU_ne_zero hQ hΔ 3),
      intVal_mul hp hp_deg hL1 (orbitU_ne_zero hQ hΔ 2),
      intVal_mul hp hp_deg hctop (orbitU_ne_zero hQ hΔ 1),
      intVal_mul hp hp_deg hR3 (orbitD_ne_zero hQ hΔ 3),
      intVal_mul hp hp_deg hR2 (orbitD_ne_zero hQ hΔ 2),
      intVal_mul hp hp_deg hR1 (orbitD_ne_zero hQ hΔ 1),
      intVal_mul hp hp_deg (orbitU_ne_zero hQ hΔ 0) (orbitD_ne_zero hQ hΔ 0),
      intVal_constFF4 hp hp_deg (charProd_ne_zero cd.hc top4V),
      hvu_all 0, hvu_all 1, hvu_all 2, hvu_all 3, hvu_all 4,
      hvD0', hvD1', hd3_eq] at h
    omega
  omega

end ForcedResonance

/-! ## 5. Character equality, affine shift `C_map`, and chain-rule contradiction -/

section FinalExclusion

variable {K : Type*} [Field K]

private theorem false_of_layerDisc_deg_two_irred_norm
    [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc5 : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1)
    (hdeg : (layerDisc P).totalDegree = 2)
    (hirr : Irreducible (layerDisc P)) : False := by
  have hΔ : layerDisc P ≠ 0 := hirr.ne_zero
  have hα_ne : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  obtain ⟨cd⟩ := prop5_charData hQ hc5 hα hdeg hirr
  obtain ⟨hγ₃_ne, hE_eq⟩ := prop7_resonance hQ hα hdeg hirr cd
  set γ₃ : K := (layerGamma P).coeff (Finsupp.single 2 1)
  -- Step 1: Character equality c 0 = c 1 = c 2 = c 3 via exact_upper_mobius
  set η : K := (cd.l 3).coeff (Finsupp.single 4 1)
  have hrCoeff_eq (n : Fin 4) : rCoeff P n = charProd cd.c (lagW3 n) * η := by
    have h1 := congrArg (pderiv (4 : Fin 5)) (cd.hG (lagW3 n))
    rw [pderiv_4_layerGrad_lagW3 hQ n, weightFin5_lagW3, pderiv_C_mul,
      pderiv_eq_C_of_totalDegree_le_one (cd.hl_deg 3) 4, ← map_mul] at h1
    exact C_injective _ _ h1
  have hfilt3 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
      Finset.univ.image lagW3 := by
    decide
  have hlag_inj : Injective lagW3 := by
    intro a b h; have ha := congrFun h a; by_contra hne; simp [lagW3, hne] at ha
  have hpderiv3_F :
      pderiv (3 : Fin 5) (layerPoly P) =
        C (∑ n : Fin 4, charProd cd.c (lagW3 n)) * cd.l 3 := by
    rw [pderiv_layerPoly P 3, hfilt3, Finset.sum_image (fun a _ b _ h ↦ hlag_inj h)]
    simp only [cd.hG, weightFin5_lagW3, ← Finset.sum_mul, ← map_sum]
  have hpderiv4_F : pderiv (4 : Fin 5) (layerPoly P) = layerGrad P top4V := by
    rw [pderiv_layerPoly P 4]
    have hfilt4 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by
      ext v; simp [weightFin5_eq_four_iff]
    rw [hfilt4, Finset.sum_singleton]
  have hpderiv0_F : pderiv (0 : Fin 5) (layerPoly P) = layerGrad P bot4V := by
    rw [pderiv_layerPoly P 0]
    have hfilt0 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by
      ext v; simp [weightFin5_eq_zero_iff]
    rw [hfilt0, Finset.sum_singleton]
  have hη_ne : η ≠ 0 := by
    have h1 : pderiv (4 : Fin 5) (pderiv 3 (layerPoly P)) =
        C ((∑ n : Fin 4, charProd cd.c (lagW3 n)) * η) := by
      rw [hpderiv3_F, pderiv_C_mul, pderiv_eq_C_of_totalDegree_le_one (cd.hl_deg 3) 4, ← map_mul]
    have h2 : pderiv (3 : Fin 5) (pderiv 4 (layerPoly P)) = C γ₃ := by
      rw [hpderiv4_F, layerGrad_top4V hQ, hα, map_one, one_mul, map_add, pderiv_X]
      have h03 : (0 : Fin 5) ≠ 3 := by decide
      rw [Pi.single_eq_of_ne h03, zero_add]
      rw [pderiv_eq_C_of_totalDegree_le_one
        ((totalDegree_rename_le _ _).trans (totalDegree_layerGamma_le hQ)) 3]
      have hmid_inj : Injective midToFin5 := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp [midToFin5] at h ⊢
      rw [show (3 : Fin 5) = midToFin5 2 from rfl,
        coeff_rename_single_of_injective hmid_inj]
    have heq : (∑ n : Fin 4, charProd cd.c (lagW3 n)) * η = γ₃ := by
      apply C_injective
      rw [← h1, ← h2, pderiv_comm']
    intro hη0
    rw [hη0, mul_zero] at heq
    exact hγ₃_ne heq.symm
  have hc_eq (a b : Fin 4) : cd.c a = cd.c b := by
    have hmob := exact_upper_mobius hQ hc5 hΔ a b
    have hNa : numN P (layerGrad P (lagW3 a)) = C (charProd cd.c (lagW3 a)) * cd.L 3 := by
      rw [cd.hG (lagW3 a), weightFin5_lagW3, numN_C_mul_arg, cd.hNl 3]
    have hNb : numN P (layerGrad P (lagW3 b)) = C (charProd cd.c (lagW3 b)) * cd.L 3 := by
      rw [cd.hG (lagW3 b), weightFin5_lagW3, numN_C_mul_arg, cd.hNl 3]
    rw [hNa, hNb, hrCoeff_eq a, hrCoeff_eq b] at hmob
    have hrhs0 : C (charProd cd.c (lagW3 b) * η) * (C (charProd cd.c (lagW3 a)) * cd.L 3) -
        C (charProd cd.c (lagW3 a) * η) * (C (charProd cd.c (lagW3 b)) * cd.L 3) = 0 := by
      simp only [map_mul]; ring
    rw [hrhs0] at hmob
    have hED : centreE P * centreD P ≠ 0 := mul_ne_zero (centreE_ne_zero hΔ) (centreD_ne_zero hΔ)
    have hC0 : C (charProd cd.c (lagW3 a) * η - charProd cd.c (lagW3 b) * η) = (0 : R4 K) :=
      (mul_eq_zero.mp hmob).resolve_left hED
    have hlag_eq : charProd cd.c (lagW3 a) = charProd cd.c (lagW3 b) :=
      mul_right_cancel₀ hη_ne (sub_eq_zero.mp (C_eq_zero.mp hC0))
    have hmul : charProd cd.c top4V * cd.c b = charProd cd.c top4V * cd.c a := by
      calc charProd cd.c top4V * cd.c b
          = (cd.c a * charProd cd.c (lagW3 a)) * cd.c b := by rw [charProd_lagW3_mul cd.c a]
        _ = (cd.c b * charProd cd.c (lagW3 b)) * cd.c a := by rw [hlag_eq]; ring
        _ = charProd cd.c top4V * cd.c a := by rw [charProd_lagW3_mul cd.c b]
    exact (mul_left_cancel₀ (charProd_ne_zero cd.hc top4V) hmul).symm
  set c₀ : K := cd.c 0
  have hc₀_ne : c₀ ≠ 0 := cd.hc 0
  have hcp_single (n : Fin 4) : charProd cd.c (single4V n) = c₀ := by
    rw [charProd_single4V, hc_eq n 0]
  have hcp_lagW3 (n : Fin 4) : charProd cd.c (lagW3 n) = c₀ ^ 3 := by
    have hcard : (Finset.univ.filter (fun i : Fin 4 ↦ lagW3 n i = true)).card = 3 :=
      weight_lagW3 n
    rw [charProd]
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ lagW3 n i = true), cd.c i
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin 4 ↦ lagW3 n i = true), c₀ :=
            Finset.prod_congr rfl fun i _ ↦ hc_eq i 0
      _ = c₀ ^ 3 := by rw [Finset.prod_const, hcard]
  have hcp_top : charProd cd.c top4V = c₀ ^ 4 := by
    have hcard : (Finset.univ.filter (fun i : Fin 4 ↦ top4V i = true)).card = 4 := by decide
    rw [charProd]
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ top4V i = true), cd.c i
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin 4 ↦ top4V i = true), c₀ :=
            Finset.prod_congr rfl fun i _ ↦ hc_eq i 0
      _ = c₀ ^ 4 := by rw [Finset.prod_const, hcard]
  -- Step 2: Relation 4 * c₀ * γ₃ * m = 1
  set m : K := (cd.l 1).coeff (Finsupp.single 0 1)
  set β₁ : K := (layerBeta P).coeff (Finsupp.single 0 1)
  have hγ₃β₁ : γ₃ * β₁ = 1 := by
    have hc0 := congrArg (fun q : R4 K ↦ q.coeff (Finsupp.single 0 1)) hE_eq
    have hL : (centreE P).coeff (Finsupp.single 0 1) = 1 := by
      rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]
      simp
    have hR : (C γ₃ * centreD P).coeff (Finsupp.single 0 1) = γ₃ * β₁ := by
      have h30 : (Finsupp.single (3 : Fin 4) 1) ≠ Finsupp.single 0 1 := by
        intro he; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) he; simp at this
      rw [coeff_C_mul, centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_X, show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
        coeff_rename_single_of_injective (Fin.castSucc_injective 3)]
      simp [h30, β₁]
    rw [hL, hR] at hc0
    exact hc0.symm
  have hfilt1 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
      Finset.univ.image single4V := by
    decide
  have hsingle_inj : Injective single4V := by
    intro a b h; have ha := congrFun h a; by_contra hne; simp [single4V, bot4V, hne] at ha
  have hpderiv1_F : pderiv (1 : Fin 5) (layerPoly P) = C (4 * c₀) * cd.l 1 := by
    rw [pderiv_layerPoly P 1, hfilt1, Finset.sum_image (fun a _ b _ h ↦ hsingle_inj h)]
    simp only [cd.hG, weightFin5_single4V, hcp_single, ← Finset.sum_mul, ← map_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h4cm : 4 * c₀ * m = β₁ := by
    have h1 : pderiv (0 : Fin 5) (pderiv 1 (layerPoly P)) = C (4 * c₀ * m) := by
      rw [hpderiv1_F, pderiv_C_mul, pderiv_eq_C_of_totalDegree_le_one (cd.hl_deg 1) 0, ← map_mul]
    have h2 : pderiv (1 : Fin 5) (pderiv 0 (layerPoly P)) = C β₁ := by
      rw [hpderiv0_F, layerGrad_bot4V hQ, hα, map_one, one_mul, map_add, pderiv_X]
      have h41 : (4 : Fin 5) ≠ 1 := by decide
      rw [Pi.single_eq_of_ne h41, zero_add,
        pderiv_eq_C_of_totalDegree_le_one
          ((totalDegree_rename_le _ _).trans (totalDegree_layerBeta_le hQ)) 1]
      have hmid_inj : Injective midToFin5 := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp [midToFin5] at h ⊢
      rw [show (1 : Fin 5) = midToFin5 0 from rfl,
        coeff_rename_single_of_injective hmid_inj]
    apply C_injective
    rw [← h1, ← h2, pderiv_comm']
  have h4cγm : 4 * c₀ * γ₃ * m = 1 := by
    calc 4 * c₀ * γ₃ * m = γ₃ * (4 * c₀ * m) := by ring
      _ = γ₃ * β₁ := by rw [h4cm]
      _ = 1 := hγ₃β₁
  -- Step 3: Affine shift map C_map and its polynomial identities
  let Lambda : MvPolynomial (Fin 5) K :=
    - C γ₃⁻¹ * cd.l 1 - eval₂ C ![X 2, X 3, X 4] (layerBeta P)
  have hLambda_deg : Lambda.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le
      (by rw [neg_mul, totalDegree_neg]; exact (totalDegree_C_mul_le _ _).trans (cd.hl_deg 1))
      (totalDegree_eval₂_le_one (fun i ↦ by fin_cases i <;> simp) (totalDegree_layerBeta_le hQ)))
  let C_map : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
    eval₂Hom C ![X 1, X 2, X 3, X 4, Lambda]
  have hC_map_deg (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
      (C_map G).totalDegree ≤ 1 := by
    refine totalDegree_eval₂_le_one (fun i ↦ ?_) hG
    fin_cases i
    · simp
    · simp
    · simp
    · simp
    · exact hLambda_deg
  have hD_ne : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hLambda_lower : eval₂ constFF4 (lowerTuple P) Lambda = centrePhi P := by
    have hbot_up := eval_upperTuple_eq_numN'_div hΔ (totalDegree_layerGrad_le hQ bot4V)
    rw [numN'_bot4V hQ, map_neg, layerGrad_bot4V hQ, hα, map_one, one_mul, eval₂_add, eval₂_X,
      eval₂_rename] at hbot_up
    have hmid_up : eval₂ constFF4 (upperTuple P ∘ midToFin5) (layerBeta P) =
        eval₂ constFF4 (lowerTuple P) (eval₂ C ![X 2, X 3, X 4] (layerBeta P)) := by
      have hcomp := hom_eval₂ (layerBeta P) C (eval₂Hom constFF4 (lowerTuple P)) ![X 2, X 3, X 4]
      change _ = eval₂Hom constFF4 (lowerTuple P) (eval₂ C ![X 2, X 3, X 4] (layerBeta P))
      rw [hcomp]
      congr 1
      · ext a; simp
      · funext i; fin_cases i <;> simp [upperTuple, lowerTuple, midToFin5]
    rw [hmid_up] at hbot_up
    have hl1_low : eval₂ constFF4 (lowerTuple P) (cd.l 1) =
        toFF4 (centreDelta1 P) / toFF4 (centreD P) := by
      rw [eval_lowerTuple_eq_numN_div hΔ (cd.hl_deg 1), cd.hNl 1, cd.hL1]
    have hE_ff : toFF4 (centreE P) = constFF4 γ₃ * toFF4 (centreD P) := by
      rw [hE_eq, map_mul]; rfl
    have hγF : constFF4 γ₃ ≠ 0 := (toFF4_ne_zero_iff _).mpr (by simp [hγ₃_ne])
    have hγinv : constFF4 γ₃⁻¹ * constFF4 γ₃ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hγ₃_ne, map_one]
    have hphi_eq : centrePhi P =
        - constFF4 γ₃⁻¹ * eval₂ constFF4 (lowerTuple P) (cd.l 1) -
          eval₂ constFF4 (lowerTuple P) (eval₂ C ![X 2, X 3, X 4] (layerBeta P)) := by
      rw [hl1_low]
      have h1 : centrePhi P +
          eval₂ constFF4 (lowerTuple P) (eval₂ C ![X 2, X 3, X 4] (layerBeta P)) =
          - toFF4 (centreDelta1 P) / (constFF4 γ₃ * toFF4 (centreD P)) := by
        simpa [upperTuple, hE_ff] using hbot_up
      have h2 : - toFF4 (centreDelta1 P) / (constFF4 γ₃ * toFF4 (centreD P)) =
          - constFF4 γ₃⁻¹ * (toFF4 (centreDelta1 P) / toFF4 (centreD P)) := by
        field_simp [hD_ne, hγF]
        simp only [one_div]
        linear_combination (toFF4 (centreDelta1 P)) * hγinv
      linear_combination h1 + h2
    dsimp only [Lambda]
    rw [eval₂_sub, eval₂_mul, eval₂_neg, eval₂_C]
    exact hphi_eq.symm
  have hC_map_lower (G : MvPolynomial (Fin 5) K) :
      eval₂ constFF4 (lowerTuple P) (C_map G) = eval₂ constFF4 (upperTuple P) G := by
    have h := hom_eval₂ G C (eval₂Hom constFF4 (lowerTuple P)) ![X 1, X 2, X 3, X 4, Lambda]
    change eval₂Hom constFF4 (lowerTuple P) (eval₂ C ![X 1, X 2, X 3, X 4, Lambda] G) = _
    rw [h]
    congr 1
    · ext a; simp
    · funext i; fin_cases i
      · simp [lowerTuple, upperTuple]
      · simp [lowerTuple, upperTuple]
      · simp [lowerTuple, upperTuple]
      · simp [lowerTuple, upperTuple]
      · simpa [upperTuple] using hLambda_lower
  -- Polynomial identities for C_map on layerGrad P top4V, cd.l 3, and layerPoly P
  have hC_top : C_map (layerGrad P top4V) = C γ₃ * layerGrad P bot4V := by
    have hdeg_diff : (C_map (layerGrad P top4V) - C γ₃ * layerGrad P bot4V).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (hC_map_deg _ (totalDegree_layerGrad_le hQ top4V))
        ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ bot4V)))
    have hN0 : numN P (C_map (layerGrad P top4V) - C γ₃ * layerGrad P bot4V) = 0 := by
      have hev : eval₂ constFF4 (lowerTuple P)
          (C_map (layerGrad P top4V) - C γ₃ * layerGrad P bot4V) = 0 := by
        rw [eval₂_sub, hC_map_lower, eval₂_mul, eval₂_C,
          eval_upperTuple_eq_numN'_div hΔ (totalDegree_layerGrad_le hQ top4V), numN'_top4V hQ,
          eval_lowerTuple_eq_numN_div hΔ (totalDegree_layerGrad_le hQ bot4V), numN_bot4V hQ,
          map_pow, map_pow, sq, sq, mul_div_cancel_right₀ _ hE_ne, mul_div_cancel_right₀ _ hD_ne,
          hE_eq, map_mul]
        exact sub_self _
      rw [eval_lowerTuple_eq_numN_div hΔ hdeg_diff] at hev
      exact (toFF4_eq_zero_iff _).mp ((div_eq_zero_iff.mp hev).resolve_right hD_ne)
    exact sub_eq_zero.mp (numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne hdeg_diff hN0)
  have hC_l3 : C_map (cd.l 3) = - C γ₃⁻¹ * cd.l 4 := by
    have hdeg_diff : (C_map (cd.l 3) - (- C γ₃⁻¹ * cd.l 4)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (hC_map_deg _ (cd.hl_deg 3))
        (by rw [neg_mul, totalDegree_neg]; exact (totalDegree_C_mul_le _ _).trans (cd.hl_deg 4)))
    have hN0 : numN P (C_map (cd.l 3) - (- C γ₃⁻¹ * cd.l 4)) = 0 := by
      have hγF : constFF4 γ₃ ≠ 0 := (toFF4_ne_zero_iff _).mpr (by simp [hγ₃_ne])
      have hγinv : constFF4 γ₃⁻¹ * constFF4 γ₃ = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hγ₃_ne, map_one]
      have hE_ff : toFF4 (centreE P) = constFF4 γ₃ * toFF4 (centreD P) := by
        rw [hE_eq, map_mul]; rfl
      have hN'3 : numN' P (cd.l 3) = - cd.L 4 := cd.hN'l 3
      have hev : eval₂ constFF4 (lowerTuple P) (C_map (cd.l 3) - (- C γ₃⁻¹ * cd.l 4)) = 0 := by
        rw [eval₂_sub, hC_map_lower, eval₂_mul, eval₂_neg, eval₂_C,
          eval_upperTuple_eq_numN'_div hΔ (cd.hl_deg 3), hN'3, map_neg,
          eval_lowerTuple_eq_numN_div hΔ (cd.hl_deg 4), cd.hNl 4, hE_ff]
        field_simp [hD_ne, hγF]
        simp only [one_div]
        linear_combination (toFF4 (cd.L 4)) * hγinv
      rw [eval_lowerTuple_eq_numN_div hΔ hdeg_diff] at hev
      exact (toFF4_eq_zero_iff _).mp ((div_eq_zero_iff.mp hev).resolve_right hD_ne)
    exact sub_eq_zero.mp (numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα_ne hdeg_diff hN0)
  -- C_map (layerPoly P) = C (-m) * layerPoly P
  have hLambda_c0 : Lambda.coeff (Finsupp.single 0 1) = - γ₃⁻¹ * m := by
    let hiEmbed : Fin 3 → Fin 5 := fun i ↦ ⟨i.val + 2, by omega⟩
    have hβ_ren : eval₂ C (![X 2, X 3, X 4] : Fin 3 → MvPolynomial (Fin 5) K) (layerBeta P) =
        rename hiEmbed (layerBeta P) := by
      rw [rename_eq_eval₂]; congr 1; funext i; fin_cases i <;> rfl
    dsimp only [Lambda]
    rw [hβ_ren, coeff_sub, neg_mul, coeff_neg, coeff_C_mul,
      coeff_rename_single_of_notMem_range hiEmbed _ (fun i ↦ by fin_cases i <;> simp [hiEmbed])]
    ring
  have hC_F : C_map (layerPoly P) = C (-m) * layerPoly P := by
    have hC_cast (g : R4 K) : C_map (rename Fin.castSucc g) = rename Fin.succ g := by
      rw [rename_eq_eval₂, rename_eq_eval₂]
      have h := hom_eval₂ g C C_map (X ∘ Fin.castSucc)
      change C_map (eval₂ C (X ∘ Fin.castSucc) g) = _
      rw [h]
      congr 1
      · ext a; simp [C_map]
      · funext i; fin_cases i <;> simp [C_map]
    have hLam_split := totalDegree_le_one_eq_add_C_mul_X hLambda_deg
    set lamRest : R4 K := eval₂ C (Fin.cons 0 X) Lambda
    have hA_eq : layerA P = centreE P := rfl
    have hCF_split : C_map (layerPoly P) =
        rename Fin.succ (C (-m) * centreD P) * X 0 +
          rename Fin.succ (centreE P * lamRest + layerB P) := by
      rw [layerPoly_eq_A_B hQ, map_add, map_mul, hC_cast, hC_cast, hA_eq]
      have hCX4 : C_map (X 4) = rename Fin.succ lamRest + C (- γ₃⁻¹ * m) * X 0 := by
        simp only [C_map, coe_eval₂Hom, eval₂_X, Matrix.cons_val_four]
        rw [hLambda_c0] at hLam_split
        exact hLam_split
      rw [hCX4, hE_eq]
      have h1 : rename Fin.succ (C γ₃ * centreD P) * (C (- γ₃⁻¹ * m) * X 0) =
          rename Fin.succ (C (-m) * centreD P) * X 0 := by
        rw [map_mul (rename Fin.succ), rename_C, map_mul (rename Fin.succ), rename_C]
        have hsc : C γ₃ * C (- γ₃⁻¹ * m) = (C (-m) : MvPolynomial (Fin 5) K) := by
          rw [← map_mul]; congr 1; field_simp [hγ₃_ne]
        calc C γ₃ * rename Fin.succ (centreD P) * (C (- γ₃⁻¹ * m) * X 0)
            = (C γ₃ * C (- γ₃⁻¹ * m)) * rename Fin.succ (centreD P) * X 0 := by ring
          _ = C (-m) * rename Fin.succ (centreD P) * X 0 := by rw [hsc]
      simp only [map_add, map_mul, rename_C] at h1 ⊢
      linear_combination h1
    have hF_split : layerPoly P =
        rename Fin.succ (centreD P) * X 0 + rename Fin.succ (- centrePsiNum P) := by
      rw [layerPoly_eq_decomp hQ, hα, map_one, one_mul]
      have hcomp : (Fin.succ : Fin 4 → Fin 5) ∘ (Fin.castSucc : Fin 3 → Fin 4) = midToFin5 := rfl
      simp only [centreD, centrePsiNum, hα, map_one, one_mul, neg_neg, map_add, map_mul,
        rename_X, rename_rename, hcomp]
      have h3 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
      rw [h3]; ring
    have hB_eq : centreE P * lamRest + layerB P = C (-m) * (- centrePsiNum P) := by
      have hev : eval₂ constFF4 (lowerTuple P) (C_map (layerPoly P)) = 0 := by
        rw [hC_map_lower, eval_layerPoly_upperTuple hQ hΔ]
      have hren_low (g : R4 K) : eval₂ constFF4 (lowerTuple P) (rename Fin.succ g) = toFF4 g := by
        rw [eval₂_rename]
        have h2 : toFF4 g = eval₂ constFF4 (toFF4 ∘ X) g := by
          conv_lhs => rw [← eval₂_C_X g]
          exact hom_eval₂ g C toFF4 X
        rw [h2]; congr 1; funext i; fin_cases i <;> rfl
      rw [hCF_split, eval₂_add, eval₂_mul, hren_low, hren_low, eval₂_X] at hev
      have hx0 : lowerTuple P 0 = toFF4 (centrePsiNum P) / toFF4 (centreD P) := rfl
      rw [hx0, map_mul] at hev
      have hmul : toFF4 (C (-m) * centrePsiNum P + (centreE P * lamRest + layerB P)) = 0 := by
        rw [map_add, map_mul]
        field_simp [hD_ne] at hev
        linear_combination hev
      have h0 := (toFF4_eq_zero_iff _).mp hmul
      linear_combination h0
    rw [hCF_split, hB_eq, hF_split]
    simp only [map_mul, rename_C]
    ring
  -- Step 4: Chain rule for pderiv 4 (C_map F) and contradiction 15 = 0
  have hpderiv4_C_map (F : MvPolynomial (Fin 5) K) :
      pderiv (4 : Fin 5) (C_map F) =
        C_map (pderiv 3 F) + C_map (pderiv 4 F) * pderiv 4 Lambda := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [C_map]
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢
      rw [hp, hq]; ring
    | mul_X p i ih =>
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add] at ih ⊢
      rw [ih]
      have hci : pderiv (4 : Fin 5) (C_map (X i)) =
          C_map (Pi.single (M := fun _ ↦ MvPolynomial (Fin 5) K) 3 1 i) +
            C_map (Pi.single (M := fun _ ↦ MvPolynomial (Fin 5) K) 4 1 i) * pderiv 4 Lambda := by
        fin_cases i <;> simp [C_map]
      rw [hci]; ring
  have hchain4 := hpderiv4_C_map (layerPoly P)
  rw [hC_F, pderiv_C_mul, hpderiv4_F, hpderiv3_F] at hchain4
  have hsum_lag : ∑ n : Fin 4, charProd cd.c (lagW3 n) = 4 * c₀ ^ 3 := by
    simp [hcp_lagW3, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hsum_lag, map_mul] at hchain4
  have hC_map_C (a : K) : C_map (C a) = C a := by simp [C_map]
  rw [hC_map_C, hC_l3, hC_top, cd.hl4, hcp_top,
    pderiv_eq_C_of_totalDegree_le_one hLambda_deg 4] at hchain4
  -- Compare X 0 coefficients in hchain4
  have htop_c0 : (layerGrad P top4V).coeff (Finsupp.single 0 1) = 1 := by
    rw [layerGrad_top4V hQ, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_X, coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)]
    simp
  have hbot_c0 : (layerGrad P bot4V).coeff (Finsupp.single 0 1) = 0 := by
    rw [layerGrad_bot4V hQ, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_X, coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)]
    have h40 : (Finsupp.single (4 : Fin 5) 1) ≠ Finsupp.single 0 1 := by
      intro he; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) he; simp at this
    simp [h40]
  have hc0_eq := congrArg (fun q : MvPolynomial (Fin 5) K ↦ q.coeff (Finsupp.single 0 1)) hchain4
  have hR1 : (C (4 * c₀ ^ 3) * (- C γ₃⁻¹ * (C (c₀ ^ 4)⁻¹ * layerGrad P top4V))).coeff
      (Finsupp.single 0 1) = - (4 * c₀ ^ 3) * γ₃⁻¹ * (c₀ ^ 4)⁻¹ := by
    have : C (4 * c₀ ^ 3) * (- C γ₃⁻¹ * (C (c₀ ^ 4)⁻¹ * layerGrad P top4V)) =
        C (- (4 * c₀ ^ 3) * γ₃⁻¹ * (c₀ ^ 4)⁻¹) * layerGrad P top4V := by
      simp only [map_neg, map_mul]; ring
    rw [this, coeff_C_mul, htop_c0, mul_one]
  have hR2 : (C γ₃ * layerGrad P bot4V * C (Lambda.coeff (Finsupp.single 4 1))).coeff
      (Finsupp.single 0 1) = 0 := by
    have : C γ₃ * layerGrad P bot4V * C (Lambda.coeff (Finsupp.single 4 1)) =
        C (γ₃ * Lambda.coeff (Finsupp.single 4 1)) * layerGrad P bot4V := by
      rw [map_mul]; ring
    rw [this, coeff_C_mul, hbot_c0, mul_zero]
  rw [coeff_C_mul, htop_c0, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    hR1, hR2, add_zero] at hc0_eq
  have hm_val : -m = - 4 * c₀⁻¹ * γ₃⁻¹ := by
    rw [hc0_eq]
    field_simp [hc₀_ne, hγ₃_ne]
  have h15 : (15 : K) = 0 := by
    have h1 : 4 * c₀ * γ₃ * (-m) = 4 * c₀ * γ₃ * (- 4 * c₀⁻¹ * γ₃⁻¹) :=
      congrArg (4 * c₀ * γ₃ * ·) hm_val
    have hL : 4 * c₀ * γ₃ * (-m) = -1 := by linear_combination -h4cγm
    have hR : 4 * c₀ * γ₃ * (- 4 * c₀⁻¹ * γ₃⁻¹) = -16 := by field_simp [hc₀_ne, hγ₃_ne]; ring
    rw [hL, hR] at h1
    linear_combination h1
  exact (by norm_num : (15 : K) ≠ 0) h15

/-- No consistent multiaffine quadric over an algebraically closed field of characteristic zero
can have an irreducible Hamming-layer discriminant of total degree two. -/
theorem false_of_layerDisc_deg_two_irreducible
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hdeg : (layerDisc P).totalDegree = 2)
    (hirr : Irreducible (layerDisc P)) : False := by
  have hα : layerAlpha P ≠ 0 := layerAlpha_ne_zero_of_layerDisc_deg_two_irred hQ hdeg hirr
  let s : K := (layerAlpha P)⁻¹
  have hs : s ≠ 0 := inv_ne_zero hα
  let P' : MvPolynomial (Vertex 4) K := C s * P
  have hQ' : IsQuadric P' := ⟨isMultiAffine_C_mul s hQ.1, (totalDegree_C_mul_le s P).trans hQ.2⟩
  have hc' : Consistent5 (polyFn P') := consistent5_C_mul hs hc
  have hα' : layerAlpha P' = 1 := by
    rw [layerAlpha_C_mul, inv_mul_cancel₀ hα]
  have hΔ' : layerDisc P' = C (s * s) * layerDisc P := layerDisc_C_mul s P
  have hss : s * s ≠ 0 := mul_ne_zero hs hs
  have hdeg' : (layerDisc P').totalDegree = 2 := by
    rw [hΔ', totalDegree_C_mul hss, hdeg]
  have hirr' : Irreducible (layerDisc P') := by
    have hassoc : Associated (layerDisc P) (layerDisc P') :=
      associated_iff_exists_C_mul.mpr ⟨s * s, hss, hΔ'⟩
    exact hassoc.irreducible_iff.mp hirr
  exact false_of_layerDisc_deg_two_irred_norm hQ' hc' hα' hdeg' hirr'

end FinalExclusion

end IntegrableSystems.BHCC.Quadric
