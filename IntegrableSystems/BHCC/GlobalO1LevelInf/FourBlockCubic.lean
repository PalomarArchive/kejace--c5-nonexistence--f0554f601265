module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.LevelIdealMain

/-!
# Four-Block Unique Cubic Rigidity (`Ω₆`) in 6 Weight-2 Variables

This module proves the exact 6-variable multiaffine rigidity theorem underlying Leaf `(α)` of
Stratum 5c (`P|_{S₁^(m)} = 0` for all `m : Fin 4`):

1. **`omega6Poly : MvPolynomial (Fin 6) K`**: the explicit 12-term homogeneous cubic in the 6
   weight-2 vertices of the 4-cube (sum over the 12 Hamiltonian paths of `K₄` with alternating signs).
2. **`eq_C_mul_omega6_of_fourBlocks`**: over ANY infinite field `K` (arbitrary characteristic!),
   EVERY multiaffine polynomial `F : MvPolynomial (Fin 6) K` that vanishes on ALL FOUR `S₁`-blocks
   `{0, 1, 2}`, `{0, 3, 4}`, `{1, 3, 5}`, `{2, 4, 5}` (corresponding to `v m = false` on
   `lagW2 : Fin 6 → Vertex 4`) is a scalar multiple of `omega6Poly`:
   `∃ c : K, F = C c * omega6Poly`!
3. **`omega6Poly_ne_zero`**, **`eval_omega6Poly_pair01_ne_zero`**, and **`omega6Poly_inv`**:
   `omega6Poly ≠ 0`, `omega6Poly` does NOT vanish on `w 0 = w 1`, and `(∏ i, w i) * Ω₆(w⁻¹) = -Ω₆(w)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open MvPolynomial
open IntegrableSystems.BHCC.Quadric

section Omega6

variable {K : Type*} [Field K]

/-- The unique 12-term homogeneous multiaffine cubic `Ω₆ ∈ K[X₀,…,X₅]` vanishing on all four
`S₁`-blocks `{0,1,2}`, `{0,3,4}`, `{1,3,5}`, `{2,4,5}`. -/
noncomputable def omega6Poly : MvPolynomial (Fin 6) K :=
  X 0 * X 1 * X 4 - X 0 * X 1 * X 5 + X 0 * X 2 * X 5 - X 0 * X 2 * X 3 +
  X 0 * X 3 * X 5 - X 0 * X 4 * X 5 + X 1 * X 2 * X 3 - X 1 * X 2 * X 4 -
  X 1 * X 3 * X 4 + X 1 * X 4 * X 5 + X 2 * X 3 * X 4 - X 2 * X 3 * X 5

theorem eval_omega6Poly (w : Fin 6 → K) :
    eval w (omega6Poly (K := K)) =
      w 0 * w 1 * w 4 - w 0 * w 1 * w 5 + w 0 * w 2 * w 5 - w 0 * w 2 * w 3 +
      w 0 * w 3 * w 5 - w 0 * w 4 * w 5 + w 1 * w 2 * w 3 - w 1 * w 2 * w 4 -
      w 1 * w 3 * w 4 + w 1 * w 4 * w 5 + w 2 * w 3 * w 4 - w 2 * w 3 * w 5 := by
  simp [omega6Poly]

theorem eval_omega6Poly_block0 (t w3 w4 w5 : K) :
    eval ![t, t, t, w3, w4, w5] (omega6Poly (K := K)) = 0 := by
  rw [eval_omega6Poly]; simp; ring

theorem eval_omega6Poly_block1 (t w1 w2 w5 : K) :
    eval ![t, w1, w2, t, t, w5] (omega6Poly (K := K)) = 0 := by
  rw [eval_omega6Poly]; simp; ring

theorem eval_omega6Poly_block2 (t w0 w2 w4 : K) :
    eval ![w0, t, w2, t, w4, t] (omega6Poly (K := K)) = 0 := by
  rw [eval_omega6Poly]; simp; ring

theorem eval_omega6Poly_block3 (t w0 w1 w3 : K) :
    eval ![w0, w1, t, w3, t, t] (omega6Poly (K := K)) = 0 := by
  rw [eval_omega6Poly]; simp; ring

theorem omega6Poly_ne_zero : (omega6Poly (K := K)) ≠ 0 := by
  intro h0
  have hev := congrArg (eval ![1, 1, 0, 0, 1, 0]) h0
  rw [eval_omega6Poly, map_zero] at hev
  simp at hev

/-- `Ω₆` does NOT vanish on `w 0 = w 1` (witness `![1, 1, 0, 0, 1, 0] ↦ 1`). -/
theorem eval_omega6Poly_pair01_ne_zero :
    eval ![1, 1, 0, 0, 1, 0] (omega6Poly (K := K)) ≠ 0 := by
  rw [eval_omega6Poly]; simp

/-- Exact inversion covariance: `(∏ i, w i) * Ω₆(w⁻¹) = -Ω₆(w)` for all `w ∈ (Kˣ)⁶`. -/
theorem eval_omega6Poly_inv (w : Fin 6 → K) (hw : ∀ i : Fin 6, w i ≠ 0) :
    (∏ i : Fin 6, w i) * eval (fun i ↦ (w i)⁻¹) (omega6Poly (K := K)) =
      -eval w (omega6Poly (K := K)) := by
  rw [eval_omega6Poly, eval_omega6Poly, Fin.prod_univ_six]
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
  have h3 := hw 3; have h4 := hw 4; have h5 := hw 5
  field_simp [h0, h1, h2, h3, h4, h5]
  ring

/-- Helper: squarefree exponent in `Fin 6 →₀ ℕ`. -/
noncomputable def sqExp6 (S : Finset (Fin 6)) : Fin 6 →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

theorem sqExp6_apply (S : Finset (Fin 6)) (i : Fin 6) :
    sqExp6 S i = if i ∈ S then 1 else 0 := by
  simp [sqExp6, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem prod_X_eq_monomial_sqExp6 (S : Finset (Fin 6)) :
    (∏ i ∈ S, (X i : MvPolynomial (Fin 6) K)) = monomial (sqExp6 S) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod]
  have hsupp : (sqExp6 S).support = S := by
    ext i; simp [Finsupp.mem_support_iff, sqExp6_apply]
  rw [hsupp]
  refine Finset.prod_congr rfl fun i hi ↦ by simp [sqExp6_apply, hi]

theorem degreeOf_omega6Poly_le_one (i : Fin 6) :
    (omega6Poly (K := K)).degreeOf i ≤ 1 := by
  have h3 (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ((X a : MvPolynomial (Fin 6) K) * X b * X c).degreeOf i ≤ 1 := by
    have h1 : ((X a : MvPolynomial (Fin 6) K) * X b * X c).degreeOf i ≤
        (X a : MvPolynomial (Fin 6) K).degreeOf i + (X b : MvPolynomial (Fin 6) K).degreeOf i +
          (X c : MvPolynomial (Fin 6) K).degreeOf i :=
      (degreeOf_mul_le i (X a * X b) (X c)).trans
        (Nat.add_le_add_right (degreeOf_mul_le i (X a) (X b)) _)
    by_cases ha : i = a
    · subst ha
      simp only [degreeOf_X, ↓reduceIte, hab, hac] at h1; omega
    · by_cases hb : i = b
      · subst hb
        simp only [degreeOf_X, ↓reduceIte, hab.symm, hbc] at h1; omega
      · by_cases hc : i = c
        · subst hc
          simp only [degreeOf_X, ↓reduceIte, hac.symm, hbc.symm] at h1; omega
        · simp only [degreeOf_X, ha, hb, hc, ↓reduceIte] at h1; omega
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf i ≤ 1) (hg : g.degreeOf i ≤ 1) :
      (f + g).degreeOf i ≤ 1 := (degreeOf_add_le i f g).trans (max_le hf hg)
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf i ≤ 1) (hg : g.degreeOf i ≤ 1) :
      (f - g).degreeOf i ≤ 1 := (degreeOf_sub_le i f g).trans (max_le hf hg)
  unfold omega6Poly
  exact hsub (hadd (hadd (hsub (hsub (hadd (hsub (hadd (hsub (hadd (hsub
    (h3 0 1 4 (by decide) (by decide) (by decide))
    (h3 0 1 5 (by decide) (by decide) (by decide)))
    (h3 0 2 5 (by decide) (by decide) (by decide)))
    (h3 0 2 3 (by decide) (by decide) (by decide)))
    (h3 0 3 5 (by decide) (by decide) (by decide)))
    (h3 0 4 5 (by decide) (by decide) (by decide)))
    (h3 1 2 3 (by decide) (by decide) (by decide)))
    (h3 1 2 4 (by decide) (by decide) (by decide)))
    (h3 1 3 4 (by decide) (by decide) (by decide)))
    (h3 1 4 5 (by decide) (by decide) (by decide)))
    (h3 2 3 4 (by decide) (by decide) (by decide)))
    (h3 2 3 5 (by decide) (by decide) (by decide))

theorem eq_sum_sqExp6_of_multiaffine {F : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, F.degreeOf i ≤ 1) :
    F = ∑ S : Finset (Fin 6), C (F.coeff (sqExp6 S)) * ∏ i ∈ S, X i := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : ∀ i : Fin 6, d i ≤ 1
  · let S₀ : Finset (Fin 6) := Finset.univ.filter (fun i ↦ d i = 1)
    have hd_eq : d = sqExp6 S₀ := by
      ext i
      rw [sqExp6_apply]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀]
      have hi := hd i; split_ifs with h1 <;> omega
    have hcoeff_prod (S : Finset (Fin 6)) :
        (C (F.coeff (sqExp6 S)) * ∏ i ∈ S, (X i : MvPolynomial (Fin 6) K)).coeff d =
          if S = S₀ then F.coeff (sqExp6 S) else 0 := by
      rw [prod_X_eq_monomial_sqExp6, C_mul_monomial, mul_one, coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2
        ext i
        have h1i := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) h1
        rw [hd_eq, sqExp6_apply, sqExp6_apply] at h1i
        by_cases hS : i ∈ S <;> by_cases hS₀ : i ∈ S₀ <;> simp_all
      · exfalso; exact h1 (by rw [h2, hd_eq])
      · rfl
    simp_rw [hcoeff_prod]
    simp [hd_eq]
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    have hF0 : F.coeff d = 0 := by
      by_contra hne
      have hle := (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans (hMA i)
      omega
    rw [hF0]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [prod_X_eq_monomial_sqExp6, C_mul_monomial, mul_one, coeff_monomial]
    split_ifs with heq
    · exfalso
      have h1i := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) heq
      rw [sqExp6_apply] at h1i
      split_ifs at h1i <;> omega
    · rfl

/-- Collapsing a 3-element block `B : Finset (Fin 6)` to a single variable `X none` in
`MvPolynomial (Option (Fin 6)) K` gives exact coefficient sums `∑_{R ⊆ B, |R| = k} coeff(R ∪ U) = 0`! -/
theorem block_coeff_sum_eq_zero [Infinite K] {G : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, G.degreeOf i ≤ 1)
    (B : Finset (Fin 6))
    (hvan : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ B then t else w i) G = 0)
    (k : ℕ) (U : Finset (Fin 6)) (hdisj : Disjoint B U) :
    ∑ R ∈ B.powerset.filter (fun R ↦ R.card = k), G.coeff (sqExp6 (R ∪ U)) = 0 := by
  classical
  let φ : Fin 6 → Option (Fin 6) := fun i ↦ if i ∈ B then none else some i
  have hren0 : rename φ G = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Option (Fin 6)) K)) one_ne_zero fun a _ ↦ ?_
    rw [eval_rename]
    have hfn : a ∘ φ = fun i ↦ if i ∈ B then a none else a (some i) := by
      funext i; dsimp [φ]; split_ifs <;> rfl
    rw [hfn]
    exact hvan (a none) (fun i ↦ a (some i))
  let target : Option (Fin 6) →₀ ℕ :=
    Finsupp.single none k + ∑ i ∈ U, Finsupp.single (some i) 1
  have hcoeff : ((rename φ) G).coeff target = 0 := by
    rw [hren0, AddMonoidAlgebra.coeff_zero]; rfl
  conv_lhs at hcoeff => rw [eq_sum_sqExp6_of_multiaffine hMA]
  rw [map_sum, MvPolynomial.coeff_sum] at hcoeff
  have hterm (S : Finset (Fin 6)) :
      (rename φ (C (G.coeff (sqExp6 S)) * ∏ i ∈ S, (X i : MvPolynomial (Fin 6) K))).coeff target =
        if (S ∩ B).card = k ∧ S \ B = U then G.coeff (sqExp6 S) else 0 := by
    rw [map_mul, rename_C, map_prod]
    have hprod_eq : (∏ i ∈ S, rename φ (X i : MvPolynomial (Fin 6) K)) =
        monomial (Finsupp.single none (S ∩ B).card + ∑ i ∈ S \ B, Finsupp.single (some i) 1) 1 := by
      have hsplit : S = (S ∩ B) ∪ (S \ B) := by ext x; simp
      have hdisj_is : Disjoint (S ∩ B) (S \ B) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hsplit]
      rw [Finset.prod_union hdisj_is]
      have h1 : (∏ i ∈ S ∩ B, rename φ (X i : MvPolynomial (Fin 6) K)) =
          monomial (Finsupp.single none (S ∩ B).card) 1 := by
        have ha : ∀ i ∈ S ∩ B, rename φ (X i : MvPolynomial (Fin 6) K) = X none := fun i hi ↦ by
          rw [rename_X]; simp [φ, (Finset.mem_inter.mp hi).2]
        rw [Finset.prod_congr rfl ha, Finset.prod_const, X_pow_eq_monomial]
      have h2 : (∏ i ∈ S \ B, rename φ (X i : MvPolynomial (Fin 6) K)) =
          monomial (∑ i ∈ S \ B, Finsupp.single (some i) 1) 1 := by
        have hb : ∀ i ∈ S \ B, rename φ (X i : MvPolynomial (Fin 6) K) = X (some i) := fun i hi ↦ by
          rw [rename_X]; simp [φ, (Finset.mem_sdiff.mp hi).2]
        rw [Finset.prod_congr rfl hb, monomial_eq, map_one, one_mul, Finsupp.prod]
        have hsupp : (∑ i ∈ S \ B, Finsupp.single (some i : Option (Fin 6)) 1).support =
            (S \ B).image some := by
          ext x
          simp only [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply,
            Finset.mem_image]
          cases x with
          | none => simp
          | some j =>
            simp only [Option.some.injEq, Finset.sum_ite_eq']
            by_cases hj : j ∈ S \ B <;> simp [hj]
        rw [hsupp, Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hj]
      rw [h1, h2, monomial_mul, one_mul]
    rw [hprod_eq, C_mul_monomial, mul_one, coeff_monomial]
    have hiff : (Finsupp.single none (S ∩ B).card + ∑ i ∈ S \ B, Finsupp.single (some i) 1 = target) ↔
        ((S ∩ B).card = k ∧ S \ B = U) := by
      constructor
      · intro heq
        constructor
        · have h0 := congrArg (fun f : Option (Fin 6) →₀ ℕ ↦ f none) heq
          simp only [target, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply] at h0
          have hsum0 (T : Finset (Fin 6)) : ∑ i ∈ T, (Finsupp.single (some i : Option (Fin 6)) 1) none = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp
          rw [hsum0, hsum0, add_zero, add_zero] at h0
          exact h0
        · ext j
          have hj := congrArg (fun f : Option (Fin 6) →₀ ℕ ↦ f (some j)) heq
          simp only [target, Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply,
            reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq, Finset.sum_ite_eq'] at hj
          by_cases h1 : j ∈ S \ B <;> by_cases h2 : j ∈ U <;> simp_all
      · rintro ⟨hc, hsd⟩
        rw [hc, hsd]
    by_cases hcond : (S ∩ B).card = k ∧ S \ B = U
    · rw [if_pos (hiff.mpr hcond), if_pos hcond]
    · rw [if_neg (mt hiff.mp hcond), if_neg hcond]
  simp_rw [hterm] at hcoeff
  rw [← Finset.sum_filter] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_bij (fun R _ ↦ R ∪ U) ?_ ?_ ?_ ?_
  · intro R hR
    have hR' := Finset.mem_filter.mp hR
    have hRB : R ⊆ B := Finset.mem_powerset.mp hR'.1
    have hRU_inter : (R ∪ U) ∩ B = R := by
      ext i; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hB⟩
        · exact h1
        · exact False.elim (Finset.disjoint_left.mp hdisj hB h2)
      · intro hi; exact ⟨Or.inl hi, hRB hi⟩
    have hRU_sdiff : (R ∪ U) \ B = U := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hnB⟩
        · exact False.elim (hnB (hRB h1))
        · exact h2
      · intro hi; exact ⟨Or.inr hi, fun hB ↦ Finset.disjoint_left.mp hdisj hB hi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hRU_sdiff⟩
    rw [hRU_inter]; exact hR'.2
  · intro R₁ hR₁ R₂ hR₂ heq
    have hRB₁ : R₁ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₁).1
    have hRB₂ : R₂ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₂).1
    ext i
    have hmem := congrArg (fun T : Finset (Fin 6) ↦ i ∈ T) heq
    simp only [Finset.mem_union] at hmem
    constructor
    · intro h1
      rcases (hmem.mp (Or.inl h1)) with h2 | hU
      · exact h2
      · exact False.elim (Finset.disjoint_left.mp hdisj (hRB₁ h1) hU)
    · intro h2
      rcases (hmem.mpr (Or.inl h2)) with h1 | hU
      · exact h1
      · exact False.elim (Finset.disjoint_left.mp hdisj (hRB₂ h2) hU)
  · intro S hS
    have hS' := (Finset.mem_filter.mp hS).2
    refine ⟨S ∩ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hS'.1⟩, ?_⟩
    rw [← hS'.2]; ext x; simp
  · intro R _; rfl

/-- Helper: `coeff (sqExp6 {0, 1, 4}) omega6Poly = 1`. -/
theorem coeff_omega6Poly_014 :
    (omega6Poly (K := K)).coeff (sqExp6 {0, 1, 4}) = 1 := by
  have h1 (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ((X a : MvPolynomial (Fin 6) K) * X b * X c).coeff (sqExp6 {0, 1, 4}) =
        if ({a, b, c} : Finset (Fin 6)) = {0, 1, 4} then 1 else 0 := by
    have hprod : ((X a : MvPolynomial (Fin 6) K) * X b * X c) =
        ∏ i ∈ ({a, b, c} : Finset (Fin 6)), X i := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
        Finset.prod_singleton, mul_assoc]
    rw [hprod, prod_X_eq_monomial_sqExp6, coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      ext i
      have hi := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) h1
      rw [sqExp6_apply, sqExp6_apply] at hi
      by_cases hL : i ∈ ({a, b, c} : Finset (Fin 6)) <;>
        by_cases hR : i ∈ ({0, 1, 4} : Finset (Fin 6)) <;> simp_all
    · exfalso; exact h1 (by rw [h2])
    · rfl
  have hadd (p q : MvPolynomial (Fin 6) K) :
      (p + q).coeff (sqExp6 {0, 1, 4}) = p.coeff (sqExp6 {0, 1, 4}) + q.coeff (sqExp6 {0, 1, 4}) :=
    by rw [AddMonoidAlgebra.coeff_add]; rfl
  have hsub (p q : MvPolynomial (Fin 6) K) :
      (p - q).coeff (sqExp6 {0, 1, 4}) = p.coeff (sqExp6 {0, 1, 4}) - q.coeff (sqExp6 {0, 1, 4}) := by
    rw [sub_eq_add_neg p q, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg]
    exact (sub_eq_add_neg (p.coeff (sqExp6 {0, 1, 4})) (q.coeff (sqExp6 {0, 1, 4}))).symm
  unfold omega6Poly
  simp only [hadd, hsub]
  rw [h1 0 1 4 (by decide) (by decide) (by decide),
      h1 0 1 5 (by decide) (by decide) (by decide),
      h1 0 2 5 (by decide) (by decide) (by decide),
      h1 0 2 3 (by decide) (by decide) (by decide),
      h1 0 3 5 (by decide) (by decide) (by decide),
      h1 0 4 5 (by decide) (by decide) (by decide),
      h1 1 2 3 (by decide) (by decide) (by decide),
      h1 1 2 4 (by decide) (by decide) (by decide),
      h1 1 3 4 (by decide) (by decide) (by decide),
      h1 1 4 5 (by decide) (by decide) (by decide),
      h1 2 3 4 (by decide) (by decide) (by decide),
      h1 2 3 5 (by decide) (by decide) (by decide)]
  simp only [↓reduceIte,
    show ({0, 1, 5} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({0, 2, 5} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({0, 2, 3} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({0, 3, 5} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({0, 4, 5} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({1, 2, 3} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({1, 2, 4} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({1, 3, 4} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({1, 4, 5} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({2, 3, 4} : Finset (Fin 6)) ≠ {0, 1, 4} by decide,
    show ({2, 3, 5} : Finset (Fin 6)) ≠ {0, 1, 4} by decide]
  ring

/-- Fast Boolean enumeration of the 18 non-block/non-disjoint subsets of `Fin 6`. -/
private theorem fin6_subset_cases (S : Finset (Fin 6))
    (h1 : ¬ (Disjoint ({0, 1, 2} : Finset (Fin 6)) S ∨ Disjoint ({0, 3, 4} : Finset (Fin 6)) S ∨
             Disjoint ({1, 3, 5} : Finset (Fin 6)) S ∨ Disjoint ({2, 4, 5} : Finset (Fin 6)) S))
    (h2 : ¬ (({0, 1, 2} : Finset (Fin 6)) ⊆ S ∨ ({0, 3, 4} : Finset (Fin 6)) ⊆ S ∨
             ({1, 3, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 4, 5} : Finset (Fin 6)) ⊆ S)) :
    S = {0, 5} ∨ S = {1, 4} ∨ S = {2, 3} ∨
    S = {1, 2, 3, 4} ∨ S = {0, 2, 3, 5} ∨ S = {0, 1, 4, 5} ∨
    S = {0, 1, 4} ∨ S = {0, 1, 5} ∨ S = {0, 2, 5} ∨ S = {0, 2, 3} ∨ S = {0, 3, 5} ∨ S = {0, 4, 5} ∨
    S = {1, 2, 3} ∨ S = {1, 2, 4} ∨ S = {1, 3, 4} ∨ S = {1, 4, 5} ∨ S = {2, 3, 4} ∨ S = {2, 3, 5} := by
  classical
  have hmem_iff (T : Finset (Fin 6)) : S = T ↔ ∀ i : Fin 6, decide (i ∈ S) = decide (i ∈ T) := by
    constructor
    · rintro rfl i; rfl
    · intro h; ext i; simpa using h i
  -- Reduce to 6 Booleans `b0..b5`!
  set b0 : Bool := decide ((0 : Fin 6) ∈ S)
  set b1 : Bool := decide ((1 : Fin 6) ∈ S)
  set b2 : Bool := decide ((2 : Fin 6) ∈ S)
  set b3 : Bool := decide ((3 : Fin 6) ∈ S)
  set b4 : Bool := decide ((4 : Fin 6) ∈ S)
  set b5 : Bool := decide ((5 : Fin 6) ∈ S)
  have hd0 : b0 = true ∨ b1 = true ∨ b2 = true := by
    by_contra h; push Not at h
    apply h1; left
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b0, b1, b2]
  have hd1 : b0 = true ∨ b3 = true ∨ b4 = true := by
    by_contra h; push Not at h
    apply h1; right; left
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b0, b3, b4]
  have hd2 : b1 = true ∨ b3 = true ∨ b5 = true := by
    by_contra h; push Not at h
    apply h1; right; right; left
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b1, b3, b5]
  have hd3 : b2 = true ∨ b4 = true ∨ b5 = true := by
    by_contra h; push Not at h
    apply h1; right; right; right
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b2, b4, b5]
  have hs0 : ¬ (b0 = true ∧ b1 = true ∧ b2 = true) := by
    rintro ⟨h0, h1', h2'⟩; apply h2; left
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b0, b1, b2]
  have hs1 : ¬ (b0 = true ∧ b3 = true ∧ b4 = true) := by
    rintro ⟨h0, h3, h4⟩; apply h2; right; left
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b0, b3, b4]
  have hs2 : ¬ (b1 = true ∧ b3 = true ∧ b5 = true) := by
    rintro ⟨h1', h3, h5⟩; apply h2; right; right; left
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b1, b3, b5]
  have hs3 : ¬ (b2 = true ∧ b4 = true ∧ b5 = true) := by
    rintro ⟨h2', h4, h5⟩; apply h2; right; right; right
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [b2, b4, b5]
  have heq_of (T : Finset (Fin 6))
      (h0 : b0 = decide ((0 : Fin 6) ∈ T)) (h1' : b1 = decide ((1 : Fin 6) ∈ T))
      (h2' : b2 = decide ((2 : Fin 6) ∈ T)) (h3 : b3 = decide ((3 : Fin 6) ∈ T))
      (h4 : b4 = decide ((4 : Fin 6) ∈ T)) (h5 : b5 = decide ((5 : Fin 6) ∈ T)) : S = T := by
    rw [hmem_iff]; intro i; fin_cases i <;> assumption
  cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;>
    cases hb3 : b3 <;> cases hb4 : b4 <;> cases hb5 : b5 <;>
    simp_all only [Bool.false_eq_true, or_false, and_true, and_false,
      not_true_eq_false, not_false_eq_true, or_true]
  all_goals
    first
    | exact Or.inl (heq_of {0, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    | exact Or.inr (Or.inl (heq_of {1, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    | exact Or.inr (Or.inr (Or.inl (heq_of {2, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (heq_of {1, 2, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 2, 3, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 1, 4, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 1, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 1, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 2, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 2, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 3, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {0, 4, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {1, 2, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {1, 2, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {1, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {1, 4, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq_of {2, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (heq_of {2, 3, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))))))))

/-- Purely algebraic coefficient elimination for an opaque function `g : Finset (Fin 6) → K`. -/
private theorem zero_of_fourBlocks_coeff {K : Type*} [Field K]
    (g : Finset (Fin 6) → K)
    (hg014 : g {0, 1, 4} = 0)
    (hdisj_zero : ∀ S : Finset (Fin 6),
      (Disjoint ({0, 1, 2} : Finset (Fin 6)) S ∨ Disjoint ({0, 3, 4} : Finset (Fin 6)) S ∨
       Disjoint ({1, 3, 5} : Finset (Fin 6)) S ∨ Disjoint ({2, 4, 5} : Finset (Fin 6)) S) → g S = 0)
    (hsup_zero : ∀ S : Finset (Fin 6),
      (({0, 1, 2} : Finset (Fin 6)) ⊆ S ∨ ({0, 3, 4} : Finset (Fin 6)) ⊆ S ∨
       ({1, 3, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 4, 5} : Finset (Fin 6)) ⊆ S) → g S = 0)
    (hk1_0 : ∀ U : Finset (Fin 6), Disjoint ({0, 1, 2} : Finset (Fin 6)) U →
      g (insert 0 U) + g (insert 1 U) + g (insert 2 U) = 0)
    (hk1_1 : ∀ U : Finset (Fin 6), Disjoint ({0, 3, 4} : Finset (Fin 6)) U →
      g (insert 0 U) + g (insert 3 U) + g (insert 4 U) = 0)
    (hk1_2 : ∀ U : Finset (Fin 6), Disjoint ({1, 3, 5} : Finset (Fin 6)) U →
      g (insert 1 U) + g (insert 3 U) + g (insert 5 U) = 0)
    (hk1_3 : ∀ U : Finset (Fin 6), Disjoint ({2, 4, 5} : Finset (Fin 6)) U →
      g (insert 2 U) + g (insert 4 U) + g (insert 5 U) = 0)
    (hk2_0 : ∀ U : Finset (Fin 6), Disjoint ({0, 1, 2} : Finset (Fin 6)) U →
      g (insert 0 (insert 1 U)) + g (insert 0 (insert 2 U)) + g (insert 1 (insert 2 U)) = 0)
    (hk2_1 : ∀ U : Finset (Fin 6), Disjoint ({0, 3, 4} : Finset (Fin 6)) U →
      g (insert 0 (insert 3 U)) + g (insert 0 (insert 4 U)) + g (insert 3 (insert 4 U)) = 0)
    (hk2_2 : ∀ U : Finset (Fin 6), Disjoint ({1, 3, 5} : Finset (Fin 6)) U →
      g (insert 1 (insert 3 U)) + g (insert 1 (insert 5 U)) + g (insert 3 (insert 5 U)) = 0) :
    ∀ S : Finset (Fin 6), g S = 0 := by
  have hg05 : g {0, 5} = 0 := by
    have h := hk1_0 {5} (by decide)
    have h15 : g {1, 5} = 0 := hdisj_zero {1, 5} (Or.inr (Or.inl (by decide)))
    have h25 : g {2, 5} = 0 := hdisj_zero {2, 5} (Or.inr (Or.inl (by decide)))
    linear_combination h - h15 - h25
  have hg14 : g {1, 4} = 0 := by
    have h := hk1_0 {4} (by decide)
    have h04 : g {0, 4} = 0 := hdisj_zero {0, 4} (Or.inr (Or.inr (Or.inl (by decide))))
    have h24 : g {2, 4} = 0 := hdisj_zero {2, 4} (Or.inr (Or.inr (Or.inl (by decide))))
    linear_combination h - h04 - h24
  have hg23 : g {2, 3} = 0 := by
    have h := hk1_0 {3} (by decide)
    have h03 : g {0, 3} = 0 := hdisj_zero {0, 3} (Or.inr (Or.inr (Or.inr (by decide))))
    have h13 : g {1, 3} = 0 := hdisj_zero {1, 3} (Or.inr (Or.inr (Or.inr (by decide))))
    linear_combination h - h03 - h13
  have hg1234 : g {1, 2, 3, 4} = 0 := by
    have h := hk2_0 {3, 4} (by decide)
    have ha : g {0, 1, 3, 4} = 0 := hsup_zero {0, 1, 3, 4} (Or.inr (Or.inl (by decide)))
    have hb : g {0, 2, 3, 4} = 0 := hsup_zero {0, 2, 3, 4} (Or.inr (Or.inl (by decide)))
    linear_combination h - ha - hb
  have hg0235 : g {0, 2, 3, 5} = 0 := by
    have h := hk2_0 {3, 5} (by decide)
    have ha : g {0, 1, 3, 5} = 0 := hsup_zero {0, 1, 3, 5} (Or.inr (Or.inr (Or.inl (by decide))))
    have hb : g {1, 2, 3, 5} = 0 := hsup_zero {1, 2, 3, 5} (Or.inr (Or.inr (Or.inl (by decide))))
    linear_combination h - ha - hb
  have hg0145 : g {0, 1, 4, 5} = 0 := by
    have h := hk2_0 {4, 5} (by decide)
    have ha : g {0, 2, 4, 5} = 0 := hsup_zero {0, 2, 4, 5} (Or.inr (Or.inr (Or.inr (by decide))))
    have hb : g {1, 2, 4, 5} = 0 := hsup_zero {1, 2, 4, 5} (Or.inr (Or.inr (Or.inr (by decide))))
    linear_combination h - ha - hb
  have hg015 : g {0, 1, 5} = 0 := by
    have h := hk1_3 {0, 1} (by decide)
    have h012 : g {0, 1, 2} = 0 := hsup_zero {0, 1, 2} (Or.inl (by decide))
    have e1 : insert (2 : Fin 6) ({0, 1} : Finset (Fin 6)) = {0, 1, 2} := by decide
    have e2 : insert (4 : Fin 6) ({0, 1} : Finset (Fin 6)) = {0, 1, 4} := by decide
    have e3 : insert (5 : Fin 6) ({0, 1} : Finset (Fin 6)) = {0, 1, 5} := by decide
    rw [e1, e2, e3] at h; linear_combination h - h012 - hg014
  have hg145 : g {1, 4, 5} = 0 := by
    have h' := hk1_1 {1, 5} (by decide)
    have h135 : g {1, 3, 5} = 0 := hsup_zero {1, 3, 5} (Or.inr (Or.inr (Or.inl (by decide))))
    have e1 : insert (0 : Fin 6) ({1, 5} : Finset (Fin 6)) = {0, 1, 5} := by decide
    have e2 : insert (3 : Fin 6) ({1, 5} : Finset (Fin 6)) = {1, 3, 5} := by decide
    have e3 : insert (4 : Fin 6) ({1, 5} : Finset (Fin 6)) = {1, 4, 5} := by decide
    rw [e1, e2, e3] at h'; linear_combination h' - hg015 - h135
  have hg045 : g {0, 4, 5} = 0 := by
    have h' := hk1_0 {4, 5} (by decide)
    have h245 : g {2, 4, 5} = 0 := hsup_zero {2, 4, 5} (Or.inr (Or.inr (Or.inr (by decide))))
    have e1 : insert (0 : Fin 6) ({4, 5} : Finset (Fin 6)) = {0, 4, 5} := by decide
    have e2 : insert (1 : Fin 6) ({4, 5} : Finset (Fin 6)) = {1, 4, 5} := by decide
    have e3 : insert (2 : Fin 6) ({4, 5} : Finset (Fin 6)) = {2, 4, 5} := by decide
    rw [e1, e2, e3] at h'; linear_combination h' - hg145 - h245
  have hg035 : g {0, 3, 5} = 0 := by
    have h2 := hk2_1 {5} (by decide)
    have h345 : g {3, 4, 5} = 0 := hdisj_zero {3, 4, 5} (Or.inl (by decide))
    have e1 : insert (0 : Fin 6) (insert (3 : Fin 6) ({5} : Finset (Fin 6))) = {0, 3, 5} := by decide
    have e2 : insert (0 : Fin 6) (insert (4 : Fin 6) ({5} : Finset (Fin 6))) = {0, 4, 5} := by decide
    have e3 : insert (3 : Fin 6) (insert (4 : Fin 6) ({5} : Finset (Fin 6))) = {3, 4, 5} := by decide
    rw [e1, e2, e3] at h2; linear_combination h2 - hg045 - h345
  have hg235 : g {2, 3, 5} = 0 := by
    have h' := hk1_0 {3, 5} (by decide)
    have h135 : g {1, 3, 5} = 0 := hsup_zero {1, 3, 5} (Or.inr (Or.inr (Or.inl (by decide))))
    have e1 : insert (0 : Fin 6) ({3, 5} : Finset (Fin 6)) = {0, 3, 5} := by decide
    have e2 : insert (1 : Fin 6) ({3, 5} : Finset (Fin 6)) = {1, 3, 5} := by decide
    have e3 : insert (2 : Fin 6) ({3, 5} : Finset (Fin 6)) = {2, 3, 5} := by decide
    rw [e1, e2, e3] at h'; linear_combination h' - hg035 - h135
  have hg025 : g {0, 2, 5} = 0 := by
    have h' := hk1_1 {2, 5} (by decide)
    have h245 : g {2, 4, 5} = 0 := hsup_zero {2, 4, 5} (Or.inr (Or.inr (Or.inr (by decide))))
    have e1 : insert (0 : Fin 6) ({2, 5} : Finset (Fin 6)) = {0, 2, 5} := by decide
    have e2 : insert (3 : Fin 6) ({2, 5} : Finset (Fin 6)) = {2, 3, 5} := by decide
    have e3 : insert (4 : Fin 6) ({2, 5} : Finset (Fin 6)) = {2, 4, 5} := by decide
    rw [e1, e2, e3] at h'; linear_combination h' - hg235 - h245
  have hg023 : g {0, 2, 3} = 0 := by
    have h' := hk1_2 {0, 2} (by decide)
    have h012 : g {0, 1, 2} = 0 := hsup_zero {0, 1, 2} (Or.inl (by decide))
    have e1 : insert (1 : Fin 6) ({0, 2} : Finset (Fin 6)) = {0, 1, 2} := by decide
    have e2 : insert (3 : Fin 6) ({0, 2} : Finset (Fin 6)) = {0, 2, 3} := by decide
    have e3 : insert (5 : Fin 6) ({0, 2} : Finset (Fin 6)) = {0, 2, 5} := by decide
    rw [e1, e2, e3] at h'; linear_combination h' - h012 - hg025
  have hg124 : g {1, 2, 4} = 0 := by
    have h2 := hk2_0 {4} (by decide)
    have h024 : g {0, 2, 4} = 0 := hdisj_zero {0, 2, 4} (Or.inr (Or.inr (Or.inl (by decide))))
    have e1 : insert (0 : Fin 6) (insert (1 : Fin 6) ({4} : Finset (Fin 6))) = {0, 1, 4} := by decide
    have e2 : insert (0 : Fin 6) (insert (2 : Fin 6) ({4} : Finset (Fin 6))) = {0, 2, 4} := by decide
    have e3 : insert (1 : Fin 6) (insert (2 : Fin 6) ({4} : Finset (Fin 6))) = {1, 2, 4} := by decide
    rw [e1, e2, e3] at h2; linear_combination h2 - hg014 - h024
  have hg134 : g {1, 3, 4} = 0 := by
    have h2 := hk2_2 {4} (by decide)
    have h345 : g {3, 4, 5} = 0 := hdisj_zero {3, 4, 5} (Or.inl (by decide))
    have e1 : insert (1 : Fin 6) (insert (3 : Fin 6) ({4} : Finset (Fin 6))) = {1, 3, 4} := by decide
    have e2 : insert (1 : Fin 6) (insert (5 : Fin 6) ({4} : Finset (Fin 6))) = {1, 4, 5} := by decide
    have e3 : insert (3 : Fin 6) (insert (5 : Fin 6) ({4} : Finset (Fin 6))) = {3, 4, 5} := by decide
    rw [e1, e2, e3] at h2; linear_combination h2 - hg145 - h345
  have hg234 : g {2, 3, 4} = 0 := by
    have h' := hk1_0 {3, 4} (by decide)
    have h034 : g {0, 3, 4} = 0 := hsup_zero {0, 3, 4} (Or.inr (Or.inl (by decide)))
    have e1 : insert (0 : Fin 6) ({3, 4} : Finset (Fin 6)) = {0, 3, 4} := by decide
    have e2 : insert (1 : Fin 6) ({3, 4} : Finset (Fin 6)) = {1, 3, 4} := by decide
    have e3 : insert (2 : Fin 6) ({3, 4} : Finset (Fin 6)) = {2, 3, 4} := by decide
    rw [e1, e2, e3] at h'; linear_combination h' - h034 - hg134
  have hg123 : g {1, 2, 3} = 0 := by
    have h' := hk1_3 {1, 3} (by decide)
    have h135 : g {1, 3, 5} = 0 := hsup_zero {1, 3, 5} (Or.inr (Or.inr (Or.inl (by decide))))
    have e1 : insert (2 : Fin 6) ({1, 3} : Finset (Fin 6)) = {1, 2, 3} := by decide
    have e2 : insert (4 : Fin 6) ({1, 3} : Finset (Fin 6)) = {1, 3, 4} := by decide
    have e3 : insert (5 : Fin 6) ({1, 3} : Finset (Fin 6)) = {1, 3, 5} := by decide
    rw [e1, e2, e3] at h'; linear_combination h' - hg134 - h135
  intro S
  by_cases h1 : Disjoint ({0, 1, 2} : Finset (Fin 6)) S ∨ Disjoint ({0, 3, 4} : Finset (Fin 6)) S ∨
      Disjoint ({1, 3, 5} : Finset (Fin 6)) S ∨ Disjoint ({2, 4, 5} : Finset (Fin 6)) S
  · exact hdisj_zero S h1
  · by_cases h2 : ({0, 1, 2} : Finset (Fin 6)) ⊆ S ∨ ({0, 3, 4} : Finset (Fin 6)) ⊆ S ∨
        ({1, 3, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 4, 5} : Finset (Fin 6)) ⊆ S
    · exact hsup_zero S h2
    · rcases fin6_subset_cases S h1 h2 with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Standalone `k = 0` block vanishing helper (opaque `G` avoids `whnf` unfolding). -/
private theorem block_k0 [Infinite K] {G : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, G.degreeOf i ≤ 1)
    (B U : Finset (Fin 6))
    (hvan : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ B then t else w i) G = 0)
    (hU : Disjoint B U) : G.coeff (sqExp6 U) = 0 := by
  have h := block_coeff_sum_eq_zero hMA B hvan 0 U hU
  have hf : B.powerset.filter (fun R ↦ R.card = 0) = {∅} := by
    ext R; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset B, h⟩⟩
  rw [hf, Finset.sum_singleton, Finset.empty_union] at h
  exact h

/-- Standalone `k = 3` block vanishing helper (opaque `G`). -/
private theorem block_k3 [Infinite K] {G : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, G.degreeOf i ≤ 1)
    (B U : Finset (Fin 6)) (hcard : B.card = 3)
    (hvan : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ B then t else w i) G = 0)
    (hU : Disjoint B U) : G.coeff (sqExp6 (B ∪ U)) = 0 := by
  have h := block_coeff_sum_eq_zero hMA B hvan 3 U hU
  have hf : B.powerset.filter (fun R ↦ R.card = 3) = {B} := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hrc⟩; exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · rintro rfl; exact ⟨Finset.Subset.refl _, hcard⟩
  rw [hf, Finset.sum_singleton] at h
  exact h

/-- Standalone `k = 1` block sum helper (opaque `G`). -/
private theorem block_k1 [Infinite K] {G : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, G.degreeOf i ≤ 1)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : Finset (Fin 6))
    (hvan : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({a, b, c} : Finset (Fin 6)) then t else w i) G = 0)
    (hU : Disjoint ({a, b, c} : Finset (Fin 6)) U) :
    G.coeff (sqExp6 (insert a U)) + G.coeff (sqExp6 (insert b U)) + G.coeff (sqExp6 (insert c U)) = 0 := by
  have h := block_coeff_sum_eq_zero hMA {a, b, c} hvan 1 U hU
  have hf : ({a, b, c} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 1) = {{a}, {b}, {c}} := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_one, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, x, rfl⟩
      have hx : x ∈ ({a, b, c} : Finset (Fin 6)) := hsub (Finset.mem_singleton_self x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> refine ⟨?_, _, rfl⟩ <;> simp
  rw [hf, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at h
  simpa [Finset.singleton_union, add_assoc] using h

/-- Standalone `k = 2` block sum helper (opaque `G`). -/
private theorem block_k2 [Infinite K] {G : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, G.degreeOf i ≤ 1)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : Finset (Fin 6))
    (hvan : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({a, b, c} : Finset (Fin 6)) then t else w i) G = 0)
    (hU : Disjoint ({a, b, c} : Finset (Fin 6)) U) :
    G.coeff (sqExp6 (insert a (insert b U))) + G.coeff (sqExp6 (insert a (insert c U))) +
      G.coeff (sqExp6 (insert b (insert c U))) = 0 := by
  have h := block_coeff_sum_eq_zero hMA {a, b, c} hvan 2 U hU
  have hf : ({a, b, c} : Finset (Fin 6)).powerset.filter (fun R ↦ R.card = 2) =
      {{a, b}, {a, c}, {b, c}} := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hrc⟩
      by_cases ha : a ∈ R
      · by_cases hb : b ∈ R
        · left; exact (Finset.eq_of_subset_of_card_le
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [Finset.card_pair hab]; omega)).symm
        · right; left
          have hc : c ∈ R := by
            by_contra hnc
            have hle : R ⊆ {a} := fun x hx ↦ by
              have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl
              · rfl
              · exact absurd hx hb
              · exact absurd hx hnc
            have := Finset.card_le_card hle; simp at this; omega
          exact (Finset.eq_of_subset_of_card_le
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [Finset.card_pair hac]; omega)).symm
      · right; right
        have hsub' : R ⊆ {b, c} := fun x hx ↦ by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd hx ha
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact Finset.eq_of_subset_of_card_le hsub' (by rw [Finset.card_pair hbc]; omega)
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto, Finset.card_pair hab⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto, Finset.card_pair hac⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto, Finset.card_pair hbc⟩
  have hne1 : ({a, b} : Finset (Fin 6)) ≠ {a, c} := fun heq ↦ by
    have : b ∈ ({a, c} : Finset (Fin 6)) := heq ▸ by simp
    simp [hab.symm, hbc] at this
  have hne2 : ({a, b} : Finset (Fin 6)) ≠ {b, c} := fun heq ↦ by
    have : a ∈ ({b, c} : Finset (Fin 6)) := heq ▸ by simp
    simp [hab, hac] at this
  have hne3 : ({a, c} : Finset (Fin 6)) ≠ {b, c} := fun heq ↦ by
    have : a ∈ ({b, c} : Finset (Fin 6)) := heq ▸ by simp
    simp [hab, hac] at this
  rw [hf, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton] at h
  simpa [Finset.insert_union, Finset.singleton_union, add_assoc] using h

/-- **Four-Block Unique Cubic Rigidity Theorem (`eq_C_mul_omega6_of_fourBlocks`):**
Over ANY infinite field `K`, every multiaffine polynomial `F : MvPolynomial (Fin 6) K` vanishing on
all four `S₁`-blocks `{0,1,2}`, `{0,3,4}`, `{1,3,5}`, `{2,4,5}` is `C c * omega6Poly`! -/
theorem eq_C_mul_omega6_of_fourBlocks [Infinite K] {F : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, F.degreeOf i ≤ 1)
    (h0 : ∀ t w3 w4 w5 : K, eval ![t, t, t, w3, w4, w5] F = 0)
    (h1 : ∀ t w1 w2 w5 : K, eval ![t, w1, w2, t, t, w5] F = 0)
    (h2 : ∀ t w0 w2 w4 : K, eval ![w0, t, w2, t, w4, t] F = 0)
    (h3 : ∀ t w0 w1 w3 : K, eval ![w0, w1, t, w3, t, t] F = 0) :
    ∃ c : K, F = C c * omega6Poly := by
  classical
  let c : K := F.coeff (sqExp6 {0, 1, 4})
  let G : MvPolynomial (Fin 6) K := F - C c * omega6Poly
  refine ⟨c, sub_eq_zero.mp ?_⟩
  change G = 0
  have hGMA : ∀ i : Fin 6, G.degreeOf i ≤ 1 := fun i ↦
    (degreeOf_sub_le i _ _).trans (max_le (hMA i)
      ((degreeOf_mul_le i (C c) omega6Poly).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_omega6Poly_le_one i)))
  have hB0 : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({0, 1, 2} : Finset (Fin 6)) then t else w i) G = 0 := by
    intro t w
    have hv : (fun i : Fin 6 ↦ if i ∈ ({0, 1, 2} : Finset (Fin 6)) then t else w i) =
        ![t, t, t, w 3, w 4, w 5] := by funext i; fin_cases i <;> rfl
    rw [hv, map_sub, map_mul, eval_C, h0, eval_omega6Poly_block0, mul_zero, sub_zero]
  have hB1 : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({0, 3, 4} : Finset (Fin 6)) then t else w i) G = 0 := by
    intro t w
    have hv : (fun i : Fin 6 ↦ if i ∈ ({0, 3, 4} : Finset (Fin 6)) then t else w i) =
        ![t, w 1, w 2, t, t, w 5] := by funext i; fin_cases i <;> rfl
    rw [hv, map_sub, map_mul, eval_C, h1, eval_omega6Poly_block1, mul_zero, sub_zero]
  have hB2 : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({1, 3, 5} : Finset (Fin 6)) then t else w i) G = 0 := by
    intro t w
    have hv : (fun i : Fin 6 ↦ if i ∈ ({1, 3, 5} : Finset (Fin 6)) then t else w i) =
        ![w 0, t, w 2, t, w 4, t] := by funext i; fin_cases i <;> rfl
    rw [hv, map_sub, map_mul, eval_C, h2, eval_omega6Poly_block2, mul_zero, sub_zero]
  have hB3 : ∀ (t : K) (w : Fin 6 → K), eval (fun i ↦ if i ∈ ({2, 4, 5} : Finset (Fin 6)) then t else w i) G = 0 := by
    intro t w
    have hv : (fun i : Fin 6 ↦ if i ∈ ({2, 4, 5} : Finset (Fin 6)) then t else w i) =
        ![w 0, w 1, t, w 3, t, t] := by funext i; fin_cases i <;> rfl
    rw [hv, map_sub, map_mul, eval_C, h3, eval_omega6Poly_block3, mul_zero, sub_zero]
  have hg014 : G.coeff (sqExp6 {0, 1, 4}) = 0 := by
    show (F - C c * omega6Poly).coeff (sqExp6 {0, 1, 4}) = 0
    rw [sub_eq_add_neg F _, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg]
    change F.coeff (sqExp6 {0, 1, 4}) + -(C c * omega6Poly).coeff (sqExp6 {0, 1, 4}) = 0
    rw [coeff_C_mul, coeff_omega6Poly_014, mul_one]; exact add_neg_cancel _
  have hdisj_zero (S : Finset (Fin 6)) :
      (Disjoint ({0, 1, 2} : Finset (Fin 6)) S ∨ Disjoint ({0, 3, 4} : Finset (Fin 6)) S ∨
       Disjoint ({1, 3, 5} : Finset (Fin 6)) S ∨ Disjoint ({2, 4, 5} : Finset (Fin 6)) S) →
      G.coeff (sqExp6 S) = 0 := by
    rintro (h | h | h | h)
    · exact block_k0 hGMA {0, 1, 2} S hB0 h
    · exact block_k0 hGMA {0, 3, 4} S hB1 h
    · exact block_k0 hGMA {1, 3, 5} S hB2 h
    · exact block_k0 hGMA {2, 4, 5} S hB3 h
  have hsup_zero (S : Finset (Fin 6)) :
      (({0, 1, 2} : Finset (Fin 6)) ⊆ S ∨ ({0, 3, 4} : Finset (Fin 6)) ⊆ S ∨
       ({1, 3, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 4, 5} : Finset (Fin 6)) ⊆ S) →
      G.coeff (sqExp6 S) = 0 := by
    rintro (h | h | h | h)
    · have heq : ({0, 1, 2} : Finset (Fin 6)) ∪ (S \ {0, 1, 2}) = S := Finset.union_sdiff_of_subset h
      rw [← heq]; exact block_k3 hGMA {0, 1, 2} (S \ {0, 1, 2}) (by decide) hB0 Finset.disjoint_sdiff
    · have heq : ({0, 3, 4} : Finset (Fin 6)) ∪ (S \ {0, 3, 4}) = S := Finset.union_sdiff_of_subset h
      rw [← heq]; exact block_k3 hGMA {0, 3, 4} (S \ {0, 3, 4}) (by decide) hB1 Finset.disjoint_sdiff
    · have heq : ({1, 3, 5} : Finset (Fin 6)) ∪ (S \ {1, 3, 5}) = S := Finset.union_sdiff_of_subset h
      rw [← heq]; exact block_k3 hGMA {1, 3, 5} (S \ {1, 3, 5}) (by decide) hB2 Finset.disjoint_sdiff
    · have heq : ({2, 4, 5} : Finset (Fin 6)) ∪ (S \ {2, 4, 5}) = S := Finset.union_sdiff_of_subset h
      rw [← heq]; exact block_k3 hGMA {2, 4, 5} (S \ {2, 4, 5}) (by decide) hB3 Finset.disjoint_sdiff
  have hall : ∀ S : Finset (Fin 6), G.coeff (sqExp6 S) = 0 :=
    zero_of_fourBlocks_coeff (fun S ↦ G.coeff (sqExp6 S)) hg014 hdisj_zero hsup_zero
      (fun U hU ↦ block_k1 hGMA 0 1 2 (by decide) (by decide) (by decide) U hB0 hU)
      (fun U hU ↦ block_k1 hGMA 0 3 4 (by decide) (by decide) (by decide) U hB1 hU)
      (fun U hU ↦ block_k1 hGMA 1 3 5 (by decide) (by decide) (by decide) U hB2 hU)
      (fun U hU ↦ block_k1 hGMA 2 4 5 (by decide) (by decide) (by decide) U hB3 hU)
      (fun U hU ↦ block_k2 hGMA 0 1 2 (by decide) (by decide) (by decide) U hB0 hU)
      (fun U hU ↦ block_k2 hGMA 0 3 4 (by decide) (by decide) (by decide) U hB1 hU)
      (fun U hU ↦ block_k2 hGMA 1 3 5 (by decide) (by decide) (by decide) U hB2 hU)
  rw [eq_sum_sqExp6_of_multiaffine hGMA]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [hall S, map_zero, zero_mul]

end Omega6

end IntegrableSystems.BHCC.GlobalO1LevelInf