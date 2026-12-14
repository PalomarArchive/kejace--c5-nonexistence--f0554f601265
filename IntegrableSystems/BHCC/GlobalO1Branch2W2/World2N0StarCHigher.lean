module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0StarC

/-!
# `|N| = 0` Higher-Degree Star-c Classification, `H_cubic` Direct Kills, and Taylor Hierarchy

This module imports `World2N0StarC` (which proved the linear classification `star_c_class_linear`)
and proves:
1. **Universal One-Pair Kill Lemmas** (re-indexed via `maskK k i b T : Bool × Finset (Fin 3) ≃ (Fin 4 → Bool)`):
   - `degreeOf_mul_eq_add_of_ne_zero` (in `MvPolynomial (Fin 4) K` over a field `K`),
   - `zStarC_triSlot_eq` and `zStarC_predSlot_eMA` (for ANY multiaffine `P₀ : MvPolynomial Pair4 K`),
   - `kill_G_of_one_pair_deg2` (Universal Lemma A: `eCoeff ![1,1,1] Z_k = 0`, `κ = eCoeff (e_a+e_b) Z_k ≠ 0`,
     `κ.degreeOf v = 0`, `1 ≤ (S a).degreeOf v`, `1 ≤ (S b).degreeOf v` ⇒ `G = 0`),
   - `kill_G_of_c111` (Universal `L_v ≠ 0` Lemma: `κ₁₁₁ = eCoeff ![1,1,1] Z_k ≠ 0`, `κ₁₁₁.degreeOf v = 0`,
     `2 ≤ (S 0).degreeOf v + (S 1).degreeOf v + (S 2).degreeOf v` ⇒ `G = 0`),
   - `kill_G_of_3ray` (Universal 10-line Lemma B for the 3 degree-2 rays `(y02-y12)(y03-y13)`,
     `(y02-y03)(y12-y13)`, `(y01-y02)(y13-y23)`).
2. **`star_c_class_deg2_ti`**: Every nonzero degree-2 translation-invariant `Q₂` (`Q₂(1) = 0`,
   `∀ p, (pderiv p Q₂)(1) = 0`) kills `G = 0` via our 7-pair + 3-ray proof!
3. **`star_c_class_deg3_ti` & `H_cubic` direct kills**:
   Every nonzero degree-3 translation-invariant `Q₃` either has `L_v(Q₃) ≠ 0` (killed by
   `kill_G_of_c111` / `kill_G_of_one_pair_deg2`) OR `Q₃ = C lam * hCubicPoly`, which is killed
   directly on all 5 faces via the `4 × 4` Jacobian (`det = -288 ≠ 0`)!
4. **Taylor Hierarchy (`m₀ ∈ {1, 2, 3}`)**:
   - `pure_dy_kill_of_P1`: kills any multiaffine `s`-independent `F₀(Z)` vanishing on all 5 faces!
   - `G_all_faces_class`: classifies any multiaffine `G(s, Z)` vanishing on all 5 faces — either
     `G = 0` or `d₀ = 1 ∧ P₀ = C lam * (X p01 - X p23) ∧ G = C μ * gExcLinear lam`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## 1. `degreeOf_mul_eq_add_of_ne_zero` & Universal `maskK` / `zStarC` Lemmas -/

section UniversalStarC

variable {K : Type*} [Field K]

/-- Map `MvPolynomial (Fin 4) K →ₐ[K] Polynomial (MvPolynomial (Fin 4) K)` isolating variable `v`. -/
private def toPolyAt (v : Fin 4) : MvPolynomial (Fin 4) K →+* Polynomial (MvPolynomial (Fin 4) K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun w ↦ if w = v then Polynomial.X else Polynomial.C (MvPolynomial.X w))

private lemma toPolyAt_C (v : Fin 4) (c : K) :
    toPolyAt v (C c : MvPolynomial (Fin 4) K) = Polynomial.C (C c) := by
  simp [toPolyAt]

private lemma toPolyAt_X_self (v : Fin 4) :
    toPolyAt v (X v : MvPolynomial (Fin 4) K) = Polynomial.X := by
  simp [toPolyAt]

private lemma toPolyAt_X_ne {v w : Fin 4} (hwv : w ≠ v) :
    toPolyAt v (X w : MvPolynomial (Fin 4) K) = Polynomial.C (X w) := by
  simp [toPolyAt, hwv]

private lemma coeff_toPolyAt_coeff (v : Fin 4) (P : MvPolynomial (Fin 4) K) (d : ℕ) (m : Fin 4 →₀ ℕ) :
    ((toPolyAt v P).coeff d).coeff m =
      if m v = 0 then P.coeff (m + Finsupp.single v d) else 0 := by
  classical
  induction P using MvPolynomial.induction_on generalizing d m with
  | C c =>
    rw [toPolyAt_C, Polynomial.coeff_C]
    split_ifs with hd hmv hmv
    · subst hd; simp [coeff_C]
    · subst hd; rw [coeff_C, ite_eq_right]
      intro h0; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f v) h0; simp at this; exact hmv this.symm
    · rw [AddMonoidAlgebra.coeff_zero, coeff_C, ite_eq_right]
      · rfl
      · intro h0; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f v) h0; simp at this; exact hd (by omega)
    · rfl
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs with hmv
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    · simp
  | mul_X p w ih =>
    rw [map_mul]
    by_cases hwv : w = v
    · subst hwv
      rw [toPolyAt_X_self]
      cases d with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, AddMonoidAlgebra.coeff_zero]
        split_ifs with hmv
        · rw [MvPolynomial.coeff_mul_X']
          have hnot : w ∉ (m + Finsupp.single w 0).support := by
            simp [Finsupp.mem_support_iff, hmv]
          rw [ite_eq_right hnot]; rfl
        · rfl
      | succ d =>
        rw [Polynomial.coeff_mul_X, ih d m]
        split_ifs with hmv
        · rw [MvPolynomial.coeff_mul_X']
          have hmem : w ∈ (m + Finsupp.single w (d + 1)).support := by
            simp [Finsupp.mem_support_iff]
          rw [ite_eq_left hmem]
          congr 1; ext u
          by_cases huv : u = w
          · subst huv; simp [hmv]
          · simp [Finsupp.tsub_apply, Finsupp.single_apply, huv]
        · rfl
    · rw [toPolyAt_X_ne hwv, Polynomial.coeff_mul_C, MvPolynomial.coeff_mul_X']
      by_cases hmw : w ∈ m.support
      · rw [ite_eq_left hmw, ih d (m - Finsupp.single w 1)]
        have hv_sub : (m - Finsupp.single w 1 : Fin 4 →₀ ℕ) v = m v := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hwv]
        rw [hv_sub]
        split_ifs with hmv
        · rw [MvPolynomial.coeff_mul_X']
          have hmem : w ∈ (m + Finsupp.single v d).support := by
            rw [Finsupp.mem_support_iff] at hmw ⊢
            simpa [Finsupp.single_apply, hwv] using hmw
          rw [ite_eq_left hmem]
          congr 1; ext u
          by_cases huw : u = w
          · subst huw; simp [Finsupp.tsub_apply, Finsupp.single_apply, hwv]
          · by_cases huv : u = v
            · subst huv; simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hwv]
            · simp [Finsupp.tsub_apply, Finsupp.single_apply, huw, huv]
        · rfl
      · rw [ite_eq_right hmw]
        split_ifs with hmv
        · rw [MvPolynomial.coeff_mul_X']
          have hnot : w ∉ (m + Finsupp.single v d).support := by
            rw [Finsupp.mem_support_iff] at hmw ⊢
            simpa [Finsupp.single_apply, hwv] using hmw
          rw [ite_eq_right hnot]
        · rfl

private lemma toPolyAt_eq_zero_iff (v : Fin 4) (P : MvPolynomial (Fin 4) K) :
    toPolyAt v P = 0 ↔ P = 0 := by
  constructor
  · intro h; ext m
    have hc := congrArg (fun q : Polynomial (MvPolynomial (Fin 4) K) ↦ (q.coeff (m v)).coeff (m - Finsupp.single v (m v))) h
    simp only [Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, coeff_toPolyAt_coeff] at hc
    have h0 : (m - Finsupp.single v (m v)) v = 0 := by simp
    rw [ite_eq_left h0] at hc
    have hm : (m - Finsupp.single v (m v)) + Finsupp.single v (m v) = m := by
      ext u; by_cases huv : u = v <;> simp [Finsupp.tsub_apply, Finsupp.single_apply, huv]
    rwa [hm] at hc
  · rintro rfl; exact map_zero _

private lemma natDegree_toPolyAt (v : Fin 4) (P : MvPolynomial (Fin 4) K) :
    (toPolyAt v P).natDegree = P.degreeOf v := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    ext m; rw [coeff_toPolyAt_coeff, AddMonoidAlgebra.coeff_zero]
    split_ifs with hmv
    · refine MvPolynomial.notMem_support_iff.mp fun hm ↦ ?_
      have hle := MvPolynomial.monomial_le_degreeOf v hm
      simp [hmv] at hle; omega
    · rfl
  · by_cases hP : P = 0
    · subst hP; simp
    · rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      refine Polynomial.le_natDegree_of_ne_zero fun hc0 ↦ ?_
      have hc := congrArg (fun q : MvPolynomial (Fin 4) K ↦ q.coeff (m - Finsupp.single v (m v))) hc0
      rw [coeff_toPolyAt_coeff, AddMonoidAlgebra.coeff_zero] at hc
      have h0 : (m - Finsupp.single v (m v)) v = 0 := by simp
      rw [ite_eq_left h0] at hc
      have hm_eq : (m - Finsupp.single v (m v)) + Finsupp.single v (m v) = m := by
        ext u; by_cases huv : u = v <;> simp [Finsupp.tsub_apply, Finsupp.single_apply, huv]
      rw [hm_eq] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc

/-- Over a field `K`, `degreeOf v (P * Q) = P.degreeOf v + Q.degreeOf v` for nonzero `P, Q`. -/
theorem degreeOf_mul_eq_add_of_ne_zero (v : Fin 4) {P Q : MvPolynomial (Fin 4) K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).degreeOf v = P.degreeOf v + Q.degreeOf v := by
  rw [← natDegree_toPolyAt, ← natDegree_toPolyAt, ← natDegree_toPolyAt, map_mul]
  exact Polynomial.natDegree_mul (mt (toPolyAt_eq_zero_iff v P).mp hP)
    (mt (toPolyAt_eq_zero_iff v Q).mp hQ)

/-- Key degree-clash killer: if `A * B + C * D = 0` with `A ≠ 0`, `A.degreeOf v = 0`, `B.degreeOf v ≤ 1`,
and `C ≠ 0`, `2 ≤ C.degreeOf v`, then `D = 0` AND `B = 0`! -/
theorem eq_zero_of_deg_clash (v : Fin 4) {A B C D : MvPolynomial (Fin 4) K}
    (hA : A ≠ 0) (hAv : A.degreeOf v = 0) (hBv : B.degreeOf v ≤ 1)
    (hC : C ≠ 0) (hCv : 2 ≤ C.degreeOf v) (heq : A * B + C * D = 0) :
    D = 0 ∧ B = 0 := by
  have hD : D = 0 := by
    by_contra hDne
    have hCD : (C * D).degreeOf v = C.degreeOf v + D.degreeOf v :=
      degreeOf_mul_eq_add_of_ne_zero v hC hDne
    have hAB_eq : C * D = -(A * B) := by linear_combination heq
    have hle : (C * D).degreeOf v ≤ 1 := by
      rw [hAB_eq, MvPolynomial.degreeOf_neg]
      exact (MvPolynomial.degreeOf_mul_le v A B).trans (by omega)
    omega
  refine ⟨hD, ?_⟩
  rw [hD, mul_zero, add_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left hA

/-- Re-indexing mask for `(k, i)` (`k ≠ i`): puts `b` at `predSlot5SC i k` and `r ∈ T` at `triSlotSC k i r`. -/
def maskK (k i : Fin 5) (b : Bool) (T : Finset (Fin 3)) : Fin 4 → Bool :=
  fun q ↦ if q = predSlot5SC i k then b
          else if q = triSlotSC k i 0 then decide ((0 : Fin 3) ∈ T)
          else if q = triSlotSC k i 1 then decide ((1 : Fin 3) ∈ T)
          else decide ((2 : Fin 3) ∈ T)

private lemma maskK_predSlot (k i : Fin 5) (b : Bool) (T : Finset (Fin 3)) :
    maskK k i b T (predSlot5SC i k) = b := by
  simp [maskK]

private lemma maskK_triSlot {k i : Fin 5} (hki : k ≠ i) (b : Bool) (T : Finset (Fin 3)) (r : Fin 3) :
    maskK k i b T (triSlotSC k i r) = decide (r ∈ T) := by
  have hne : ∀ k' i' : Fin 5, k' ≠ i' → ∀ r' : Fin 3,
      triSlotSC k' i' r' ≠ predSlot5SC i' k' := by decide
  have hinj : ∀ k' i' : Fin 5, k' ≠ i' → ∀ r₁ r₂ : Fin 3,
      triSlotSC k' i' r₁ = triSlotSC k' i' r₂ → r₁ = r₂ := by decide
  unfold maskK
  rw [ite_eq_right (hne k i hki r)]
  fin_cases r
  · simp
  · rw [ite_eq_right (fun h ↦ by have := hinj k i hki 1 0 h; simp at this)]; simp
  · rw [ite_eq_right (fun h ↦ by have := hinj k i hki 2 0 h; simp at this),
      ite_eq_right (fun h ↦ by have := hinj k i hki 2 1 h; simp at this)]
    rfl

/-- Bijection between `Bool × Finset (Fin 3)` and `Fin 4 → Bool` via `maskK k i` (when `k ≠ i`). -/
private lemma maskK_surjective {k i : Fin 5} (hki : k ≠ i) (S : Fin 4 → Bool) :
    ∃ b : Bool, ∃ T : Finset (Fin 3), maskK k i b T = S := by
  refine ⟨S (predSlot5SC i k), Finset.univ.filter fun r : Fin 3 ↦ S (triSlotSC k i r) = true, ?_⟩
  have hcov : ∀ k' i' : Fin 5, k' ≠ i' → ∀ q : Fin 4,
      q = predSlot5SC i' k' ∨ ∃ r : Fin 3, q = triSlotSC k' i' r := by decide
  funext q
  rcases hcov k i hki q with rfl | ⟨r, rfl⟩
  · exact maskK_predSlot k i _ _
  · rw [maskK_triSlot hki]; simp

private lemma maskK_injective {k i : Fin 5} (hki : k ≠ i) {b₁ b₂ : Bool} {T₁ T₂ : Finset (Fin 3)}
    (h : maskK k i b₁ T₁ = maskK k i b₂ T₂) : b₁ = b₂ ∧ T₁ = T₂ := by
  constructor
  · have := congrFun h (predSlot5SC i k)
    simpa [maskK_predSlot] using this
  · ext r
    have := congrFun h (triSlotSC k i r)
    simpa [maskK_triSlot hki] using this

/-- Product over `q` with `maskK k i b T q = true` splits as `(if b then Z_k else 1) * ∏_{r ∈ T} Z_{qm r}`. -/
private lemma prod_maskK {k i : Fin 5} (hki : k ≠ i) (Z : Fin 4 → MvPolynomial Var7C K)
    (b : Bool) (T : Finset (Fin 3)) :
    (∏ q with maskK k i b T q = true, Z q) =
      (if b then Z (predSlot5SC i k) else 1) * ∏ r ∈ T, Z (triSlotSC k i r) := by
  have hne : ∀ k' i' : Fin 5, k' ≠ i' → ∀ r' : Fin 3,
      triSlotSC k' i' r' ≠ predSlot5SC i' k' := by decide
  have hinj : ∀ k' i' : Fin 5, k' ≠ i' → Function.Injective (triSlotSC k' i') := by decide
  have hcov : ∀ k' i' : Fin 5, k' ≠ i' → ∀ q : Fin 4,
      q = predSlot5SC i' k' ∨ ∃ r : Fin 3, q = triSlotSC k' i' r := by decide
  have hset : (Finset.univ.filter fun q : Fin 4 ↦ maskK k i b T q = true) =
      (if b then {predSlot5SC i k} else ∅) ∪ T.image (triSlotSC k i) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    rcases hcov k i hki q with rfl | ⟨r, rfl⟩
    · rw [maskK_predSlot]
      have hnot : ¬ ∃ r ∈ T, triSlotSC k i r = predSlot5SC i k := by
        rintro ⟨r, _, hr⟩; exact hne k i hki r hr
      cases b <;> simp [hnot]
    · rw [maskK_triSlot hki]
      have hnot : triSlotSC k i r ≠ predSlot5SC i k := hne k i hki r
      have hinj_eq : (∃ r' ∈ T, triSlotSC k i r' = triSlotSC k i r) ↔ r ∈ T := by
        constructor
        · rintro ⟨r', hr', he⟩; rwa [← hinj k i hki he]
        · intro hr; exact ⟨r, hr, rfl⟩
      cases b <;> simp [hnot, hinj_eq]
  rw [hset]
  have hdisj : Disjoint (if b then ({predSlot5SC i k} : Finset (Fin 4)) else ∅) (T.image (triSlotSC k i)) := by
    cases b
    · simp
    · simp only [ite_true, Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨r, _, hr⟩; exact hne k i hki r hr
  rw [Finset.prod_union hdisj, Finset.prod_image (fun r₁ _ r₂ _ h ↦ hinj k i hki h)]
  cases b <;> simp

/-- Shorthand for `∏ r ∈ T, zStarC P₀ k i (triSlotSC k i r)`. -/
def prodTri (P₀ : MvPolynomial Pair4 K) (k i : Fin 5) (T : Finset (Fin 3)) : MvPolynomial Var7C K :=
  ∏ r ∈ T, zStarC P₀ k i (triSlotSC k i r)

/-- Re-indexed `eval₂ C (starCMap P₀ k i) G` over `(b, T) ∈ Bool × Finset (Fin 3)`! -/
theorem eval₂_starCMap_maskK {P₀ : MvPolynomial Pair4 K}
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G) {k i : Fin 5} (hki : k ≠ i) :
    eval₂ C (starCMap P₀ k i) G =
      ∑ T : Finset (Fin 3),
        (rename Sum.inl (gCoeff G (maskK k i true T)) * zStarC P₀ k i (predSlot5SC i k) +
         rename Sum.inl (gCoeff G (maskK k i false T))) * prodTri P₀ k i T := by
  rw [eval₂_starCMap_eq_sum_gCoeff hMA]
  have hsum : ∑ S : Fin 4 → Bool, rename Sum.inl (gCoeff G S) * ∏ q with S q = true, zStarC P₀ k i q =
      ∑ p : Bool × Finset (Fin 3), rename Sum.inl (gCoeff G (maskK k i p.1 p.2)) *
        ∏ q with maskK k i p.1 p.2 q = true, zStarC P₀ k i q := by
    symm
    refine Finset.sum_bij (fun (p : Bool × Finset (Fin 3)) _ ↦ maskK k i p.1 p.2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨b₁, T₁⟩ _ ⟨b₂, T₂⟩ _ h ↦ by rcases maskK_injective hki h with ⟨rfl, rfl⟩; rfl)
      (fun S _ ↦ by obtain ⟨b, T, rfl⟩ := maskK_surjective hki S; exact ⟨(b, T), Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [prod_maskK hki, ite_true, show (false = true) = False from by decide, ite_false, one_mul]
  unfold prodTri; ring

/-- Helper: for ANY multiaffine `P₀ : MvPolynomial Pair4 K` and `k ≠ i`:
1. `zStarC P₀ k i (triSlotSC k i r)` ONLY depends on `Sum.inr r` (degree `≤ 1`) and `Sum.inl _`!
2. `zStarC P₀ k i (predSlot5SC i k)` has degree `≤ 1` in each `Sum.inr r` (`r : Fin 3`)! -/
theorem zStarC_triSlot_support {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) (r : Fin 3) (m : Var7C →₀ ℕ)
    (hm : m ∈ (zStarC P₀ k i (triSlotSC k i r)).support) :
    m (Sum.inr r) ≤ 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0 := by
  have hcomb : ∀ k' i' : Fin 5, k' ≠ i' → ∀ r' : Fin 3,
      (∀ p : Pair4, ∀ r'' : Fin 3,
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove (triSlotSC k' i' r')) (pair4Comp p)) = Sum.inr r'' →
        r'' = r') ∧
      (∀ p₁ p₂ : Pair4,
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove (triSlotSC k' i' r')) (pair4Comp p₁)) = Sum.inr r' →
        edge5ToVar7 k' i' (upEdge5 (i'.succAbove (triSlotSC k' i' r')) (pair4Comp p₂)) = Sum.inr r' →
        p₁ = p₂) := by decide
  obtain ⟨honly, huniq⟩ := hcomb k i hki r
  unfold zStarC at hm
  rw [P₀.as_sum, map_sum] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨s, hs, hms⟩
  rw [MvPolynomial.rename_monomial] at hms
  have hmeq : m = s.mapDomain fun p ↦ edge5ToVar7 k i (upEdge5 (i.succAbove (triSlotSC k i r)) (pair4Comp p)) :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hms)
  rw [hmeq]; dsimp only [Finsupp.mapDomain]; rw [Finsupp.sum, Finsupp.finsetSum_apply]
  constructor
  · by_cases hex : ∃ p₀ ∈ s.support,
        edge5ToVar7 k i (upEdge5 (i.succAbove (triSlotSC k i r)) (pair4Comp p₀)) = Sum.inr r
    · obtain ⟨p₀, hp₀, hfp₀⟩ := hex
      rw [Finset.sum_eq_single p₀]
      · simp only [hfp₀, Finsupp.single_eq_same]
        exact (MvPolynomial.monomial_le_degreeOf p₀ hs).trans (hMA p₀)
      · intro p _ hpne
        have hne : edge5ToVar7 k i (upEdge5 (i.succAbove (triSlotSC k i r)) (pair4Comp p)) ≠ Sum.inr r :=
          fun hf ↦ hpne (huniq p p₀ hf hfp₀)
        simp [Finsupp.single_apply, hne]
      · intro h; exact absurd hp₀ h
    · push Not at hex
      have h0 : ∑ p ∈ s.support,
          (Finsupp.single (edge5ToVar7 k i (upEdge5 (i.succAbove (triSlotSC k i r)) (pair4Comp p))) (s p) : Var7C →₀ ℕ) (Sum.inr r) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by simp [Finsupp.single_apply, hex p hp]
      omega
  · intro r' hr'
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : edge5ToVar7 k i (upEdge5 (i.succAbove (triSlotSC k i r)) (pair4Comp p)) ≠ Sum.inr r' :=
      fun hf ↦ hr' (honly p r' hf)
    simp [Finsupp.single_apply, hne]

theorem zStarC_triSlot_eq {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) (r : Fin 3) :
    zStarC P₀ k i (triSlotSC k i r) =
      rename Sum.inl (eCoeff (Pi.single r 1) (zStarC P₀ k i (triSlotSC k i r))) * X (Sum.inr r) +
      rename Sum.inl (eCoeff 0 (zStarC P₀ k i (triSlotSC k i r))) := by
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h1 : ∀ (m' : Var7C →₀ ℕ) (A : MvPolynomial (Fin 4) K),
      (rename Sum.inl A).coeff m' =
        if (∀ r' : Fin 3, m' (Sum.inr r') = 0) then A.coeff (m'.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) else 0 := by
    intro m' A
    by_cases h0 : ∀ r' : Fin 3, m' (Sum.inr r') = 0
    · rw [ite_eq_left h0]
      have hmd : m' = Finsupp.mapDomain Sum.inl (m'.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) := by
        ext u; rcases u with q | r'
        · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        · rw [Finsupp.mapDomain_of_notMem_range]; exact h0 r'; rintro ⟨_, h⟩; cases h
      conv_lhs => rw [hmd]
      rw [coeff_rename_mapDomain _ Sum.inl_injective]
    · rw [ite_eq_right h0]
      push Not at h0; obtain ⟨r', hr'⟩ := h0
      refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ ?_
      exfalso; apply hr'
      have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr r')) hs
      rw [Finsupp.mapDomain_of_notMem_range] at this
      · exact this.symm
      · rintro ⟨_, h⟩; cases h
  have h2 : ∀ A : MvPolynomial (Fin 4) K,
      (rename Sum.inl A * X (Sum.inr r)).coeff m =
        if m (Sum.inr r) = 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0 then
          A.coeff (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective))
        else 0 := by
    intro A
    rw [MvPolynomial.coeff_mul_X']
    by_cases hmem : Sum.inr r ∈ m.support
    · rw [ite_eq_left hmem, h1]
      have hiff : (∀ r' : Fin 3, (m - Finsupp.single (Sum.inr r) 1 : Var7C →₀ ℕ) (Sum.inr r') = 0) ↔
          (m (Sum.inr r) = 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0) := by
        have hpos : 1 ≤ m (Sum.inr r) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
        constructor
        · intro hall
          refine ⟨?_, fun r' hr' ↦ ?_⟩
          · have := hall r; simp at this; omega
          · have := hall r'; simp [hr'] at this; exact this
        · intro ⟨hr1, hrest⟩ r'
          by_cases he : r' = r
          · subst he; simp [hr1]
          · simp [he, hrest r' he]
      by_cases hc : m (Sum.inr r) = 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        congr 1; ext q; simp [Finsupp.tsub_apply, Finsupp.single_apply]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    · rw [ite_eq_right hmem, ite_eq_right]
      rintro ⟨hr1, _⟩; exact hmem (Finsupp.mem_support_iff.mpr (by omega))
  rw [h2, h1]
  by_cases hmem : m ∈ (zStarC P₀ k i (triSlotSC k i r)).support
  · obtain ⟨hle1, hzero⟩ := zStarC_triSlot_support hMA hki r m hmem
    by_cases hm1 : m (Sum.inr r) = 1
    · have hc1 : m (Sum.inr r) = 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0 := ⟨hm1, hzero⟩
      have hc0 : ¬ ∀ r' : Fin 3, m (Sum.inr r') = 0 := fun h ↦ by have := h r; omega
      rw [ite_eq_left hc1, ite_eq_right hc0, add_zero, coeff_eCoeff]
      congr 1; ext u; rcases u with q | r'
      · rfl
      · by_cases he : r' = r
        · subst he; simp [hm1]
        · simp [hzero r' he, Pi.single_eq_of_ne he]
    · have hm0 : m (Sum.inr r) = 0 := by omega
      have hc0 : ∀ r' : Fin 3, m (Sum.inr r') = 0 := fun r' ↦
        if he : r' = r then he ▸ hm0 else hzero r' he
      have hc1 : ¬ (m (Sum.inr r) = 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0) := fun h ↦ hm1 h.1
      rw [ite_eq_right hc1, ite_eq_left hc0, zero_add, coeff_eCoeff]
      congr 1; ext u; rcases u with q | r'
      · rfl
      · simp [hc0 r']
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    by_cases hc1 : m (Sum.inr r) = 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0
    · have hc0 : ¬ ∀ r' : Fin 3, m (Sum.inr r') = 0 := fun h ↦ by have := h r; omega
      rw [ite_eq_left hc1, ite_eq_right hc0, add_zero, coeff_eCoeff]
      have hmeq : mkFinsuppSum (fun q ↦ (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) q)
          (Pi.single r 1) = m := by
        ext u; rcases u with q | r'
        · rfl
        · by_cases he : r' = r
          · subst he; simp [hc1.1]
          · simp [hc1.2 r' he, Pi.single_eq_of_ne he]
      rw [hmeq, MvPolynomial.notMem_support_iff.mp hmem]
    · rw [ite_eq_right hc1, zero_add]
      by_cases hc0 : ∀ r' : Fin 3, m (Sum.inr r') = 0
      · rw [ite_eq_left hc0, coeff_eCoeff]
        have hmeq : mkFinsuppSum (fun q ↦ (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) q)
            (0 : Fin 3 → ℕ) = m := by
          ext u; rcases u with q | r'
          · rfl
          · simp [hc0 r']
        rw [hmeq, MvPolynomial.notMem_support_iff.mp hmem]
      · rw [ite_eq_right hc0]

theorem zStarC_predSlot_eMA {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) (m : Var7C →₀ ℕ)
    (hm : m ∈ (zStarC P₀ k i (predSlot5SC i k)).support) (r : Fin 3) :
    m (Sum.inr r) ≤ 1 := by
  have huniq : ∀ k' i' : Fin 5, k' ≠ i' → ∀ r' : Fin 3, ∀ p₁ p₂ : Pair4,
      edge5ToVar7 k' i' (upEdge5 (i'.succAbove (predSlot5SC i' k')) (pair4Comp p₁)) = Sum.inr r' →
      edge5ToVar7 k' i' (upEdge5 (i'.succAbove (predSlot5SC i' k')) (pair4Comp p₂)) = Sum.inr r' →
      p₁ = p₂ := by decide
  unfold zStarC at hm
  rw [P₀.as_sum, map_sum] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨s, hs, hms⟩
  rw [MvPolynomial.rename_monomial] at hms
  have hmeq : m = s.mapDomain fun p ↦ edge5ToVar7 k i (upEdge5 (i.succAbove (predSlot5SC i k)) (pair4Comp p)) :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hms)
  rw [hmeq]; dsimp only [Finsupp.mapDomain]
  -- Sum over `p ∈ s.support` with `f p = Sum.inr r` has at most 1 term, each `≤ 1`!
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hex : ∃ p₀ ∈ s.support, edge5ToVar7 k i (upEdge5 (i.succAbove (predSlot5SC i k)) (pair4Comp p₀)) = Sum.inr r
  · obtain ⟨p₀, hp₀, hfp₀⟩ := hex
    rw [Finset.sum_eq_single p₀]
    · simp only [hfp₀, Finsupp.single_eq_same]
      exact (MvPolynomial.monomial_le_degreeOf p₀ hs).trans (hMA p₀)
    · intro p hp hpne
      have hne : edge5ToVar7 k i (upEdge5 (i.succAbove (predSlot5SC i k)) (pair4Comp p)) ≠ Sum.inr r := fun hf ↦
        hpne (huniq k i hki r p p₀ hf hfp₀)
      simp [Finsupp.single_apply, hne]
    · intro h; exact absurd hp₀ h
  · push Not at hex
    have h0 : ∑ p ∈ s.support, (Finsupp.single (edge5ToVar7 k i (upEdge5 (i.succAbove (predSlot5SC i k)) (pair4Comp p))) (s p)) (Sum.inr r) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [Finsupp.single_apply, hex p hp]
    omega

/-! ### `eCoeff` recursion for `W * ∏ r ∈ T, zStarC P₀ k i (triSlotSC k i r)` -/

/-- Shorthand for `eCoeff (Pi.single r 1) (zStarC P₀ k i (triSlotSC k i r))`. -/
def triSlope (P₀ : MvPolynomial Pair4 K) (k i : Fin 5) (r : Fin 3) : MvPolynomial (Fin 4) K :=
  eCoeff (Pi.single r 1) (zStarC P₀ k i (triSlotSC k i r))

/-- Shorthand for `eCoeff 0 (zStarC P₀ k i (triSlotSC k i r))`. -/
def triConst (P₀ : MvPolynomial Pair4 K) (k i : Fin 5) (r : Fin 3) : MvPolynomial (Fin 4) K :=
  eCoeff 0 (zStarC P₀ k i (triSlotSC k i r))

/-- Fundamental 5-line recursion for `eCoeff d (W * prodTri P₀ k i (insert r T))`. -/
theorem eCoeff_mul_prodTri_insert {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) (W : MvPolynomial Var7C K) {r : Fin 3} {T : Finset (Fin 3)}
    (hr : r ∉ T) (d : Fin 3 → ℕ) :
    eCoeff d (W * prodTri P₀ k i (insert r T)) =
      (if 1 ≤ d r then triSlope P₀ k i r * eCoeff (Function.update d r (d r - 1)) (W * prodTri P₀ k i T) else 0) +
      triConst P₀ k i r * eCoeff d (W * prodTri P₀ k i T) := by
  unfold prodTri
  rw [Finset.prod_insert hr, zStarC_triSlot_eq hMA hki r]
  change eCoeff d (W * ((rename Sum.inl (triSlope P₀ k i r) * X (Sum.inr r) +
      rename Sum.inl (triConst P₀ k i r)) * ∏ x ∈ T, zStarC P₀ k i (triSlotSC k i x))) = _
  have hmul : W * ((rename Sum.inl (triSlope P₀ k i r) * X (Sum.inr r) +
      rename Sum.inl (triConst P₀ k i r)) * ∏ x ∈ T, zStarC P₀ k i (triSlotSC k i x)) =
      rename Sum.inl (triSlope P₀ k i r) * (X (Sum.inr r) * (W * ∏ x ∈ T, zStarC P₀ k i (triSlotSC k i x))) +
      rename Sum.inl (triConst P₀ k i r) * (W * ∏ x ∈ T, zStarC P₀ k i (triSlotSC k i x)) := by ring
  rw [hmul, eCoeff_add, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul, eCoeff_X_inr_mul]
  split_ifs <;> simp

/-- Support degree bound: if every `m ∈ W.support` satisfies `m (Sum.inr r) ≤ w r`, then every
`m ∈ (W * prodTri P₀ k i T).support` satisfies `m (Sum.inr r) ≤ w r + (if r ∈ T then 1 else 0)`. -/
theorem support_mul_prodTri_le {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) {W : MvPolynomial Var7C K} {w : Fin 3 → ℕ}
    (hW : ∀ m ∈ W.support, ∀ r : Fin 3, m (Sum.inr r) ≤ w r)
    (T : Finset (Fin 3)) (m : Var7C →₀ ℕ) (hm : m ∈ (W * prodTri P₀ k i T).support) (r : Fin 3) :
    m (Sum.inr r) ≤ w r + if r ∈ T then 1 else 0 := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    simp only [prodTri, Finset.prod_empty, mul_one, Finset.notMem_empty, ite_false, add_zero] at hm ⊢
    exact hW m hm r
  | insert a T ha ih =>
    have hmul : W * prodTri P₀ k i (insert a T) = (W * prodTri P₀ k i T) * zStarC P₀ k i (triSlotSC k i a) := by
      unfold prodTri; rw [Finset.prod_insert ha]; ring
    rw [hmul] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have h1 := ih m₁ hm₁
    obtain ⟨hle1, hzero⟩ := zStarC_triSlot_support hMA hki a m₂ hm₂
    simp only [Finsupp.add_apply]
    by_cases hra : r = a
    · subst hra; simp only [Finset.mem_insert_self, ite_true, ha, ite_false, add_zero] at h1 ⊢; omega
    · simp only [Finset.mem_insert, hra, false_or] at h1 ⊢
      rw [hzero r hra]; omega

/-- Corollary: `eCoeff d (W * prodTri P₀ k i T) = 0` whenever `∃ r, w r + (if r ∈ T then 1 else 0) < d r`. -/
theorem eCoeff_mul_prodTri_eq_zero_of_lt {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) {W : MvPolynomial Var7C K} {w : Fin 3 → ℕ}
    (hW : ∀ m ∈ W.support, ∀ r : Fin 3, m (Sum.inr r) ≤ w r)
    (T : Finset (Fin 3)) {d : Fin 3 → ℕ} {r : Fin 3}
    (hlt : w r + (if r ∈ T then 1 else 0) < d r) :
    eCoeff d (W * prodTri P₀ k i T) = 0 :=
  eCoeff_eq_zero_of_eDeg_lt fun m hm ↦ ⟨r, (support_mul_prodTri_le hMA hki hW T m hm r).trans_lt hlt⟩

/-- Total-degree bound: if every `m ∈ W.support` satisfies `m (inr 0) + m (inr 1) + m (inr 2) ≤ D`, then
every `m ∈ (W * prodTri P₀ k i T).support` has `∑ r, m (inr r) ≤ D + T.card`. -/
theorem support_mul_prodTri_total_le {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) {W : MvPolynomial Var7C K} {D : ℕ}
    (hW : ∀ m ∈ W.support, m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ D)
    (T : Finset (Fin 3)) (m : Var7C →₀ ℕ) (hm : m ∈ (W * prodTri P₀ k i T).support) :
    m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ D + T.card := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    simp only [prodTri, Finset.prod_empty, mul_one, Finset.card_empty, add_zero] at hm ⊢
    exact hW m hm
  | insert a T ha ih =>
    have hmul : W * prodTri P₀ k i (insert a T) = (W * prodTri P₀ k i T) * zStarC P₀ k i (triSlotSC k i a) := by
      unfold prodTri; rw [Finset.prod_insert ha]; ring
    rw [hmul] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have h1 := ih m₁ hm₁
    obtain ⟨hle1, hzero⟩ := zStarC_triSlot_support hMA hki a m₂ hm₂
    have hm2_le : m₂ (Sum.inr 0) + m₂ (Sum.inr 1) + m₂ (Sum.inr 2) ≤ 1 := by
      fin_cases a
      · rw [hzero 1 (by decide), hzero 2 (by decide)]; exact hle1
      · rw [hzero 0 (by decide), hzero 2 (by decide)]; simpa using hle1
      · rw [hzero 0 (by decide), hzero 1 (by decide)]; simpa using hle1
    rw [Finset.card_insert_of_notMem ha]
    simp only [Finsupp.add_apply]; omega

/-- Corollary: `eCoeff d (W * prodTri P₀ k i T) = 0` when `D + T.card < d 0 + d 1 + d 2`. -/
theorem eCoeff_mul_prodTri_eq_zero_of_total_lt {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) {W : MvPolynomial Var7C K} {D : ℕ}
    (hW : ∀ m ∈ W.support, m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ D)
    (T : Finset (Fin 3)) {d : Fin 3 → ℕ} (hlt : D + T.card < d 0 + d 1 + d 2) :
    eCoeff d (W * prodTri P₀ k i T) = 0 :=
  eCoeff_eq_zero_of_total_eDeg_lt fun m hm ↦ by
    have h := support_mul_prodTri_total_le hMA hki hW T m hm
    simp only [Fin.sum_univ_three]; omega

/-- Exact top-slot formula: when `W` has `∀ m ∈ W.support, ∀ r, m (inr r) ≤ w r` and `∀ r ∈ T, d r = w r + 1`,
every `r ∈ T` MUST take the `triSlope` branch! -/
theorem eCoeff_mul_prodTri_top_slots {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) {W : MvPolynomial Var7C K} {w : Fin 3 → ℕ}
    (hW : ∀ m ∈ W.support, ∀ r : Fin 3, m (Sum.inr r) ≤ w r)
    (T : Finset (Fin 3)) {d : Fin 3 → ℕ} (hd : ∀ r ∈ T, d r = w r + 1) :
    eCoeff d (W * prodTri P₀ k i T) =
      (∏ r ∈ T, triSlope P₀ k i r) * eCoeff (fun r ↦ if r ∈ T then w r else d r) W := by
  induction T using Finset.induction_on generalizing d with
  | empty => simp [prodTri]
  | insert a T ha ih =>
    rw [eCoeff_mul_prodTri_insert hMA hki W ha d]
    have hda : d a = w a + 1 := hd a (Finset.mem_insert_self a T)
    have h1 : 1 ≤ d a := by omega
    have hR0 : eCoeff d (W * prodTri P₀ k i T) = 0 :=
      eCoeff_mul_prodTri_eq_zero_of_lt hMA hki hW T (r := a) (by simp [ha, hda])
    rw [ite_eq_left h1, hR0, mul_zero, add_zero, Finset.prod_insert ha, mul_assoc]
    congr 1
    have ih' := ih (d := Function.update d a (d a - 1)) fun r hr ↦ by
      have hne : r ≠ a := fun h ↦ ha (h ▸ hr)
      rw [Function.update_of_ne hne]
      exact hd r (Finset.mem_insert_of_mem hr)
    rw [ih']; congr 2; funext r
    by_cases hra : r = a
    · subst hra; simp [ha, hda]
    · simp [hra, Function.update_of_ne hra]

/-- Exact total-top formula: when `W` has `total e-deg ≤ D`, `T` has `∀ r ∈ T, 1 ≤ d r`, and `d 0 + d 1 + d 2 = D + T.card`,
every `r ∈ T` MUST take the `triSlope` branch! -/
theorem eCoeff_mul_prodTri_top_total {P₀ : MvPolynomial Pair4 K} (hMA : IsMA P₀)
    {k i : Fin 5} (hki : k ≠ i) {W : MvPolynomial Var7C K} {D : ℕ}
    (hW : ∀ m ∈ W.support, m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ D)
    (T : Finset (Fin 3)) {d : Fin 3 → ℕ}
    (hge : ∀ r ∈ T, 1 ≤ d r) (htot : d 0 + d 1 + d 2 = D + T.card) :
    eCoeff d (W * prodTri P₀ k i T) =
      (∏ r ∈ T, triSlope P₀ k i r) * eCoeff (fun r ↦ if r ∈ T then d r - 1 else d r) W := by
  induction T using Finset.induction_on generalizing d with
  | empty => simp [prodTri]
  | insert a T ha ih =>
    rw [eCoeff_mul_prodTri_insert hMA hki W ha d]
    have h1 : 1 ≤ d a := hge a (Finset.mem_insert_self a T)
    rw [Finset.card_insert_of_notMem ha] at htot
    have hR0 : eCoeff d (W * prodTri P₀ k i T) = 0 :=
      eCoeff_mul_prodTri_eq_zero_of_total_lt hMA hki hW T (by omega)
    rw [ite_eq_left h1, hR0, mul_zero, add_zero, Finset.prod_insert ha, mul_assoc]
    congr 1
    have ih' := ih (d := Function.update d a (d a - 1))
      (fun r hr ↦ by
        have hne : r ≠ a := fun h ↦ ha (h ▸ hr)
        rw [Function.update_of_ne hne]; exact hge r (Finset.mem_insert_of_mem hr))
      (by fin_cases a <;> simp [Function.update] at h1 htot ⊢ <;> omega)
    rw [ih']; congr 2; funext r
    by_cases hra : r = a
    · subst hra; simp [ha]
    · simp [hra, Function.update_of_ne hra]

/-- Helper: once all `b = true` (`Z_k`) coefficients of `G` vanish and `∀ r, triSlope P₀ k i r ≠ 0`,
diagonal elimination kills all 8 remaining `b = false` coefficients, hence `G = 0`! -/
theorem eq_zero_of_all_true_maskK_zero {P₀ : MvPolynomial Pair4 K} (hMA_P : IsMA P₀)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap P₀ k i) G = 0)
    (hS : ∀ r : Fin 3, triSlope P₀ k i r ≠ 0)
    (htrue : ∀ T : Finset (Fin 3), gCoeff G (maskK k i true T) = 0) :
    G = 0 := by
  have hfalse : ∀ n : ℕ, ∀ T : Finset (Fin 3), 3 - T.card ≤ n → gCoeff G (maskK k i false T) = 0 := by
    intro n
    induction n with
    | zero =>
      intro T hcard
      have hle3 : T.card ≤ 3 := by simpa using Finset.card_le_univ T
      have hT : T = Finset.univ := Finset.eq_univ_of_card T (by simp; omega)
      subst hT
      have h := congrArg (eCoeff ![1, 1, 1]) hvan
      rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
      rw [Finset.sum_eq_single Finset.univ] at h
      · rw [htrue, map_zero, zero_mul, zero_add, eCoeff_rename_inl_mul] at h
        have h1 : prodTri P₀ k i Finset.univ = (1 : MvPolynomial Var7C K) * prodTri P₀ k i Finset.univ := (one_mul _).symm
        change gCoeff G (maskK k i false Finset.univ) * eCoeff ![1, 1, 1] (prodTri P₀ k i Finset.univ) = 0 at h
        rw [h1, eCoeff_mul_prodTri_top_slots hMA_P hki (w := 0)
          (fun m hm r ↦ by
            have hm0 : m = 0 := by
              by_contra hne; have hnz := MvPolynomial.mem_support_iff.mp hm
              rw [coeff_one, ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
            subst hm0; simp)
          Finset.univ (fun r _ ↦ by fin_cases r <;> rfl)] at h
        have he1 : eCoeff (fun r : Fin 3 ↦ if r ∈ (Finset.univ : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else ![1, 1, 1] r)
            (1 : MvPolynomial Var7C K) = 1 := by
          have : (fun r : Fin 3 ↦ if r ∈ (Finset.univ : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else ![1, 1, 1] r) = 0 := by
            funext r; simp
          rw [this]; simpa using eCoeff_rename_inl (0 : Fin 3 → ℕ) (1 : MvPolynomial (Fin 4) K)
        rw [he1, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r)
      · intro T' _ hne
        rw [htrue, map_zero, zero_mul, zero_add, eCoeff_rename_inl_mul]
        have hlt : T'.card < 3 := lt_of_le_of_ne (by simpa using Finset.card_le_univ T') (fun hc ↦ hne (Finset.eq_univ_of_card T' (by simpa using hc)))
        have h0 := eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki (W := (1 : MvPolynomial Var7C K)) (D := 0)
          (fun m hm ↦ by
            have hm0 : m = 0 := by
              by_contra hne'; have hnz := MvPolynomial.mem_support_iff.mp hm
              rw [coeff_one, ite_eq_right (Ne.symm hne')] at hnz; exact hnz rfl
            subst hm0; simp) T' (d := ![1, 1, 1]) (by simp; omega)
        rw [one_mul] at h0; change gCoeff G (maskK k i false T') * eCoeff ![1, 1, 1] (prodTri P₀ k i T') = 0
        rw [h0, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    | succ n ih =>
      intro T hcard
      by_cases hle : 3 - T.card ≤ n
      · exact ih T hle
      · let d : Fin 3 → ℕ := fun r ↦ if r ∈ T then 1 else 0
        have h := congrArg (eCoeff d) hvan
        rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
        rw [Finset.sum_eq_single T] at h
        · rw [htrue, map_zero, zero_mul, zero_add, eCoeff_rename_inl_mul] at h
          have h1 : prodTri P₀ k i T = (1 : MvPolynomial Var7C K) * prodTri P₀ k i T := (one_mul _).symm
          change gCoeff G (maskK k i false T) * eCoeff d (prodTri P₀ k i T) = 0 at h
          rw [h1, eCoeff_mul_prodTri_top_slots hMA_P hki (w := 0)
            (fun m hm r ↦ by
              have hm0 : m = 0 := by
                by_contra hne; have hnz := MvPolynomial.mem_support_iff.mp hm
                rw [coeff_one, ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
              subst hm0; simp)
            T (fun r hr ↦ by simp [d, hr])] at h
          have he1 : eCoeff (fun r : Fin 3 ↦ if r ∈ T then (0 : Fin 3 → ℕ) r else d r)
              (1 : MvPolynomial Var7C K) = 1 := by
            have : (fun r : Fin 3 ↦ if r ∈ T then (0 : Fin 3 → ℕ) r else d r) = 0 := by
              funext r; by_cases hr : r ∈ T <;> simp [d, hr]
            rw [this]; simpa using eCoeff_rename_inl (0 : Fin 3 → ℕ) (1 : MvPolynomial (Fin 4) K)
          rw [he1, mul_one] at h
          exact (mul_eq_zero.mp h).resolve_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r)
        · intro T' _ hne
          rw [htrue, map_zero, zero_mul, zero_add, eCoeff_rename_inl_mul]
          by_cases hsub : T ⊆ T'
          · have hgt : T.card < T'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
            have hle3 : T'.card ≤ 3 := by simpa using Finset.card_le_univ T'
            rw [ih T' (by omega), zero_mul]
          · obtain ⟨r, hrT, hrT'⟩ := Finset.not_subset.mp hsub
            have h0 := eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki (W := (1 : MvPolynomial Var7C K)) (w := 0)
              (fun m hm r' ↦ by
                have hm0 : m = 0 := by
                  by_contra hne'; have hnz := MvPolynomial.mem_support_iff.mp hm
                  rw [coeff_one, ite_eq_right (Ne.symm hne')] at hnz; exact hnz rfl
                subst hm0; simp) T' (d := d) (r := r) (by simp [d, hrT, hrT'])
            rw [one_mul] at h0
            change gCoeff G (maskK k i false T') * eCoeff d (prodTri P₀ k i T') = 0
            rw [h0, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Reconstruct `G = 0` from all `gCoeff G S = 0`!
  have hallS : ∀ S : Fin 4 → Bool, gCoeff G S = 0 := fun S ↦ by
    obtain ⟨b, T, rfl⟩ := maskK_surjective hki S
    cases b
    · exact hfalse 3 T (by omega)
    · exact htrue T
  exact eq_zero_of_all_g16_zero hMA (hallS _) (fun q ↦ hallS _) (fun a b _ ↦ hallS _) (fun q ↦ hallS _) (hallS _)

/-- Helper: `d = d_ab + ind(T₀)` arithmetic over `Fin 3`, proved once by `decide`! -/
private def dAddInd (a b : Fin 3) (T₀ : Finset (Fin 3)) : Fin 3 → ℕ :=
  fun r ↦ (if r = a ∨ r = b then 1 else 0) + (if r ∈ T₀ then 1 else 0)

private lemma dAddInd_empty_eq {a b : Fin 3} (hab : a ≠ b) :
    dAddInd a b ∅ = (Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) := by
  funext r
  have : ∀ a' b' r' : Fin 3, a' ≠ b' →
      dAddInd a' b' ∅ r' = (if r' = a' then 1 else 0) + (if r' = b' then 1 else 0) := by decide
  simpa [Pi.single_apply, eq_comm] using this a b r hab

private lemma dAddInd_sum {a b : Fin 3} (hab : a ≠ b) (T₀ : Finset (Fin 3)) :
    dAddInd a b T₀ 0 + dAddInd a b T₀ 1 + dAddInd a b T₀ 2 = 2 + T₀.card := by
  revert a b hab T₀; decide

private lemma dAddInd_sub {a b : Fin 3} (hab : a ≠ b) (T₀ : Finset (Fin 3)) :
    (fun r : Fin 3 ↦ if r ∈ T₀ then dAddInd a b T₀ r - 1 else dAddInd a b T₀ r) =
      (Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) := by
  rw [← dAddInd_empty_eq hab]
  funext r
  have : ∀ a' b' r' : Fin 3, ∀ S : Finset (Fin 3),
      (if r' ∈ S then dAddInd a' b' S r' - 1 else dAddInd a' b' S r') = dAddInd a' b' ∅ r' := by
    decide
  exact this a b r T₀

private lemma dAddInd_ge1 {a b : Fin 3} (T₀ : Finset (Fin 3)) {r : Fin 3} (hr : r ∈ T₀) :
    1 ≤ dAddInd a b T₀ r := by
  simp [dAddInd, hr]

private lemma dAddInd_eq2_of_mem_left {a b : Fin 3} {T₀ : Finset (Fin 3)} (ha : a ∈ T₀) :
    dAddInd a b T₀ a = 2 := by
  simp [dAddInd, ha]

private lemma dAddInd_eq2_of_mem_right {a b : Fin 3} {T₀ : Finset (Fin 3)} (hb : b ∈ T₀) :
    dAddInd a b T₀ b = 2 := by
  simp [dAddInd, hb]

private lemma finset_univ_eq_abc {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
  revert a b c hab hac hbc; decide

/-- **UNIVERSAL LEMMA A (`kill_G_of_one_pair_deg2`)**:
On ONE single pair `(k, i)` (`k ≠ i`), if:
1. `P₀` is multiaffine and `eCoeff ![1, 1, 1] (zStarC P₀ k i (predSlot5SC i k)) = 0` (so `deg_e(Z_k) ≤ 2`),
2. All 3 slopes `S r := triSlope P₀ k i r ≠ 0`,
3. For some permutation `(a, b, c)` of `Fin 3` and some `v : Fin 4`:
   - `κ := eCoeff (Pi.single a 1 + Pi.single b 1) (zStarC P₀ k i (predSlot5SC i k)) ≠ 0`,
   - `κ.degreeOf v = 0`,
   - `1 ≤ (S a).degreeOf v` and `1 ≤ (S b).degreeOf v`,
then ANY multiaffine `G` with `eval₂ C (starCMap P₀ k i) G = 0` satisfies **`G = 0`**! -/
theorem kill_G_of_one_pair_deg2 {P₀ : MvPolynomial Pair4 K} (hMA_P : IsMA P₀)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap P₀ k i) G = 0)
    (hno111 : eCoeff ![1, 1, 1] (zStarC P₀ k i (predSlot5SC i k)) = 0)
    (hS : ∀ r : Fin 3, triSlope P₀ k i r ≠ 0)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin 4)
    (hκ : eCoeff (Pi.single a 1 + Pi.single b 1) (zStarC P₀ k i (predSlot5SC i k)) ≠ 0)
    (hκv : (eCoeff (Pi.single a 1 + Pi.single b 1) (zStarC P₀ k i (predSlot5SC i k))).degreeOf v = 0)
    (hSav : 1 ≤ (triSlope P₀ k i a).degreeOf v)
    (hSbv : 1 ≤ (triSlope P₀ k i b).degreeOf v) :
    G = 0 := by
  let Zk := zStarC P₀ k i (predSlot5SC i k)
  let S := triSlope P₀ k i
  let d_ab : Fin 3 → ℕ := Pi.single a 1 + Pi.single b 1
  let κ := eCoeff d_ab Zk
  have huniv_abc : (Finset.univ : Finset (Fin 3)) = {a, b, c} := finset_univ_eq_abc hab hac hbc
  have hZk_le1 : ∀ m ∈ Zk.support, ∀ r : Fin 3, m (Sum.inr r) ≤ 1 := zStarC_predSlot_eMA hMA_P hki
  have hZk_tot2 : ∀ m ∈ Zk.support, m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ 2 := fun m hm ↦ by
    have h0 := hZk_le1 m hm 0; have h1 := hZk_le1 m hm 1; have h2 := hZk_le1 m hm 2
    by_contra hgt
    have heq111 : m (Sum.inr 0) = 1 ∧ m (Sum.inr 1) = 1 ∧ m (Sum.inr 2) = 1 := by omega
    have hms_eq : m = mkFinsuppSum (fun q ↦ m (Sum.inl q)) ![1, 1, 1] := by
      ext u; rcases u with q | r
      · simp
      · fin_cases r <;> simp [heq111.1, heq111.2.1, heq111.2.2]
    have hc0 := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective))) hno111
    rw [coeff_eCoeff, AddMonoidAlgebra.coeff_zero] at hc0
    have hmeq2 : mkFinsuppSum (fun q ↦ (m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)) q) ![1, 1, 1] = m :=
      hms_eq.symm
    rw [hmeq2] at hc0
    exact MvPolynomial.mem_support_iff.mp hm hc0
  have h1_le0 : ∀ m ∈ (1 : MvPolynomial Var7C K).support, ∀ r : Fin 3, m (Sum.inr r) ≤ 0 := fun m hm r ↦ by
    have hm0 : m = 0 := by
      by_contra hne; have hnz := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_one, ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
    subst hm0; simp
  have h1_tot0 : ∀ m ∈ (1 : MvPolynomial Var7C K).support, m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ 0 := fun m hm ↦ by
    have h0 := h1_le0 m hm 0; have h1 := h1_le0 m hm 1; have h2 := h1_le0 m hm 2; omega
  have ha_not_bc : a ∉ ({b, c} : Finset (Fin 3)) := by simp [hab, hac]
  have hb_not_c : b ∉ ({c} : Finset (Fin 3)) := by simp [hbc]
  have ha_not_b : a ∉ ({b} : Finset (Fin 3)) := by simp [hab]
  have ha_not_c : a ∉ ({c} : Finset (Fin 3)) := by simp [hac]
  -- 1. `T = {a, b, c}` (`d = dAddInd a b {a, b, c}`):
  have hT_abc : gCoeff G (maskK k i true {a, b, c}) = 0 := by
    let d := dAddInd a b {a, b, c}
    have hsum_d : d 0 + d 1 + d 2 = 2 + ({a, b, c} : Finset (Fin 3)).card := dAddInd_sum hab _
    have hcard3 : ({a, b, c} : Finset (Fin 3)).card = 3 := by rw [← huniv_abc]; simp
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    rw [Finset.sum_eq_single ({a, b, c} : Finset (Fin 3))] at h
    · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
      have hfalse0 : eCoeff d (prodTri P₀ k i {a, b, c}) = 0 := by
        rw [← one_mul (prodTri P₀ k i {a, b, c})]
        exact eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki h1_tot0 _ (by omega)
      rw [hfalse0, mul_zero, add_zero] at h
      have htop := eCoeff_mul_prodTri_top_total hMA_P hki hZk_tot2 ({a, b, c} : Finset (Fin 3)) (d := d)
        (fun r hr ↦ dAddInd_ge1 _ hr) hsum_d
      rw [dAddInd_sub hab] at htop; rw [htop] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r) hκ)
    · intro T _ hne
      have hlt : T.card < 3 := lt_of_le_of_ne (by simpa using Finset.card_le_univ T)
        (fun hc ↦ hne (by rw [← huniv_abc]; exact Finset.eq_univ_of_card T (by simpa using hc)))
      rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
      have h1 := eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki hZk_tot2 T (d := d) (by omega)
      have h2 := eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki h1_tot0 T (d := d) (by omega)
      rw [one_mul] at h2; rw [h1, h2]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- 2. `T = {a, b}` (`d = dAddInd a b {a, b}`):
  have hT_ab : gCoeff G (maskK k i true {a, b}) = 0 := by
    let d := dAddInd a b {a, b}
    have hsum_d : d 0 + d 1 + d 2 = 2 + ({a, b} : Finset (Fin 3)).card := dAddInd_sum hab _
    have hda : d a = 2 := dAddInd_eq2_of_mem_left (Finset.mem_insert_self a {b})
    have hdb : d b = 2 := dAddInd_eq2_of_mem_right (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    rw [Finset.sum_eq_single ({a, b} : Finset (Fin 3))] at h
    · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
      have hfalse0 : eCoeff d (prodTri P₀ k i {a, b}) = 0 := by
        rw [← one_mul (prodTri P₀ k i {a, b})]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 _ (r := a) (by simp [hda])
      rw [hfalse0, mul_zero, add_zero] at h
      have htop := eCoeff_mul_prodTri_top_total hMA_P hki hZk_tot2 ({a, b} : Finset (Fin 3)) (d := d)
        (fun r hr ↦ dAddInd_ge1 _ hr) hsum_d
      rw [dAddInd_sub hab] at htop; rw [htop] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r) hκ)
    · intro T _ hne
      rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
      have hfalse0 : eCoeff d (prodTri P₀ k i T) = 0 := by
        rw [← one_mul (prodTri P₀ k i T)]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := a)
          (by have : (if a ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega)
      rw [hfalse0, mul_zero, add_zero]
      by_cases hT3 : T = {a, b, c}
      · rw [hT3, hT_abc, zero_mul]
      · have hmiss : a ∉ T ∨ b ∉ T := by
          by_contra hboth; push Not at hboth
          by_cases hcT : c ∈ T
          · apply hT3; rw [← huniv_abc]; ext r; rw [huniv_abc]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor; · intro _; have := Finset.mem_univ r; rw [huniv_abc] at this; simpa using this
            · rintro (rfl | rfl | rfl) <;> [exact hboth.1; exact hboth.2; exact hcT]
          · apply hne; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hr; have := Finset.mem_univ r; rw [huniv_abc] at this
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · left; rfl
              · right; rfl
              · exact absurd hr hcT
            · rintro (rfl | rfl) <;> [exact hboth.1; exact hboth.2]
        rcases hmiss with hna | hnb
        · rw [eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki hZk_le1 T (r := a) (by simp [hna, hda]), mul_zero]
        · rw [eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki hZk_le1 T (r := b) (by simp [hnb, hdb]), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- 3. `T = {a, c}` (`d = dAddInd a b {a, c}`):
  have hT_ac : gCoeff G (maskK k i true {a, c}) = 0 := by
    let d := dAddInd a b {a, c}
    have hsum_d : d 0 + d 1 + d 2 = 2 + ({a, c} : Finset (Fin 3)).card := dAddInd_sum hab _
    have hcard_ac : ({a, c} : Finset (Fin 3)).card = 2 := by rw [Finset.card_insert_of_notMem ha_not_c, Finset.card_singleton]
    have hda : d a = 2 := dAddInd_eq2_of_mem_left (Finset.mem_insert_self a {c})
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    rw [Finset.sum_eq_single ({a, c} : Finset (Fin 3))] at h
    · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
      have hfalse0 : eCoeff d (prodTri P₀ k i {a, c}) = 0 := by
        rw [← one_mul (prodTri P₀ k i {a, c})]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 _ (r := a) (by simp [hda])
      rw [hfalse0, mul_zero, add_zero] at h
      have htop := eCoeff_mul_prodTri_top_total hMA_P hki hZk_tot2 ({a, c} : Finset (Fin 3)) (d := d)
        (fun r hr ↦ dAddInd_ge1 _ hr) hsum_d
      rw [dAddInd_sub hab] at htop; rw [htop] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r) hκ)
    · intro T _ hne
      rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
      have hfalse0 : eCoeff d (prodTri P₀ k i T) = 0 := by
        rw [← one_mul (prodTri P₀ k i T)]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := a)
          (by have : (if a ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega)
      rw [hfalse0, mul_zero, add_zero]
      by_cases hT3 : T = {a, b, c}
      · rw [hT3, hT_abc, zero_mul]
      · by_cases hTab : T = {a, b}
        · rw [hTab, hT_ab, zero_mul]
        · have hor : a ∉ T ∨ T.card < 2 := by
            have hdec : ∀ (a' b' c' : Fin 3) (S : Finset (Fin 3)),
                a' ≠ b' → a' ≠ c' → b' ≠ c' → S ≠ {a', c'} → S ≠ {a', b', c'} → S ≠ {a', b'} →
                a' ∉ S ∨ S.card < 2 := by decide
            exact hdec a b c T hab hac hbc hne hT3 hTab
          rcases hor with hna | hlt
          · rw [eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki hZk_le1 T (r := a) (by simp [hna, hda]), mul_zero]
          · rw [eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki hZk_tot2 T (by omega), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- 4. `T = {b, c}` (`d = dAddInd a b {b, c}`):
  have hT_bc : gCoeff G (maskK k i true {b, c}) = 0 := by
    let d := dAddInd a b {b, c}
    have hsum_d : d 0 + d 1 + d 2 = 2 + ({b, c} : Finset (Fin 3)).card := dAddInd_sum hab _
    have hcard_bc : ({b, c} : Finset (Fin 3)).card = 2 := by rw [Finset.card_insert_of_notMem hb_not_c, Finset.card_singleton]
    have hdb : d b = 2 := dAddInd_eq2_of_mem_right (Finset.mem_insert_self b {c})
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    rw [Finset.sum_eq_single ({b, c} : Finset (Fin 3))] at h
    · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
      have hfalse0 : eCoeff d (prodTri P₀ k i {b, c}) = 0 := by
        rw [← one_mul (prodTri P₀ k i {b, c})]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 _ (r := b) (by simp [hdb])
      rw [hfalse0, mul_zero, add_zero] at h
      have htop := eCoeff_mul_prodTri_top_total hMA_P hki hZk_tot2 ({b, c} : Finset (Fin 3)) (d := d)
        (fun r hr ↦ dAddInd_ge1 _ hr) hsum_d
      rw [dAddInd_sub hab] at htop; rw [htop] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r) hκ)
    · intro T _ hne
      rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
      have hfalse0 : eCoeff d (prodTri P₀ k i T) = 0 := by
        rw [← one_mul (prodTri P₀ k i T)]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := b)
          (by have : (if b ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega)
      rw [hfalse0, mul_zero, add_zero]
      by_cases hT3 : T = {a, b, c}
      · rw [hT3, hT_abc, zero_mul]
      · by_cases hTab : T = {a, b}
        · rw [hTab, hT_ab, zero_mul]
        · have hor : b ∉ T ∨ T.card < 2 := by
            have hdec : ∀ (a' b' c' : Fin 3) (S : Finset (Fin 3)),
                a' ≠ b' → a' ≠ c' → b' ≠ c' → S ≠ {b', c'} → S ≠ {a', b', c'} → S ≠ {a', b'} →
                b' ∉ S ∨ S.card < 2 := by decide
            exact hdec a b c T hab hac hbc hne hT3 hTab
          rcases hor with hnb | hlt
          · rw [eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki hZk_le1 T (r := b) (by simp [hnb, hdb]), mul_zero]
          · rw [eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki hZk_tot2 T (by omega), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Helper: all `b = true` with `T.card ≥ 2` are now 0!
  have hT_ge2 : ∀ T : Finset (Fin 3), 2 ≤ T.card → gCoeff G (maskK k i true T) = 0 := fun T hge ↦ by
    have hcases : T = {a, b, c} ∨ T = {a, b} ∨ T = {a, c} ∨ T = {b, c} := by
      have hdec : ∀ (a' b' c' : Fin 3) (S : Finset (Fin 3)),
          a' ≠ b' → a' ≠ c' → b' ≠ c' → 2 ≤ S.card →
          S = {a', b', c'} ∨ S = {a', b'} ∨ S = {a', c'} ∨ S = {b', c'} := by decide
      exact hdec a b c T hab hac hbc hge
    rcases hcases with rfl | rfl | rfl | rfl <;> assumption
  -- 5. `T = {a}` (`d = dAddInd a b {a}`):
  have hT_a : gCoeff G (maskK k i true {a}) = 0 := by
    let d := dAddInd a b {a}
    have hsum_d : d 0 + d 1 + d 2 = 2 + ({a} : Finset (Fin 3)).card := dAddInd_sum hab _
    have hda : d a = 2 := dAddInd_eq2_of_mem_left (Finset.mem_singleton_self a)
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    rw [Finset.sum_eq_single ({a} : Finset (Fin 3))] at h
    · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
      have hfalse0 : eCoeff d (prodTri P₀ k i {a}) = 0 := by
        rw [← one_mul (prodTri P₀ k i {a})]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 _ (r := a) (by simp [hda])
      rw [hfalse0, mul_zero, add_zero] at h
      have htop := eCoeff_mul_prodTri_top_total hMA_P hki hZk_tot2 ({a} : Finset (Fin 3)) (d := d)
        (fun r hr ↦ dAddInd_ge1 _ hr) hsum_d
      rw [dAddInd_sub hab, Finset.prod_singleton] at htop; rw [htop] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (hS a) hκ)
    · intro T _ hne
      rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
      have hfalse0 : eCoeff d (prodTri P₀ k i T) = 0 := by
        rw [← one_mul (prodTri P₀ k i T)]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := a)
          (by have : (if a ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega)
      rw [hfalse0, mul_zero, add_zero]
      by_cases hge2 : 2 ≤ T.card
      · rw [hT_ge2 T hge2, zero_mul]
      · have hna : a ∉ T := by
          have hdec : ∀ (a' : Fin 3) (S : Finset (Fin 3)), S ≠ {a'} → ¬ (2 ≤ S.card) → a' ∉ S := by decide
          exact hdec a T hne hge2
        rw [eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki hZk_le1 T (r := a) (by simp [hna, hda]), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- 6. `T = {b}` (`d = dAddInd a b {b}`):
  have hT_b : gCoeff G (maskK k i true {b}) = 0 := by
    let d := dAddInd a b {b}
    have hsum_d : d 0 + d 1 + d 2 = 2 + ({b} : Finset (Fin 3)).card := dAddInd_sum hab _
    have hdb : d b = 2 := dAddInd_eq2_of_mem_right (Finset.mem_singleton_self b)
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    rw [Finset.sum_eq_single ({b} : Finset (Fin 3))] at h
    · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
      have hfalse0 : eCoeff d (prodTri P₀ k i {b}) = 0 := by
        rw [← one_mul (prodTri P₀ k i {b})]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 _ (r := b) (by simp [hdb])
      rw [hfalse0, mul_zero, add_zero] at h
      have htop := eCoeff_mul_prodTri_top_total hMA_P hki hZk_tot2 ({b} : Finset (Fin 3)) (d := d)
        (fun r hr ↦ dAddInd_ge1 _ hr) hsum_d
      rw [dAddInd_sub hab, Finset.prod_singleton] at htop; rw [htop] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (hS b) hκ)
    · intro T _ hne
      rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
      have hfalse0 : eCoeff d (prodTri P₀ k i T) = 0 := by
        rw [← one_mul (prodTri P₀ k i T)]
        exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := b)
          (by have : (if b ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega)
      rw [hfalse0, mul_zero, add_zero]
      by_cases hge2 : 2 ≤ T.card
      · rw [hT_ge2 T hge2, zero_mul]
      · have hnb : b ∉ T := by
          have hdec : ∀ (b' : Fin 3) (S : Finset (Fin 3)), S ≠ {b'} → ¬ (2 ≤ S.card) → b' ∉ S := by decide
          exact hdec b T hne hge2
        rw [eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki hZk_le1 T (r := b) (by simp [hnb, hdb]), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- 7. `T = {c}` AND `b = false, T = {a, b, c}` (`d = dAddInd a b {c} = ![1, 1, 1]`):
  have hT_c_and_f3 : gCoeff G (maskK k i false {a, b, c}) = 0 ∧ gCoeff G (maskK k i true {c}) = 0 := by
    let d : Fin 3 → ℕ := ![1, 1, 1]
    have hd_eq : d = dAddInd a b {c} := by
      funext r
      have hdec : ∀ a' b' c' r' : Fin 3, a' ≠ b' → a' ≠ c' → b' ≠ c' →
          (![1, 1, 1] : Fin 3 → ℕ) r' = dAddInd a' b' {c'} r' := by decide
      exact hdec a b c r hab hac hbc
    have hsum_d : d 0 + d 1 + d 2 = 3 := rfl
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    have hother_sum : ∀ T : Finset (Fin 3), T ≠ {c} → T ≠ {a, b, c} →
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true T)) * zStarC P₀ k i (predSlot5SC i k) +
          rename Sum.inl (gCoeff G (maskK k i false T))) * prodTri P₀ k i T) = 0 := fun T hnc hn3 ↦ by
      rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
      have hf0 : eCoeff d (prodTri P₀ k i T) = 0 := by
        rw [← one_mul (prodTri P₀ k i T)]
        have hlt : T.card < 3 := lt_of_le_of_ne (by simpa using Finset.card_le_univ T)
          (fun hc ↦ hn3 (by rw [← huniv_abc]; exact Finset.eq_univ_of_card T (by simpa using hc)))
        exact eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki h1_tot0 T (by omega)
      rw [hf0, mul_zero, add_zero]
      by_cases hge2 : 2 ≤ T.card
      · rw [hT_ge2 T hge2, zero_mul]
      · have hcases : T = ∅ ∨ T = {a} ∨ T = {b} := by
          have hdec : ∀ (a' b' c' : Fin 3) (S : Finset (Fin 3)),
              a' ≠ b' → a' ≠ c' → b' ≠ c' → ¬ (2 ≤ S.card) → S ≠ {c'} →
              S = ∅ ∨ S = {a'} ∨ S = {b'} := by decide
          exact hdec a b c T hab hac hbc hge2 hnc
        rcases hcases with rfl | rfl | rfl
        · rw [show prodTri P₀ k i ∅ = 1 from rfl, mul_one, hno111, mul_zero]
        · rw [hT_a, zero_mul]
        · rw [hT_b, zero_mul]
    have hsplit : ∑ T : Finset (Fin 3),
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true T)) * zStarC P₀ k i (predSlot5SC i k) +
          rename Sum.inl (gCoeff G (maskK k i false T))) * prodTri P₀ k i T) =
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true {c})) * Zk +
          rename Sum.inl (gCoeff G (maskK k i false {c}))) * prodTri P₀ k i {c}) +
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true {a, b, c})) * Zk +
          rename Sum.inl (gCoeff G (maskK k i false {a, b, c}))) * prodTri P₀ k i {a, b, c}) := by
      have hne_c3 : ({c} : Finset (Fin 3)) ≠ {a, b, c} := fun he ↦ by
        have := congrArg Finset.card he; rw [← huniv_abc] at this; simp at this
      rw [← Finset.sum_subset (Finset.subset_univ ({({c} : Finset (Fin 3)), {a, b, c}} : Finset (Finset (Fin 3))))]
      · rw [Finset.sum_pair hne_c3]
      · intro T _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother_sum T hnot.1 hnot.2
    rw [hsplit] at h
    rw [hT_abc, map_zero, zero_mul, zero_add] at h
    rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
    have hf_c0 : eCoeff d (prodTri P₀ k i {c}) = 0 := by
      rw [← one_mul (prodTri P₀ k i {c})]
      exact eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki h1_tot0 _ (by simp [hsum_d])
    rw [hf_c0, mul_zero, add_zero] at h
    have ht_c := eCoeff_mul_prodTri_top_total hMA_P hki hZk_tot2 ({c} : Finset (Fin 3)) (d := d)
      (fun r _ ↦ by fin_cases r <;> decide) (by simp [hsum_d])
    have hdsub_c : (fun r : Fin 3 ↦ if r ∈ ({c} : Finset (Fin 3)) then d r - 1 else d r) = d_ab := by
      rw [hd_eq]; exact dAddInd_sub hab {c}
    rw [hdsub_c, Finset.prod_singleton] at ht_c
    have ht_f3 : eCoeff d (prodTri P₀ k i {a, b, c}) = S a * S b * S c := by
      rw [← one_mul (prodTri P₀ k i {a, b, c}),
        eCoeff_mul_prodTri_top_slots hMA_P hki (w := 0) h1_le0 ({a, b, c} : Finset (Fin 3))
          (fun r _ ↦ by fin_cases r <;> rfl)]
      have he1 : eCoeff (fun r : Fin 3 ↦ if r ∈ ({a, b, c} : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else d r)
          (1 : MvPolynomial Var7C K) = 1 := by
        have : (fun r : Fin 3 ↦ if r ∈ ({a, b, c} : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else d r) = 0 := by
          funext r; rw [← huniv_abc]; simp
        rw [this]; simpa using eCoeff_rename_inl (0 : Fin 3 → ℕ) (1 : MvPolynomial (Fin 4) K)
      rw [he1, mul_one, Finset.prod_insert ha_not_bc, Finset.prod_insert hb_not_c, Finset.prod_singleton]; ring
    rw [ht_c, ht_f3] at h
    have hrel : κ * gCoeff G (maskK k i true {c}) + (S a * S b) * gCoeff G (maskK k i false {a, b, c}) = 0 :=
      (mul_eq_zero.mp (show S c * (κ * gCoeff G (maskK k i true {c}) + (S a * S b) * gCoeff G (maskK k i false {a, b, c})) = 0 by
        dsimp only [κ, S, Zk] at h ⊢; linear_combination h)).resolve_left (hS c)
    have hSab_ne : S a * S b ≠ 0 := mul_ne_zero (hS a) (hS b)
    have hSab_deg : 2 ≤ (S a * S b).degreeOf v := by
      rw [degreeOf_mul_eq_add_of_ne_zero v (hS a) (hS b)]; omega
    exact eq_zero_of_deg_clash v hκ hκv (gCoeff_isMA hMA _ v) hSab_ne hSab_deg hrel
  -- 8. `T = ∅` AND `b = false, T = {a, b}` (`d = d_ab = dAddInd a b ∅`):
  have hT_empty : gCoeff G (maskK k i true ∅) = 0 := by
    let d : Fin 3 → ℕ := d_ab
    have hd_eq : d = dAddInd a b ∅ := (dAddInd_empty_eq hab).symm
    have hsum_d : d 0 + d 1 + d 2 = 2 := by rw [hd_eq]; simpa using dAddInd_sum hab ∅
    have h := congrArg (eCoeff d) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    have htrue_ne0 : ∀ T : Finset (Fin 3), T ≠ ∅ → gCoeff G (maskK k i true T) = 0 := fun T hne ↦ by
      by_cases hge2 : 2 ≤ T.card
      · exact hT_ge2 T hge2
      · have hcases : T = {a} ∨ T = {b} ∨ T = {c} := by
          have hdec : ∀ (a' b' c' : Fin 3) (S : Finset (Fin 3)),
              a' ≠ b' → a' ≠ c' → b' ≠ c' → S ≠ ∅ → ¬ (2 ≤ S.card) →
              S = {a'} ∨ S = {b'} ∨ S = {c'} := by decide
          exact hdec a b c T hab hac hbc hne hge2
        rcases hcases with rfl | rfl | rfl
        · exact hT_a
        · exact hT_b
        · exact hT_c_and_f3.2
    have hother_sum : ∀ T : Finset (Fin 3), T ≠ ∅ → T ≠ {a, b} →
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true T)) * zStarC P₀ k i (predSlot5SC i k) +
          rename Sum.inl (gCoeff G (maskK k i false T))) * prodTri P₀ k i T) = 0 := fun T hn0 hnab ↦ by
      rw [htrue_ne0 T hn0, map_zero, zero_mul, zero_add, eCoeff_rename_inl_mul]
      by_cases hT3 : T = {a, b, c}
      · rw [hT3, hT_c_and_f3.1, zero_mul]
      · have hmiss : a ∉ T ∨ b ∉ T := by
          by_contra hboth; push Not at hboth
          by_cases hcT : c ∈ T
          · apply hT3; rw [← huniv_abc]; ext r; rw [huniv_abc]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor; · intro _; have := Finset.mem_univ r; rw [huniv_abc] at this; simpa using this
            · rintro (rfl | rfl | rfl) <;> [exact hboth.1; exact hboth.2; exact hcT]
          · apply hnab; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hr; have := Finset.mem_univ r; rw [huniv_abc] at this
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · left; rfl
              · right; rfl
              · exact absurd hr hcT
            · rintro (rfl | rfl) <;> [exact hboth.1; exact hboth.2]
        rcases hmiss with hna | hnb
        · rw [← one_mul (prodTri P₀ k i T),
            eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := a)
              (by rw [hd_eq]; simp [dAddInd, hna]), mul_zero]
        · rw [← one_mul (prodTri P₀ k i T),
            eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := b)
              (by rw [hd_eq]; simp [dAddInd, hnb]), mul_zero]
    have hsplit : ∑ T : Finset (Fin 3),
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true T)) * zStarC P₀ k i (predSlot5SC i k) +
          rename Sum.inl (gCoeff G (maskK k i false T))) * prodTri P₀ k i T) =
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true ∅)) * Zk +
          rename Sum.inl (gCoeff G (maskK k i false ∅))) * prodTri P₀ k i ∅) +
        eCoeff d ((rename Sum.inl (gCoeff G (maskK k i true {a, b})) * Zk +
          rename Sum.inl (gCoeff G (maskK k i false {a, b}))) * prodTri P₀ k i {a, b}) := by
      have hne_0ab : (∅ : Finset (Fin 3)) ≠ {a, b} :=
        fun he ↦ Finset.notMem_empty a (he ▸ Finset.mem_insert_self a {b})
      rw [← Finset.sum_subset (Finset.subset_univ ({(∅ : Finset (Fin 3)), {a, b}} : Finset (Finset (Fin 3))))]
      · rw [Finset.sum_pair hne_0ab]
      · intro T _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother_sum T hnot.1 hnot.2
    rw [hsplit, hT_ab, map_zero, zero_mul, zero_add] at h
    rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
    have hf0 : eCoeff d (prodTri P₀ k i ∅) = 0 := by
      rw [← one_mul (prodTri P₀ k i ∅)]
      exact eCoeff_mul_prodTri_eq_zero_of_total_lt hMA_P hki h1_tot0 _ (by simp [hsum_d])
    rw [hf0, mul_zero, add_zero, show prodTri P₀ k i ∅ = 1 from rfl, mul_one] at h
    have htab : eCoeff d (prodTri P₀ k i {a, b}) = S a * S b := by
      rw [← one_mul (prodTri P₀ k i {a, b}),
        eCoeff_mul_prodTri_top_slots hMA_P hki (w := 0) h1_le0 ({a, b} : Finset (Fin 3))
          (fun r hr ↦ by rw [hd_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> simp [dAddInd])]
      have he1 : eCoeff (fun r : Fin 3 ↦ if r ∈ ({a, b} : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else d r)
          (1 : MvPolynomial Var7C K) = 1 := by
        have : (fun r : Fin 3 ↦ if r ∈ ({a, b} : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else d r) = 0 := by
          funext r; rw [hd_eq]; by_cases hr : r ∈ ({a, b} : Finset (Fin 3))
          · simp [hr]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [dAddInd, hr.1, hr.2]
        rw [this]; simpa using eCoeff_rename_inl (0 : Fin 3 → ℕ) (1 : MvPolynomial (Fin 4) K)
      rw [he1, mul_one, Finset.prod_insert ha_not_b, Finset.prod_singleton]
    rw [htab] at h
    have hSab_ne : S a * S b ≠ 0 := mul_ne_zero (hS a) (hS b)
    have hSab_deg : 2 ≤ (S a * S b).degreeOf v := by
      rw [degreeOf_mul_eq_add_of_ne_zero v (hS a) (hS b)]; omega
    exact (eq_zero_of_deg_clash v hκ hκv (B := gCoeff G (maskK k i true ∅)) (gCoeff_isMA hMA _ v)
      hSab_ne hSab_deg (D := gCoeff G (maskK k i false {a, b}))
      (by dsimp only [κ, S, Zk] at h ⊢; linear_combination h)).2
  -- 9. All 8 `b = true` coefficients vanish -> diagonal elimination kills all remaining 8!
  refine eq_zero_of_all_true_maskK_zero hMA_P hMA hki hvan hS fun T ↦ ?_
  by_cases h0 : T = ∅
  · exact h0 ▸ hT_empty
  · by_cases hge2 : 2 ≤ T.card
    · exact hT_ge2 T hge2
    · have hcases : T = {a} ∨ T = {b} ∨ T = {c} := by
        have hdec : ∀ (a' b' c' : Fin 3) (S : Finset (Fin 3)),
            a' ≠ b' → a' ≠ c' → b' ≠ c' → S ≠ ∅ → ¬ (2 ≤ S.card) →
            S = {a'} ∨ S = {b'} ∨ S = {c'} := by decide
        exact hdec a b c T hab hac hbc h0 hge2
      rcases hcases with rfl | rfl | rfl
      · exact hT_a
      · exact hT_b
      · exact hT_c_and_f3.2

/-- **UNIVERSAL `L_v ≠ 0` LEMMA (`kill_G_of_c111`)**:
On ONE single pair `(k, i)` (`k ≠ i`), if `P₀` is multiaffine, all 3 slopes `triSlope P₀ k i r ≠ 0`,
`κ₁₁₁ := eCoeff ![1, 1, 1] (zStarC P₀ k i (predSlot5SC i k)) ≠ 0` with `κ₁₁₁.degreeOf v = 0`,
and `2 ≤ (S 0).degreeOf v + (S 1).degreeOf v + (S 2).degreeOf v`, then **`G = 0`**! -/
theorem kill_G_of_c111 {P₀ : MvPolynomial Pair4 K} (hMA_P : IsMA P₀)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap P₀ k i) G = 0)
    (hS : ∀ r : Fin 3, triSlope P₀ k i r ≠ 0) (v : Fin 4)
    (hκ : eCoeff ![1, 1, 1] (zStarC P₀ k i (predSlot5SC i k)) ≠ 0)
    (hκv : (eCoeff ![1, 1, 1] (zStarC P₀ k i (predSlot5SC i k))).degreeOf v = 0)
    (hSdeg : 2 ≤ (triSlope P₀ k i 0).degreeOf v + (triSlope P₀ k i 1).degreeOf v + (triSlope P₀ k i 2).degreeOf v) :
    G = 0 := by
  let Zk := zStarC P₀ k i (predSlot5SC i k)
  let S := triSlope P₀ k i
  let κ := eCoeff ![1, 1, 1] Zk
  have hZk_le1 : ∀ m ∈ Zk.support, ∀ r : Fin 3, m (Sum.inr r) ≤ 1 := zStarC_predSlot_eMA hMA_P hki
  have h1_le0 : ∀ m ∈ (1 : MvPolynomial Var7C K).support, ∀ r : Fin 3, m (Sum.inr r) ≤ 0 := fun m hm r ↦ by
    have hm0 : m = 0 := by
      by_contra hne; have hnz := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_one, ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
    subst hm0; simp
  -- Step 1: strong induction on `3 - T.card` kills ALL `b = true` with `T ≠ ∅` via `d r = if r ∈ T then 2 else 1`!
  have hT_nonempty : ∀ n : ℕ, ∀ T : Finset (Fin 3), T.Nonempty → 3 - T.card ≤ n →
      gCoeff G (maskK k i true T) = 0 := by
    intro n
    induction n with
    | zero =>
      intro T _ hle
      have hle3 : T.card ≤ 3 := by simpa using Finset.card_le_univ T
      have hT : T = Finset.univ := Finset.eq_univ_of_card T (by simp; omega)
      subst hT
      have h := congrArg (eCoeff ![2, 2, 2]) hvan
      rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
      rw [Finset.sum_eq_single Finset.univ] at h
      · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
        have hf0 : eCoeff ![2, 2, 2] (prodTri P₀ k i Finset.univ) = 0 := by
          rw [← one_mul (prodTri P₀ k i Finset.univ)]
          exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 _ (r := 0) (by decide)
        rw [hf0, mul_zero, add_zero] at h
        have htop := eCoeff_mul_prodTri_top_slots hMA_P hki (w := fun _ ↦ 1) hZk_le1 Finset.univ
          (d := ![2, 2, 2]) (fun r _ ↦ by fin_cases r <;> rfl)
        have hd1 : (fun r : Fin 3 ↦ if r ∈ (Finset.univ : Finset (Fin 3)) then (1 : ℕ) else ![2, 2, 2] r) = ![1, 1, 1] := by
          funext r; fin_cases r <;> rfl
        rw [hd1] at htop; rw [htop] at h
        exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r) hκ)
      · intro T' _ hne
        rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
        have hf0 : eCoeff ![2, 2, 2] (prodTri P₀ k i T') = 0 := by
          rw [← one_mul (prodTri P₀ k i T')]
          exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T' (r := 0) (by split_ifs <;> decide)
        have hmiss : ∃ r : Fin 3, r ∉ T' := by
          by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨r, hr⟩ := hmiss
        have ht0 := eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki (w := fun _ ↦ 1) hZk_le1 T' (r := r) (d := ![2, 2, 2])
          (by fin_cases r <;> (simp only [hr, ite_false]; decide))
        rw [hf0, ht0]; simp
      · intro h'; exact absurd (Finset.mem_univ _) h'
    | succ n ih =>
      intro T hneT hle
      by_cases hle' : 3 - T.card ≤ n
      · exact ih T hneT hle'
      · let d : Fin 3 → ℕ := fun r ↦ if r ∈ T then 2 else 1
        obtain ⟨r₀, hr₀⟩ := hneT
        have h := congrArg (eCoeff d) hvan
        rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
        rw [Finset.sum_eq_single T] at h
        · rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
          have hf0 : eCoeff d (prodTri P₀ k i T) = 0 := by
            rw [← one_mul (prodTri P₀ k i T)]
            exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := r₀) (by simp [d, hr₀])
          rw [hf0, mul_zero, add_zero] at h
          have htop := eCoeff_mul_prodTri_top_slots hMA_P hki (w := fun _ ↦ 1) hZk_le1 T
            (d := d) (fun r hr ↦ by simp [d, hr])
          have hd1 : (fun r : Fin 3 ↦ if r ∈ T then (1 : ℕ) else d r) = ![1, 1, 1] := by
            funext r; by_cases hr : r ∈ T <;> fin_cases r <;> simp [d, hr]
          rw [hd1] at htop; rw [htop] at h
          exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hS r) hκ)
        · intro T' _ hne
          rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul]
          have hf0 : eCoeff d (prodTri P₀ k i T') = 0 := by
            rw [← one_mul (prodTri P₀ k i T')]
            exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T' (r := r₀)
              (by have : (if r₀ ∈ T' then 1 else 0) ≤ 1 := by split_ifs <;> omega
                  simp only [d, hr₀, ite_true]; omega)
          rw [hf0, mul_zero, add_zero]
          by_cases hsub : T ⊆ T'
          · have hgt : T.card < T'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
            have hle3 : T'.card ≤ 3 := by simpa using Finset.card_le_univ T'
            rw [ih T' ⟨r₀, hsub hr₀⟩ (by omega), zero_mul]
          · obtain ⟨r, hrT, hrT'⟩ := Finset.not_subset.mp hsub
            rw [eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki (w := fun _ ↦ 1) hZk_le1 T' (r := r)
              (by simp [d, hrT, hrT']), mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Step 2: `d = ![1, 1, 1]` gives `κ * gC(true, ∅) + (S 0 * S 1 * S 2) * gC(false, univ) = 0` -> `deg_v` clash kills BOTH!
  have hT_empty : gCoeff G (maskK k i true ∅) = 0 := by
    have h := congrArg (eCoeff ![1, 1, 1]) hvan
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hki, eCoeff_sum] at h
    have hother : ∀ T : Finset (Fin 3), T ≠ ∅ → T ≠ Finset.univ →
        eCoeff ![1, 1, 1] ((rename Sum.inl (gCoeff G (maskK k i true T)) * Zk +
          rename Sum.inl (gCoeff G (maskK k i false T))) * prodTri P₀ k i T) = 0 := fun T hn0 hnu ↦ by
      rw [hT_nonempty 3 T (Finset.nonempty_iff_ne_empty.mpr hn0) (by omega), map_zero, zero_mul, zero_add, eCoeff_rename_inl_mul]
      have hmiss : ∃ r : Fin 3, r ∉ T := by by_contra hall; push Not at hall; exact hnu (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨r, hr⟩ := hmiss
      rw [← one_mul (prodTri P₀ k i T),
        eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 T (r := r) (d := ![1, 1, 1]) (by fin_cases r <;> (simp only [hr, ite_false]; decide)), mul_zero]
    have hsplit : ∑ T : Finset (Fin 3),
        eCoeff ![1, 1, 1] ((rename Sum.inl (gCoeff G (maskK k i true T)) * zStarC P₀ k i (predSlot5SC i k) +
          rename Sum.inl (gCoeff G (maskK k i false T))) * prodTri P₀ k i T) =
        eCoeff ![1, 1, 1] ((rename Sum.inl (gCoeff G (maskK k i true ∅)) * Zk +
          rename Sum.inl (gCoeff G (maskK k i false ∅))) * prodTri P₀ k i ∅) +
        eCoeff ![1, 1, 1] ((rename Sum.inl (gCoeff G (maskK k i true Finset.univ)) * Zk +
          rename Sum.inl (gCoeff G (maskK k i false Finset.univ))) * prodTri P₀ k i Finset.univ) := by
      have hne0u : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
      rw [← Finset.sum_subset (Finset.subset_univ ({(∅ : Finset (Fin 3)), Finset.univ} : Finset (Finset (Fin 3))))]
      · rw [Finset.sum_pair hne0u]
      · intro T _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother T hnot.1 hnot.2
    rw [hsplit, hT_nonempty 3 Finset.univ ⟨0, Finset.mem_univ 0⟩ (by omega), map_zero, zero_mul, zero_add] at h
    rw [add_mul, eCoeff_add, mul_assoc, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul, eCoeff_rename_inl_mul] at h
    have hf0 : eCoeff ![1, 1, 1] (prodTri P₀ k i ∅) = 0 := by
      rw [← one_mul (prodTri P₀ k i ∅)]
      exact eCoeff_mul_prodTri_eq_zero_of_lt hMA_P hki h1_le0 _ (r := 0) (by decide)
    rw [hf0, mul_zero, add_zero, show prodTri P₀ k i ∅ = 1 from rfl, mul_one] at h
    have htu : eCoeff ![1, 1, 1] (prodTri P₀ k i Finset.univ) = S 0 * S 1 * S 2 := by
      rw [← one_mul (prodTri P₀ k i Finset.univ),
        eCoeff_mul_prodTri_top_slots hMA_P hki (w := 0) h1_le0 Finset.univ (fun r _ ↦ by fin_cases r <;> rfl)]
      have he1 : eCoeff (fun r : Fin 3 ↦ if r ∈ (Finset.univ : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else ![1, 1, 1] r)
          (1 : MvPolynomial Var7C K) = 1 := by
        have : (fun r : Fin 3 ↦ if r ∈ (Finset.univ : Finset (Fin 3)) then (0 : Fin 3 → ℕ) r else ![1, 1, 1] r) = 0 := by
          funext r; simp
        rw [this]; simpa using eCoeff_rename_inl (0 : Fin 3 → ℕ) (1 : MvPolynomial (Fin 4) K)
      rw [he1, mul_one, Fin.prod_univ_three]
    rw [htu] at h
    have hS012_ne : S 0 * S 1 * S 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hS 0) (hS 1)) (hS 2)
    have hS012_deg : 2 ≤ (S 0 * S 1 * S 2).degreeOf v := by
      rw [degreeOf_mul_eq_add_of_ne_zero v (mul_ne_zero (hS 0) (hS 1)) (hS 2),
        degreeOf_mul_eq_add_of_ne_zero v (hS 0) (hS 1)]; exact hSdeg
    exact (eq_zero_of_deg_clash v hκ hκv (B := gCoeff G (maskK k i true ∅)) (gCoeff_isMA hMA _ v)
      hS012_ne hS012_deg (D := gCoeff G (maskK k i false Finset.univ))
      (by dsimp only [κ, S, Zk] at h ⊢; linear_combination h)).2
  -- Step 3: All 8 `b = true` coefficients vanish -> diagonal elimination kills all remaining 8!
  refine eq_zero_of_all_true_maskK_zero hMA_P hMA hki hvan hS fun T ↦ ?_
  by_cases h0 : T = ∅
  · exact h0 ▸ hT_empty
  · exact hT_nonempty 3 T (Finset.nonempty_iff_ne_empty.mpr h0) (by omega)

/-- **10-LINE LINEAR-ROOT LEMMA** (used by `kill_G_of_3ray`!):
If `H : MvPolynomial (Fin 4) K` has `H.degreeOf v ≤ 1`, and for `p, r : Fin 4` with `v, p, r` pairwise distinct:
`(X p - X r) * H + (X v - X r) * H₁ = 0` AND `(X p - X r) * H + (X v - X p) * H₂ = 0`, then `H = 0`! -/
theorem eq_zero_of_two_linear_factors {v p r : Fin 4} (hvp : v ≠ p) (hvr : v ≠ r) (hpr : p ≠ r)
    {H H₁ H₂ : MvPolynomial (Fin 4) K} (hdeg : H.degreeOf v ≤ 1)
    (heq1 : (X p - X r) * H + (X v - X r) * H₁ = 0)
    (heq2 : (X p - X r) * H + (X v - X p) * H₂ = 0) : H = 0 := by
  -- Evaluate `X v ↦ X r` in `heq1` and `X v ↦ X p` in `heq2`!
  let subR : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) v (X r))
  let subP : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) v (X p))
  have h1 := congrArg subR heq1
  have h2 := congrArg subP heq2
  simp only [subR, subP, map_add, map_mul, map_sub, map_zero, aeval_X,
    Function.update_self, Function.update_of_ne hpr, Function.update_of_ne hvp.symm,
    Function.update_of_ne hvr.symm, sub_self, zero_mul, add_zero] at h1 h2
  have hH_R : subR H = 0 := (mul_eq_zero.mp h1).resolve_left (X_sub_X_ne_zero hpr)
  have hH_P : subP H = 0 := (mul_eq_zero.mp h2).resolve_left (X_sub_X_ne_zero hpr)
  -- Since `H.degreeOf v ≤ 1`, write `H = A + B * X v` where `A = (toPolyAt v H).coeff 0`, `B = (toPolyAt v H).coeff 1`!
  let A : MvPolynomial (Fin 4) K := (toPolyAt v H).coeff 0
  let B : MvPolynomial (Fin 4) K := (toPolyAt v H).coeff 1
  have hAB : H = A + B * X v := by
    ext m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul_X']
    -- Case-split on `m v` (`0`, `1`, `≥ 2`)!
    rcases hm_v : m v with _ | n
    · have hnot : v ∉ m.support := by simp [Finsupp.mem_support_iff, hm_v]
      rw [ite_eq_right hnot, add_zero, coeff_toPolyAt_coeff, ite_eq_left hm_v]; simp
    · cases n with
      | zero =>
        have hmem : v ∈ m.support := by simp [Finsupp.mem_support_iff, hm_v]
        rw [ite_eq_left hmem, coeff_toPolyAt_coeff, coeff_toPolyAt_coeff]
        have hne0 : m v ≠ 0 := by omega
        have hsub0 : (m - Finsupp.single v 1 : Fin 4 →₀ ℕ) v = 0 := by simp [hm_v]
        rw [ite_eq_right hne0, ite_eq_left hsub0, zero_add]
        congr 1; ext u; by_cases huv : u = v
        · subst huv; simp [hm_v]
        · simp [Finsupp.tsub_apply, Finsupp.single_apply, huv]
      | succ n =>
        have hmem : v ∈ m.support := by simp [Finsupp.mem_support_iff, hm_v]
        rw [ite_eq_left hmem, coeff_toPolyAt_coeff, coeff_toPolyAt_coeff]
        have hne0 : m v ≠ 0 := by omega
        have hsub_ne : (m - Finsupp.single v 1 : Fin 4 →₀ ℕ) v ≠ 0 := by simp [hm_v]
        rw [ite_eq_right hne0, ite_eq_right hsub_ne, add_zero]
        refine MvPolynomial.notMem_support_iff.mp fun hm ↦ ?_
        have := (MvPolynomial.monomial_le_degreeOf v hm).trans hdeg; omega
  have hfix (Q : MvPolynomial (Fin 4) K) (hQ0 : Q.degreeOf v = 0) (t : MvPolynomial (Fin 4) K) :
      MvPolynomial.aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) v t) Q = Q := by
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply Q]
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom, Q.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval₂Hom_monomial, eval₂Hom_monomial]
    congr 1; refine Finsupp.prod_congr fun w hw ↦ ?_
    have hwv : w ≠ v := fun h ↦ by
      have hle := MvPolynomial.monomial_le_degreeOf v hm
      rw [hQ0] at hle
      have hpos := Finsupp.mem_support_iff.mp hw
      rw [h] at hpos; omega
    simp [Function.update_of_ne hwv]
  have hA0 : A.degreeOf v = 0 := Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
    have hnz := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_toPolyAt_coeff] at hnz
    by_contra hne; rw [ite_eq_right (by omega : m v ≠ 0)] at hnz; exact hnz rfl)
  have hB0 : B.degreeOf v = 0 := Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
    have hnz := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_toPolyAt_coeff] at hnz
    by_contra hne; rw [ite_eq_right (by omega : m v ≠ 0)] at hnz; exact hnz rfl)
  have hR_eq : A + B * X r = 0 := by
    rw [hAB] at hH_R
    dsimp only [subR] at hH_R
    rw [map_add, map_mul, aeval_X, Function.update_self, hfix A hA0 (X r), hfix B hB0 (X r)] at hH_R
    exact hH_R
  have hP_eq : A + B * X p = 0 := by
    rw [hAB] at hH_P
    dsimp only [subP] at hH_P
    rw [map_add, map_mul, aeval_X, Function.update_self, hfix A hA0 (X p), hfix B hB0 (X p)] at hH_P
    exact hH_P
  have hB_zero : B = 0 := (mul_eq_zero.mp (show (X p - X r) * B = 0 by linear_combination hP_eq - hR_eq)).resolve_left (X_sub_X_ne_zero hpr)
  have hA_zero : A = 0 := by linear_combination hP_eq - hB_zero * X p
  rw [hAB, hA_zero, hB_zero]; ring

/-- Helper 3-variable killer extracted from `kill_G_of_3ray` so both run in low heartbeats. -/
private theorem kill_3var_of_3ray {P₀ : MvPolynomial Pair4 K}
    {k i : Fin 5} {a b : Fin 3} (hab : a ≠ b)
    {v p r : Fin 4} (hvp : v ≠ p) (hvr : v ≠ r) (hpr : p ≠ r)
    {lam εa εb : K} (hlam : lam ≠ 0) (hεa : εa ≠ 0) (hεb : εb ≠ 0)
    (hZk : zStarC P₀ k i (predSlot5SC i k) =
      rename Sum.inl (C lam * (X p - X r)) * (X (Sum.inr b) - X (Sum.inr a)))
    (hZa : zStarC P₀ k i (triSlotSC k i a) =
      rename Sum.inl (C (lam * εa) * (X v - X r)) * (X (Sum.inl v) - X (Sum.inr a)))
    (hZb : zStarC P₀ k i (triSlotSC k i b) =
      rename Sum.inl (C (lam * εb) * (X v - X p)) * (X (Sum.inl v) - X (Sum.inr b)))
    (fT fF : Finset (Fin 3) → MvPolynomial (Fin 4) K)
    (hdegV : ∀ T', T' ⊆ {a, b} → (fT T').degreeOf v ≤ 1)
    (hsum0 : (∑ T' ∈ ({∅, {a}, {b}, {a, b}} : Finset (Finset (Fin 3))),
      (rename Sum.inl (fT T') * zStarC P₀ k i (predSlot5SC i k) + rename Sum.inl (fF T')) *
        prodTri P₀ k i T') = 0) :
    ∀ T' ∈ ({∅, {a}, {b}, {a, b}} : Finset (Finset (Fin 3))), fT T' = 0 ∧ fF T' = 0 := by
  let Zk := zStarC P₀ k i (predSlot5SC i k)
  let A₀ : MvPolynomial (Fin 4) K := C lam * (X p - X r)
  let B₀ : MvPolynomial (Fin 4) K := C (lam * εa) * (X v - X r)
  let C₀ : MvPolynomial (Fin 4) K := C (lam * εb) * (X v - X p)
  have hA₀ : A₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hlam) (X_sub_X_ne_zero hpr)
  have hB₀ : B₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hlam hεa)) (X_sub_X_ne_zero hvr)
  have hC₀ : C₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hlam hεb)) (X_sub_X_ne_zero hvp)
  have hZ_ab : prodTri P₀ k i {a, b} = zStarC P₀ k i (triSlotSC k i a) * zStarC P₀ k i (triSlotSC k i b) := by
    unfold prodTri; rw [Finset.prod_insert (by simp [hab]), Finset.prod_singleton]
  have hZ_a : prodTri P₀ k i {a} = zStarC P₀ k i (triSlotSC k i a) := by unfold prodTri; simp
  have hZ_b : prodTri P₀ k i {b} = zStarC P₀ k i (triSlotSC k i b) := by unfold prodTri; simp
  have hZ_0 : prodTri P₀ k i ∅ = 1 := rfl
  have hne0a : (∅ : Finset (Fin 3)) ∉ ({({a} : Finset (Fin 3)), {b}, {a, b}} : Finset (Finset (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Finset.empty_ne_singleton a, Finset.empty_ne_singleton b,
      fun h ↦ Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {b})⟩
  have hneab1 : ({a} : Finset (Fin 3)) ∉ ({({b} : Finset (Fin 3)), {a, b}} : Finset (Finset (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hab (Finset.singleton_injective h),
      fun h ↦ by have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton] at this; omega⟩
  have hneb2 : ({b} : Finset (Fin 3)) ∉ ({({a, b} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ by have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton] at this; omega
  rw [Finset.sum_insert hne0a, Finset.sum_insert hneab1, Finset.sum_insert hneb2, Finset.sum_singleton,
    hZ_0, hZ_a, hZ_b, hZ_ab, mul_one] at hsum0
  let ea : MvPolynomial Var7C K := X (Sum.inr a)
  let eb : MvPolynomial Var7C K := X (Sum.inr b)
  let xv : MvPolynomial Var7C K := X (Sum.inl v)
  have hexp :
      rename Sum.inl (fT {a, b} * A₀ * B₀ * C₀) * ((eb - ea) * (xv - ea) * (xv - eb)) +
      rename Sum.inl (fF {a, b} * B₀ * C₀) * ((xv - ea) * (xv - eb)) +
      rename Sum.inl (fT {a} * A₀ * B₀) * ((eb - ea) * (xv - ea)) +
      rename Sum.inl (fF {a} * B₀) * (xv - ea) +
      rename Sum.inl (fT {b} * A₀ * C₀) * ((eb - ea) * (xv - eb)) +
      rename Sum.inl (fF {b} * C₀) * (xv - eb) +
      rename Sum.inl (fT ∅ * A₀) * (eb - ea) +
      rename Sum.inl (fF ∅) = 0 := by
    rw [← hsum0]; dsimp only [Zk, A₀, B₀, C₀, ea, eb, xv]
    rw [hZk, hZa, hZb]; simp only [map_mul]; ring
  have hec (d : Fin 3 → ℕ) := congrArg (eCoeff d) hexp
  have hcoeff_ev (d : Fin 3 → ℕ) :
      (fT {a, b} * A₀ * B₀ * C₀) * eCoeff d ((eb - ea) * (xv - ea) * (xv - eb)) +
      (fF {a, b} * B₀ * C₀) * eCoeff d ((xv - ea) * (xv - eb)) +
      (fT {a} * A₀ * B₀) * eCoeff d ((eb - ea) * (xv - ea)) +
      (fF {a} * B₀) * eCoeff d (xv - ea) +
      (fT {b} * A₀ * C₀) * eCoeff d ((eb - ea) * (xv - eb)) +
      (fF {b} * C₀) * eCoeff d (xv - eb) +
      (fT ∅ * A₀) * eCoeff d (eb - ea) +
      (fF ∅) * eCoeff d (1 : MvPolynomial Var7C K) = 0 := by
    have h := hec d
    rw [eCoeff_zero] at h
    simp only [eCoeff_add, eCoeff_rename_inl_mul] at h
    have h1 : eCoeff d (rename Sum.inl (fF ∅)) = fF ∅ * eCoeff d (1 : MvPolynomial Var7C K) := by
      rw [← eCoeff_rename_inl_mul, mul_one]
    rw [h1] at h; exact h
  have h1_ev (d : Fin 3 → ℕ) : eCoeff d (1 : MvPolynomial Var7C K) = if d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 then 1 else 0 := by
    have h := eCoeff_rename_inl d (1 : MvPolynomial (Fin 4) K)
    rw [map_one] at h; rw [h]
    have hiff : d = 0 ↔ d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
      constructor; · rintro rfl; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h0, h1, h2⟩; funext r'; fin_cases r' <;> assumption
    by_cases hd : d = 0
    · rw [ite_eq_left hd, ite_eq_left (hiff.mp hd)]
    · rw [ite_eq_right hd, ite_eq_right (mt hiff.mpr hd)]
  have hX1 (r' : Fin 3) (d' : Fin 3 → ℕ) : eCoeff d' (X (Sum.inr r') : MvPolynomial Var7C K) =
      if 1 ≤ d' r' then eCoeff (Function.update d' r' (d' r' - 1)) (1 : MvPolynomial Var7C K) else 0 := by
    rw [← mul_one (X (Sum.inr r') : MvPolynomial Var7C K), eCoeff_X_inr_mul]
  have hX0 (v' : Fin 4) (d' : Fin 3 → ℕ) : eCoeff d' (X (Sum.inl v') : MvPolynomial Var7C K) =
      X v' * eCoeff d' (1 : MvPolynomial Var7C K) := by
    rw [← mul_one (X (Sum.inl v') : MvPolynomial Var7C K), eCoeff_X_inl_mul]
  have hev_21 : fT {a, b} = 0 := by
    have h := hcoeff_ev (Pi.single a 2 + Pi.single b 1)
    have hv1 : eCoeff (Pi.single a 2 + Pi.single b 1) ((eb - ea) * (xv - ea) * (xv - eb)) = -1 ∧
        eCoeff (Pi.single a 2 + Pi.single b 1) ((xv - ea) * (xv - eb)) = 0 ∧
        eCoeff (Pi.single a 2 + Pi.single b 1) ((eb - ea) * (xv - ea)) = 0 ∧
        eCoeff (Pi.single a 2 + Pi.single b 1) (xv - ea) = 0 ∧
        eCoeff (Pi.single a 2 + Pi.single b 1) ((eb - ea) * (xv - eb)) = 0 ∧
        eCoeff (Pi.single a 2 + Pi.single b 1) (xv - eb) = 0 ∧
        eCoeff (Pi.single a 2 + Pi.single b 1) (eb - ea) = 0 ∧
        eCoeff (Pi.single a 2 + Pi.single b 1) (1 : MvPolynomial Var7C K) = 0 := by
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals (dsimp only [ea, eb, xv]; simp only [mul_assoc, sub_mul, mul_sub, eCoeff_sub, eCoeff_X_inr_mul, eCoeff_X_inl_mul, hX1, hX0, h1_ev]; norm_num [Pi.single_apply, Function.update])
    rcases hv1 with ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩
    rw [v1, v2, v3, v4, v5, v6, v7, v8] at h
    exact (mul_eq_zero.mp (show fT {a, b} * (A₀ * B₀ * C₀) = 0 by linear_combination -h)).resolve_right (mul_ne_zero (mul_ne_zero hA₀ hB₀) hC₀)
  have hev_20 : fT {a} = 0 := by
    have h := hcoeff_ev (Pi.single a 2)
    rw [hev_21, zero_mul, zero_mul, zero_mul, zero_mul, zero_add] at h
    have hv : eCoeff (Pi.single a 2) ((xv - ea) * (xv - eb)) = 0 ∧
        eCoeff (Pi.single a 2) ((eb - ea) * (xv - ea)) = 1 ∧
        eCoeff (Pi.single a 2) (xv - ea) = 0 ∧
        eCoeff (Pi.single a 2) ((eb - ea) * (xv - eb)) = 0 ∧
        eCoeff (Pi.single a 2) (xv - eb) = 0 ∧
        eCoeff (Pi.single a 2) (eb - ea) = 0 ∧
        eCoeff (Pi.single a 2) (1 : MvPolynomial Var7C K) = 0 := by
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals (dsimp only [ea, eb, xv]; simp only [sub_mul, mul_sub, eCoeff_sub, eCoeff_X_inr_mul, eCoeff_X_inl_mul, hX1, hX0, h1_ev]; norm_num [Pi.single_apply, Function.update])
    rcases hv with ⟨v2, v3, v4, v5, v6, v7, v8⟩
    rw [v2, v3, v4, v5, v6, v7, v8] at h
    exact (mul_eq_zero.mp (show fT {a} * (A₀ * B₀) = 0 by linear_combination h)).resolve_right (mul_ne_zero hA₀ hB₀)
  have hev_02 : fT {b} = 0 := by
    have h := hcoeff_ev (Pi.single b 2)
    rw [hev_21, hev_20] at h; simp only [zero_mul, zero_add, add_zero] at h
    have hv : eCoeff (Pi.single b 2) ((xv - ea) * (xv - eb)) = 0 ∧
        eCoeff (Pi.single b 2) (xv - ea) = 0 ∧
        eCoeff (Pi.single b 2) ((eb - ea) * (xv - eb)) = -1 ∧
        eCoeff (Pi.single b 2) (xv - eb) = 0 ∧
        eCoeff (Pi.single b 2) (eb - ea) = 0 ∧
        eCoeff (Pi.single b 2) (1 : MvPolynomial Var7C K) = 0 := by
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals (dsimp only [ea, eb, xv]; simp only [sub_mul, mul_sub, eCoeff_sub, eCoeff_X_inr_mul, eCoeff_X_inl_mul, hX1, hX0, h1_ev]; norm_num [Pi.single_apply, Function.update])
    rcases hv with ⟨v2, v4, v5, v6, v7, v8⟩
    rw [v2, v4, v5, v6, v7, v8] at h
    exact (mul_eq_zero.mp (show fT {b} * (A₀ * C₀) = 0 by linear_combination -h)).resolve_right (mul_ne_zero hA₀ hC₀)
  have hev_11 : fF {a, b} = 0 := by
    have h := hcoeff_ev (Pi.single a 1 + Pi.single b 1)
    rw [hev_21, hev_20, hev_02] at h; simp only [zero_mul, zero_add, add_zero] at h
    have hv : eCoeff (Pi.single a 1 + Pi.single b 1) ((xv - ea) * (xv - eb)) = 1 ∧
        eCoeff (Pi.single a 1 + Pi.single b 1) (xv - ea) = 0 ∧
        eCoeff (Pi.single a 1 + Pi.single b 1) (xv - eb) = 0 ∧
        eCoeff (Pi.single a 1 + Pi.single b 1) (eb - ea) = 0 ∧
        eCoeff (Pi.single a 1 + Pi.single b 1) (1 : MvPolynomial Var7C K) = 0 := by
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals (dsimp only [ea, eb, xv]; simp only [sub_mul, mul_sub, eCoeff_sub, eCoeff_X_inr_mul, eCoeff_X_inl_mul, hX1, hX0, h1_ev]; norm_num [Pi.single_apply, Function.update])
    rcases hv with ⟨v2, v4, v6, v7, v8⟩
    rw [v2, v4, v6, v7, v8] at h
    exact (mul_eq_zero.mp (show fF {a, b} * (B₀ * C₀) = 0 by linear_combination h)).resolve_right (mul_ne_zero hB₀ hC₀)
  have hrel_a : (X p - X r) * fT ∅ + (X v - X r) * (C εa * fF {a}) = 0 := by
    have h := hcoeff_ev (Pi.single a 1)
    rw [hev_21, hev_20, hev_02, hev_11] at h; simp only [zero_mul, zero_add, add_zero] at h
    have hv : eCoeff (Pi.single a 1) (xv - ea) = -1 ∧
        eCoeff (Pi.single a 1) (xv - eb) = 0 ∧
        eCoeff (Pi.single a 1) (eb - ea) = -1 ∧
        eCoeff (Pi.single a 1) (1 : MvPolynomial Var7C K) = 0 := by
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals (dsimp only [ea, eb, xv]; simp only [eCoeff_sub, hX1, hX0, h1_ev]; norm_num [Pi.single_apply, Function.update])
    rcases hv with ⟨v4, v6, v7, v8⟩
    rw [v4, v6, v7, v8] at h
    exact eq_zero_of_C_mul_eq_zero_sc hlam (by dsimp only [A₀, B₀] at h; simp only [map_mul] at h; linear_combination -h)
  have hrel_b : (X p - X r) * fT ∅ + (X v - X p) * (C (-εb) * fF {b}) = 0 := by
    have h := hcoeff_ev (Pi.single b 1)
    rw [hev_21, hev_20, hev_02, hev_11] at h; simp only [zero_mul, zero_add, add_zero] at h
    have hv : eCoeff (Pi.single b 1) (xv - ea) = 0 ∧
        eCoeff (Pi.single b 1) (xv - eb) = -1 ∧
        eCoeff (Pi.single b 1) (eb - ea) = 1 ∧
        eCoeff (Pi.single b 1) (1 : MvPolynomial Var7C K) = 0 := by
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals (dsimp only [ea, eb, xv]; simp only [eCoeff_sub, hX1, hX0, h1_ev]; norm_num [Pi.single_apply, Function.update])
    rcases hv with ⟨v4, v6, v7, v8⟩
    rw [v4, v6, v7, v8] at h
    exact eq_zero_of_C_mul_eq_zero_sc hlam (by dsimp only [A₀, C₀] at h; simp only [map_mul, map_neg] at h ⊢; linear_combination h)
  have hfT0 : fT ∅ = 0 := eq_zero_of_two_linear_factors hvp hvr hpr (hdegV ∅ (Finset.empty_subset _)) hrel_a hrel_b
  have hfFa : fF {a} = 0 := by
    rw [hfT0, mul_zero, zero_add] at hrel_a
    exact eq_zero_of_C_mul_eq_zero_sc hεa ((mul_eq_zero.mp hrel_a).resolve_left (X_sub_X_ne_zero hvr))
  have hfFb : fF {b} = 0 := by
    rw [hfT0, mul_zero, zero_add] at hrel_b
    exact eq_zero_of_C_mul_eq_zero_sc (neg_ne_zero.mpr hεb) ((mul_eq_zero.mp hrel_b).resolve_left (X_sub_X_ne_zero hvp))
  have hfF0 : fF ∅ = 0 := by
    have h := hcoeff_ev 0
    rw [hev_21, hev_20, hev_02, hev_11, hfT0, hfFa, hfFb] at h
    simp only [zero_mul, zero_add, add_zero, h1_ev, Pi.zero_apply, and_self, ite_true, mul_one] at h
    exact h
  intro T' hT'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT'
  rcases hT' with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

/-- **UNIVERSAL 3-RAY LEMMA B (`kill_G_of_3ray`)**:
Closes ALL THREE degree-2 rays (`(y02-y12)(y03-y13)`, `(y02-y03)(y12-y13)`, `(y01-y02)(y13-y23)`) in ONE stroke! -/
theorem kill_G_of_3ray {P₀ : MvPolynomial Pair4 K} (hMA_P : IsMA P₀)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k i : Fin 5} (hki : k ≠ i) (hvan : eval₂ C (starCMap P₀ k i) G = 0)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {v p r : Fin 4} (hvp : v ≠ p) (hvr : v ≠ r) (hpr : p ≠ r)
    {lam εa εb : K} (hlam : lam ≠ 0) (hεa : εa ≠ 0) (hεb : εb ≠ 0)
    (hZk : zStarC P₀ k i (predSlot5SC i k) =
      rename Sum.inl (C lam * (X p - X r)) * (X (Sum.inr b) - X (Sum.inr a)))
    (hZa : zStarC P₀ k i (triSlotSC k i a) =
      rename Sum.inl (C (lam * εa) * (X v - X r)) * (X (Sum.inl v) - X (Sum.inr a)))
    (hZb : zStarC P₀ k i (triSlotSC k i b) =
      rename Sum.inl (C (lam * εb) * (X v - X p)) * (X (Sum.inl v) - X (Sum.inr b)))
    (hSc : triSlope P₀ k i c ≠ 0) :
    G = 0 := by
  let Zk := zStarC P₀ k i (predSlot5SC i k)
  let subAB : Finset (Finset (Fin 3)) := {∅, {a}, {b}, {a, b}}
  let P_c : MvPolynomial Var7C K := ∑ T' ∈ subAB,
    (rename Sum.inl (gCoeff G (maskK k i true (insert c T'))) * Zk +
     rename Sum.inl (gCoeff G (maskK k i false (insert c T')))) * prodTri P₀ k i T'
  let P_no : MvPolynomial Var7C K := ∑ T' ∈ subAB,
    (rename Sum.inl (gCoeff G (maskK k i true T')) * Zk +
     rename Sum.inl (gCoeff G (maskK k i false T'))) * prodTri P₀ k i T'
  have hpart : (Finset.univ : Finset (Finset (Fin 3))) = subAB.image (insert c) ∪ subAB := by
    have hdec : ∀ (a' b' c' : Fin 3), a' ≠ b' → a' ≠ c' → b' ≠ c' →
        (Finset.univ : Finset (Finset (Fin 3))) =
          ({∅, {a'}, {b'}, {a', b'}} : Finset (Finset (Fin 3))).image (insert c') ∪ {∅, {a'}, {b'}, {a', b'}} := by
      decide
    exact hdec a b c hab hac hbc
  have hnotc : ∀ T' ∈ subAB, c ∉ T' := fun T' hT' ↦ by
    simp only [subAB, Finset.mem_insert, Finset.mem_singleton] at hT'
    rcases hT' with rfl | rfl | rfl | rfl <;> simp [hac.symm, hbc.symm]
  have hsplit_all : eval₂ C (starCMap P₀ k i) G = P_c * zStarC P₀ k i (triSlotSC k i c) + P_no := by
    rw [eval₂_starCMap_maskK hMA hki]
    have hdisj : Disjoint (subAB.image (insert c)) subAB := Finset.disjoint_left.mpr fun T h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨T', _, rfl⟩
      exact hnotc _ h2 (Finset.mem_insert_self c T')
    have hinj : Set.InjOn (insert c) (subAB : Set (Finset (Fin 3))) := fun T₁ h₁ T₂ h₂ heq ↦ by
      have h1 := hnotc T₁ h₁; have h2 := hnotc T₂ h₂
      ext r'; by_cases hr : r' = c
      · subst hr; simp [h1, h2]
      · have := congrArg (fun S : Finset (Fin 3) ↦ r' ∈ S) heq
        simpa [Finset.mem_insert, hr] using this
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
    dsimp only [P_c, P_no, Zk]
    rw [Finset.sum_mul]
    refine congrArg (· + _) (Finset.sum_congr rfl fun T' hT' ↦ ?_)
    have hpr : prodTri P₀ k i (insert c T') = prodTri P₀ k i T' * zStarC P₀ k i (triSlotSC k i c) := by
      unfold prodTri; rw [Finset.prod_insert (hnotc T' hT')]; ring
    rw [hpr]; ring
  have hZk_noc : ∀ m ∈ Zk.support, m (Sum.inr c) = 0 := fun m hm ↦ by
    dsimp only [Zk] at hm; rw [hZk, mul_sub, sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have hm2 : m₂ = Finsupp.single (Sum.inr b) 1 := Finset.mem_singleton.mp (by rw [X] at hm₂; exact MvPolynomial.support_monomial_subset hm₂)
      have hm1_c : m₁ (Sum.inr c) = 0 := by
        rw [MvPolynomial.mem_support_iff] at hm₁; by_contra hnc; apply hm₁
        exact MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ by
          exfalso; apply hnc; have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr c)) hs
          rw [Finsupp.mapDomain_of_notMem_range] at this; exact this.symm; rintro ⟨_, h⟩; cases h
      subst hm2; simp [hm1_c, hbc.symm]
    · rw [MvPolynomial.support_neg] at h2
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have hm2 : m₂ = Finsupp.single (Sum.inr a) 1 := Finset.mem_singleton.mp (by rw [X] at hm₂; exact MvPolynomial.support_monomial_subset hm₂)
      have hm1_c : m₁ (Sum.inr c) = 0 := by
        rw [MvPolynomial.mem_support_iff] at hm₁; by_contra hnc; apply hm₁
        exact MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ by
          exfalso; apply hnc; have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr c)) hs
          rw [Finsupp.mapDomain_of_notMem_range] at this; exact this.symm; rintro ⟨_, h⟩; cases h
      subst hm2; simp [hm1_c, hac.symm]
  have hP_noc : ∀ (fT fF : Finset (Fin 3) → MvPolynomial (Fin 4) K),
      ∀ m ∈ (∑ T' ∈ subAB, (rename Sum.inl (fT T') * Zk + rename Sum.inl (fF T')) * prodTri P₀ k i T').support,
        m (Sum.inr c) = 0 := fun fT fF m hm ↦ by
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨T', hT', hmT⟩
    have hcnot := hnotc T' hT'
    have hprod_noc : ∀ m₂ ∈ (prodTri P₀ k i T').support, m₂ (Sum.inr c) = 0 := fun m₂ hm₂ ↦ by
      have h1 : prodTri P₀ k i T' = (1 : MvPolynomial Var7C K) * prodTri P₀ k i T' := (one_mul _).symm
      rw [h1] at hm₂
      have hle := support_mul_prodTri_le hMA_P hki (w := 0) (fun m0 hm0 r' ↦ by
        have : m0 = 0 := by by_contra hne; have hnz := MvPolynomial.mem_support_iff.mp hm0; rw [coeff_one, ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
        subst this; simp) T' m₂ hm₂ c
      simp [hcnot] at hle; exact hle
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmT) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have h2 := hprod_noc m₂ hm₂
    have h1 : m₁ (Sum.inr c) = 0 := by
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm₁) with hA | hB
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hA) with ⟨mA, hmA, mZ, hmZ, rfl⟩
        have hmA_c : mA (Sum.inr c) = 0 := by
          rw [MvPolynomial.mem_support_iff] at hmA; by_contra hnc; apply hmA
          exact MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ by
            exfalso; apply hnc; have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr c)) hs
            rw [Finsupp.mapDomain_of_notMem_range] at this; exact this.symm; rintro ⟨_, h⟩; cases h
        simp [hmA_c, hZk_noc mZ hmZ]
      · rw [MvPolynomial.mem_support_iff] at hB; by_contra hnc; apply hB
        exact MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ by
          exfalso; apply hnc; have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr c)) hs
          rw [Finsupp.mapDomain_of_notMem_range] at this; exact this.symm; rintro ⟨_, h⟩; cases h
    simp [h1, h2]
  have hPc_noc : ∀ m ∈ P_c.support, m (Sum.inr c) = 0 := hP_noc _ _
  have hPno_noc : ∀ m ∈ P_no.support, m (Sum.inr c) = 0 := hP_noc _ _
  have hPc_zero : P_c = 0 := by
    rw [hsplit_all, zStarC_triSlot_eq hMA_P hki c] at hvan
    have hScP : P_c * rename Sum.inl (triSlope P₀ k i c) = 0 := by
      ext m
      by_cases hmc : m (Sum.inr c) = 0
      · have hmc1 : (m + Finsupp.single (Sum.inr c) 1 : Var7C →₀ ℕ) (Sum.inr c) = 1 := by simp [hmc]
        have hc0 := congrArg (fun Q : MvPolynomial Var7C K ↦ Q.coeff (m + Finsupp.single (Sum.inr c) 1)) hvan
        rw [MvPolynomial.coeff_zero, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc0
        have hPno0 : P_no.coeff (m + Finsupp.single (Sum.inr c) 1) = 0 :=
          MvPolynomial.notMem_support_iff.mp fun hm ↦ by have := hPno_noc _ hm; omega
        have hRc0 : (P_c * rename Sum.inl (eCoeff 0 (zStarC P₀ k i (triSlotSC k i c)))).coeff (m + Finsupp.single (Sum.inr c) 1) = 0 :=
          MvPolynomial.notMem_support_iff.mp fun hm ↦ by
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, heq⟩
            have h1 := hPc_noc m₁ hm₁
            have h2 : m₂ (Sum.inr c) = 0 := by
              rw [MvPolynomial.mem_support_iff] at hm₂; by_contra hnc; apply hm₂
              exact MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ by
                exfalso; apply hnc; have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr c)) hs
                rw [Finsupp.mapDomain_of_notMem_range] at this; exact this.symm; rintro ⟨_, h⟩; cases h
            have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr c)) heq
            simp [h1, h2, hmc1] at this
        have hXterm : (P_c * (rename Sum.inl (eCoeff (Pi.single c 1) (zStarC P₀ k i (triSlotSC k i c))) * X (Sum.inr c))).coeff
            (m + Finsupp.single (Sum.inr c) 1) = (P_c * rename Sum.inl (triSlope P₀ k i c)).coeff m := by
          rw [← mul_assoc, MvPolynomial.coeff_mul_X']
          have hmem : Sum.inr c ∈ (m + Finsupp.single (Sum.inr c) 1).support := by simp [Finsupp.mem_support_iff, hmc1]
          rw [ite_eq_left hmem]; congr 1; simp
        rw [hPno0, hRc0, hXterm, add_zero, add_zero] at hc0
        exact hc0
      · rw [MvPolynomial.coeff_zero]
        exact MvPolynomial.notMem_support_iff.mp fun hm ↦ by
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
          have h1 := hPc_noc m₁ hm₁
          have h2 : m₂ (Sum.inr c) = 0 := by
            rw [MvPolynomial.mem_support_iff] at hm₂; by_contra hnc; apply hm₂
            exact MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ by
              exfalso; apply hnc; have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr c)) hs
              rw [Finsupp.mapDomain_of_notMem_range] at this; exact this.symm; rintro ⟨_, h⟩; cases h
          simp [h1, h2] at hmc
    have hSc_ren : rename Sum.inl (triSlope P₀ k i c) ≠ (0 : MvPolynomial Var7C K) := fun h ↦
      hSc (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h))
    exact (mul_eq_zero.mp hScP).resolve_right hSc_ren
  have hPno_zero : P_no = 0 := by
    rw [hsplit_all, hPc_zero, zero_mul, zero_add] at hvan; exact hvan
  have hc_kill := kill_3var_of_3ray hab hvp hvr hpr hlam hεa hεb hZk hZa hZb
    (fun T' ↦ gCoeff G (maskK k i true (insert c T'))) (fun T' ↦ gCoeff G (maskK k i false (insert c T')))
    (fun T' _ ↦ gCoeff_isMA hMA _ v) hPc_zero
  have hno_kill := kill_3var_of_3ray hab hvp hvr hpr hlam hεa hεb hZk hZa hZb
    (fun T' ↦ gCoeff G (maskK k i true T')) (fun T' ↦ gCoeff G (maskK k i false T'))
    (fun T' _ ↦ gCoeff_isMA hMA _ v) hPno_zero
  have hallS : ∀ S : Fin 4 → Bool, gCoeff G S = 0 := fun S ↦ by
    obtain ⟨b', T, rfl⟩ := maskK_surjective hki S
    have hmem_T : T ∈ subAB.image (insert c) ∪ subAB := hpart ▸ Finset.mem_univ T
    rcases Finset.mem_union.mp hmem_T with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨T', hT', rfl⟩
      cases b'
      · exact (hc_kill T' hT').2
      · exact (hc_kill T' hT').1
    · cases b'
      · exact (hno_kill T h2).2
      · exact (hno_kill T h2).1
  exact eq_zero_of_all_g16_zero hMA (hallS _) (fun q ↦ hallS _) (fun a' b' _ ↦ hallS _) (fun q ↦ hallS _) (hallS _)

end UniversalStarC

/-! ## 2. Zero-Heartbeat `eCoeffProd3` Evaluator & Degree-2 TI Classification (`star_c_class_deg2_ti`) -/

section Deg2TI

variable {K : Type*} [Field K]

/-- Computable 0-heartbeat evaluator for `eCoeff ![d0, d1, d2] (L.map X).prod` for ANY list `L : List Var7C`! -/
def eCoeffProd3 : List Var7C → ℕ → ℕ → ℕ → MvPolynomial (Fin 4) K
  | [], d0, d1, d2 => if d0 = 0 ∧ d1 = 0 ∧ d2 = 0 then 1 else 0
  | Sum.inl q :: rest, d0, d1, d2 => X q * eCoeffProd3 rest d0 d1 d2
  | Sum.inr 0 :: rest, d0, d1, d2 => if 1 ≤ d0 then eCoeffProd3 rest (d0 - 1) d1 d2 else 0
  | Sum.inr 1 :: rest, d0, d1, d2 => if 1 ≤ d1 then eCoeffProd3 rest d0 (d1 - 1) d2 else 0
  | Sum.inr 2 :: rest, d0, d1, d2 => if 1 ≤ d2 then eCoeffProd3 rest d0 d1 (d2 - 1) else 0

theorem eCoeff_list_prod (L : List Var7C) (d0 d1 d2 : ℕ) :
    eCoeff ![d0, d1, d2] (L.map (X : Var7C → MvPolynomial Var7C K)).prod = eCoeffProd3 L d0 d1 d2 := by
  induction L generalizing d0 d1 d2 with
  | nil =>
    simp only [List.map_nil, List.prod_nil, eCoeffProd3]
    have h := eCoeff_rename_inl ![d0, d1, d2] (1 : MvPolynomial (Fin 4) K)
    rw [map_one] at h; rw [h]
    have hiff : (![d0, d1, d2] : Fin 3 → ℕ) = 0 ↔ d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
      constructor
      · intro he; exact ⟨congrFun he 0, congrFun he 1, congrFun he 2⟩
      · rintro ⟨h0, h1, h2⟩; funext r; fin_cases r <;> assumption
    by_cases h0 : (![d0, d1, d2] : Fin 3 → ℕ) = 0
    · rw [ite_eq_left h0, ite_eq_left (hiff.mp h0)]
    · rw [ite_eq_right h0, ite_eq_right (mt hiff.mpr h0)]
  | cons u rest ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases u with q | r
    · rw [eCoeff_X_inl_mul, ih, eCoeffProd3]
    · fin_cases r
      · rw [eCoeff_X_inr_mul]
        change (if 1 ≤ d0 then eCoeff (Function.update ![d0, d1, d2] 0 (d0 - 1)) _ else 0) = _
        have hup : Function.update (![d0, d1, d2] : Fin 3 → ℕ) 0 (d0 - 1) = ![d0 - 1, d1, d2] := by
          funext x; fin_cases x <;> rfl
        rw [hup, ih]; rfl
      · rw [eCoeff_X_inr_mul]
        change (if 1 ≤ d1 then eCoeff (Function.update ![d0, d1, d2] 1 (d1 - 1)) _ else 0) = _
        have hup : Function.update (![d0, d1, d2] : Fin 3 → ℕ) 1 (d1 - 1) = ![d0, d1 - 1, d2] := by
          funext x; fin_cases x <;> rfl
        rw [hup, ih]; rfl
      · rw [eCoeff_X_inr_mul]
        change (if 1 ≤ d2 then eCoeff (Function.update ![d0, d1, d2] 2 (d2 - 1)) _ else 0) = _
        have hup : Function.update (![d0, d1, d2] : Fin 3 → ℕ) 2 (d2 - 1) = ![d0, d1, d2 - 1] := by
          funext x; fin_cases x <;> rfl
        rw [hup, ih]; rfl

/-- Helper: `eCoeff ![d0, d1, d2] (X u * X v)` via `eCoeffProd3 [u, v]`. -/
theorem eCoeff_X_mul_X (u v : Var7C) (d0 d1 d2 : ℕ) :
    eCoeff ![d0, d1, d2] ((X u : MvPolynomial Var7C K) * X v) = eCoeffProd3 [u, v] d0 d1 d2 := by
  simpa using eCoeff_list_prod (K := K) [u, v] d0 d1 d2

/-- Helper: `eCoeff ![d0, d1, d2] (X u * X v * X w)` via `eCoeffProd3 [u, v, w]`. -/
theorem eCoeff_X_mul_X_mul_X (u v w : Var7C) (d0 d1 d2 : ℕ) :
    eCoeff ![d0, d1, d2] ((X u : MvPolynomial Var7C K) * X v * X w) = eCoeffProd3 [u, v, w] d0 d1 d2 := by
  simpa [mul_assoc] using eCoeff_list_prod (K := K) [u, v, w] d0 d1 d2

/-- Shorthand for the 6 `Pair4` elements. -/
abbrev _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h : Pair4 := ⟨(0, 1), by decide⟩
abbrev _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h : Pair4 := ⟨(0, 2), by decide⟩
abbrev _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h : Pair4 := ⟨(0, 3), by decide⟩
abbrev _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h : Pair4 := ⟨(1, 2), by decide⟩
abbrev _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h : Pair4 := ⟨(1, 3), by decide⟩
abbrev _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h : Pair4 := ⟨(2, 3), by decide⟩

/-- Variable mapping of `zStarC` on `p : Pair4`. -/
def starCVar (k i : Fin 5) (q : Fin 4) (p : Pair4) : Var7C :=
  edge5ToVar7 k i (upEdge5 (i.succAbove q) (pair4Comp p))

/-- Helper: linear combination `c0*s0 + c1*s1 + c2*s2 + c3*s3` has `L ≠ 0 ∧ 1 ≤ L.degreeOf v` when `c v ≠ 0`! -/
theorem lin4_ne_zero_and_deg_ge1 (c0 c1 c2 c3 : K) (v : Fin 4)
    (hv : (![c0, c1, c2, c3] : Fin 4 → K) v ≠ 0) :
    let L : MvPolynomial (Fin 4) K := C c0 * X 0 + C c1 * X 1 + C c2 * X 2 + C c3 * X 3
    L ≠ 0 ∧ 1 ≤ L.degreeOf v := by
  intro L
  have hcf : L.coeff (Finsupp.single v 1) = (![c0, c1, c2, c3] : Fin 4 → K) v := by
    have hX (q : Fin 4) (a : K) : (C a * X q : MvPolynomial (Fin 4) K).coeff (Finsupp.single v 1) =
        if q = v then a else 0 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
      by_cases hq : q = v
      · subst hq; simp
      · have hne : Finsupp.single q 1 ≠ Finsupp.single v 1 := fun h ↦
          hq (by have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f q) h; simp [hq] at this)
        rw [ite_eq_right hne, mul_zero, ite_eq_right hq]
    dsimp only [L]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hX]
    fin_cases v <;> simp
  have hmem : Finsupp.single v 1 ∈ L.support := MvPolynomial.mem_support_iff.mpr (by rw [hcf]; exact hv)
  refine ⟨fun h0 ↦ hv (by rw [← hcf, h0]; simp), ?_⟩
  have := MvPolynomial.monomial_le_degreeOf v hmem
  simpa using this

/-- Helper: `1 ≤ (X v - X p).degreeOf v` when `v ≠ p`. -/
theorem degreeOf_X_sub_X_ge1 {v p : Fin 4} (hvp : v ≠ p) :
    1 ≤ (X v - X p : MvPolynomial (Fin 4) K).degreeOf v := by
  have hcf : (X v - X p : MvPolynomial (Fin 4) K).coeff (Finsupp.single v 1) = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_X', ite_eq_left rfl, ite_eq_right]
    · simp
    · intro h; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f v) h; simp [hvp] at this
  have hmem : Finsupp.single v 1 ∈ (X v - X p : MvPolynomial (Fin 4) K).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcf]; exact one_ne_zero)
  simpa using MvPolynomial.monomial_le_degreeOf v hmem

/-- Helper: `C a * (X v - X p) * (X v - X r)` (`a ≠ 0`, `v ≠ p`, `v ≠ r`) has `P ≠ 0 ∧ 2 ≤ P.degreeOf v`! -/
theorem quad4_ne_zero_and_deg_ge2 {a : K} (ha : a ≠ 0) {v p r : Fin 4} (hvp : v ≠ p) (hvr : v ≠ r) :
    (C a * (X v - X p) * (X v - X r) : MvPolynomial (Fin 4) K) ≠ 0 ∧
    2 ≤ (C a * (X v - X p) * (X v - X r) : MvPolynomial (Fin 4) K).degreeOf v := by
  have hne1 : X v - X p ≠ (0 : MvPolynomial (Fin 4) K) := X_sub_X_ne_zero hvp
  have hne2 : X v - X r ≠ (0 : MvPolynomial (Fin 4) K) := X_sub_X_ne_zero hvr
  have hd1 := degreeOf_X_sub_X_ge1 (K := K) hvp
  have hd2 := degreeOf_X_sub_X_ge1 (K := K) hvr
  refine ⟨mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) hne1) hne2, ?_⟩
  rw [degreeOf_mul_eq_add_of_ne_zero v (mul_ne_zero (C_ne_zero.mpr ha) hne1) hne2,
    degreeOf_mul_eq_add_of_ne_zero v (C_ne_zero.mpr ha) hne1, degreeOf_C, zero_add]
  omega

/-- Pure finite computable extractor for `eCoeff ![d0, d1, d2] (L.map X).prod`. -/
def monomECoeffOpt : List Var7C → ℕ → ℕ → ℕ → Option (List (Fin 4))
  | [], 0, 0, 0 => some []
  | [], _, _, _ => none
  | Sum.inl q :: rest, d0, d1, d2 => (monomECoeffOpt rest d0 d1 d2).map (q :: ·)
  | Sum.inr 0 :: rest, d0 + 1, d1, d2 => monomECoeffOpt rest d0 d1 d2
  | Sum.inr 1 :: rest, d0, d1 + 1, d2 => monomECoeffOpt rest d0 d1 d2
  | Sum.inr 2 :: rest, d0, d1, d2 + 1 => monomECoeffOpt rest d0 d1 d2
  | Sum.inr _ :: _, _, _, _ => none

def evalOptList (o : Option (List (Fin 4))) : MvPolynomial (Fin 4) K :=
  match o with
  | none => 0
  | some qs => (qs.map (X : Fin 4 → MvPolynomial (Fin 4) K)).prod

theorem eCoeffProd3_eq_evalOptList (L : List Var7C) (d0 d1 d2 : ℕ) :
    eCoeffProd3 (K := K) L d0 d1 d2 = evalOptList (monomECoeffOpt L d0 d1 d2) := by
  induction L generalizing d0 d1 d2 with
  | nil =>
    cases d0 <;> cases d1 <;> cases d2 <;> simp [eCoeffProd3, monomECoeffOpt, evalOptList]
  | cons u rest ih =>
    rcases u with q | r
    · simp only [eCoeffProd3, monomECoeffOpt, ih]
      cases monomECoeffOpt rest d0 d1 d2 <;> simp [evalOptList]
    · fin_cases r
      · cases d0 <;> simp [eCoeffProd3, monomECoeffOpt, evalOptList, ih]
      · cases d1 <;> simp [eCoeffProd3, monomECoeffOpt, evalOptList, ih]
      · cases d2 <;> simp [eCoeffProd3, monomECoeffOpt, evalOptList, ih]

/-- Ordered list of all 15 distinct unordered pairs of `Pair4`. -/
def quadPairs15 : List (Pair4 × Pair4) :=
  [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h),
   (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h),
   (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)]

/-- Pure finite computable list of nonzero terms in `eCoeff ![d0, d1, d2] (zStarC (quadP0 m) k i q)`. -/
def quadECoeffList (k i : Fin 5) (q : Fin 4) (d0 d1 d2 : ℕ) : List (Pair4 × Pair4 × List (Fin 4)) :=
  quadPairs15.filterMap fun pr ↦
    (monomECoeffOpt [starCVar k i q pr.1, starCVar k i q pr.2] d0 d1 d2).map fun qs ↦ (pr.1, pr.2, qs)

def evalQuadTerms (m : Pair4 → Pair4 → K) (L : List (Pair4 × Pair4 × List (Fin 4))) : MvPolynomial (Fin 4) K :=
  (L.map fun t ↦ C (m t.1 t.2.1) * (t.2.2.map (X : Fin 4 → MvPolynomial (Fin 4) K)).prod).sum

/-- Explicit 15-term homogeneous multiaffine degree-2 polynomial on `Pair4`. -/
def quadP0 (m : Pair4 → Pair4 → K) : MvPolynomial Pair4 K :=
  (quadPairs15.map fun pr ↦ C (m pr.1 pr.2) * (X pr.1 * X pr.2)).sum

theorem eCoeff_zStarC_quadP0_eq (m : Pair4 → Pair4 → K) (k i : Fin 5) (q : Fin 4) (d0 d1 d2 : ℕ)
    {L : List (Pair4 × Pair4 × List (Fin 4))} (hL : quadECoeffList k i q d0 d1 d2 = L) :
    eCoeff ![d0, d1, d2] (zStarC (quadP0 m) k i q) = evalQuadTerms m L := by
  subst hL
  have hgen : ∀ (ps : List (Pair4 × Pair4)),
      eCoeff ![d0, d1, d2] (zStarC ((ps.map fun pr ↦ C (m pr.1 pr.2) * (X pr.1 * X pr.2)).sum) k i q) =
      evalQuadTerms m (ps.filterMap fun pr ↦
        (monomECoeffOpt [starCVar k i q pr.1, starCVar k i q pr.2] d0 d1 d2).map fun qs ↦ (pr.1, pr.2, qs)) := by
    intro ps; induction ps with
    | nil => simp [zStarC, evalQuadTerms, eCoeff_zero]
    | cons pr rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
      unfold zStarC at ih ⊢
      rw [map_add, eCoeff_add, ih, map_mul, map_mul, rename_C, rename_X, rename_X, eCoeff_C_mul, eCoeff_X_mul_X, eCoeffProd3_eq_evalOptList]
      change C (m pr.1 pr.2) * evalOptList (monomECoeffOpt [starCVar k i q pr.1, starCVar k i q pr.2] d0 d1 d2) + _ = _
      cases hopt : monomECoeffOpt [starCVar k i q pr.1, starCVar k i q pr.2] d0 d1 d2 with
      | none => simp [evalOptList, evalQuadTerms]
      | some qs => simp [evalOptList, evalQuadTerms]
  exact hgen quadPairs15

/-- Every multiaffine homogeneous degree-2 polynomial `Q₂ : MvPolynomial Pair4 K` equals `quadP0 m`
with `m p q := Q₂.coeff (Finsupp.single p 1 + Finsupp.single q 1)`. -/
theorem eq_quadP0_of_isMA_deg2 {Q₂ : MvPolynomial Pair4 K} (hMA : IsMA Q₂)
    (hdeg : ∀ s ∈ Q₂.support, ∑ p : Pair4, s p = 2) :
    Q₂ = quadP0 (fun p q ↦ Q₂.coeff (Finsupp.single p 1 + Finsupp.single q 1)) := by
  have hcoeff_quad (s : Pair4 →₀ ℕ) :
      (quadP0 (fun p q ↦ Q₂.coeff (Finsupp.single p 1 + Finsupp.single q 1))).coeff s =
      (quadPairs15.map fun pr ↦
        if s = Finsupp.single pr.1 1 + Finsupp.single pr.2 1 then Q₂.coeff s else 0).sum := by
    unfold quadP0
    have hgen : ∀ ps : List (Pair4 × Pair4),
        ((ps.map fun pr ↦ (C (Q₂.coeff (Finsupp.single pr.1 1 + Finsupp.single pr.2 1)) * (X pr.1 * X pr.2) : MvPolynomial Pair4 K)).sum).coeff s =
        (ps.map fun pr ↦ if s = Finsupp.single pr.1 1 + Finsupp.single pr.2 1 then Q₂.coeff s else 0).sum := by
      intro ps; induction ps with
      | nil => simp
      | cons pr rest ih =>
        simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
        congr 1
        have hX2 : (X pr.1 * X pr.2 : MvPolynomial Pair4 K) = monomial (Finsupp.single pr.1 1 + Finsupp.single pr.2 1) 1 := by
          rw [X, X, monomial_mul, mul_one]
        rw [hX2, C_mul_monomial, mul_one, coeff_monomial]
        by_cases he : s = Finsupp.single pr.1 1 + Finsupp.single pr.2 1
        · rw [ite_eq_left he.symm, ite_eq_left he, he]
        · rw [ite_eq_right (Ne.symm he), ite_eq_right he]
    exact hgen quadPairs15
  ext s; rw [hcoeff_quad]
  by_cases hs : s ∈ Q₂.support
  · have hle1 : ∀ p : Pair4, s p ≤ 1 := fun p ↦ (monomial_le_degreeOf p hs).trans (hMA p)
    have hsum : ∑ p : Pair4, s p = 2 := hdeg s hs
    have huniq : ∀ (a b c d : Pair4), a ≠ b → c ≠ d →
        (Finsupp.single a 1 + Finsupp.single b 1 = (Finsupp.single c 1 + Finsupp.single d 1 : Pair4 →₀ ℕ) ↔
          (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := fun a b c d hab _ ↦ by
      constructor
      · intro he
        have ha := congrArg (fun f : Pair4 →₀ ℕ ↦ f a) he
        have hb := congrArg (fun f : Pair4 →₀ ℕ ↦ f b) he
        simp [hab, Ne.symm hab, Finsupp.single_apply] at ha hb
        by_cases hac : a = c
        · left; refine ⟨hac, ?_⟩; subst hac; by_contra hbd
          have hbc : b ≠ a := Ne.symm hab
          have hdb : d ≠ b := Ne.symm hbd
          simp [hab, hbc, hbd, hdb, Finsupp.single_apply] at hb
        · right; have had : a = d := by by_contra hne; simp [hac, Ne.symm hac, hne, Ne.symm hne] at ha
          refine ⟨had, ?_⟩; subst had; by_contra hbc
          have hcb : c ≠ b := Ne.symm hbc
          simp [hbc, hcb, hab, Ne.symm hab, Finsupp.single_apply] at hb
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    have hmem15 : ∃ pr ∈ quadPairs15, s = Finsupp.single pr.1 1 + Finsupp.single pr.2 1 := by
      let S : Finset Pair4 := Finset.univ.filter fun p ↦ s p = 1
      have hScard : S.card = 2 := by
        have hsumS : ∑ p : Pair4, s p = S.card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have := hle1 p; split_ifs with h <;> omega
        omega
      have hex : ∀ S' : Finset Pair4, S'.card = 2 → ∃ pr ∈ quadPairs15, S' = {pr.1, pr.2} := by decide
      obtain ⟨pr, hpr, hSeq⟩ := hex S hScard
      refine ⟨pr, hpr, ?_⟩
      have hne : pr.1 ≠ pr.2 := (by decide : ∀ pr' ∈ quadPairs15, pr'.1 ≠ pr'.2) pr hpr
      ext p; by_cases hp1 : p = pr.1
      · have hmem : pr.1 ∈ S := hSeq ▸ Finset.mem_insert_self pr.1 {pr.2}
        rw [hp1]; simp [(Finset.mem_filter.mp hmem).2, hne]
      · by_cases hp2 : p = pr.2
        · have hmem : pr.2 ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self pr.2)
          rw [hp2]; simp [(Finset.mem_filter.mp hmem).2, Ne.symm hne]
        · have hnot : p ∉ S := by rw [hSeq]; simp [hp1, hp2]
          have h0 : s p = 0 := by have := hle1 p; simp [S] at hnot; omega
          simp [h0, hp1, hp2]
    obtain ⟨pr₀, hpr₀, rfl⟩ := hmem15
    have hnodup : ∀ pr₁ ∈ quadPairs15, ∀ pr₂ ∈ quadPairs15,
        ((pr₁.1 = pr₂.1 ∧ pr₁.2 = pr₂.2) ∨ (pr₁.1 = pr₂.2 ∧ pr₁.2 = pr₂.1)) → pr₁ = pr₂ := by decide
    have hne_all : ∀ pr ∈ quadPairs15, pr.1 ≠ pr.2 := by decide
    have hsum_single : ∀ (L : List (Pair4 × Pair4)), L.Nodup → (∀ pr ∈ L, pr ∈ quadPairs15) →
        pr₀ ∈ L → (L.map fun pr ↦ if Finsupp.single pr₀.1 1 + Finsupp.single pr₀.2 1 = Finsupp.single pr.1 1 + Finsupp.single pr.2 1
          then Q₂.coeff (Finsupp.single pr₀.1 1 + Finsupp.single pr₀.2 1) else 0).sum =
        Q₂.coeff (Finsupp.single pr₀.1 1 + Finsupp.single pr₀.2 1) := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons a rest ih =>
        intro hnd hsub hmem
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases ha : a = pr₀
        · subst ha; rw [ite_eq_left rfl]
          have hrest0 : (rest.map fun pr ↦ if Finsupp.single a.1 1 + Finsupp.single a.2 1 = Finsupp.single pr.1 1 + Finsupp.single pr.2 1
              then Q₂.coeff (Finsupp.single a.1 1 + Finsupp.single a.2 1) else 0).sum = 0 := by
            refine List.sum_eq_zero fun x hx ↦ ?_
            rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩
            rw [ite_eq_right]; intro he
            have hpr_in : pr ∈ quadPairs15 := hsub pr (List.mem_cons_of_mem a hpr)
            have heq := hnodup a hpr₀ pr hpr_in ((huniq a.1 a.2 pr.1 pr.2 (hne_all a hpr₀) (hne_all pr hpr_in)).mp he)
            exact hnd.1 (heq ▸ hpr)
          rw [hrest0, add_zero]
        · have ha_in : a ∈ quadPairs15 := hsub a (List.mem_cons_self ..)
          have hne_eq : Finsupp.single pr₀.1 1 + Finsupp.single pr₀.2 1 ≠ Finsupp.single a.1 1 + Finsupp.single a.2 1 := fun he ↦
            ha (hnodup pr₀ hpr₀ a ha_in ((huniq pr₀.1 pr₀.2 a.1 a.2 (hne_all pr₀ hpr₀) (hne_all a ha_in)).mp he)).symm
          rw [ite_eq_right hne_eq, zero_add]
          exact ih hnd.2 (fun pr hpr ↦ hsub pr (List.mem_cons_of_mem a hpr))
            ((List.mem_cons.mp hmem).resolve_left (Ne.symm ha))
    exact (hsum_single quadPairs15 (by decide) (fun _ h ↦ h) hpr₀).symm
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    symm; refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨pr, _, rfl⟩
    split_ifs <;> rfl

/-- Extract the 6 TI linear equations for `quadP0 m` cleanly! -/
private lemma quadP0_ti_sum (m : Pair4 → Pair4 → K) (p : Pair4) :
    MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (quadP0 m)) =
    ((quadPairs15.filter fun pr ↦ pr.1 = p ∨ pr.2 = p).map fun pr ↦ m pr.1 pr.2).sum := by
  unfold quadP0
  have hgen : ∀ ps : List (Pair4 × Pair4), (∀ pr ∈ ps, pr.1 ≠ pr.2) →
      MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p ((ps.map fun pr ↦ (C (m pr.1 pr.2) * (X pr.1 * X pr.2) : MvPolynomial Pair4 K)).sum)) =
      ((ps.filter fun pr ↦ pr.1 = p ∨ pr.2 = p).map fun pr ↦ m pr.1 pr.2).sum := by
    intro ps; induction ps with
    | nil => intro _; simp
    | cons pr rest ih =>
      intro hne
      simp only [List.map_cons, List.sum_cons, List.filter_cons, map_add, Derivation.leibniz, pderiv_C,
        pderiv_X, smul_eq_mul, eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      rw [ih (fun q hq ↦ hne q (List.mem_cons_of_mem pr hq))]
      have hprne : pr.1 ≠ pr.2 := hne pr (List.mem_cons_self ..)
      by_cases h1 : pr.1 = p
      · subst h1; simp [Ne.symm hprne]
      · by_cases h2 : pr.2 = p
        · subst h2; simp [h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  exact hgen quadPairs15 (by decide)

/-- Helper: concrete 0-heartbeat branch of `star_c_class_deg2_ti` once `m0102=m0103=m0323=m1323=0`! -/
private theorem star_c_class_deg2_ti_5param [CharZero K] {Q₂ : MvPolynomial Pair4 K} (hMA_Q : IsMA Q₂) (hQ_ne : Q₂ ≠ 0)
    {m : Pair4 → Pair4 → K} (hQ_eq : Q₂ = quadP0 m)
    (hm0102 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = 0) (hm0103 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = 0)
    (hm0323 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0) (hm1323 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0)
    (hm0123 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)
    (hm0113 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h)
    (hm0112 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)
    (hm0203 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)
    (hm0212 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)
    (hm0312 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)
    (hno111 : ∀ k i : Fin 5, eCoeff ![1, 1, 1] (zStarC Q₂ k i (predSlot5SC i k)) = 0)
    (hslope_eq : ∀ (k i : Fin 5) (r : Fin 3), triSlope Q₂ k i r =
      eCoeff (match r with | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1])
        (zStarC (quadP0 m) k i (triSlotSC k i r)))
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap Q₂ k i) G = 0) :
    G = 0 := by
  let a := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h; let b := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h; let c := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h; let d := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h; let ev := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h
  -- Branch 1: `d + ev ≠ 0` → Pairs `(0, 4)`, `(0, 3)`, and Ray 1 `(0, 3)`!
  by_cases hde : d + ev ≠ 0
  · by_cases hc : c ≠ 0
    · have hS0 : triSlope Q₂ 0 4 0 = C (-(d + ev)) * X 0 + C 0 * X 1 + C (d + ev) * X 2 + C 0 * X 3 := by
        rw [hslope_eq 0 4 0, eCoeff_zStarC_quadP0_eq m 0 4 (triSlotSC 0 4 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
        simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0103, hm0323, hm0203, hm0312, map_add, map_neg, map_sub, C_0]; ring
      have hS1 : triSlope Q₂ 0 4 1 = C (-(d + ev)) * X 0 + C (d + ev) * X 1 + C 0 * X 2 + C 0 * X 3 := by
        rw [hslope_eq 0 4 1, eCoeff_zStarC_quadP0_eq m 0 4 (triSlotSC 0 4 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
        simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0103, hm0323, hm0203, hm0312, map_add, map_neg, map_sub, C_0]; ring
      have hS2 : triSlope Q₂ 0 4 2 = C (-(d + ev)) * X 0 + C (d + ev) * X 1 + C 0 * X 2 + C 0 * X 3 := by
        rw [hslope_eq 0 4 2, eCoeff_zStarC_quadP0_eq m 0 4 (triSlotSC 0 4 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
        simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0103, hm0323, hm0203, hm0312, map_add, map_neg, map_sub, C_0]; ring
      have hK01 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 1 1) (zStarC Q₂ 0 4 (predSlot5SC 4 0)) = C c := by
        have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![1, 1, 0] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 0 4 (predSlot5SC 4 0) 1 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [])]) (by decide)]
        simp [evalQuadTerms, c]
      have h0 := lin4_ne_zero_and_deg_ge1 (-(d + ev)) 0 (d + ev) 0 0 (by simpa using neg_ne_zero.mpr hde)
      have h1 := lin4_ne_zero_and_deg_ge1 (-(d + ev)) (d + ev) 0 0 0 (by simpa using neg_ne_zero.mpr hde)
      have hSall : ∀ r : Fin 3, triSlope Q₂ 0 4 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h1.1]
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 4) (hvan 0 4 (by decide)) (hno111 0 4) hSall
        (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 0
        (by rw [hK01]; exact C_ne_zero.mpr hc) (by rw [hK01]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS1 ▸ h1.2)
    push Not at hc
    have hS0 : triSlope Q₂ 0 3 0 = C (-(d + ev)) * X 0 + C 0 * X 1 + C (d + ev) * X 2 + C 0 * X 3 := by
      rw [hslope_eq 0 3 0, eCoeff_zStarC_quadP0_eq m 0 3 (triSlotSC 0 3 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0102, hm0203, hm0212, map_add, map_neg, map_sub, C_0]; ring
    have hS1 : triSlope Q₂ 0 3 1 = C (-(d + ev)) * X 0 + C (d + ev) * X 1 + C 0 * X 2 + C 0 * X 3 := by
      rw [hslope_eq 0 3 1, eCoeff_zStarC_quadP0_eq m 0 3 (triSlotSC 0 3 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0102, hm0203, hm0212, map_add, map_neg, map_sub, C_0]; ring
    have hS2 : triSlope Q₂ 0 3 2 = C (-(d + ev)) * X 0 + C (d + ev) * X 1 + C 0 * X 2 + C 0 * X 3 := by
      rw [hslope_eq 0 3 2, eCoeff_zStarC_quadP0_eq m 0 3 (triSlotSC 0 3 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0103, hm0323, hm0203, hm0312, map_add, map_neg, map_sub, C_0]; ring
    have h0 := lin4_ne_zero_and_deg_ge1 (-(d + ev)) 0 (d + ev) 0 0 (by simpa using neg_ne_zero.mpr hde)
    have h1 := lin4_ne_zero_and_deg_ge1 (-(d + ev)) (d + ev) 0 0 0 (by simpa using neg_ne_zero.mpr hde)
    have hSall : ∀ r : Fin 3, triSlope Q₂ 0 3 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h1.1]
    by_cases hb : b ≠ 0
    · have hK02 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 0 3 (predSlot5SC 3 0)) = C b := by
        have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 1] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 0 3 (predSlot5SC 3 0) 1 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [])]) (by decide)]
        simp [evalQuadTerms, b]
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide)) (hno111 0 3) hSall
        (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) 0
        (by rw [hK02]; exact C_ne_zero.mpr hb) (by rw [hK02]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS2 ▸ h1.2)
    push Not at hb
    by_cases hev : ev ≠ 0
    · have hK12 : eCoeff (Pi.single (1 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 0 3 (predSlot5SC 3 0)) = C ev := by
        have hd : (Pi.single (1 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![0, 1, 1] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 0 3 (predSlot5SC 3 0) 0 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [])]) (by decide)]
        simp [evalQuadTerms, ev]
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide)) (hno111 0 3) hSall
        (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) 0
        (by rw [hK12]; exact C_ne_zero.mpr hev) (by rw [hK12]; exact degreeOf_C _ _) (hS1 ▸ h1.2) (hS2 ▸ h1.2)
    push Not at hev
    by_cases habde : a + b + d + ev ≠ 0
    · have hK01 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 1 1) (zStarC Q₂ 0 3 (predSlot5SC 3 0)) = C (-(a + b + d + ev)) := by
        have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![1, 1, 0] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 0 3 (predSlot5SC 3 0) 1 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [])]) (by decide)]
        simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0212, map_add, map_neg, map_sub]; ring
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide)) (hno111 0 3) hSall
        (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 0
        (by rw [hK01]; exact C_ne_zero.mpr (neg_ne_zero.mpr habde)) (by rw [hK01]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS1 ▸ h1.2)
    push Not at habde
    -- Ray 1 (`Q₂ = d * (y02 - y12) * (y03 - y13)`, `d ≠ 0`) on `(0, 3)`:
    have hd_ne : d ≠ 0 := by intro hd0; exact hde (by rw [hd0, hev, add_zero])
    have ha_eq : a = -d := by linear_combination habde - hb - hev
    have hQ_ray1 : Q₂ = C d * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h) * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h) := by
      rw [hQ_eq]; unfold quadP0 quadPairs15
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hm0102, hm0103, hm0323, hm1323, hm0123, hm0113, hm0112, hm0203, hm0212, hm0312]
      dsimp only [a, b, c, d, ev] at ha_eq hb hc hev ⊢
      rw [ha_eq, hb, hc, hev]; simp only [map_add, map_neg, map_sub, C_0]; ring
    have hZk : zStarC Q₂ 0 3 (predSlot5SC 3 0) =
        rename Sum.inl (C d * (X 1 - X 2)) * (X (Sum.inr 1) - X (Sum.inr 0)) := by
      rw [hQ_ray1]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X]
      change C d * (X (starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) - X (starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h)) *
        (X (starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) - X (starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h)) = _
      rw [show starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inr 0 by decide,
          show starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = Sum.inr 1 by decide,
          show starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = Sum.inl 2 by decide,
          show starCVar 0 3 (predSlot5SC 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inl 1 by decide]; ring
    have hZa : zStarC Q₂ 0 3 (triSlotSC 0 3 0) =
        rename Sum.inl (C (d * 1) * (X 0 - X 2)) * (X (Sum.inl 0) - X (Sum.inr 0)) := by
      rw [hQ_ray1]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X, mul_one]
      change C d * (X (starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) - X (starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h)) *
        (X (starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) - X (starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h)) = _
      rw [show starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inr 0 by decide,
          show starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = Sum.inl 0 by decide,
          show starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = Sum.inl 2 by decide,
          show starCVar 0 3 (triSlotSC 0 3 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inl 0 by decide]; ring
    have hZb : zStarC Q₂ 0 3 (triSlotSC 0 3 1) =
        rename Sum.inl (C (d * 1) * (X 0 - X 1)) * (X (Sum.inl 0) - X (Sum.inr 1)) := by
      rw [hQ_ray1]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X, mul_one]
      change C d * (X (starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) - X (starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h)) *
        (X (starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) - X (starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h)) = _
      rw [show starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inr 1 by decide,
          show starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = Sum.inl 0 by decide,
          show starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = Sum.inl 1 by decide,
          show starCVar 0 3 (triSlotSC 0 3 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inl 0 by decide]; ring
    exact kill_G_of_3ray hMA_Q hMA (by decide : (0 : Fin 5) ≠ 3) (hvan 0 3 (by decide))
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      (v := 0) (p := 1) (r := 2) (by decide) (by decide) (by decide)
      hd_ne one_ne_zero one_ne_zero hZk hZa hZb (hSall 2)
  push Not at hde
  have hev_eq : ev = -d := by linear_combination hde
  -- Branch 2: `d + ev = 0, c ≠ 0` → Pair `(4, 1)` + Ray 2 `(4, 1)`!
  by_cases hc : c ≠ 0
  · have hS0 : triSlope Q₂ 4 1 0 = C 0 * X 0 + C 0 * X 1 + C c * X 2 + C (-c) * X 3 := by
      rw [hslope_eq 4 1 0, eCoeff_zStarC_quadP0_eq m 4 1 (triSlotSC 4 1 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0103, hm0323, hm0203, hm0312]
      dsimp only [c, d, ev] at hev_eq ⊢; rw [hev_eq]; simp only [map_add, map_neg, map_sub, C_0]; ring
    have hS1 : triSlope Q₂ 4 1 1 = C 0 * X 0 + C 0 * X 1 + C c * X 2 + C (-c) * X 3 := by
      rw [hslope_eq 4 1 1, eCoeff_zStarC_quadP0_eq m 4 1 (triSlotSC 4 1 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0113, hm1323]
      simp only [map_add, map_neg, map_sub, C_0]; ring
    have hS2 : triSlope Q₂ 4 1 2 = C 0 * X 0 + C c * X 1 + C 0 * X 2 + C (-c) * X 3 := by
      rw [hslope_eq 4 1 2, eCoeff_zStarC_quadP0_eq m 4 1 (triSlotSC 4 1 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0113, hm1323]
      simp only [map_add, map_neg, map_sub, C_0]; ring
    have h0 := lin4_ne_zero_and_deg_ge1 0 0 c (-c) 3 (by simpa using neg_ne_zero.mpr hc)
    have h2 := lin4_ne_zero_and_deg_ge1 0 c 0 (-c) 3 (by simpa using neg_ne_zero.mpr hc)
    have hSall : ∀ r : Fin 3, triSlope Q₂ 4 1 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h0.1; exact hS2 ▸ h2.1]
    by_cases hd : d ≠ 0
    · have hK12 : eCoeff (Pi.single (1 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 4 1 (predSlot5SC 1 4)) = C d := by
        have hd' : (Pi.single (1 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![0, 1, 1] := by funext x; fin_cases x <;> rfl
        rw [hd', hQ_eq, eCoeff_zStarC_quadP0_eq m 4 1 (predSlot5SC 1 4) 0 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [])]) (by decide)]
        simp [evalQuadTerms, d]
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (4 : Fin 5) ≠ 1) (hvan 4 1 (by decide)) (hno111 4 1) hSall
        (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) 3
        (by rw [hK12]; exact C_ne_zero.mpr hd) (by rw [hK12]; exact degreeOf_C _ _) (hS1 ▸ h0.2) (hS2 ▸ h2.2)
    push Not at hd
    by_cases hac : a + c ≠ 0
    · have hK02 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 4 1 (predSlot5SC 1 4)) = C (-(a + c)) := by
        have hd' : (Pi.single (0 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 1] := by funext x; fin_cases x <;> rfl
        rw [hd', hQ_eq, eCoeff_zStarC_quadP0_eq m 4 1 (predSlot5SC 1 4) 1 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [])]) (by decide)]
        simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0113]
        dsimp only [a, c, d] at hd ⊢; rw [hd]; congr 1; ring
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (4 : Fin 5) ≠ 1) (hvan 4 1 (by decide)) (hno111 4 1) hSall
        (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) 3
        (by rw [hK02]; exact C_ne_zero.mpr (neg_ne_zero.mpr hac)) (by rw [hK02]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS2 ▸ h2.2)
    push Not at hac
    by_cases habc : a + b + c ≠ 0
    · have hK01 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 1 1) (zStarC Q₂ 4 1 (predSlot5SC 1 4)) = C (a + b + c) := by
        have hd' : (Pi.single (0 : Fin 3) 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![1, 1, 0] := by funext x; fin_cases x <;> rfl
        rw [hd', hQ_eq, eCoeff_zStarC_quadP0_eq m 4 1 (predSlot5SC 1 4) 1 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [])]) (by decide)]
        simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0112]
        dsimp only [a, b, c, d, ev] at hd hev_eq ⊢; rw [hev_eq, hd]; simp only [map_add, map_neg, map_sub]; ring
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (4 : Fin 5) ≠ 1) (hvan 4 1 (by decide)) (hno111 4 1) hSall
        (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 3
        (by rw [hK01]; exact C_ne_zero.mpr habc) (by rw [hK01]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS1 ▸ h0.2)
    push Not at habc
    -- Ray 2 (`Q₂ = c * (y02 - y03) * (y12 - y13)`, `c ≠ 0`) on `(4, 1)`:
    have ha_eq : a = -c := by linear_combination hac
    have hb_eq : b = 0 := by linear_combination habc - hac
    have hQ_ray2 : Q₂ = C c * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h) := by
      rw [hQ_eq]; unfold quadP0 quadPairs15
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hm0102, hm0103, hm0323, hm1323, hm0123, hm0113, hm0112, hm0203, hm0212, hm0312]
      dsimp only [a, b, c, d, ev] at ha_eq hb_eq hd hev_eq ⊢
      rw [hev_eq, ha_eq, hb_eq, hd]; simp only [map_add, map_neg, map_sub, C_0]; ring
    have hZk : zStarC Q₂ 4 1 (predSlot5SC 1 4) =
        rename Sum.inl (C c * (X 1 - X 2)) * (X (Sum.inr 2) - X (Sum.inr 1)) := by
      rw [hQ_ray2]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X]
      change C c * (X (starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) - X (starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) *
        (X (starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h) - X (starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h)) = _
      rw [show starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inl 2 by decide,
          show starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = Sum.inl 1 by decide,
          show starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = Sum.inr 1 by decide,
          show starCVar 4 1 (predSlot5SC 1 4) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inr 2 by decide]; ring
    have hZa : zStarC Q₂ 4 1 (triSlotSC 4 1 1) =
        rename Sum.inl (C (c * 1) * (X 3 - X 2)) * (X (Sum.inl 3) - X (Sum.inr 1)) := by
      rw [hQ_ray2]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X, mul_one]
      change C c * (X (starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) - X (starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) *
        (X (starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h) - X (starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h)) = _
      rw [show starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inl 3 by decide,
          show starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = Sum.inl 2 by decide,
          show starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = Sum.inl 3 by decide,
          show starCVar 4 1 (triSlotSC 4 1 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inr 1 by decide]
    have hZb : zStarC Q₂ 4 1 (triSlotSC 4 1 2) =
        rename Sum.inl (C (c * 1) * (X 3 - X 1)) * (X (Sum.inl 3) - X (Sum.inr 2)) := by
      rw [hQ_ray2]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X, mul_one]
      change C c * (X (starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) - X (starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) *
        (X (starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h) - X (starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h)) = _
      rw [show starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inl 3 by decide,
          show starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = Sum.inl 1 by decide,
          show starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = Sum.inl 3 by decide,
          show starCVar 4 1 (triSlotSC 4 1 2) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inr 2 by decide]
    exact kill_G_of_3ray hMA_Q hMA (by decide : (4 : Fin 5) ≠ 1) (hvan 4 1 (by decide))
      (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)
      (v := 3) (p := 1) (r := 2) (by decide) (by decide) (by decide)
      hc one_ne_zero one_ne_zero hZk hZa hZb (hSall 0)
  push Not at hc
  -- Branch 3: `c = 0, ev = -d` → Pair `(2, 1)` if `b = d = 0`, else Pair `(2, 3)` + Ray 3 `(1, 0)`!
  by_cases hbd0 : b = 0 ∧ d = 0
  · rcases hbd0 with ⟨hb, hd⟩
    have ha_ne : a ≠ 0 := by
      intro ha; apply hQ_ne; rw [hQ_eq]; unfold quadP0 quadPairs15
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hm0102, hm0103, hm0323, hm1323, hm0123, hm0113, hm0112, hm0203, hm0212, hm0312]
      dsimp only [a, b, c, d, ev] at ha hb hc hd hev_eq ⊢; rw [hev_eq, ha, hb, hc, hd]; simp
    have hS0 : triSlope Q₂ 2 1 0 = C 0 * X 0 + C 0 * X 1 + C (-a) * X 2 + C a * X 3 := by
      rw [hslope_eq 2 1 0, eCoeff_zStarC_quadP0_eq m 2 1 (triSlotSC 2 1 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0102, hm0103, hm0112, hm0113, hm0123]
      dsimp only [a, b, c, d, ev] at hb hc hd hev_eq ⊢; rw [hev_eq, hb, hc, hd]; simp only [map_add, map_neg, map_sub, C_0]; ring
    have hS1 : triSlope Q₂ 2 1 1 = C 0 * X 0 + C a * X 1 + C 0 * X 2 + C (-a) * X 3 := by
      rw [hslope_eq 2 1 1, eCoeff_zStarC_quadP0_eq m 2 1 (triSlotSC 2 1 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0112, hm0212, hm0312]
      dsimp only [a, b, c, d, ev] at hb hc hd hev_eq ⊢; rw [hev_eq, hb, hc, hd]; simp only [map_add, map_neg, map_sub, C_0]; ring
    have hS2 : triSlope Q₂ 2 1 2 = C 0 * X 0 + C a * X 1 + C (-a) * X 2 + C 0 * X 3 := by
      rw [hslope_eq 2 1 2, eCoeff_zStarC_quadP0_eq m 2 1 (triSlotSC 2 1 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0112, hm0212, hm0312]
      dsimp only [a, b, c, d, ev] at hb hc hd hev_eq ⊢; rw [hev_eq, hb, hc, hd]; simp only [map_add, map_neg, map_sub, C_0]; ring
    have hK01 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 1 1) (zStarC Q₂ 2 1 (predSlot5SC 1 2)) = C a := by
      have hd' : (Pi.single (0 : Fin 3) 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![1, 1, 0] := by funext x; fin_cases x <;> rfl
      rw [hd', hQ_eq, eCoeff_zStarC_quadP0_eq m 2 1 (predSlot5SC 1 2) 1 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0112]
      dsimp only [a, b, c, d, ev] at hb hc hd hev_eq ⊢; rw [hev_eq, hb, hc, hd]; ring
    have h0 := lin4_ne_zero_and_deg_ge1 0 0 (-a) a 3 (by simpa using ha_ne)
    have h1 := lin4_ne_zero_and_deg_ge1 0 a 0 (-a) 3 (by simpa using neg_ne_zero.mpr ha_ne)
    have h2 := lin4_ne_zero_and_deg_ge1 0 a (-a) 0 1 (by simpa using ha_ne)
    have hSall : ∀ r : Fin 3, triSlope Q₂ 2 1 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]
    exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (2 : Fin 5) ≠ 1) (hvan 2 1 (by decide)) (hno111 2 1) hSall
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 3
      (by rw [hK01]; exact C_ne_zero.mpr ha_ne) (by rw [hK01]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS1 ▸ h1.2)
  have hS0_23 : triSlope Q₂ 2 3 0 = C 0 * X 0 + C d * X 1 + C (-(a + b + d)) * X 2 + C (a + b) * X 3 := by
    rw [hslope_eq 2 3 0, eCoeff_zStarC_quadP0_eq m 2 3 (triSlotSC 2 3 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2])]) (by decide)]
    simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0112, hm0212, hm0312]
    dsimp only [a, b, c, d, ev] at hc hev_eq ⊢; rw [hev_eq, hc]; simp only [map_add, map_neg, map_sub, C_0]; ring
  have hS1_23 : triSlope Q₂ 2 3 1 = C d * X 0 + C 0 * X 1 + C (-(a + b + d)) * X 2 + C (a + b) * X 3 := by
    rw [hslope_eq 2 3 1, eCoeff_zStarC_quadP0_eq m 2 3 (triSlotSC 2 3 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2])]) (by decide)]
    simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0112, hm0212, hm0312]
    dsimp only [a, b, c, d, ev] at hc hev_eq ⊢; rw [hev_eq, hc]; simp only [map_add, map_neg, map_sub, C_0]; ring
  have hS2_23 : triSlope Q₂ 2 3 2 = C (-d) * X 0 + C b * X 1 + C (d - b) * X 2 + C 0 * X 3 := by
    rw [hslope_eq 2 3 2, eCoeff_zStarC_quadP0_eq m 2 3 (triSlotSC 2 3 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2])]) (by decide)]
    simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0123, hm0323, hm1323]
    dsimp only [a, b, c, d, ev] at hc hev_eq ⊢; rw [hev_eq]; simp only [map_add, map_neg, map_sub, C_0]; ring
  have hS2_ne : triSlope Q₂ 2 3 2 ≠ 0 := by
    by_cases hd0 : d = 0
    · have hb_ne : b ≠ 0 := fun hb0 ↦ hbd0 ⟨hb0, hd0⟩
      exact hS2_23 ▸ (lin4_ne_zero_and_deg_ge1 (-d) b (d - b) 0 1 (by simpa using hb_ne)).1
    · exact hS2_23 ▸ (lin4_ne_zero_and_deg_ge1 (-d) b (d - b) 0 0 (by simpa using neg_ne_zero.mpr hd0)).1
  by_cases hab : a + b ≠ 0
  · have h0 := lin4_ne_zero_and_deg_ge1 0 d (-(a + b + d)) (a + b) 3 (by simpa using hab)
    have h1 := lin4_ne_zero_and_deg_ge1 d 0 (-(a + b + d)) (a + b) 3 (by simpa using hab)
    have hSall : ∀ r : Fin 3, triSlope Q₂ 2 3 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0_23 ▸ h0.1; exact hS1_23 ▸ h1.1; exact hS2_ne]
    have hK01 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 1 1) (zStarC Q₂ 2 3 (predSlot5SC 3 2)) = C (-(a + b)) := by
      have hd' : (Pi.single (0 : Fin 3) 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![1, 1, 0] := by funext x; fin_cases x <;> rfl
      rw [hd', hQ_eq, eCoeff_zStarC_quadP0_eq m 2 3 (predSlot5SC 3 2) 1 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0212]
      dsimp only [a, b, d, ev] at hev_eq ⊢; rw [hev_eq]; simp only [map_add, map_neg, map_sub]; ring
    exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (2 : Fin 5) ≠ 3) (hvan 2 3 (by decide)) (hno111 2 3) hSall
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 3
      (by rw [hK01]; exact C_ne_zero.mpr (neg_ne_zero.mpr hab)) (by rw [hK01]; exact degreeOf_C _ _) (hS0_23 ▸ h0.2) (hS1_23 ▸ h1.2)
  push Not at hab
  by_cases hd : d ≠ 0
  · have h0 := lin4_ne_zero_and_deg_ge1 0 d (-(a + b + d)) (a + b) 1 (by simpa using hd)
    have h1 := lin4_ne_zero_and_deg_ge1 d 0 (-(a + b + d)) (a + b) 0 (by simpa using hd)
    have h2 := lin4_ne_zero_and_deg_ge1 (-d) b (d - b) 0 0 (by simpa using neg_ne_zero.mpr hd)
    have hSall : ∀ r : Fin 3, triSlope Q₂ 2 3 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0_23 ▸ h0.1; exact hS1_23 ▸ h1.1; exact hS2_23 ▸ h2.1]
    have hK12 : eCoeff (Pi.single (1 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 2 3 (predSlot5SC 3 2)) = C (-d) := by
      have hd' : (Pi.single (1 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![0, 1, 1] := by funext x; fin_cases x <;> rfl
      rw [hd', hQ_eq, eCoeff_zStarC_quadP0_eq m 2 3 (predSlot5SC 3 2) 0 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
      dsimp only [d, ev] at hev_eq ⊢; rw [hev_eq]
    exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (2 : Fin 5) ≠ 3) (hvan 2 3 (by decide)) (hno111 2 3) hSall
      (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) 0
      (by rw [hK12]; exact C_ne_zero.mpr (neg_ne_zero.mpr hd)) (by rw [hK12]; exact degreeOf_C _ _) (hS1_23 ▸ h1.2) (hS2_23 ▸ h2.2)
  push Not at hd
  -- Ray 3 (`Q₂ = b * (y01 - y02) * (y13 - y23)`, `b ≠ 0`) on `(1, 0)`:
  have hb_ne : b ≠ 0 := fun hb0 ↦ hbd0 ⟨hb0, hd⟩
  have ha_eq : a = -b := by linear_combination hab
  have hQ_ray3 : Q₂ = C b * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) := by
    rw [hQ_eq]; unfold quadP0 quadPairs15
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hm0102, hm0103, hm0323, hm1323, hm0123, hm0113, hm0112, hm0203, hm0212, hm0312]
    dsimp only [a, b, c, d, ev] at ha_eq hc hd hev_eq ⊢
    rw [hev_eq, ha_eq, hc, hd]; simp only [map_add, map_neg, map_sub, C_0]; ring
  have hZk : zStarC Q₂ 1 0 (predSlot5SC 0 1) =
      rename Sum.inl (C b * (X 1 - X 2)) * (X (Sum.inr 1) - X (Sum.inr 0)) := by
    rw [hQ_ray3]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X]
    change C b * (X (starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h) - X (starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h)) *
      (X (starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h) - X (starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) = _
    rw [show starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h = Sum.inr 0 by decide,
        show starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inr 1 by decide,
        show starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inl 2 by decide,
        show starCVar 1 0 (predSlot5SC 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = Sum.inl 1 by decide]; ring
  have hZa : zStarC Q₂ 1 0 (triSlotSC 1 0 0) =
      rename Sum.inl (C (b * 1) * (X 0 - X 2)) * (X (Sum.inl 0) - X (Sum.inr 0)) := by
    rw [hQ_ray3]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X, mul_one]
    change C b * (X (starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h) - X (starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h)) *
      (X (starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h) - X (starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) = _
    rw [show starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h = Sum.inr 0 by decide,
        show starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inl 0 by decide,
        show starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inl 2 by decide,
        show starCVar 1 0 (triSlotSC 1 0 0) _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = Sum.inl 0 by decide]; ring
  have hZb : zStarC Q₂ 1 0 (triSlotSC 1 0 1) =
      rename Sum.inl (C (b * 1) * (X 0 - X 1)) * (X (Sum.inl 0) - X (Sum.inr 1)) := by
    rw [hQ_ray3]; unfold zStarC; simp only [map_mul, map_sub, rename_C, rename_X, mul_one]
    change C b * (X (starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h) - X (starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h)) *
      (X (starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h) - X (starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) = _
    rw [show starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h = Sum.inr 1 by decide,
        show starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h = Sum.inl 0 by decide,
        show starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = Sum.inl 1 by decide,
        show starCVar 1 0 (triSlotSC 1 0 1) _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = Sum.inl 0 by decide]; ring
  have hSc : triSlope Q₂ 1 0 2 ≠ 0 := by
    have hS2 : triSlope Q₂ 1 0 2 = C (-b) * X 0 + C b * X 1 + C 0 * X 2 + C 0 * X 3 := by
      rw [hslope_eq 1 0 2, eCoeff_zStarC_quadP0_eq m 1 0 (triSlotSC 1 0 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, hm0102, hm0103, hm0112, hm0113, hm0123]
      dsimp only [a, b, c, d, ev] at ha_eq hc hd hev_eq ⊢; rw [hev_eq, ha_eq, hc, hd]; simp only [map_add, map_neg, map_sub, C_0]; ring
    exact hS2 ▸ (lin4_ne_zero_and_deg_ge1 (-b) b 0 0 1 (by simpa using hb_ne)).1
  exact kill_G_of_3ray hMA_Q hMA (by decide : (1 : Fin 5) ≠ 0) (hvan 1 0 (by decide))
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    (v := 0) (p := 1) (r := 2) (by decide) (by decide) (by decide)
    hb_ne one_ne_zero one_ne_zero hZk hZa hZb hSc

/-- **7-PAIR + 3-RAY DEGREE-2 CLASSIFICATION (`star_c_class_deg2_ti`):**
For ANY nonzero multiaffine homogeneous degree-2 `Q₂ : MvPolynomial Pair4 K` satisfying the 6 TI
identities `∀ p, eval (fun _ ↦ 1) (pderiv p Q₂) = 0`, ANY multiaffine `G : MvPolynomial (Fin 4 ⊕ Fin 4) K`
satisfying `∀ k i, k ≠ i → eval₂ C (starCMap Q₂ k i) G = 0` must be **`G = 0`**! -/
theorem star_c_class_deg2_ti [CharZero K] {Q₂ : MvPolynomial Pair4 K} (hMA_Q : IsMA Q₂) (hQ_ne : Q₂ ≠ 0)
    (hdeg : ∀ s ∈ Q₂.support, ∑ p : Pair4, s p = 2)
    (hTI : ∀ p : Pair4, MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p Q₂) = 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap Q₂ k i) G = 0) :
    G = 0 := by
  let m : Pair4 → Pair4 → K := fun p q ↦ Q₂.coeff (Finsupp.single p 1 + Finsupp.single q 1)
  have hQ_eq : Q₂ = quadP0 m := eq_quadP0_of_isMA_deg2 hMA_Q hdeg
  have hTI_ev (p : Pair4) : ((quadPairs15.filter fun pr ↦ pr.1 = p ∨ pr.2 = p).map fun pr ↦ m pr.1 pr.2).sum = 0 := by
    rw [← quadP0_ti_sum m p, ← hQ_eq]; exact hTI p
  have hti01 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have h := hTI_ev _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h; rw [show (quadPairs15.filter fun pr ↦ pr.1 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h ∨ pr.2 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at h; simpa [add_assoc] using h
  have hti02 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have h := hTI_ev _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h; rw [show (quadPairs15.filter fun pr ↦ pr.1 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h ∨ pr.2 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at h; simpa [add_assoc] using h
  have hti03 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have h := hTI_ev _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h; rw [show (quadPairs15.filter fun pr ↦ pr.1 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h ∨ pr.2 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at h; simpa [add_assoc] using h
  have hti12 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have h := hTI_ev _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h; rw [show (quadPairs15.filter fun pr ↦ pr.1 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h ∨ pr.2 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at h; simpa [add_assoc] using h
  have hti13 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have h := hTI_ev _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h; rw [show (quadPairs15.filter fun pr ↦ pr.1 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h ∨ pr.2 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at h; simpa [add_assoc] using h
  have hti23 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have h := hTI_ev _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h; rw [show (quadPairs15.filter fun pr ↦ pr.1 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ∨ pr.2 = _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at h; simpa [add_assoc] using h
  have hno111 (k i : Fin 5) : eCoeff ![1, 1, 1] (zStarC Q₂ k i (predSlot5SC i k)) = 0 := by
    rw [hQ_eq, eCoeff_zStarC_quadP0_eq m k i (predSlot5SC i k) 1 1 1 (L := []) (by
      have hdec : ∀ k' i' : Fin 5, quadECoeffList k' i' (predSlot5SC i' k') 1 1 1 = [] := by decide
      exact hdec k i)]
    rfl
  have hslope_eq (k i : Fin 5) (r : Fin 3) :
      triSlope Q₂ k i r = eCoeff (match r with | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1])
        (zStarC (quadP0 m) k i (triSlotSC k i r)) := by
    rw [hQ_eq]; unfold triSlope; congr 1
    fin_cases r <;> (funext x; fin_cases x <;> rfl)
  -- STEP 1: Pair `(0, 1)` kills `m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h ≠ 0` and `m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h ≠ 0`!
  by_cases h0102_or : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h ≠ 0 ∨ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h ≠ 0
  · have hsum0C : (C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h) + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h) + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) : MvPolynomial (Fin 4) K) =
        C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) := by
      rw [← map_add, ← map_add]; congr 1; linear_combination hti01
    have hS0 : triSlope Q₂ 0 1 0 = C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) * X 0 + C 0 * X 1 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) * X 2 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) * X 3 := by
      rw [hslope_eq 0 1 0, eCoeff_zStarC_quadP0_eq m 0 1 (triSlotSC 0 1 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, C_0]
      linear_combination X 0 * hsum0C
    have hS1 : triSlope Q₂ 0 1 1 = C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) * X 0 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) * X 1 + C 0 * X 2 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) * X 3 := by
      rw [hslope_eq 0 1 1, eCoeff_zStarC_quadP0_eq m 0 1 (triSlotSC 0 1 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, C_0]
      linear_combination X 0 * hsum0C
    have hS2 : triSlope Q₂ 0 1 2 = C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) * X 0 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) * X 1 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) * X 2 + C 0 * X 3 := by
      rw [hslope_eq 0 1 2, eCoeff_zStarC_quadP0_eq m 0 1 (triSlotSC 0 1 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, C_0]
      linear_combination X 0 * hsum0C
    have hK01 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 1 1) (zStarC Q₂ 0 1 (predSlot5SC 1 0)) = C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) := by
      have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![1, 1, 0] := by funext x; fin_cases x <;> rfl
      rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 0 1 (predSlot5SC 1 0) 1 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, [])]) (by decide)]
      simp [evalQuadTerms]
    have hK02 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 0 1 (predSlot5SC 1 0)) = C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) := by
      have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 1] := by funext x; fin_cases x <;> rfl
      rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 0 1 (predSlot5SC 1 0) 1 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [])]) (by decide)]
      simp [evalQuadTerms]
    by_cases hsum : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h ≠ 0
    · have h0 := lin4_ne_zero_and_deg_ge1 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) 0 (by simpa using neg_ne_zero.mpr hsum)
      have h1 := lin4_ne_zero_and_deg_ge1 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) 0 (by simpa using neg_ne_zero.mpr hsum)
      have h2 := lin4_ne_zero_and_deg_ge1 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) 0 0 (by simpa using neg_ne_zero.mpr hsum)
      have hSall : ∀ r : Fin 3, triSlope Q₂ 0 1 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]
      rcases h0102_or with hne | hne
      · exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) (hno111 0 1) hSall
          (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 0
          (by rw [hK01]; exact C_ne_zero.mpr hne) (by rw [hK01]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS1 ▸ h1.2)
      · exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) (hno111 0 1) hSall
          (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) 0
          (by rw [hK02]; exact C_ne_zero.mpr hne) (by rw [hK02]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS2 ▸ h2.2)
    · push Not at hsum
      have hne0102 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h ≠ 0 := by
        rcases h0102_or with h | h
        · exact h
        · intro h0; exact h (by linear_combination hsum - h0)
      have h0 := lin4_ne_zero_and_deg_ge1 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) 3 (by simpa using hne0102)
      have h1 := lin4_ne_zero_and_deg_ge1 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) 3 (by simpa using hne0102)
      have h2 := lin4_ne_zero_and_deg_ge1 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h)) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h) 0 2 (by simpa using hne0102)
      have hSall : ∀ r : Fin 3, triSlope Q₂ 0 1 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide)) (hno111 0 1) hSall
        (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 3
        (by rw [hK01]; exact C_ne_zero.mpr hne0102) (by rw [hK01]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS1 ▸ h1.2)
  push Not at h0102_or; rcases h0102_or with ⟨hm0102, hm0103⟩
  -- STEP 2: Pair `(4, 3)` kills `m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ≠ 0` and `m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ≠ 0`!
  by_cases h23_or : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ≠ 0 ∨ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ≠ 0
  · have hsum3C : (C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) : MvPolynomial (Fin 4) K) =
        C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) := by
      rw [← map_add, ← map_add]; congr 1; linear_combination hti23
    have hS0 : triSlope Q₂ 4 3 0 = C 0 * X 0 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) * X 1 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) * X 2 + C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) * X 3 := by
      rw [hslope_eq 4 3 0, eCoeff_zStarC_quadP0_eq m 4 3 (triSlotSC 4 3 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, C_0]
      linear_combination X 3 * hsum3C
    have hS1 : triSlope Q₂ 4 3 1 = C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) * X 0 + C 0 * X 1 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) * X 2 + C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) * X 3 := by
      rw [hslope_eq 4 3 1, eCoeff_zStarC_quadP0_eq m 4 3 (triSlotSC 4 3 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, C_0]
      linear_combination X 3 * hsum3C
    have hS2 : triSlope Q₂ 4 3 2 = C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) * X 0 + C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) * X 1 + C 0 * X 2 + C (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) * X 3 := by
      rw [hslope_eq 4 3 2, eCoeff_zStarC_quadP0_eq m 4 3 (triSlotSC 4 3 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
      simp only [evalQuadTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, C_0]
      linear_combination X 3 * hsum3C
    have hK02 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 4 3 (predSlot5SC 3 4)) = C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) := by
      have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 1] := by funext x; fin_cases x <;> rfl
      rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 4 3 (predSlot5SC 3 4) 1 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [])]) (by decide)]
      simp [evalQuadTerms]
    have hK12 : eCoeff (Pi.single (1 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₂ 4 3 (predSlot5SC 3 4)) = C (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) := by
      have hd : (Pi.single (1 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![0, 1, 1] := by funext x; fin_cases x <;> rfl
      rw [hd, hQ_eq, eCoeff_zStarC_quadP0_eq m 4 3 (predSlot5SC 3 4) 0 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [])]) (by decide)]
      simp [evalQuadTerms]
    by_cases hsum : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ≠ 0
    · have h0 := lin4_ne_zero_and_deg_ge1 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) 3 (by simpa using neg_ne_zero.mpr hsum)
      have h1 := lin4_ne_zero_and_deg_ge1 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) 3 (by simpa using neg_ne_zero.mpr hsum)
      have h2 := lin4_ne_zero_and_deg_ge1 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) 0 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) 3 (by simpa using neg_ne_zero.mpr hsum)
      have hSall : ∀ r : Fin 3, triSlope Q₂ 4 3 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]
      rcases h23_or with hne | hne
      · exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (4 : Fin 5) ≠ 3) (hvan 4 3 (by decide)) (hno111 4 3) hSall
          (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) 3
          (by rw [hK02]; exact C_ne_zero.mpr hne) (by rw [hK02]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS2 ▸ h2.2)
      · exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (4 : Fin 5) ≠ 3) (hvan 4 3 (by decide)) (hno111 4 3) hSall
          (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) 3
          (by rw [hK12]; exact C_ne_zero.mpr hne) (by rw [hK12]; exact degreeOf_C _ _) (hS1 ▸ h1.2) (hS2 ▸ h2.2)
    · push Not at hsum
      have hne0323 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ≠ 0 := by
        rcases h23_or with h | h
        · exact h
        · intro h0; exact h (by linear_combination hsum - h0)
      have hne1323 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h ≠ 0 := fun h0 ↦ hne0323 (by linear_combination hsum - h0)
      have h0 := lin4_ne_zero_and_deg_ge1 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) 1 (by simpa using hne1323)
      have h1 := lin4_ne_zero_and_deg_ge1 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) 0 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) 0 (by simpa using hne1323)
      have h2 := lin4_ne_zero_and_deg_ge1 (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) (m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) 0 (-(m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)) 1 (by simpa using hne0323)
      have hSall : ∀ r : Fin 3, triSlope Q₂ 4 3 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (4 : Fin 5) ≠ 3) (hvan 4 3 (by decide)) (hno111 4 3) hSall
        (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) 1
        (by rw [hK02]; exact C_ne_zero.mpr hne0323) (by rw [hK02]; exact degreeOf_C _ _) (hS0 ▸ h0.2) (hS2 ▸ h2.2)
  push Not at h23_or; rcases h23_or with ⟨hm0323, hm1323⟩
  have hm0123 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h := by linear_combination hti23 - hm0323 - hm1323
  have hm0113 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h := by linear_combination hti13 - hm1323
  have hm0112 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h := by
    linear_combination hti01 - hm0102 - hm0103 - hm0113 - hm0123
  have hm0203 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h = m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h := by
    linear_combination (hti02 + hti03 - hti12 + hti01 - hti13 - hti23) / 2 - hm0102 - hm0103 + hm1323
  have hm0212 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h := by
    linear_combination hti02 - hm0102 - hm0203
  have hm0312 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h - m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h := by
    linear_combination hti03 - hm0103 - hm0203 - hm0323
  exact star_c_class_deg2_ti_5param hMA_Q hQ_ne hQ_eq hm0102 hm0103 hm0323 hm1323
    hm0123 hm0113 hm0112 hm0203 hm0212 hm0312 hno111 hslope_eq hMA hvan

end Deg2TI

/-! ## 3. Degree-3 TI Classification (`star_c_class_deg3_ti`) & `H_cubic` Direct Elimination (`kill_G_of_hCubic`) -/

section Deg3TI

variable {K : Type*} [Field K]

/-- All 20 ordered triples of `Pair4`. -/
def cubicTriples20 : List (Pair4 × Pair4 × Pair4) :=
  [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h),
   (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h),
   (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h),
   (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h),
   (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)]

/-- Pure finite computable list of nonzero terms in `eCoeff ![d0, d1, d2] (zStarC (cubicP0 m) k i q)`. -/
def cubicECoeffList (k i : Fin 5) (q : Fin 4) (d0 d1 d2 : ℕ) :
    List (Pair4 × Pair4 × Pair4 × List (Fin 4)) :=
  cubicTriples20.filterMap fun tr ↦
    (monomECoeffOpt [starCVar k i q tr.1, starCVar k i q tr.2.1, starCVar k i q tr.2.2] d0 d1 d2).map
      fun qs ↦ (tr.1, tr.2.1, tr.2.2, qs)

def evalCubicTerms (m : Pair4 → Pair4 → Pair4 → K) (L : List (Pair4 × Pair4 × Pair4 × List (Fin 4))) :
    MvPolynomial (Fin 4) K :=
  (L.map fun t ↦ C (m t.1 t.2.1 t.2.2.1) * (t.2.2.2.map (X : Fin 4 → MvPolynomial (Fin 4) K)).prod).sum

/-- Explicit 20-term homogeneous multiaffine degree-3 polynomial on `Pair4`. -/
def cubicP0 (m : Pair4 → Pair4 → Pair4 → K) : MvPolynomial Pair4 K :=
  (cubicTriples20.map fun tr ↦ C (m tr.1 tr.2.1 tr.2.2) * (X tr.1 * X tr.2.1 * X tr.2.2)).sum

/-- The unique star-vanishing degree-3 translation-invariant polynomial `H_cubic ∈ K[Pair4]`. -/
def hCubicPoly : MvPolynomial Pair4 K :=
  X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h -
  X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h -
  X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h -
  X _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + X _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h

theorem eCoeff_zStarC_cubicP0_eq (m : Pair4 → Pair4 → Pair4 → K) (k i : Fin 5) (q : Fin 4) (d0 d1 d2 : ℕ)
    {L : List (Pair4 × Pair4 × Pair4 × List (Fin 4))} (hL : cubicECoeffList k i q d0 d1 d2 = L) :
    eCoeff ![d0, d1, d2] (zStarC (cubicP0 m) k i q) = evalCubicTerms m L := by
  subst hL
  have hgen : ∀ (ps : List (Pair4 × Pair4 × Pair4)),
      eCoeff ![d0, d1, d2] (zStarC ((ps.map fun tr ↦ C (m tr.1 tr.2.1 tr.2.2) * (X tr.1 * X tr.2.1 * X tr.2.2)).sum) k i q) =
      evalCubicTerms m (ps.filterMap fun tr ↦
        (monomECoeffOpt [starCVar k i q tr.1, starCVar k i q tr.2.1, starCVar k i q tr.2.2] d0 d1 d2).map
          fun qs ↦ (tr.1, tr.2.1, tr.2.2, qs)) := by
    intro ps; induction ps with
    | nil => simp [zStarC, evalCubicTerms, eCoeff_zero]
    | cons tr rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
      unfold zStarC at ih ⊢
      rw [map_add, eCoeff_add, ih, map_mul, map_mul, map_mul, rename_C, rename_X, rename_X, rename_X,
        eCoeff_C_mul, eCoeff_X_mul_X_mul_X, eCoeffProd3_eq_evalOptList]
      change C (m tr.1 tr.2.1 tr.2.2) * evalOptList (monomECoeffOpt [starCVar k i q tr.1, starCVar k i q tr.2.1, starCVar k i q tr.2.2] d0 d1 d2) + _ = _
      cases monomECoeffOpt [starCVar k i q tr.1, starCVar k i q tr.2.1, starCVar k i q tr.2.2] d0 d1 d2 with
      | none => simp [evalOptList, evalCubicTerms]
      | some qs => simp [evalOptList, evalCubicTerms]
  exact hgen cubicTriples20

/-- Every multiaffine homogeneous degree-3 polynomial `Q₃ : MvPolynomial Pair4 K` equals `cubicP0 m`. -/
theorem eq_cubicP0_of_isMA_deg3 {Q₃ : MvPolynomial Pair4 K} (hMA : IsMA Q₃)
    (hdeg : ∀ s ∈ Q₃.support, ∑ p : Pair4, s p = 3) :
    Q₃ = cubicP0 (fun p q r ↦ Q₃.coeff (Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1)) := by
  have hcoeff_cub (s : Pair4 →₀ ℕ) :
      (cubicP0 (fun p q r ↦ Q₃.coeff (Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1))).coeff s =
      (cubicTriples20.map fun tr ↦
        if s = Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1 then Q₃.coeff s else 0).sum := by
    unfold cubicP0
    have hgen : ∀ ps : List (Pair4 × Pair4 × Pair4),
        ((ps.map fun tr ↦ (C (Q₃.coeff (Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1)) *
          (X tr.1 * X tr.2.1 * X tr.2.2) : MvPolynomial Pair4 K)).sum).coeff s =
        (ps.map fun tr ↦ if s = Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1 then Q₃.coeff s else 0).sum := by
      intro ps; induction ps with
      | nil => simp
      | cons tr rest ih =>
        simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
        congr 1
        have hX3 : (X tr.1 * X tr.2.1 * X tr.2.2 : MvPolynomial Pair4 K) =
            monomial (Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1) 1 := by
          rw [X, X, X, monomial_mul, monomial_mul, mul_one, mul_one]
        rw [hX3, C_mul_monomial, mul_one, coeff_monomial]
        by_cases he : s = Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1
        · rw [ite_eq_left he.symm, ite_eq_left he, he]
        · rw [ite_eq_right (Ne.symm he), ite_eq_right he]
    exact hgen cubicTriples20
  ext s; rw [hcoeff_cub]
  by_cases hs : s ∈ Q₃.support
  · have hle1 : ∀ p : Pair4, s p ≤ 1 := fun p ↦ (monomial_le_degreeOf p hs).trans (hMA p)
    have hsum : ∑ p : Pair4, s p = 3 := hdeg s hs
    have hsupp_eq (a b c : Pair4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
        (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 : Pair4 →₀ ℕ).support = {a, b, c} := by
      ext p; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : p = a
      · subst h1; simp [hab, hac]
      · by_cases h2 : p = b
        · subst h2; simp [Ne.symm hab, hbc]
        · by_cases h3 : p = c
          · subst h3; simp [Ne.symm hac, Ne.symm hbc]
          · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, h1, h2, h3]
    have hmem20 : ∃ tr ∈ cubicTriples20, s = Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1 := by
      let S : Finset Pair4 := Finset.univ.filter fun p ↦ s p = 1
      have hScard : S.card = 3 := by
        have hsumS : ∑ p : Pair4, s p = S.card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have := hle1 p; split_ifs with h <;> omega
        omega
      have hex : ∀ S' : Finset Pair4, S'.card = 3 → ∃ tr ∈ cubicTriples20, S' = {tr.1, tr.2.1, tr.2.2} := by decide
      obtain ⟨tr, htr, hSeq⟩ := hex S hScard
      refine ⟨tr, htr, ?_⟩
      have hne : tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 :=
        (by decide : ∀ t ∈ cubicTriples20, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) tr htr
      ext p; by_cases hp1 : p = tr.1
      · have hmem : tr.1 ∈ S := hSeq ▸ Finset.mem_insert_self _ _
        rw [hp1]; simp [(Finset.mem_filter.mp hmem).2, hne.1, hne.2.1]
      · by_cases hp2 : p = tr.2.1
        · have hmem : tr.2.1 ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          rw [hp2]; simp [(Finset.mem_filter.mp hmem).2, Ne.symm hne.1, hne.2.2]
        · by_cases hp3 : p = tr.2.2
          · have hmem : tr.2.2 ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rw [hp3]; simp [(Finset.mem_filter.mp hmem).2, Ne.symm hne.2.1, Ne.symm hne.2.2]
          · have hnot : p ∉ S := by rw [hSeq]; simp [hp1, hp2, hp3]
            have h0 : s p = 0 := by have := hle1 p; simp [S] at hnot; omega
            simp [h0, hp1, hp2, hp3]
    obtain ⟨tr₀, htr₀, rfl⟩ := hmem20
    have hnodup_set : ∀ t₁ ∈ cubicTriples20, ∀ t₂ ∈ cubicTriples20,
        ({t₁.1, t₁.2.1, t₁.2.2} : Finset Pair4) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂ := by decide
    have hne_all : ∀ t ∈ cubicTriples20, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by decide
    have hsum_single : ∀ (L : List (Pair4 × Pair4 × Pair4)), L.Nodup → (∀ tr ∈ L, tr ∈ cubicTriples20) →
        tr₀ ∈ L → (L.map fun tr ↦ if Finsupp.single tr₀.1 1 + Finsupp.single tr₀.2.1 1 + Finsupp.single tr₀.2.2 1 =
            Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1
          then Q₃.coeff (Finsupp.single tr₀.1 1 + Finsupp.single tr₀.2.1 1 + Finsupp.single tr₀.2.2 1) else 0).sum =
        Q₃.coeff (Finsupp.single tr₀.1 1 + Finsupp.single tr₀.2.1 1 + Finsupp.single tr₀.2.2 1) := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons a rest ih =>
        intro hnd hsub hmem; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases ha : a = tr₀
        · subst ha; rw [ite_eq_left rfl]
          have hrest0 : (rest.map fun tr ↦ if Finsupp.single a.1 1 + Finsupp.single a.2.1 1 + Finsupp.single a.2.2 1 =
              Finsupp.single tr.1 1 + Finsupp.single tr.2.1 1 + Finsupp.single tr.2.2 1
              then Q₃.coeff (Finsupp.single a.1 1 + Finsupp.single a.2.1 1 + Finsupp.single a.2.2 1) else 0).sum = 0 := by
            refine List.sum_eq_zero fun x hx ↦ ?_
            rcases List.mem_map.mp hx with ⟨tr, htr, rfl⟩
            rw [ite_eq_right]; intro he
            have htr_in := hsub tr (List.mem_cons_of_mem a htr)
            have hna := hne_all a htr₀; have hnt := hne_all tr htr_in
            have hset := congrArg Finsupp.support he
            rw [hsupp_eq _ _ _ hna.1 hna.2.1 hna.2.2, hsupp_eq _ _ _ hnt.1 hnt.2.1 hnt.2.2] at hset
            exact hnd.1 ((hnodup_set a htr₀ tr htr_in hset) ▸ htr)
          rw [hrest0, add_zero]
        · have ha_in := hsub a (List.mem_cons_self ..)
          have hne_eq : Finsupp.single tr₀.1 1 + Finsupp.single tr₀.2.1 1 + Finsupp.single tr₀.2.2 1 ≠
              Finsupp.single a.1 1 + Finsupp.single a.2.1 1 + Finsupp.single a.2.2 1 := fun he ↦ by
            have hn0 := hne_all tr₀ htr₀; have hna := hne_all a ha_in
            have hset := congrArg Finsupp.support he
            rw [hsupp_eq _ _ _ hn0.1 hn0.2.1 hn0.2.2, hsupp_eq _ _ _ hna.1 hna.2.1 hna.2.2] at hset
            exact ha (hnodup_set tr₀ htr₀ a ha_in hset).symm
          rw [ite_eq_right hne_eq, zero_add]
          exact ih hnd.2 (fun tr htr ↦ hsub tr (List.mem_cons_of_mem a htr))
            ((List.mem_cons.mp hmem).resolve_left (Ne.symm ha))
    exact (hsum_single cubicTriples20 (by decide) (fun _ h ↦ h) htr₀).symm
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    symm; refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨tr, _, rfl⟩
    split_ifs <;> rfl

/-- Extract the 15 second-derivative TI linear equations for `cubicP0 m` cleanly! -/
private lemma cubicP0_ti2_sum (m : Pair4 → Pair4 → Pair4 → K) {p q : Pair4} (hpq : p ≠ q) :
    MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (pderiv q (cubicP0 m))) =
    ((cubicTriples20.filter fun tr ↦
        (tr.1 = p ∨ tr.2.1 = p ∨ tr.2.2 = p) ∧ (tr.1 = q ∨ tr.2.1 = q ∨ tr.2.2 = q)).map
      fun tr ↦ m tr.1 tr.2.1 tr.2.2).sum := by
  unfold cubicP0
  have hgen : ∀ ps : List (Pair4 × Pair4 × Pair4),
      (∀ t ∈ ps, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
      MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (pderiv q ((ps.map fun tr ↦
        (C (m tr.1 tr.2.1 tr.2.2) * (X tr.1 * X tr.2.1 * X tr.2.2) : MvPolynomial Pair4 K)).sum))) =
      ((ps.filter fun tr ↦
          (tr.1 = p ∨ tr.2.1 = p ∨ tr.2.2 = p) ∧ (tr.1 = q ∨ tr.2.1 = q ∨ tr.2.2 = q)).map
        fun tr ↦ m tr.1 tr.2.1 tr.2.2).sum := by
    intro ps; induction ps with
    | nil => intro _; simp
    | cons tr rest ih =>
      intro hne
      simp only [List.map_cons, List.sum_cons, List.filter_cons, map_add]
      rw [ih (fun t ht ↦ hne t (List.mem_cons_of_mem tr ht))]
      have hnt := hne tr (List.mem_cons_self ..)
      have hterm : MvPolynomial.eval (fun _ ↦ (1 : K))
          (pderiv p (pderiv q (C (m tr.1 tr.2.1 tr.2.2) * (X tr.1 * X tr.2.1 * X tr.2.2) : MvPolynomial Pair4 K))) =
          if (tr.1 = p ∨ tr.2.1 = p ∨ tr.2.2 = p) ∧ (tr.1 = q ∨ tr.2.1 = q ∨ tr.2.2 = q)
          then m tr.1 tr.2.1 tr.2.2 else 0 := by
        have hpdC : pderiv p (pderiv q (C (m tr.1 tr.2.1 tr.2.2) * (X tr.1 * X tr.2.1 * X tr.2.2) : MvPolynomial Pair4 K)) =
            C (m tr.1 tr.2.1 tr.2.2) * pderiv p (pderiv q (X tr.1 * X tr.2.1 * X tr.2.2)) := by
          simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
        rw [hpdC, map_mul, eval_C]
        have hpd2 (a b : Pair4) (hab : a ≠ b) :
            MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (X a * X b : MvPolynomial Pair4 K)) =
              if a = p ∨ b = p then 1 else 0 := by
          simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, Pi.single_apply]
          by_cases ha : a = p
          · subst ha; simp [Ne.symm hab]
          · by_cases hb : b = p
            · subst hb; simp [ha]
            · simp [ha, hb, Ne.symm ha, Ne.symm hb]
        have hpd3 : pderiv q (X tr.1 * X tr.2.1 * X tr.2.2 : MvPolynomial Pair4 K) =
            (if tr.1 = q then X tr.2.1 * X tr.2.2 else 0) +
            (if tr.2.1 = q then X tr.1 * X tr.2.2 else 0) +
            (if tr.2.2 = q then X tr.1 * X tr.2.1 else 0) := by
          simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
          by_cases h1 : tr.1 = q
          · subst h1; simp [Ne.symm hnt.1, Ne.symm hnt.2.1, hnt.1, hnt.2.1]; ring
          · by_cases h2 : tr.2.1 = q
            · subst h2; simp [h1, Ne.symm h1, Ne.symm hnt.2.2, hnt.2.2]; ring
            · by_cases h3 : tr.2.2 = q
              · subst h3; simp [h1, Ne.symm h1, h2, Ne.symm h2]
              · simp [h1, Ne.symm h1, h2, Ne.symm h2, h3, Ne.symm h3]
        rw [hpd3, map_add, map_add, map_add, map_add]
        by_cases h1q : tr.1 = q
        · have h2q : tr.2.1 ≠ q := fun h ↦ hnt.1 (h1q.trans h.symm)
          have h3q : tr.2.2 ≠ q := fun h ↦ hnt.2.1 (h1q.trans h.symm)
          have h1p : tr.1 ≠ p := fun h ↦ hpq (h.symm.trans h1q)
          simp only [h1q, h2q, h3q, h1p, ↓reduceIte, map_zero, add_zero, true_or, or_true, false_or, and_true,
            hpd2 tr.2.1 tr.2.2 hnt.2.2]
          by_cases h23 : tr.2.1 = p ∨ tr.2.2 = p <;> simp [h23, hpq, Ne.symm hpq]
        · by_cases h2q : tr.2.1 = q
          · have h3q : tr.2.2 ≠ q := fun h ↦ hnt.2.2 (h2q.trans h.symm)
            have h2p : tr.2.1 ≠ p := fun h ↦ hpq (h.symm.trans h2q)
            simp only [h1q, h2q, h3q, h2p, ↓reduceIte, map_zero, add_zero, zero_add, true_or, or_true, false_or, and_true,
              hpd2 tr.1 tr.2.2 hnt.2.1]
            by_cases h13 : tr.1 = p ∨ tr.2.2 = p <;> simp [h13, hpq, Ne.symm hpq]
          · by_cases h3q : tr.2.2 = q
            · have h3p : tr.2.2 ≠ p := fun h ↦ hpq (h.symm.trans h3q)
              simp only [h1q, h2q, h3q, h3p, ↓reduceIte, map_zero, add_zero, zero_add, true_or, or_true, or_false, and_true,
                hpd2 tr.1 tr.2.1 hnt.1]
              by_cases h12 : tr.1 = p ∨ tr.2.1 = p <;> simp [h12, hpq, Ne.symm hpq]
            · simp [h1q, h2q, h3q]
      rw [hterm]
      by_cases hc : (tr.1 = p ∨ tr.2.1 = p ∨ tr.2.2 = p) ∧ (tr.1 = q ∨ tr.2.1 = q ∨ tr.2.2 = q) <;> simp [hc]
  exact hgen cubicTriples20 (by decide)

/-- Helper: 5-param reduction of `cubicP0 m` from the 15 second-derivative TI equations! -/
private lemma cubicP0_5param [CharZero K] (m : Pair4 → Pair4 → Pair4 → K)
    (hTI2 : ∀ p q : Pair4, p ≠ q → MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (pderiv q (cubicP0 m))) = 0) :
    let L0 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h; let L1 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h
    let L2 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h; let L3 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h; let h := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -L3 ∧ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -L0 - h - L1 + L2 + L3 ∧
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = h + L1 - L2 ∧ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -L2 ∧
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -L0 - h + L2 ∧ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -h - L1 + L3 ∧
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = L0 + h - L3 ∧ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -L0 - h + L3 ∧
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = h + L1 - L3 ∧ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -L1 ∧
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = L0 + h - L2 ∧ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -h ∧
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -h - L1 + L2 ∧ m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = L0 + h + L1 - L2 - L3 ∧
    m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -L0 := by
  intro L0 L1 L2 L3 h
  have hsum (p q : Pair4) (hpq : p ≠ q) :
      ((cubicTriples20.filter fun tr ↦
          (tr.1 = p ∨ tr.2.1 = p ∨ tr.2.2 = p) ∧ (tr.1 = q ∨ tr.2.1 = q ∨ tr.2.2 = q)).map
        fun tr ↦ m tr.1 tr.2.1 tr.2.2).sum = 0 := by
    rw [← cubicP0_ti2_sum m hpq]; exact hTI2 p q hpq
  have hti_01 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_02 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_03 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_04 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_05 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_12 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_13 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_14 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_15 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_23 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_24 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_25 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_34 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_35 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have hti_45 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h + m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = 0 := by
    have e := hsum _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h (by decide); rw [show (cubicTriples20.filter _) = [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)] by decide] at e; simpa [add_assoc] using e
  have c013 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -L3 := by
    linear_combination (1/3 : K) * hti_01 + (-1/6 : K) * hti_02 + (1/3 : K) * hti_03 + (-1/6 : K) * hti_04 +
      (-1/6 : K) * hti_05 + (-1/6 : K) * hti_12 + (1/3 : K) * hti_13 + (-1/6 : K) * hti_14 + (-1/6 : K) * hti_15 +
      (-1/6 : K) * hti_23 + (1/3 : K) * hti_24 + (1/3 : K) * hti_25 + (-1/6 : K) * hti_34 + (-1/6 : K) * hti_35 + (1/3 : K) * hti_45
  have c024 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -L2 := by
    linear_combination (-1/6 : K) * hti_01 + (1/3 : K) * hti_02 + (-1/6 : K) * hti_03 + (1/3 : K) * hti_04 +
      (-1/6 : K) * hti_05 + (-1/6 : K) * hti_12 + (1/3 : K) * hti_13 + (-1/6 : K) * hti_14 + (1/3 : K) * hti_15 +
      (-1/6 : K) * hti_23 + (1/3 : K) * hti_24 + (-1/6 : K) * hti_25 + (-1/6 : K) * hti_34 + (1/3 : K) * hti_35 + (-1/6 : K) * hti_45
  have c125 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -L1 := by
    linear_combination (-1/6 : K) * hti_01 + (-1/6 : K) * hti_02 + (1/3 : K) * hti_03 + (1/3 : K) * hti_04 +
      (-1/6 : K) * hti_05 + (1/3 : K) * hti_12 + (-1/6 : K) * hti_13 + (-1/6 : K) * hti_14 + (1/3 : K) * hti_15 +
      (-1/6 : K) * hti_23 + (-1/6 : K) * hti_24 + (1/3 : K) * hti_25 + (1/3 : K) * hti_34 + (-1/6 : K) * hti_35 + (-1/6 : K) * hti_45
  have c145 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -h := by
    linear_combination (-1/6 : K) * hti_01 + (1/3 : K) * hti_02 + (1/3 : K) * hti_03 + (-1/6 : K) * hti_04 +
      (-1/6 : K) * hti_05 + (-1/6 : K) * hti_12 + (-1/6 : K) * hti_13 + (1/3 : K) * hti_14 + (1/3 : K) * hti_15 +
      (1/3 : K) * hti_23 + (-1/6 : K) * hti_24 + (-1/6 : K) * hti_25 + (-1/6 : K) * hti_34 + (-1/6 : K) * hti_35 + (1/3 : K) * hti_45
  have c345 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -L0 := by
    linear_combination (1/3 : K) * hti_01 + (1/3 : K) * hti_02 + (-1/6 : K) * hti_03 + (-1/6 : K) * hti_04 +
      (-1/6 : K) * hti_05 + (1/3 : K) * hti_12 + (-1/6 : K) * hti_13 + (-1/6 : K) * hti_14 + (-1/6 : K) * hti_15 +
      (-1/6 : K) * hti_23 + (-1/6 : K) * hti_24 + (-1/6 : K) * hti_25 + (1/3 : K) * hti_34 + (1/3 : K) * hti_35 + (1/3 : K) * hti_45
  have c025 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -L0 - h + L2 := by linear_combination hti_02 - c024
  have c035 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = -h - L1 + L3 := by linear_combination hti_03 - c013
  have c045 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = L0 + h - L3 := by linear_combination hti_45 - c145 - c345
  have c015 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = h + L1 - L2 := by linear_combination hti_15 - c125 - c145
  have c014 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -L0 - h - L1 + L2 + L3 := by linear_combination hti_01 - c013 - c015
  have c123 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h = -L0 - h + L3 := by linear_combination (1/2 : K) * hti_02 + (1/2 : K) * hti_12 + (1/2 : K) * hti_23 - (1/2 : K) * hti_24 - (1/2 : K) * hti_25
  have c124 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = h + L1 - L3 := by linear_combination hti_12 - c123 - c125
  have c134 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = L0 + h - L2 := by linear_combination hti_13 - c013 - c123
  have c234 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h = -h - L1 + L2 := by linear_combination hti_34 - c134 - c345
  have c235 : m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = L0 + h + L1 - L2 - L3 := by linear_combination hti_23 - c123 - c234
  exact ⟨c013, c014, c015, c024, c025, c035, c045, c123, c124, c125, c134, c145, c234, c235, c345⟩

/-- **5-PAIR DEGREE-3 TI CLASSIFICATION (`star_c_class_deg3_ti`):**
For ANY multiaffine homogeneous degree-3 `Q₃ : MvPolynomial Pair4 K` with all 15 second derivatives
vanishing at `const 1`, ANY multiaffine `G` with `∀ k i, k ≠ i → eval₂ C (starCMap Q₃ k i) G = 0`
satisfies **`G = 0 ∨ ∃ h : K, Q₃ = C h * hCubicPoly`**! -/
theorem star_c_class_deg3_ti [CharZero K] {Q₃ : MvPolynomial Pair4 K} (hMA_Q : IsMA Q₃)
    (hdeg : ∀ s ∈ Q₃.support, ∑ p : Pair4, s p = 3)
    (hTI2 : ∀ p q : Pair4, p ≠ q → MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (pderiv q Q₃)) = 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap Q₃ k i) G = 0) :
    G = 0 ∨ ∃ h : K, Q₃ = C h * hCubicPoly := by
  let m : Pair4 → Pair4 → Pair4 → K :=
    fun p q r ↦ Q₃.coeff (Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1)
  have hQ_eq : Q₃ = cubicP0 m := eq_cubicP0_of_isMA_deg3 hMA_Q hdeg
  obtain ⟨c013, c014, c015, c024, c025, c035, c045, c123, c124, c125, c134, c145, c234, c235, c345⟩ :=
    cubicP0_5param m fun p q hpq ↦ hQ_eq ▸ hTI2 p q hpq
  let L0 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h; let L1 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h
  let L2 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h; let L3 := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h; let h := m _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h
  have hslope_eq (k i : Fin 5) (r : Fin 3) :
      triSlope Q₃ k i r = eCoeff (match r with | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1])
        (zStarC (cubicP0 m) k i (triSlotSC k i r)) := by
    rw [hQ_eq]; unfold triSlope; congr 1
    fin_cases r <;> (funext x; fin_cases x <;> rfl)
  -- Helper: degreeOf v of `C a * (X p - X r)` is `0` when `v ≠ p, v ≠ r`!
  have hdeg_lin0 (v p r : Fin 4) (hvp : v ≠ p) (hvr : v ≠ r) (a : K) :
      (C a * (X p - X r) : MvPolynomial (Fin 4) K).degreeOf v = 0 := by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le v _ _).trans ?_)
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact (MvPolynomial.degreeOf_sub_le v _ _).trans (max_le
      (by simp [MvPolynomial.degreeOf_X, hvp])
      (by simp [MvPolynomial.degreeOf_X, hvr]))
  -- Case 1: `L0 ≠ 0` → `kill_G_of_c111` on `(0, 1)` (`v = 0`)!
  by_cases hL0 : L0 ≠ 0
  · left
    have hS0 : triSlope Q₃ 0 1 0 = C L0 * (X 0 - X 2) * (X 0 - X 3) := by
      rw [hslope_eq 0 1 0, eCoeff_zStarC_cubicP0_eq m 0 1 (triSlotSC 0 1 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015, c024, c025, c035, c045, map_add, map_sub, map_neg]; ring
    have hS1 : triSlope Q₃ 0 1 1 = C L0 * (X 0 - X 1) * (X 0 - X 3) := by
      rw [hslope_eq 0 1 1, eCoeff_zStarC_cubicP0_eq m 0 1 (triSlotSC 0 1 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015, c024, c025, c035, c045, map_add, map_sub, map_neg]; ring
    have hS2 : triSlope Q₃ 0 1 2 = C L0 * (X 0 - X 1) * (X 0 - X 2) := by
      rw [hslope_eq 0 1 2, eCoeff_zStarC_cubicP0_eq m 0 1 (triSlotSC 0 1 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [2, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015, c024, c025, c035, c045, map_add, map_sub, map_neg]; ring
    have hK : eCoeff ![1, 1, 1] (zStarC Q₃ 0 1 (predSlot5SC 1 0)) = C L0 := by
      rw [hQ_eq, eCoeff_zStarC_cubicP0_eq m 0 1 (predSlot5SC 1 0) 1 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [])]) (by decide)]
      simp [evalCubicTerms, L0]
    have h0 := quad4_ne_zero_and_deg_ge2 hL0 (v := 0) (p := 2) (r := 3) (by decide) (by decide)
    have h1 := quad4_ne_zero_and_deg_ge2 hL0 (v := 0) (p := 1) (r := 3) (by decide) (by decide)
    have h2 := quad4_ne_zero_and_deg_ge2 hL0 (v := 0) (p := 1) (r := 2) (by decide) (by decide)
    exact kill_G_of_c111 hMA_Q hMA (by decide : (0 : Fin 5) ≠ 1) (hvan 0 1 (by decide))
      (fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]) 0
      (by rw [hK]; exact C_ne_zero.mpr hL0) (by rw [hK]; exact degreeOf_C _ _)
      (by rw [hS0, hS1, hS2]; omega)
  push Not at hL0
  -- Case 2: `L3 ≠ 0` → `kill_G_of_c111` on `(4, 3)` (`v = 3`)!
  by_cases hL3 : L3 ≠ 0
  · left
    have hS0 : triSlope Q₃ 4 3 0 = C L3 * (X 3 - X 1) * (X 3 - X 2) := by
      rw [hslope_eq 4 3 0, eCoeff_zStarC_cubicP0_eq m 4 3 (triSlotSC 4 3 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c015, c025, c035, c045, c125, c145, c235, c345, map_add, map_sub, map_neg]; ring
    have hS1 : triSlope Q₃ 4 3 1 = C L3 * (X 3 - X 0) * (X 3 - X 2) := by
      rw [hslope_eq 4 3 1, eCoeff_zStarC_cubicP0_eq m 4 3 (triSlotSC 4 3 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c015, c025, c035, c045, c125, c145, c235, c345, map_add, map_sub, map_neg]; ring
    have hS2 : triSlope Q₃ 4 3 2 = C L3 * (X 3 - X 0) * (X 3 - X 1) := by
      rw [hslope_eq 4 3 2, eCoeff_zStarC_cubicP0_eq m 4 3 (triSlotSC 4 3 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c015, c025, c035, c045, c125, c145, c235, c345, map_add, map_sub, map_neg]; ring
    have hK : eCoeff ![1, 1, 1] (zStarC Q₃ 4 3 (predSlot5SC 3 4)) = C L3 := by
      rw [hQ_eq, eCoeff_zStarC_cubicP0_eq m 4 3 (predSlot5SC 3 4) 1 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [])]) (by decide)]
      simp [evalCubicTerms, L3]
    have h0 := quad4_ne_zero_and_deg_ge2 hL3 (v := 3) (p := 1) (r := 2) (by decide) (by decide)
    have h1 := quad4_ne_zero_and_deg_ge2 hL3 (v := 3) (p := 0) (r := 2) (by decide) (by decide)
    have h2 := quad4_ne_zero_and_deg_ge2 hL3 (v := 3) (p := 0) (r := 1) (by decide) (by decide)
    exact kill_G_of_c111 hMA_Q hMA (by decide : (4 : Fin 5) ≠ 3) (hvan 4 3 (by decide))
      (fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]) 3
      (by rw [hK]; exact C_ne_zero.mpr hL3) (by rw [hK]; exact degreeOf_C _ _)
      (by rw [hS0, hS1, hS2]; omega)
  push Not at hL3
  -- Case 3: `L0 = L3 = 0, L1 ≠ 0, L2 ≠ 0` → `kill_G_of_c111` on `(2, 1)` (`v = 1`)!
  by_cases hL1 : L1 ≠ 0
  · by_cases hL2 : L2 ≠ 0
    · left
      have hS0 : triSlope Q₃ 2 1 0 = C L1 * (X 1 - X 2) * (X 1 - X 3) := by
        rw [hslope_eq 2 1 0, eCoeff_zStarC_cubicP0_eq m 2 1 (triSlotSC 2 1 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 1])]) (by decide)]
        simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015, c024, c025, c035, c045]
        dsimp only [L0, L1, L2, L3, h] at hL0 hL3 ⊢; rw [hL0, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
      have hS1 : triSlope Q₃ 2 1 1 = C L2 * (X 1 - X 0) * (X 1 - X 3) := by
        rw [hslope_eq 2 1 1, eCoeff_zStarC_cubicP0_eq m 2 1 (triSlotSC 2 1 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0])]) (by decide)]
        simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c035, c123, c134, c234, c235, c345]
        dsimp only [L0, L1, L2, L3, h] at hL0 hL3 ⊢; rw [hL0, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
      have hS2 : triSlope Q₃ 2 1 2 = C L2 * (X 1 - X 0) * (X 1 - X 2) := by
        rw [hslope_eq 2 1 2, eCoeff_zStarC_cubicP0_eq m 2 1 (triSlotSC 2 1 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [2, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [1, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0])]) (by decide)]
        simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c035, c123, c134, c234, c235, c345]
        dsimp only [L0, L1, L2, L3, h] at hL0 hL3 ⊢; rw [hL0, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
      have hK : eCoeff ![1, 1, 1] (zStarC Q₃ 2 1 (predSlot5SC 1 2)) = C L1 := by
        rw [hQ_eq, eCoeff_zStarC_cubicP0_eq m 2 1 (predSlot5SC 1 2) 1 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [])]) (by decide)]
        simp [evalCubicTerms, L1]
      have h0 := quad4_ne_zero_and_deg_ge2 hL1 (v := 1) (p := 2) (r := 3) (by decide) (by decide)
      have h1 := quad4_ne_zero_and_deg_ge2 hL2 (v := 1) (p := 0) (r := 3) (by decide) (by decide)
      have h2 := quad4_ne_zero_and_deg_ge2 hL2 (v := 1) (p := 0) (r := 2) (by decide) (by decide)
      exact kill_G_of_c111 hMA_Q hMA (by decide : (2 : Fin 5) ≠ 1) (hvan 2 1 (by decide))
        (fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]) 1
        (by rw [hK]; exact C_ne_zero.mpr hL1) (by rw [hK]; exact degreeOf_C _ _)
        (by rw [hS0, hS1, hS2]; omega)
    push Not at hL2
    -- Case 4: `L0 = L3 = L2 = 0, L1 ≠ 0` → `kill_G_of_one_pair_deg2` on `(1, 0)` (`v = 0`)!
    left
    have hno111 : eCoeff ![1, 1, 1] (zStarC Q₃ 1 0 (predSlot5SC 0 1)) = 0 := by
      rw [hQ_eq, eCoeff_zStarC_cubicP0_eq m 1 0 (predSlot5SC 0 1) 1 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
      dsimp only [L0] at hL0; rw [hL0, C_0]
    have hS0 : triSlope Q₃ 1 0 0 = C L1 * (X 0 - X 2) * (X 0 - X 3) := by
      rw [hslope_eq 1 0 0, eCoeff_zStarC_cubicP0_eq m 1 0 (triSlotSC 1 0 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015, c024, c025, c035, c045]
      dsimp only [L0, L1, L2, L3, h] at hL0 hL2 hL3 ⊢; rw [hL0, hL2, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
    have hS1 : triSlope Q₃ 1 0 1 = C L1 * (X 0 - X 1) * (X 0 - X 3) := by
      rw [hslope_eq 1 0 1, eCoeff_zStarC_cubicP0_eq m 1 0 (triSlotSC 1 0 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015, c024, c025, c035, c045]
      dsimp only [L0, L1, L2, L3, h] at hL0 hL2 hL3 ⊢; rw [hL0, hL2, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
    have hS2 : triSlope Q₃ 1 0 2 = C L1 * (X 0 - X 1) * (X 0 - X 2) := by
      rw [hslope_eq 1 0 2, eCoeff_zStarC_cubicP0_eq m 1 0 (triSlotSC 1 0 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [0, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [0, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015, c024, c025, c035, c045]
      dsimp only [L0, L1, L2, L3, h] at hL0 hL2 hL3 ⊢; rw [hL0, hL2, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
    have h0 := quad4_ne_zero_and_deg_ge2 hL1 (v := 0) (p := 2) (r := 3) (by decide) (by decide)
    have h1 := quad4_ne_zero_and_deg_ge2 hL1 (v := 0) (p := 1) (r := 3) (by decide) (by decide)
    have h2 := quad4_ne_zero_and_deg_ge2 hL1 (v := 0) (p := 1) (r := 2) (by decide) (by decide)
    have hSall : ∀ r : Fin 3, triSlope Q₃ 1 0 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]
    by_cases hL1h : L1 + h ≠ 0
    · have hK01 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 1 1) (zStarC Q₃ 1 0 (predSlot5SC 0 1)) = C (L1 + h) * (X 1 - X 2) := by
        have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![1, 1, 0] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_cubicP0_eq m 1 0 (predSlot5SC 0 1) 1 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1])]) (by decide)]
        simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c013, c014, c015]
        dsimp only [L0, L1, L2, L3, h] at hL0 hL2 hL3 ⊢; rw [hL0, hL2, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (1 : Fin 5) ≠ 0) (hvan 1 0 (by decide)) hno111 hSall
        (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) 0
        (by rw [hK01]; exact mul_ne_zero (C_ne_zero.mpr hL1h) (X_sub_X_ne_zero (by decide)))
        (by rw [hK01]; exact hdeg_lin0 0 1 2 (by decide) (by decide) _)
        (by rw [hS0]; omega) (by rw [hS1]; omega)
    · push Not at hL1h
      have hh_ne : h ≠ 0 := fun hh0 ↦ hL1 (by linear_combination hL1h - hh0)
      have hK02 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₃ 1 0 (predSlot5SC 0 1)) = C (-h) * (X 1 - X 3) := by
        have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 1] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_cubicP0_eq m 1 0 (predSlot5SC 0 1) 1 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, [3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1])]) (by decide)]
        simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c024, c025]
        dsimp only [L0, L1, L2, L3, h] at hL0 hL2 hL3 ⊢; rw [hL0, hL2]; simp only [map_add, map_sub, map_neg, C_0]; ring
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (1 : Fin 5) ≠ 0) (hvan 1 0 (by decide)) hno111 hSall
        (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) 0
        (by rw [hK02]; exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hh_ne)) (X_sub_X_ne_zero (by decide)))
        (by rw [hK02]; exact hdeg_lin0 0 1 3 (by decide) (by decide) _)
        (by rw [hS0]; omega) (by rw [hS2]; omega)
  push Not at hL1
  -- Case 5: `L0 = L3 = L1 = 0, L2 ≠ 0` → `kill_G_of_one_pair_deg2` on `(3, 4)` (`v = 3`)!
  by_cases hL2 : L2 ≠ 0
  · left
    have hno111 : eCoeff ![1, 1, 1] (zStarC Q₃ 3 4 (predSlot5SC 4 3)) = 0 := by
      rw [hQ_eq, eCoeff_zStarC_cubicP0_eq m 3 4 (predSlot5SC 4 3) 1 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
      dsimp only [L3] at hL3; rw [hL3, C_0]
    have hS0 : triSlope Q₃ 3 4 0 = C L2 * (X 3 - X 1) * (X 3 - X 2) := by
      rw [hslope_eq 3 4 0, eCoeff_zStarC_cubicP0_eq m 3 4 (triSlotSC 3 4 0) 1 0 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 3])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c015, c025, c035, c045, c125, c145, c235, c345]
      dsimp only [L0, L1, L2, L3, h] at hL0 hL1 hL3 ⊢; rw [hL0, hL1, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
    have hS1 : triSlope Q₃ 3 4 1 = C L2 * (X 3 - X 0) * (X 3 - X 2) := by
      rw [hslope_eq 3 4 1, eCoeff_zStarC_cubicP0_eq m 3 4 (triSlotSC 3 4 1) 0 1 0 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 3])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c015, c025, c035, c045, c125, c145, c235, c345]
      dsimp only [L0, L1, L2, L3, h] at hL0 hL1 hL3 ⊢; rw [hL0, hL1, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
    have hS2 : triSlope Q₃ 3 4 2 = C L2 * (X 3 - X 0) * (X 3 - X 1) := by
      rw [hslope_eq 3 4 2, eCoeff_zStarC_cubicP0_eq m 3 4 (triSlotSC 3 4 2) 0 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 0]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [3, 3]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0, 3])]) (by decide)]
      simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c015, c025, c035, c045, c125, c145, c235, c345]
      dsimp only [L0, L1, L2, L3, h] at hL0 hL1 hL3 ⊢; rw [hL0, hL1, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
    have h0 := quad4_ne_zero_and_deg_ge2 hL2 (v := 3) (p := 1) (r := 2) (by decide) (by decide)
    have h1 := quad4_ne_zero_and_deg_ge2 hL2 (v := 3) (p := 0) (r := 2) (by decide) (by decide)
    have h2 := quad4_ne_zero_and_deg_ge2 hL2 (v := 3) (p := 0) (r := 1) (by decide) (by decide)
    have hSall : ∀ r : Fin 3, triSlope Q₃ 3 4 r ≠ 0 := fun r ↦ by fin_cases r <;> [exact hS0 ▸ h0.1; exact hS1 ▸ h1.1; exact hS2 ▸ h2.1]
    by_cases hhL2 : h - L2 ≠ 0
    · have hK02 : eCoeff (Pi.single (0 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₃ 3 4 (predSlot5SC 4 3)) = C (h - L2) * (X 0 - X 2) := by
        have hd : (Pi.single (0 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 1] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_cubicP0_eq m 3 4 (predSlot5SC 4 3) 1 0 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
        simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c025, c125, c235]
        dsimp only [L0, L1, L2, L3, h] at hL0 hL1 hL3 ⊢; rw [hL0, hL1, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hno111 hSall
        (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) 3
        (by rw [hK02]; exact mul_ne_zero (C_ne_zero.mpr hhL2) (X_sub_X_ne_zero (by decide)))
        (by rw [hK02]; exact hdeg_lin0 3 0 2 (by decide) (by decide) _)
        (by rw [hS0]; omega) (by rw [hS2]; omega)
    · push Not at hhL2
      have hh_ne : h ≠ 0 := fun hh0 ↦ hL2 (by linear_combination hh0 - hhL2)
      have hK12 : eCoeff (Pi.single (1 : Fin 3) 1 + Pi.single 2 1) (zStarC Q₃ 3 4 (predSlot5SC 4 3)) = C (-h) * (X 1 - X 2) := by
        have hd : (Pi.single (1 : Fin 3) 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![0, 1, 1] := by funext x; fin_cases x <;> rfl
        rw [hd, hQ_eq, eCoeff_zStarC_cubicP0_eq m 3 4 (predSlot5SC 4 3) 0 1 1 (L := [(_p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [2]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [1]), (_p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h, [0])]) (by decide)]
        simp only [evalCubicTerms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, c045, c145, c345]
        dsimp only [L0, L1, L2, L3, h] at hL0 hL1 hL3 ⊢; rw [hL0, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring
      exact kill_G_of_one_pair_deg2 hMA_Q hMA (by decide : (3 : Fin 5) ≠ 4) (hvan 3 4 (by decide)) hno111 hSall
        (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) 3
        (by rw [hK12]; exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hh_ne)) (X_sub_X_ne_zero (by decide)))
        (by rw [hK12]; exact hdeg_lin0 3 1 2 (by decide) (by decide) _)
        (by rw [hS1]; omega) (by rw [hS2]; omega)
  push Not at hL2
  -- Sole survivor: `L0 = L1 = L2 = L3 = 0` ⇒ `Q₃ = C h * hCubicPoly`!
  right; refine ⟨h, ?_⟩
  rw [hQ_eq]; unfold cubicP0 cubicTriples20 hCubicPoly
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    c013, c014, c015, c024, c025, c035, c045, c123, c124, c125, c134, c145, c234, c235, c345]
  dsimp only [L0, L1, L2, L3, h] at hL0 hL1 hL2 hL3 ⊢
  rw [hL0, hL1, hL2, hL3]; simp only [map_add, map_sub, map_neg, C_0]; ring

/-! ### Direct `H_cubic` Elimination (`kill_G_of_hCubic`, ZERO Jacobian!) -/

/-- Substitution `Edge5 → MvPolynomial Var7C K` sending `star(0) ↦ s₀..s₃`, `triEdgeSC k 0 r ↦ e_r`,
and `star(k) \ {0k} ↦ 0` (valid for `k ∈ {1, 2, 3, 4}`)! -/
def zeroStarKMap (k : Fin 5) (ed : Edge5) : MvPolynomial Var7C K :=
  if ed.val.1 = 0 then X (Sum.inl (predSlot5SC 0 ed.val.2))
  else if ed.val.1 = k ∨ ed.val.2 = k then 0
  else if ed = triEdgeSC k 0 0 then X (Sum.inr 0)
  else if ed = triEdgeSC k 0 1 then X (Sum.inr 1)
  else X (Sum.inr 2)

/-- Image of `lowerZEdge5 hCubicPoly j` under `zeroStarKMap k`. -/
def zZeroStarK (k j : Fin 5) : MvPolynomial Var7C K :=
  eval₂ C (zeroStarKMap k) (lowerZEdge5 hCubicPoly j)

/-- Pure finite list for `zZeroStarK k j` (`Option Var7C` per factor; `none` means `0`). -/
private def zeroStarKOpt (k : Fin 5) (ed : Edge5) : Option Var7C :=
  if ed.val.1 = 0 then some (Sum.inl (predSlot5SC 0 ed.val.2))
  else if ed.val.1 = k ∨ ed.val.2 = k then none
  else if ed = triEdgeSC k 0 0 then some (Sum.inr 0)
  else if ed = triEdgeSC k 0 1 then some (Sum.inr 1)
  else some (Sum.inr 2)

private lemma zeroStarKMap_eq_opt (k : Fin 5) (ed : Edge5) :
    zeroStarKMap (K := K) k ed = match zeroStarKOpt k ed with | none => 0 | some u => X u := by
  unfold zeroStarKMap zeroStarKOpt; split_ifs <;> rfl

/-- Exact 12-term signed representation of `hCubicPoly`. -/
private def hCubicTerms12 : List (Int × Pair4 × Pair4 × Pair4) :=
  [(1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (-1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h),
   (-1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (-1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h),
   (-1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h), (1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h),
   (-1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p02h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h), (-1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p13h), (1, _p_GlobalO1Branch2W2_World2N0StarCHigher_p03h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p12h, _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h)]

private def zZeroStarKList (k j : Fin 5) : List (Int × Var7C × Var7C × Var7C) :=
  hCubicTerms12.filterMap fun t ↦
    match zeroStarKOpt k (upEdge5 j (pair4Comp t.2.1)),
          zeroStarKOpt k (upEdge5 j (pair4Comp t.2.2.1)),
          zeroStarKOpt k (upEdge5 j (pair4Comp t.2.2.2)) with
    | some u1, some u2, some u3 => some (t.1, u1, u2, u3)
    | _, _, _ => none

private def evalZSKList (L : List (Int × Var7C × Var7C × Var7C)) : MvPolynomial Var7C K :=
  (L.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Var7C K)).sum

private lemma zZeroStarK_eq_list (k j : Fin 5) {L : List (Int × Var7C × Var7C × Var7C)}
    (hL : zZeroStarKList k j = L) :
    zZeroStarK (K := K) k j = evalZSKList L := by
  subst hL
  have hHC : hCubicPoly (K := K) =
      (hCubicTerms12.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Pair4 K)).sum := by
    unfold hCubicPoly hCubicTerms12
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
      one_smul, neg_smul, add_zero]; ring
  unfold zZeroStarK lowerZEdge5 zZeroStarKList evalZSKList
  rw [hHC, eval₂_rename]
  have hgen : ∀ ts : List (Int × Pair4 × Pair4 × Pair4),
      eval₂ C (fun p ↦ zeroStarKMap k (upEdge5 j (pair4Comp p)))
        ((ts.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Pair4 K)).sum) =
      ((ts.filterMap fun t ↦
        match zeroStarKOpt k (upEdge5 j (pair4Comp t.2.1)),
              zeroStarKOpt k (upEdge5 j (pair4Comp t.2.2.1)),
              zeroStarKOpt k (upEdge5 j (pair4Comp t.2.2.2)) with
        | some u1, some u2, some u3 => some (t.1, u1, u2, u3)
        | _, _, _ => none).map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Var7C K)).sum := by
    intro ts; induction ts with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, eval₂_add, ih]
      have hterm : eval₂ C (fun p ↦ zeroStarKMap k (upEdge5 j (pair4Comp p)))
          ((t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Pair4 K)) =
          (t.1 : K) • (zeroStarKMap k (upEdge5 j (pair4Comp t.2.1)) *
            zeroStarKMap k (upEdge5 j (pair4Comp t.2.2.1)) *
            zeroStarKMap k (upEdge5 j (pair4Comp t.2.2.2))) := by
        rw [smul_eq_C_mul, smul_eq_C_mul, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_X, eval₂_X, eval₂_X]
      rw [hterm, zeroStarKMap_eq_opt, zeroStarKMap_eq_opt, zeroStarKMap_eq_opt]
      cases zeroStarKOpt k (upEdge5 j (pair4Comp t.2.1)) <;>
        cases zeroStarKOpt k (upEdge5 j (pair4Comp t.2.2.1)) <;>
        cases zeroStarKOpt k (upEdge5 j (pair4Comp t.2.2.2)) <;>
        simp [List.map_cons, List.sum_cons]
  exact hgen hCubicTerms12

/-- Pure finite list computing `eCoeff ![d0, d1, d2] (zZeroStarK k j)`. -/
private def zZeroStarKECoeffList (k j : Fin 5) (d0 d1 d2 : ℕ) : List (Int × List (Fin 4)) :=
  (zZeroStarKList k j).filterMap fun t ↦
    (monomECoeffOpt [t.2.1, t.2.2.1, t.2.2.2] d0 d1 d2).map fun qs ↦ (t.1, qs)

private def evalZSKTerms (L : List (Int × List (Fin 4))) : MvPolynomial (Fin 4) K :=
  (L.map fun t ↦ (t.1 : K) • (t.2.map (X : Fin 4 → MvPolynomial (Fin 4) K)).prod).sum

private lemma eCoeff_zZeroStarK_eq (k j : Fin 5) (d0 d1 d2 : ℕ)
    {L : List (Int × List (Fin 4))} (hL : zZeroStarKECoeffList k j d0 d1 d2 = L) :
    eCoeff ![d0, d1, d2] (zZeroStarK (K := K) k j) = evalZSKTerms L := by
  subst hL
  rw [zZeroStarK_eq_list k j rfl]
  unfold zZeroStarKECoeffList evalZSKList evalZSKTerms
  have hgen : ∀ ts : List (Int × Var7C × Var7C × Var7C),
      eCoeff ![d0, d1, d2] ((ts.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Var7C K)).sum) =
      ((ts.filterMap fun t ↦ (monomECoeffOpt [t.2.1, t.2.2.1, t.2.2.2] d0 d1 d2).map fun qs ↦ (t.1, qs)).map
        fun t ↦ (t.1 : K) • (t.2.map (X : Fin 4 → MvPolynomial (Fin 4) K)).prod).sum := by
    intro ts; induction ts with
    | nil => simp [eCoeff_zero]
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, eCoeff_add, ih]
      rw [smul_eq_C_mul, eCoeff_C_mul, eCoeff_X_mul_X_mul_X, eCoeffProd3_eq_evalOptList]
      cases monomECoeffOpt [t.2.1, t.2.2.1, t.2.2.2] d0 d1 d2 with
      | none => simp [evalOptList]
      | some qs => simp [evalOptList, smul_eq_C_mul]
  exact hgen (zZeroStarKList k j)

/-- Helper: on `zeroStarKMap k` (`k ∈ {1, 2, 3, 4}`), `zZeroStarK k 0 = 0`! -/
private lemma zZeroStarK_zero_eq_zero {k : Fin 5} (hk : k ≠ 0) :
    zZeroStarK (K := K) k 0 = 0 := by
  have hL : zZeroStarKList k 0 = [] := by revert k hk; decide
  rw [zZeroStarK_eq_list k 0 hL]; rfl

/-- Helper: `eCoeff` support of `zZeroStarK k (triVertSC k 0 r)` is linear in `e_r` ONLY! -/
private lemma zZeroStarK_triVert_support {k : Fin 5} (hk : k ≠ 0) (r : Fin 3)
    (m : Var7C →₀ ℕ) (hm : m ∈ (zZeroStarK (K := K) k (triVertSC k 0 r)).support) :
    m (Sum.inr r) ≤ 1 ∧ ∀ r' : Fin 3, r' ≠ r → m (Sum.inr r') = 0 := by
  have hdec : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (r' : Fin 3),
      ∀ t ∈ zZeroStarKList k' (triVertSC k' 0 r'),
        (∀ r'' : Fin 3, r'' ≠ r' → t.2.1 ≠ Sum.inr r'' ∧ t.2.2.1 ≠ Sum.inr r'' ∧ t.2.2.2 ≠ Sum.inr r'') ∧
        ((if t.2.1 = Sum.inr r' then 1 else 0) + (if t.2.2.1 = Sum.inr r' then 1 else 0) +
          (if t.2.2.2 = Sum.inr r' then 1 else 0) ≤ 1) := by decide
  rw [zZeroStarK_eq_list k (triVertSC k 0 r) rfl] at hm
  unfold evalZSKList at hm
  have hlist : ∀ (ts : List (Int × Var7C × Var7C × Var7C)),
      (∀ t ∈ ts, (∀ r'' : Fin 3, r'' ≠ r → t.2.1 ≠ Sum.inr r'' ∧ t.2.2.1 ≠ Sum.inr r'' ∧ t.2.2.2 ≠ Sum.inr r'') ∧
        ((if t.2.1 = Sum.inr r then 1 else 0) + (if t.2.2.1 = Sum.inr r then 1 else 0) +
          (if t.2.2.2 = Sum.inr r then 1 else 0) ≤ 1)) →
      ∀ m' ∈ ((ts.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Var7C K)).sum).support,
        m' (Sum.inr r) ≤ 1 ∧ ∀ r' : Fin 3, r' ≠ r → m' (Sum.inr r') = 0 := by
    intro ts; induction ts with
    | nil => intro _ m' hm'; simp at hm'
    | cons t rest ih =>
      intro hall m' hm'
      simp only [List.map_cons, List.sum_cons] at hm'
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
      · have ht := hall t (List.mem_cons_self ..)
        rw [smul_eq_C_mul] at h1
        have hX3 : (C (t.1 : K) * (X t.2.1 * X t.2.2.1 * X t.2.2.2) : MvPolynomial Var7C K) =
            monomial (Finsupp.single t.2.1 1 + Finsupp.single t.2.2.1 1 + Finsupp.single t.2.2.2 1) (t.1 : K) := by
          rw [X, X, X, monomial_mul, monomial_mul, C_mul_monomial, mul_one, mul_one, mul_one]
        rw [hX3] at h1
        have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
        subst hmeq
        refine ⟨?_, fun r' hr' ↦ ?_⟩
        · have hle := ht.2
          simp only [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs at hle ⊢ <;> omega
        · obtain ⟨h1', h2', h3'⟩ := ht.1 r' hr'
          simp [Finsupp.add_apply, Finsupp.single_apply, h1', h2', h3']
      · exact ih (fun t' ht' ↦ hall t' (List.mem_cons_of_mem t ht')) m' h2
  exact hlist _ (hdec k hk r) m hm

/-- Helper: `zZeroStarK k k` has `m (inr r) ≤ 1` for each `r` AND `m (inr 0) + m (inr 1) + m (inr 2) ≤ 2`! -/
private lemma zZeroStarK_self_support {k : Fin 5} (hk : k ≠ 0)
    (m : Var7C →₀ ℕ) (hm : m ∈ (zZeroStarK (K := K) k k).support) :
    (∀ r : Fin 3, m (Sum.inr r) ≤ 1) ∧ m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) ≤ 2 := by
  have hdec : ∀ (k' : Fin 5), k' ≠ 0 →
      ∀ t ∈ zZeroStarKList k' k',
        (∀ r : Fin 3, (if t.2.1 = Sum.inr r then 1 else 0) + (if t.2.2.1 = Sum.inr r then 1 else 0) +
          (if t.2.2.2 = Sum.inr r then 1 else 0) ≤ 1) ∧
        ((if t.2.1.isRight then 1 else 0) + (if t.2.2.1.isRight then 1 else 0) +
          (if t.2.2.2.isRight then 1 else 0) ≤ 2) := by decide
  rw [zZeroStarK_eq_list k k rfl] at hm; unfold evalZSKList at hm
  have hlist : ∀ (ts : List (Int × Var7C × Var7C × Var7C)),
      (∀ t ∈ ts, (∀ r : Fin 3, (if t.2.1 = Sum.inr r then 1 else 0) + (if t.2.2.1 = Sum.inr r then 1 else 0) +
          (if t.2.2.2 = Sum.inr r then 1 else 0) ≤ 1) ∧
        ((if t.2.1.isRight then 1 else 0) + (if t.2.2.1.isRight then 1 else 0) +
          (if t.2.2.2.isRight then 1 else 0) ≤ 2)) →
      ∀ m' ∈ ((ts.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Var7C K)).sum).support,
        (∀ r : Fin 3, m' (Sum.inr r) ≤ 1) ∧ m' (Sum.inr 0) + m' (Sum.inr 1) + m' (Sum.inr 2) ≤ 2 := by
    intro ts; induction ts with
    | nil => intro _ m' hm'; simp at hm'
    | cons t rest ih =>
      intro hall m' hm'
      simp only [List.map_cons, List.sum_cons] at hm'
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
      · have ht := hall t (List.mem_cons_self ..)
        rw [smul_eq_C_mul] at h1
        have hX3 : (C (t.1 : K) * (X t.2.1 * X t.2.2.1 * X t.2.2.2) : MvPolynomial Var7C K) =
            monomial (Finsupp.single t.2.1 1 + Finsupp.single t.2.2.1 1 + Finsupp.single t.2.2.2 1) (t.1 : K) := by
          rw [X, X, X, monomial_mul, monomial_mul, C_mul_monomial, mul_one, mul_one, mul_one]
        rw [hX3] at h1
        have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
        subst hmeq
        refine ⟨fun r ↦ ?_, ?_⟩
        · have hle := ht.1 r; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs at hle ⊢ <;> omega
        · have hle := ht.2
          have his (u : Var7C) : (Finsupp.single u 1 : Var7C →₀ ℕ) (Sum.inr 0) +
              (Finsupp.single u 1 : Var7C →₀ ℕ) (Sum.inr 1) + (Finsupp.single u 1 : Var7C →₀ ℕ) (Sum.inr 2) =
              if u.isRight then 1 else 0 := by
            rcases u with q | r
            · simp
            · fin_cases r <;> simp
          simp only [Finsupp.add_apply]
          have h1' := his t.2.1; have h2' := his t.2.2.1; have h3' := his t.2.2.2
          omega
      · exact ih (fun t' ht' ↦ hall t' (List.mem_cons_of_mem t ht')) m' h2
  exact hlist _ (hdec k hk) m hm

/-- Multiaffine decomposition of `G : MvPolynomial (Fin 4 ⊕ Fin 4) K` into its 16 `gCoeff`s. -/
private lemma isMA_decomp_gCoeff {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G) :
    G = ∑ S : Fin 4 → Bool, rename Sum.inl (gCoeff G S) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), X (Sum.inr q) := by
  classical
  have hprod_mon (S : Fin 4 → Bool) :
      (∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), (X (Sum.inr q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)) =
        monomial (mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0)) 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
    simp only [mkFinsuppSum_inl, pow_zero, Finset.prod_const_one, one_mul, mkFinsuppSum_inr]
    rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun q _ ↦ by cases S q <;> simp
  have hmd_inr (ms' : Fin 4 →₀ ℕ) (q : Fin 4) :
      Finsupp.mapDomain (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 4) ms' (Sum.inr q) = 0 :=
    Finsupp.mapDomain_of_notMem_range ms' _ (by rintro ⟨_, h⟩; cases h)
  ext m; rw [coeff_sum]
  by_cases hm : m ∈ G.support
  · let S₀ : Fin 4 → Bool := fun q ↦ decide (m (Sum.inr q) = 1)
    have hS₀ (q : Fin 4) : (if S₀ q then 1 else 0) = m (Sum.inr q) := by
      have hle : m (Sum.inr q) ≤ 1 := (monomial_le_degreeOf (Sum.inr q) hm).trans (hMA (Sum.inr q))
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [S₀, h0]
      · simp [S₀, h1]
    have hterm (S : Fin 4 → Bool) :
        (rename Sum.inl (gCoeff G S) *
          ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), X (Sum.inr q)).coeff m =
          if S = S₀ then G.coeff m else 0 := by
      rw [hprod_mon S, coeff_mul_monomial']
      by_cases hS : S = S₀
      · subst hS
        have hle_m : mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S₀ q then 1 else 0) ≤ m := by
          intro u; rcases u with q | q <;> simp [hS₀]
        rw [ite_eq_left hle_m, ite_eq_left rfl, mul_one]
        let ms : Fin 4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
        have hsub_eq : m - mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S₀ q then 1 else 0) =
            Finsupp.mapDomain Sum.inl ms := by
          ext u; rcases u with q | q
          · simp [ms, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
          · simp [hS₀ q, hmd_inr]
        rw [hsub_eq, coeff_rename_mapDomain _ Sum.inl_injective, coeff_gCoeff]
        congr 1; ext u; rcases u with q | q
        · rfl
        · exact hS₀ q
      · rw [ite_eq_right hS]
        by_cases hle_m : mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) ≤ m
        · rw [ite_eq_left hle_m, mul_one]
          let b : Fin 4 ⊕ Fin 4 →₀ ℕ := mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0)
          have hex : ∃ q : Fin 4, (m - b) (Sum.inr q) ≠ 0 := by
            by_contra hall; push Not at hall; apply hS; funext q
            have hq0 := hall q; have hle_q := hle_m (Sum.inr q)
            simp only [b, Finsupp.tsub_apply, mkFinsuppSum_inr] at hq0 hle_q
            have heq_q : (if S q = true then 1 else 0) = m (Sum.inr q) := by omega
            rw [← hS₀ q] at heq_q; cases h1' : S q <;> cases h2' : S₀ q <;> simp_all
          obtain ⟨q, hq⟩ := hex
          rw [MvPolynomial.coeff_rename_eq_zero]
          intro s hs; exfalso; apply hq
          have hq' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr q)) hs
          rw [← hq', hmd_inr]
        · rw [ite_eq_right hle_m]
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S, Finset.sum_ite_eq']; simp
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm; refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [hprod_mon S, coeff_mul_monomial']
    split_ifs with hle_m
    · rw [mul_one]
      by_cases heq_r : ∀ q : Fin 4, m (Sum.inr q) = if S q then 1 else 0
      · let ms : Fin 4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
        have hsub_eq : m - mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) =
            Finsupp.mapDomain Sum.inl ms := by
          ext u; rcases u with q | q
          · simp [ms, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
          · simp [heq_r q, hmd_inr]
        rw [hsub_eq, coeff_rename_mapDomain _ Sum.inl_injective, coeff_gCoeff]
        have hmeq : mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0) = m := by
          ext u; rcases u with q | q
          · rfl
          · exact (heq_r q).symm
        rw [hmeq, MvPolynomial.notMem_support_iff.mp hm]
      · push Not at heq_r; obtain ⟨q, hq⟩ := heq_r
        rw [MvPolynomial.coeff_rename_eq_zero]
        intro s hs; exfalso; apply hq
        have hle_q := hle_m (Sum.inr q)
        have hsub_q := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr q)) hs
        rw [hmd_inr] at hsub_q
        simp only [Finsupp.tsub_apply, mkFinsuppSum_inr] at hle_q hsub_q; omega
    · rfl

private lemma eval₂_C_eval₂_C_h {α β γ : Type*} (f : α → MvPolynomial β K)
    (g : β → MvPolynomial γ K) (P : MvPolynomial α K) :
    eval₂ C g (eval₂ C f P) = eval₂ C (fun a ↦ eval₂ C g (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p a hp => simp [eval₂_mul, eval₂_X, hp]

private lemma eval₂_eq_sum_gCoeff {σ : Type*} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (f : Fin 4 ⊕ Fin 4 → MvPolynomial σ K) :
    eval₂ C f G = ∑ S : Fin 4 → Bool,
      eval₂ C (f ∘ Sum.inl) (gCoeff G S) *
        ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), f (Sum.inr q) := by
  conv_lhs => rw [isMA_decomp_gCoeff hMA]
  rw [eval₂_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eval₂_mul, eval₂_prod]; congr 1
  · rw [rename_eq_eval₂, eval₂_C_eval₂_C_h]; congr 1; funext q; simp
  · refine Finset.prod_congr rfl fun q _ ↦ by simp

private lemma eval₂_zeroStarK_upperDy {h : K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (k j : Fin 5) :
    eval₂ C (zeroStarKMap k) (upperDy (C h * hCubicPoly) G j) =
      ∑ S : Fin 4 → Bool,
        eval₂ C (fun q ↦ zeroStarKMap k (starEdge5 j q)) (gCoeff G S) *
          ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), C h * zZeroStarK k (j.succAbove q) := by
  unfold upperDy
  rw [eval₂_C_eval₂_C_h, eval₂_eq_sum_gCoeff hMA]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  · congr 1; funext q; simp
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp only [Sum.elim_inr, lowerZEdge5, map_mul, rename_C, eval₂_mul, eval₂_C, zZeroStarK]

private lemma zeroStarKMap_starEdge5_0 (k : Fin 5) (q : Fin 4) :
    zeroStarKMap (K := K) k (starEdge5 0 q) = X (Sum.inl q) := by
  have h1 : (starEdge5 0 q).val.1 = 0 := by revert q; decide
  have h2 : predSlot5SC 0 (starEdge5 0 q).val.2 = q := by revert q; decide
  unfold zeroStarKMap; rw [if_pos h1, h2]

private lemma zeroStarKMap_starEdge5_k_no_e {k : Fin 5} (hk : k ≠ 0) (q : Fin 4)
    (m : Var7C →₀ ℕ) (hm : m ∈ (zeroStarKMap (K := K) k (starEdge5 k q)).support) (r : Fin 3) :
    m (Sum.inr r) = 0 := by
  have hor_all : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (q' : Fin 4),
      (starEdge5 k' q').val.1 = 0 ∨ ((starEdge5 k' q').val.1 = k' ∨ (starEdge5 k' q').val.2 = k') := by decide
  have hor := hor_all k hk q
  unfold zeroStarKMap at hm
  by_cases h0 : (starEdge5 k q).val.1 = 0
  · rw [if_pos h0, MvPolynomial.support_X] at hm
    simp only [Finset.mem_singleton] at hm
    rw [hm]; simp
  · rw [if_neg h0, if_pos (hor.resolve_left h0)] at hm
    simp at hm

/-- Helper: `eCoeff d (eval₂ C (zeroStarKMap k) (upperDy (C h * hCubicPoly) G k)) = 0` whenever `∃ r, 2 ≤ d r`! -/
private lemma eCoeff_zeroStarK_upperDy_k_eq_zero {h : K} {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    {k : Fin 5} (hk : k ≠ 0) {d : Fin 3 → ℕ} {r₀ : Fin 3} (hr₀ : 2 ≤ d r₀) :
    eCoeff d (eval₂ C (zeroStarKMap k) (upperDy (C h * hCubicPoly) G k)) = 0 := by
  rw [eval₂_zeroStarK_upperDy hMA k k, eCoeff_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases h0S : S (predSlot5SC k 0) = true
  · have hmem : predSlot5SC k 0 ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0S⟩
    have hprod0 : (∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true),
        C h * zZeroStarK (K := K) k (k.succAbove q)) = 0 :=
      Finset.prod_eq_zero hmem (by rw [succAbove_predSlot5SC hk, zZeroStarK_zero_eq_zero hk, mul_zero])
    rw [hprod0, mul_zero, eCoeff_zero]
  · refine eCoeff_eq_zero_of_eDeg_lt fun m hm ↦ ⟨r₀, ?_⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    -- `m₁` has zero `e`-degree since `zeroStarKMap k (starEdge5 k q)` has no `e`-vars!
    have hm₁0 : ∀ r : Fin 3, m₁ (Sum.inr r) = 0 := by
      have hgen : ∀ (P : MvPolynomial (Fin 4) K) (m' : Var7C →₀ ℕ),
          m' ∈ (eval₂ C (fun q ↦ zeroStarKMap (K := K) k (starEdge5 k q)) P).support →
          ∀ r : Fin 3, m' (Sum.inr r) = 0 := by
        intro P; induction P using MvPolynomial.induction_on with
        | C c =>
          intro m' hm' r; rw [eval₂_C, ← monomial_zero'] at hm'
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm'); subst this; simp
        | add p q hp hq =>
          intro m' hm' r; rw [eval₂_add] at hm'
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
          · exact hp m' h1 r
          · exact hq m' h2 r
        | mul_X p q hp =>
          intro m' hm' r; rw [eval₂_mul, eval₂_X] at hm'
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
          simp [hp a ha r, zeroStarKMap_starEdge5_k_no_e hk q b hb r]
      exact hgen (gCoeff G S) m₁ hm₁
    -- For `m₂`: each `q ∈ filter S` has `k.succAbove q = triVertSC k 0 r(q)` with distinct `r(q) : Fin 3`!
    have hq_tri (q : Fin 4) (hqS : S q = true) : ∃ r : Fin 3, k.succAbove q = triVertSC k 0 r := by
      have hne0 : q ≠ predSlot5SC k 0 := fun hq ↦ h0S (hq ▸ hqS)
      have hdec : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (q' : Fin 4), q' ≠ predSlot5SC k' 0 →
          ∃ r : Fin 3, k'.succAbove q' = triVertSC k' 0 r := by decide
      exact hdec k hk q hne0
    have htri_inj : Function.Injective (triVertSC k 0) := fun r₁ r₂ h ↦
      Fin.succAbove_right_injective (Fin.succAbove_right_injective h)
    have hprod_le : ∀ (fs : Finset (Fin 4)), (∀ q ∈ fs, S q = true) →
        ∀ m' ∈ (∏ q ∈ fs, C h * zZeroStarK (K := K) k (k.succAbove q)).support,
        m' (Sum.inr r₀) ≤ if ∃ q ∈ fs, k.succAbove q = triVertSC k 0 r₀ then 1 else 0 := by
      classical
      intro fs; induction fs using Finset.induction_on with
      | empty =>
        intro _ m' hm'; simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, ↓reduceIte] at hm' ⊢
        rw [show (1 : MvPolynomial Var7C K) = monomial 0 1 from rfl] at hm'
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm'); subst this; simp
      | insert a t ha ih =>
        intro hfs m' hm'
        rw [Finset.prod_insert ha] at hm'
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
        have hu' : u ∈ (zZeroStarK (K := K) k (k.succAbove a)).support := by
          by_contra hnu; exact (MvPolynomial.mem_support_iff.mp hu)
            (by rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnu, mul_zero])
        obtain ⟨ra, hra⟩ := hq_tri a (hfs a (Finset.mem_insert_self a t))
        rw [hra] at hu'
        have hua := zZeroStarK_triVert_support hk ra u hu'
        have hvt := ih (fun q hq ↦ hfs q (Finset.mem_insert_of_mem hq)) v hv
        simp only [Finsupp.add_apply]
        by_cases hrar0 : ra = r₀
        · subst hrar0
          have hno_t : ¬ ∃ q ∈ t, k.succAbove q = triVertSC k 0 ra := by
            rintro ⟨q, hqt, hqeq⟩
            exact ha (Fin.succAbove_right_injective (hra.trans hqeq.symm) ▸ hqt)
          rw [if_neg hno_t] at hvt
          rw [if_pos ⟨a, Finset.mem_insert_self a t, hra⟩]; omega
        · have hu0 : u (Sum.inr r₀) = 0 := hua.2 r₀ (Ne.symm hrar0)
          rw [hu0, zero_add]
          by_cases ht_ex : ∃ q ∈ t, k.succAbove q = triVertSC k 0 r₀
          · obtain ⟨q, hqt, hqeq⟩ := ht_ex
            rw [if_pos ⟨q, hqt, hqeq⟩] at hvt
            rw [if_pos ⟨q, Finset.mem_insert_of_mem hqt, hqeq⟩]; exact hvt
          · rw [if_neg ht_ex] at hvt
            have hno : ¬ ∃ q ∈ insert a t, k.succAbove q = triVertSC k 0 r₀ := by
              rintro ⟨q, hq, hqeq⟩
              rcases Finset.mem_insert.mp hq with rfl | hqt
              · exact hrar0 (htri_inj (hra.symm.trans hqeq))
              · exact ht_ex ⟨q, hqt, hqeq⟩
            rw [if_neg hno]; exact hvt
    have hm₂_le := hprod_le (Finset.univ.filter (fun q : Fin 4 ↦ S q = true))
      (fun q hq ↦ (Finset.mem_filter.mp hq).2) m₂ hm₂
    simp only [Finsupp.add_apply, hm₁0 r₀, zero_add]
    split_ifs at hm₂_le <;> omega

/-- Pure finite nonvanishing test for `evalZSKTerms L`: if `L` evaluates to `±1` at a Boolean point `f`, then `evalZSKTerms L ≠ 0`. -/
private lemma evalZSKTerms_ne_zero_of_bool (L : List (Int × List (Fin 4))) (f : Fin 4 → Bool)
    (he : (L.map fun t ↦ if t.2.all f then t.1 else 0).sum = 1 ∨
          (L.map fun t ↦ if t.2.all f then t.1 else 0).sum = -1) :
    evalZSKTerms (K := K) L ≠ 0 := by
  intro h0
  let ev : Fin 4 → K := fun q ↦ if f q then 1 else 0
  have hev_all : ∀ L' : List (Int × List (Fin 4)),
      MvPolynomial.eval ev (evalZSKTerms (K := K) L') =
      (((L'.map fun t ↦ if t.2.all f then t.1 else 0).sum : Int) : K) := by
    intro L'; unfold evalZSKTerms
    induction L' with
    | nil => simp
    | cons t rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, ih, Int.cast_add]
      congr 1
      simp only [smul_eq_C_mul, map_mul, eval_C]
      have hprod : MvPolynomial.eval ev (t.2.map (X : Fin 4 → MvPolynomial (Fin 4) K)).prod =
          if t.2.all f then 1 else 0 := by
        induction t.2 with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.map_cons, List.prod_cons, map_mul, eval_X, List.all_cons, ihq]
          dsimp only [ev]
          rcases Bool.eq_false_or_eq_true (f q) with hf | hf <;>
            rcases Bool.eq_false_or_eq_true (qs.all f) with hq | hq <;> simp [hf, hq]
      rw [hprod]
      rcases Bool.eq_false_or_eq_true (t.2.all f) with h | h <;> simp [h]
  have hev := hev_all L
  rw [h0, map_zero] at hev
  rcases he with h1 | hm1
  · rw [h1, Int.cast_one] at hev; exact one_ne_zero hev.symm
  · rw [hm1, Int.cast_neg, Int.cast_one] at hev; exact neg_ne_zero.mpr one_ne_zero hev.symm

/-- For EVERY `k ≠ 0` and `a < b : Fin 3`, `eCoeff (e_a + e_b) (zZeroStarK k k) ≠ 0`! -/
private lemma zZeroStarK_self_eCoeff_ne_zero {k : Fin 5} (hk : k ≠ 0) {a b : Fin 3} (hab : a < b) :
    eCoeff (Pi.single a 1 + Pi.single b 1) (zZeroStarK (K := K) k k) ≠ 0 := by
  have hex : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (a' b' : Fin 3), a' < b' →
      ∃ f : Fin 4 → Bool,
        let d0 := (if a' = 0 ∨ b' = 0 then 1 else 0)
        let d1 := (if a' = 1 ∨ b' = 1 then 1 else 0)
        let d2 := (if a' = 2 ∨ b' = 2 then 1 else 0)
        let s := ((zZeroStarKECoeffList k' k' d0 d1 d2).map fun t ↦ if t.2.all f then t.1 else 0).sum
        s = 1 ∨ s = -1 := by decide
  obtain ⟨f, hf⟩ := hex k hk a b hab
  have hd : (Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) =
      ![if a = 0 ∨ b = 0 then 1 else 0, if a = 1 ∨ b = 1 then 1 else 0, if a = 2 ∨ b = 2 then 1 else 0] := by
    funext r; fin_cases a <;> fin_cases b <;> fin_cases r <;> first | exact absurd hab (by decide) | rfl
  rw [hd, eCoeff_zZeroStarK_eq k k _ _ _ rfl]
  exact evalZSKTerms_ne_zero_of_bool _ f hf

/-- For EVERY `k ≠ 0` and `r : Fin 3`, `eCoeff (e_r) (zZeroStarK k (triVertSC k 0 r)) ≠ 0`! -/
private lemma zZeroStarK_triVert_eCoeff_ne_zero {k : Fin 5} (hk : k ≠ 0) (r : Fin 3) :
    eCoeff (Pi.single r 1) (zZeroStarK (K := K) k (triVertSC k 0 r)) ≠ 0 := by
  have hex : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (r' : Fin 3),
      ∃ f : Fin 4 → Bool,
        let d0 := if r' = 0 then 1 else 0
        let d1 := if r' = 1 then 1 else 0
        let d2 := if r' = 2 then 1 else 0
        let s := ((zZeroStarKECoeffList k' (triVertSC k' 0 r') d0 d1 d2).map fun t ↦ if t.2.all f then t.1 else 0).sum
        s = 1 ∨ s = -1 := by decide
  obtain ⟨f, hf⟩ := hex k hk r
  have hd : (Pi.single r 1 : Fin 3 → ℕ) = ![if r = 0 then 1 else 0, if r = 1 then 1 else 0, if r = 2 then 1 else 0] := by
    funext x; fin_cases r <;> fin_cases x <;> rfl
  rw [hd, eCoeff_zZeroStarK_eq k (triVertSC k 0 r) _ _ _ rfl]
  exact evalZSKTerms_ne_zero_of_bool _ f hf

/-- General top-`e`-degree product lemma: if `A` has total `e`-degree `≤ ∑ dA` and `B` has componentwise
`e`-degree `≤ dB`, then `eCoeff (dA + dB) (A * B) = eCoeff dA A * eCoeff dB B`! -/
private lemma eCoeff_mul_of_sum_le {A B : MvPolynomial Var7C K} {dA dB : Fin 3 → ℕ}
    (hA : ∀ m ∈ A.support, ∑ r : Fin 3, m (Sum.inr r) ≤ ∑ r : Fin 3, dA r)
    (hB : ∀ m ∈ B.support, ∀ r : Fin 3, m (Sum.inr r) ≤ dB r) :
    eCoeff (dA + dB) (A * B) = eCoeff dA A * eCoeff dB B := by
  classical
  ext ms; rw [coeff_eCoeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  let P : (Var7C →₀ ℕ) × (Var7C →₀ ℕ) → Prop :=
    fun xy ↦ (∀ r : Fin 3, xy.1 (Sum.inr r) = dA r) ∧ (∀ r : Fin 3, xy.2 (Sum.inr r) = dB r)
  rw [← Finset.sum_filter_of_ne (p := P)]
  · refine Finset.sum_bij'
      (fun xy _ ↦ (xy.1.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective),
                    xy.2.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)))
      (fun ab _ ↦ (mkFinsuppSum (fun q ↦ ab.1 q) dA, mkFinsuppSum (fun q ↦ ab.2 q) dB))
      ?_ ?_ ?_ ?_ ?_
    · intro xy hxy
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hxy).1
      rw [Finset.mem_antidiagonal]; ext q
      have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inl q)) hsum
      simpa using this
    · intro ab hab
      have hsum := Finset.mem_antidiagonal.mp hab
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
      ext u; rcases u with q | r
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f q) hsum; simpa using this
      · simp
    · intro xy hxy
      obtain ⟨hA_eq, hB_eq⟩ := (Finset.mem_filter.mp hxy).2
      ext u <;> rcases u with q | r
      · rfl
      · exact (hA_eq r).symm
      · rfl
      · exact (hB_eq r).symm
    · intro ab _; ext <;> rfl
    · intro xy hxy
      obtain ⟨hA_eq, hB_eq⟩ := (Finset.mem_filter.mp hxy).2
      rw [coeff_eCoeff, coeff_eCoeff]
      congr 1
      · congr 1; ext u; rcases u with q | r
        · rfl
        · exact hA_eq r
      · congr 1; ext u; rcases u with q | r
        · rfl
        · exact hB_eq r
  · intro xy hxy hnz
    have hsum := Finset.mem_antidiagonal.mp hxy
    have h1 : xy.1 ∈ A.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have h2 : xy.2 ∈ B.support := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
    have hA_le := hA xy.1 h1
    have hB_le := hB xy.2 h2
    have hsum_r (r : Fin 3) : xy.1 (Sum.inr r) + xy.2 (Sum.inr r) = dA r + dB r := by
      have := congrArg (fun f : Var7C →₀ ℕ ↦ f (Sum.inr r)) hsum
      simpa using this
    have hsum_tot : ∑ r : Fin 3, xy.1 (Sum.inr r) + ∑ r : Fin 3, xy.2 (Sum.inr r) =
        ∑ r : Fin 3, dA r + ∑ r : Fin 3, dB r := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ hsum_r r
    have hB_sum_le : ∑ r : Fin 3, xy.2 (Sum.inr r) ≤ ∑ r : Fin 3, dB r :=
      Finset.sum_le_sum fun r _ ↦ hB_le r
    have hB_sum_eq : ∑ r : Fin 3, xy.2 (Sum.inr r) = ∑ r : Fin 3, dB r := by omega
    have hB_eq : ∀ r : Fin 3, xy.2 (Sum.inr r) = dB r := fun r ↦ by
      by_contra hne
      have hlt : xy.2 (Sum.inr r) < dB r := lt_of_le_of_ne (hB_le r) hne
      have hstr : ∑ r' : Fin 3, xy.2 (Sum.inr r') < ∑ r' : Fin 3, dB r' :=
        Finset.sum_lt_sum (fun r' _ ↦ hB_le r') ⟨r, Finset.mem_univ r, hlt⟩
      omega
    exact ⟨fun r ↦ by have := hsum_r r; have := hB_eq r; omega, hB_eq⟩

/-- Exact top-`e`-degree product extraction for `zZeroStarK k k * ∏ r ∈ T, zZeroStarK k (triVertSC k 0 r)`! -/
private lemma eCoeff_zZeroStarK_prod {k : Fin 5} (hk : k ≠ 0) (T : Finset (Fin 3))
    {a b : Fin 3} (hab : a < b) :
    eCoeff ((∑ r ∈ T, Pi.single r 1) + Pi.single a 1 + Pi.single b 1)
      (zZeroStarK (K := K) k k * ∏ r ∈ T, zZeroStarK (K := K) k (triVertSC k 0 r)) =
      eCoeff (Pi.single a 1 + Pi.single b 1) (zZeroStarK (K := K) k k) *
        ∏ r ∈ T, eCoeff (Pi.single r 1) (zZeroStarK (K := K) k (triVertSC k 0 r)) := by
  classical
  have htri_sup : ∀ (U : Finset (Fin 3)) (m : Var7C →₀ ℕ),
      m ∈ (∏ r ∈ U, zZeroStarK (K := K) k (triVertSC k 0 r)).support →
      ∀ r : Fin 3, m (Sum.inr r) ≤ (∑ r' ∈ U, Pi.single r' (1 : ℕ) : Fin 3 → ℕ) r := by
    intro U; induction U using Finset.induction_on with
    | empty =>
      intro m hm r; simp only [Finset.prod_empty, Finset.sum_empty, Pi.zero_apply] at hm ⊢
      rw [show (1 : MvPolynomial Var7C K) = monomial 0 1 from rfl] at hm
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst this; simp
    | insert r₀ U hr₀ ih =>
      intro m hm r; rw [Finset.prod_insert hr₀] at hm
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hu' := zZeroStarK_triVert_support hk r₀ u hu
      have hv' := ih v hv r
      rw [Finset.sum_insert hr₀, Pi.add_apply, Finsupp.add_apply]
      by_cases hr : r = r₀
      · subst hr; simp only [Pi.single_eq_same]; omega
      · rw [hu'.2 r hr, zero_add, Pi.single_eq_of_ne hr, zero_add]; exact hv'
  have htri_eCoeff : ∀ (U : Finset (Fin 3)),
      eCoeff (∑ r ∈ U, Pi.single r 1) (∏ r ∈ U, zZeroStarK (K := K) k (triVertSC k 0 r)) =
        ∏ r ∈ U, eCoeff (Pi.single r 1) (zZeroStarK (K := K) k (triVertSC k 0 r)) := by
    intro U; induction U using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      have h1 := eCoeff_rename_inl (K := K) (0 : Fin 3 → ℕ) (1 : MvPolynomial (Fin 4) K)
      simpa using h1
    | insert r₀ U hr₀ ih =>
      rw [Finset.sum_insert hr₀, Finset.prod_insert hr₀, Finset.prod_insert hr₀, ← ih]
      refine eCoeff_mul_of_sum_le (fun m hm ↦ ?_) (htri_sup U)
      have hm' := zZeroStarK_triVert_support hk r₀ m hm
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases r₀
      · have h1 := hm'.2 1 (by decide); have h2 := hm'.2 2 (by decide); simp [h1, h2]; exact hm'.1
      · have h0 := hm'.2 0 (by decide); have h2 := hm'.2 2 (by decide); simp [h0, h2]; exact hm'.1
      · have h0 := hm'.2 0 (by decide); have h1 := hm'.2 1 (by decide); simp [h0, h1]; exact hm'.1
  have hadd_eq : ((∑ r ∈ T, Pi.single r 1) + Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) =
      (Pi.single a 1 + Pi.single b 1) + ∑ r ∈ T, Pi.single r 1 := by
    funext r; simp only [Pi.add_apply]; omega
  rw [hadd_eq, ← htri_eCoeff T]
  refine eCoeff_mul_of_sum_le (fun m hm ↦ ?_) (htri_sup T)
  have hm2 := (zZeroStarK_self_support hk m hm).2
  have hsum_ab : ∑ r : Fin 3, (Pi.single a (1 : ℕ) + Pi.single b 1 : Fin 3 → ℕ) r = 2 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  rw [Fin.sum_univ_three, hsum_ab]; exact hm2

/-- Master `H_cubic` Elimination Theorem (`kill_G_of_hCubic`, ZERO Jacobian!):
If `h ≠ 0`, `IsMA G`, `∀ i, upperDy (C h * hCubicPoly) G i = upperDy (C h * hCubicPoly) G 0`, and
`∀ k i, k ≠ i → eval₂ C (starCMap (C h * hCubicPoly) k i) G = 0`, then `G = 0`! -/
theorem kill_G_of_hCubic {h : K} (hh : h ≠ 0) {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA : IsMA G)
    (hinv : ∀ i : Fin 5, upperDy (C h * hCubicPoly) G i = upperDy (C h * hCubicPoly) G 0)
    (hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap (C h * hCubicPoly) k i) G = 0) :
    G = 0 := by
  -- Step 1: On `zeroStarKMap k` (`k ∈ {1, 2, 3, 4}`), extract `gE = 0`, all `gD = 0`, all `gC = 0`!
  have hzero_k (k : Fin 5) (hk : k ≠ 0) (d : Fin 3 → ℕ) (r₀ : Fin 3) (hr₀ : 2 ≤ d r₀) :
      eCoeff d (eval₂ C (zeroStarKMap k) (upperDy (C h * hCubicPoly) G 0)) = 0 := by
    rw [← hinv k]; exact eCoeff_zeroStarK_upperDy_k_eq_zero hMA hk hr₀
  have hU0_mask (k : Fin 5) (hk : k ≠ 0) :
      eval₂ C (zeroStarKMap k) (upperDy (C h * hCubicPoly) G 0) =
        ∑ b : Bool, ∑ T : Finset (Fin 3),
          rename Sum.inl (gCoeff G (maskK k 0 b T)) *
            (if b then C h * zZeroStarK k k else 1) *
            ∏ r ∈ T, C h * zZeroStarK k (triVertSC k 0 r) := by
    rw [eval₂_zeroStarK_upperDy hMA k 0]
    have hsum : ∑ S : Fin 4 → Bool,
        eval₂ C (fun q ↦ zeroStarKMap (K := K) k (starEdge5 0 q)) (gCoeff G S) *
          ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), C h * zZeroStarK k ((0 : Fin 5).succAbove q) =
        ∑ p : Bool × Finset (Fin 3),
          eval₂ C (fun q ↦ zeroStarKMap (K := K) k (starEdge5 0 q)) (gCoeff G (maskK k 0 p.1 p.2)) *
            ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ maskK k 0 p.1 p.2 q = true),
              C h * zZeroStarK k ((0 : Fin 5).succAbove q) := by
      symm
      refine Finset.sum_bij (fun (p : Bool × Finset (Fin 3)) _ ↦ maskK k 0 p.1 p.2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨b₁, T₁⟩ _ ⟨b₂, T₂⟩ _ h ↦ by rcases maskK_injective hk h with ⟨rfl, rfl⟩; rfl)
        (fun S _ ↦ by obtain ⟨b, T, rfl⟩ := maskK_surjective hk S; exact ⟨(b, T), Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
    have hl : eval₂ C (fun q ↦ zeroStarKMap k (starEdge5 0 q)) (gCoeff G (maskK k 0 b T)) =
        rename Sum.inl (gCoeff G (maskK k 0 b T)) := by
      rw [rename_eq_eval₂]
      exact congrArg (fun f ↦ eval₂ C f _) (funext fun q ↦ zeroStarKMap_starEdge5_0 k q)
    rw [hl, mul_assoc]; congr 1
    -- Split `∏ q ∈ filter (maskK k 0 b T)` into `predSlot5SC 0 k` (if `b`) and `triSlotSC k 0 r` (`r ∈ T`)!
    have hfilt : Finset.univ.filter (fun q : Fin 4 ↦ maskK k 0 b T q = true) =
        (if b then {predSlot5SC 0 k} else ∅) ∪ T.image (triSlotSC k 0) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      unfold maskK
      by_cases hq : q = predSlot5SC 0 k
      · subst hq; simp only [ite_true]
        constructor
        · intro hb; left; simp [hb]
        · rintro (hl' | ⟨r, _, hr⟩)
          · cases b <;> simp_all
          · exact False.elim ((by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ r' : Fin 3, triSlotSC k' 0 r' ≠ predSlot5SC 0 k') k hk r hr)
      · simp only [hq, ite_false]
        have hdec_iff : (∃ r : Fin 3, triSlotSC k 0 r = q) :=
          (by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (q' : Fin 4), q' ≠ predSlot5SC 0 k' →
              ∃ r : Fin 3, triSlotSC k' 0 r = q') k hk q hq
        have hinj : Function.Injective (triSlotSC k 0) := Fin.succAbove_right_injective
        constructor
        · intro hT; right
          obtain ⟨r, rfl⟩ := hdec_iff
          refine ⟨r, ?_, rfl⟩
          have hT' : (if r = 0 then 0 ∈ T else if r = 1 then 1 ∈ T else 2 ∈ T) := by simpa [hinj.eq_iff] using hT
          fin_cases r <;> simpa using hT'
        · rintro (hl' | ⟨r, hrT, rfl⟩)
          · exfalso; cases b <;> simp_all
          · suffices (if r = 0 then 0 ∈ T else if r = 1 then 1 ∈ T else 2 ∈ T) by simpa [hinj.eq_iff]
            fin_cases r <;> simpa using hrT
    have hdisj : Disjoint (if b then ({predSlot5SC 0 k} : Finset (Fin 4)) else ∅) (T.image (triSlotSC k 0)) := by
      cases b
      · simp
      · simp only [↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨r, _, hr⟩
        exact (by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ r' : Fin 3, triSlotSC k' 0 r' ≠ predSlot5SC 0 k') k hk r hr
    rw [hfilt, Finset.prod_union hdisj,
      Finset.prod_image (f := fun q ↦ C h * zZeroStarK (K := K) k ((0 : Fin 5).succAbove q))
        (g := triSlotSC k 0) (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)]
    cases b
    · simp [triVertSC, triSlotSC]
    · simp only [↓reduceIte, Finset.prod_singleton, succAbove_predSlot5SC hk.symm]
      simp [triVertSC, triSlotSC]
  -- Helper: on `zeroStarKMap k`, `eCoeff d` of `b = false` terms is `0` whenever `∃ r, 2 ≤ d r`!
  have hb_false_zero (k : Fin 5) (hk : k ≠ 0) (T : Finset (Fin 3)) (d : Fin 3 → ℕ) (r₀ : Fin 3) (hr₀ : 2 ≤ d r₀) :
      eCoeff d (rename Sum.inl (gCoeff G (maskK k 0 false T)) * 1 *
        ∏ r ∈ T, C h * zZeroStarK (K := K) k (triVertSC k 0 r)) = 0 := by
    rw [mul_one, eCoeff_rename_inl_mul]
    suffices h0 : eCoeff d (∏ r ∈ T, C h * zZeroStarK (K := K) k (triVertSC k 0 r)) = 0 by rw [h0, mul_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, eCoeff_C_mul]
    suffices h0 : eCoeff d (∏ r ∈ T, zZeroStarK (K := K) k (triVertSC k 0 r)) = 0 by rw [h0, mul_zero]
    refine eCoeff_eq_zero_of_eDeg_lt fun m hm ↦ ⟨r₀, ?_⟩
    have hsup : ∀ (U : Finset (Fin 3)) (m' : Var7C →₀ ℕ),
        m' ∈ (∏ r ∈ U, zZeroStarK (K := K) k (triVertSC k 0 r)).support →
        ∀ r : Fin 3, m' (Sum.inr r) ≤ if r ∈ U then 1 else 0 := by
      classical
      intro U; induction U using Finset.induction_on with
      | empty =>
        intro m' hm' r; simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte] at hm' ⊢
        rw [show (1 : MvPolynomial Var7C K) = monomial 0 1 from rfl] at hm'
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm'); subst this; simp
      | insert r₁ U hr₁ ih =>
        intro m' hm' r; rw [Finset.prod_insert hr₁] at hm'
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
        have hu' := zZeroStarK_triVert_support hk r₁ u hu
        have hv' := ih v hv r
        simp only [Finsupp.add_apply]
        by_cases hr : r = r₁
        · subst hr; rw [if_neg hr₁] at hv'; rw [if_pos (Finset.mem_insert_self r U)]; omega
        · rw [hu'.2 r hr, zero_add]; simp only [Finset.mem_insert, hr, false_or]; exact hv'
    have hle := hsup T m hm r₀; split_ifs at hle <;> omega
  -- Helper: on `zeroStarKMap k`, `eCoeff d` of `b = true, T` is `0` unless `(∀ r, d r = 2 → r ∈ T) ∧ (∑ r, d r ≤ T.card + 2)`!
  have hb_true_zero (k : Fin 5) (hk : k ≠ 0) (T : Finset (Fin 3)) (d : Fin 3 → ℕ)
      (hskip : (∃ r : Fin 3, 2 ≤ d r ∧ r ∉ T) ∨ T.card + 2 < ∑ r : Fin 3, d r) :
      eCoeff d (rename Sum.inl (gCoeff G (maskK k 0 true T)) * (C h * zZeroStarK (K := K) k k) *
        ∏ r ∈ T, C h * zZeroStarK (K := K) k (triVertSC k 0 r)) = 0 := by
    rw [mul_assoc, eCoeff_rename_inl_mul]
    suffices h0 : eCoeff d ((C h * zZeroStarK (K := K) k k) *
        ∏ r ∈ T, C h * zZeroStarK (K := K) k (triVertSC k 0 r)) = 0 by rw [h0, mul_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
    have hpull : (C h * zZeroStarK (K := K) k k) * (C (h ^ T.card) * ∏ r ∈ T, zZeroStarK (K := K) k (triVertSC k 0 r)) =
        C (h * h ^ T.card) * (zZeroStarK (K := K) k k * ∏ r ∈ T, zZeroStarK (K := K) k (triVertSC k 0 r)) := by
      rw [map_mul]; ring
    rw [hpull, eCoeff_C_mul]
    suffices h0 : eCoeff d (zZeroStarK (K := K) k k * ∏ r ∈ T, zZeroStarK (K := K) k (triVertSC k 0 r)) = 0 by
      rw [h0, mul_zero]
    have hsup : ∀ (U : Finset (Fin 3)) (m' : Var7C →₀ ℕ),
        m' ∈ (∏ r ∈ U, zZeroStarK (K := K) k (triVertSC k 0 r)).support →
        ∀ r : Fin 3, m' (Sum.inr r) ≤ if r ∈ U then 1 else 0 := by
      classical
      intro U; induction U using Finset.induction_on with
      | empty =>
        intro m' hm' r; simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte] at hm' ⊢
        rw [show (1 : MvPolynomial Var7C K) = monomial 0 1 from rfl] at hm'
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm'); subst this; simp
      | insert r₁ U hr₁ ih =>
        intro m' hm' r; rw [Finset.prod_insert hr₁] at hm'
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
        have hu' := zZeroStarK_triVert_support hk r₁ u hu
        have hv' := ih v hv r
        simp only [Finsupp.add_apply]
        by_cases hr : r = r₁
        · subst hr; rw [if_neg hr₁] at hv'; rw [if_pos (Finset.mem_insert_self r U)]; omega
        · rw [hu'.2 r hr, zero_add]; simp only [Finset.mem_insert, hr, false_or]; exact hv'
    rcases hskip with ⟨r₀, hdr₀, hr₀T⟩ | hcard
    · refine eCoeff_eq_zero_of_eDeg_lt fun m hm ↦ ⟨r₀, ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hu' := (zZeroStarK_self_support hk u hu).1 r₀
      have hv' := hsup T v hv r₀
      rw [if_neg hr₀T] at hv'; simp only [Finsupp.add_apply]; omega
    · refine eCoeff_eq_zero_of_total_eDeg_lt fun m hm ↦ ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hu2 := (zZeroStarK_self_support hk u hu).2
      have hsu : ∑ r : Fin 3, u (Sum.inr r) ≤ 2 := by
        rw [Fin.sum_univ_three]; exact hu2
      have hsv : ∑ r : Fin 3, v (Sum.inr r) ≤ T.card := by
        calc ∑ r : Fin 3, v (Sum.inr r)
            ≤ ∑ r : Fin 3, (if r ∈ T then 1 else 0) := Finset.sum_le_sum fun r _ ↦ hsup T v hv r
          _ = T.card := by simp
      have hadd : ∑ r : Fin 3, (u + v) (Sum.inr r) = ∑ r : Fin 3, u (Sum.inr r) + ∑ r : Fin 3, v (Sum.inr r) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ rfl
      omega
  -- Helper: extract a SINGLE `(true, T)` term once all `T'` with `T ⊂ T'` are zero!
  have hkill_T (k : Fin 5) (hk : k ≠ 0) (T : Finset (Fin 3)) (a b : Fin 3) (hab : a < b)
      (hsup_zero : ∀ T' : Finset (Fin 3), T' ≠ T →
        (∃ r : Fin 3, 2 ≤ ((∑ r' ∈ T, Pi.single r' 1) + Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) r ∧ r ∉ T') ∨
        T'.card + 2 < ∑ r : Fin 3, ((∑ r' ∈ T, Pi.single r' 1) + Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) r ∨
        gCoeff G (maskK k 0 true T') = 0)
      (h2 : ∃ r₀ : Fin 3, 2 ≤ ((∑ r' ∈ T, Pi.single r' 1) + Pi.single a 1 + Pi.single b 1 : Fin 3 → ℕ) r₀) :
      gCoeff G (maskK k 0 true T) = 0 := by
    let d : Fin 3 → ℕ := (∑ r' ∈ T, Pi.single r' 1) + Pi.single a 1 + Pi.single b 1
    obtain ⟨r₀, hr₀⟩ := h2
    have h0 := hzero_k k hk d r₀ hr₀
    rw [hU0_mask k hk, Fintype.sum_bool, eCoeff_add, eCoeff_sum, eCoeff_sum] at h0
    have hf0 : ∑ T' : Finset (Fin 3), eCoeff d (rename Sum.inl (gCoeff G (maskK k 0 false T')) *
        (if false then C h * zZeroStarK (K := K) k k else 1) *
        ∏ r ∈ T', C h * zZeroStarK (K := K) k (triVertSC k 0 r)) = 0 :=
      Finset.sum_eq_zero fun T' _ ↦ hb_false_zero k hk T' d r₀ hr₀
    rw [hf0, add_zero] at h0
    rw [Finset.sum_eq_single T] at h0
    · simp only [↓reduceIte, mul_assoc, eCoeff_rename_inl_mul, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow] at h0
      have hpull : C h * (zZeroStarK (K := K) k k * (C (h ^ T.card) * ∏ r ∈ T, zZeroStarK (K := K) k (triVertSC k 0 r))) =
          C (h * h ^ T.card) * (zZeroStarK (K := K) k k * ∏ r ∈ T, zZeroStarK (K := K) k (triVertSC k 0 r)) := by
        rw [map_mul]; ring
      rw [hpull, eCoeff_C_mul] at h0; dsimp only [d] at h0
      rw [eCoeff_zZeroStarK_prod hk T hab] at h0
      have hfac_ne : C (h * h ^ T.card) *
          (eCoeff (Pi.single a 1 + Pi.single b 1) (zZeroStarK (K := K) k k) *
            ∏ r ∈ T, eCoeff (Pi.single r 1) (zZeroStarK (K := K) k (triVertSC k 0 r))) ≠ 0 := by
        refine mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hh (pow_ne_zero _ hh)))
          (mul_ne_zero (zZeroStarK_self_eCoeff_ne_zero hk hab) ?_)
        exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ zZeroStarK_triVert_eCoeff_ne_zero hk r
      exact (mul_eq_zero.mp h0).resolve_right hfac_ne
    · intro T' _ hne
      rcases hsup_zero T' hne with h1 | h2' | h3
      · exact hb_true_zero k hk T' d (Or.inl h1)
      · exact hb_true_zero k hk T' d (Or.inr h2')
      · simp [h3, eCoeff_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ T))
  -- 1. Kill `gE G = 0` (`k = 1`, `T = univ`, `(a, b) = (0, 1)`):
  have hE : gE G = 0 := by
    have h := hkill_T 1 (by decide) Finset.univ 0 1 (by decide)
      (fun T' hne ↦ Or.inr (Or.inl (by
        have hlt : T'.card < 3 := lt_of_le_of_ne (by simpa using Finset.card_le_univ T')
          (fun hc ↦ hne (Finset.eq_univ_of_card T' (by simpa using hc)))
        have hs : ∑ r : Fin 3, ((∑ r' ∈ Finset.univ, Pi.single r' 1) + Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℕ) r = 5 := by decide
        omega)))
      ⟨0, by decide⟩
    have hm : maskK (1 : Fin 5) 0 true Finset.univ = maskAll := by decide
    rw [hm] at h; exact h
  -- 2. Kill ALL `gD G q = 0` using `k = 1` (gives `q = 1, 2, 3`) and `k = 2` (gives `q = 0`)!
  have hD_of_k (k : Fin 5) (hk : k ≠ 0) (r_miss : Fin 3) :
      gD G (triSlotSC k 0 r_miss) = 0 := by
    let T : Finset (Fin 3) := Finset.univ.erase r_miss
    have hcardT : T.card = 2 := by simp [T]
    let a : Fin 3 := if r_miss = 0 then 1 else 0
    let b : Fin 3 := if r_miss = 2 then 1 else 2
    have hab : a < b := by fin_cases r_miss <;> decide
    have hT_eq : T = {a, b} := by fin_cases r_miss <;> decide
    have h := hkill_T k hk T a b hab
      (fun T' hne ↦ by
        by_cases hu : T' = Finset.univ
        · right; right; subst hu
          have hm : maskK k 0 true Finset.univ = maskAll := by revert k hk; decide
          rw [hm]; exact hE
        · by_cases haT' : a ∉ T'
          · left; exact ⟨a, by fin_cases r_miss <;> decide, haT'⟩
          · push Not at haT'
            by_cases hbT' : b ∉ T'
            · left; exact ⟨b, by fin_cases r_miss <;> decide, hbT'⟩
            · push Not at hbT'
              have hsub : T ⊆ T' := by
                rw [hT_eq]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact haT'
                · rw [Finset.mem_singleton.mp hx']; exact hbT'
              have h3 : T'.card = 3 := by
                have hgt : 2 < T'.card := by
                  rw [← hcardT]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
                have hle : T'.card ≤ 3 := by simpa using Finset.card_le_univ T'
                omega
              exact False.elim (hu (Finset.eq_univ_of_card T' (by simpa using h3))))
      ⟨a, by fin_cases r_miss <;> decide⟩
    have hm : maskK k 0 true T = maskDrop (triSlotSC k 0 r_miss) :=
      (by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (rm : Fin 3),
        maskK k' 0 true (Finset.univ.erase rm) = maskDrop (triSlotSC k' 0 rm)) k hk r_miss
    rw [hm] at h; exact h
  have hD : ∀ q : Fin 4, gD G q = 0 := fun q ↦ by
    fin_cases q
    · simpa [triSlotSC, predSlot5SC] using hD_of_k 2 (by decide) 0
    · simpa [triSlotSC, predSlot5SC] using hD_of_k 1 (by decide) 0
    · simpa [triSlotSC, predSlot5SC] using hD_of_k 1 (by decide) 1
    · simpa [triSlotSC, predSlot5SC] using hD_of_k 1 (by decide) 2
  -- 3. Kill ALL `gC G p q = 0` (`p < q`) using `k = p + 1`!
  have hC_of_k (k : Fin 5) (hk : k ≠ 0) (r₀ : Fin 3) :
      gC G (predSlot5SC 0 k) (triSlotSC k 0 r₀) = 0 := by
    let T : Finset (Fin 3) := {r₀}
    let a : Fin 3 := if r₀ = 2 then 0 else r₀
    let b : Fin 3 := if r₀ = 0 then 1 else 2
    have hab : a < b := by fin_cases r₀ <;> decide
    have h := hkill_T k hk T a b hab
      (fun T' hne ↦ by
        by_cases hcard : 2 ≤ T'.card
        · right; right
          by_cases h3 : T'.card = 3
          · have hu : T' = Finset.univ := Finset.eq_univ_of_card T' (by simpa using h3)
            subst hu; have hm : maskK k 0 true Finset.univ = maskAll := by revert k hk; decide
            rw [hm]; exact hE
          · have h2 : T'.card = 2 := by
              have hle : T'.card ≤ 3 := by simpa using Finset.card_le_univ T'
              omega
            obtain ⟨r_m, hr_m⟩ : ∃ r_m : Fin 3, T' = Finset.univ.erase r_m := by
              have hex : ∃ r_m : Fin 3, r_m ∉ T' := by
                by_contra hall; push Not at hall
                have hu : T' = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
                rw [hu] at h2; simp at h2
              obtain ⟨r_m, hr_m⟩ := hex
              refine ⟨r_m, Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxm ↦ hr_m (hxm ▸ hx), Finset.mem_univ x⟩) (by simp [h2])⟩
            rw [hr_m]
            have hm_all : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (rm : Fin 3),
                maskK k' 0 true (Finset.univ.erase rm) = maskDrop (triSlotSC k' 0 rm) := by decide
            rw [hm_all k hk r_m]; exact hD _
        · left; refine ⟨r₀, by fin_cases r₀ <;> decide, fun hr₀T' ↦ hne ?_⟩
          have hsub : T ⊆ T' := Finset.singleton_subset_iff.mpr hr₀T'
          have hT1 : T.card = 1 := by simp [T]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
      ⟨r₀, by fin_cases r₀ <;> decide⟩
    have hm : maskK k 0 true T = maskPair (predSlot5SC 0 k) (triSlotSC k 0 r₀) :=
      (by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (r' : Fin 3),
        maskK k' 0 true {r'} = maskPair (predSlot5SC 0 k') (triSlotSC k' 0 r')) k hk r₀
    rw [hm] at h; exact h
  have hC : ∀ p q : Fin 4, p < q → gC G p q = 0 := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q
    · exact absurd hpq (by decide)
    · exact hC_of_k 1 (by decide) 0
    · exact hC_of_k 1 (by decide) 1
    · exact hC_of_k 1 (by decide) 2
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact hC_of_k 2 (by decide) 1
    · exact hC_of_k 2 (by decide) 2
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact hC_of_k 3 (by decide) 2
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
  -- 4. Kill ALL `gB G q = 0` from `eCoeff ![1, 1, 0]` of `eval₂ C (starCMap (C h * hCubicPoly) k 0) G = 0`!
  have hHC_MA : IsMA (C h * hCubicPoly (K := K)) := by
    have h1 : IsMA (hCubicPoly (K := K)) := by
      intro p
      have hHC_eq : hCubicPoly (K := K) =
          (hCubicTerms12.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Pair4 K)).sum := by
        unfold hCubicPoly hCubicTerms12
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
          one_smul, neg_smul, add_zero]; ring
      rw [hHC_eq]
      have hne : ∀ t ∈ hCubicTerms12, t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by decide
      have hlist : ∀ ts : List (Int × Pair4 × Pair4 × Pair4),
          (∀ t ∈ ts, t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2) →
          ((ts.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Pair4 K)).sum).degreeOf p ≤ 1 := by
        intro ts; induction ts with
        | nil => intro _; simp
        | cons t rest ih =>
          intro hall; simp only [List.map_cons, List.sum_cons]
          refine (degreeOf_add_le p _ _).trans (max_le ?_ (ih (fun t' ht' ↦ hall t' (List.mem_cons_of_mem t ht'))))
          have ht := hall t (List.mem_cons_self ..)
          rw [smul_eq_C_mul]
          refine (degreeOf_mul_le p _ _).trans ?_
          rw [degreeOf_C, zero_add]
          refine (degreeOf_mul_le p _ _).trans ?_
          refine (add_le_add (degreeOf_mul_le p _ _) le_rfl).trans ?_
          rw [degreeOf_X, degreeOf_X, degreeOf_X]
          by_cases h1 : p = t.2.1
          · subst h1; simp [ht.1, ht.2.1, Ne.symm ht.1, Ne.symm ht.2.1]
          · by_cases h2 : p = t.2.2.1
            · subst h2; simp [h1, Ne.symm h1, ht.2.2, Ne.symm ht.2.2]
            · by_cases h3 : p = t.2.2.2
              · subst h3; simp [h1, Ne.symm h1, h2, Ne.symm h2]
              · simp [h1, Ne.symm h1, h2, Ne.symm h2, h3, Ne.symm h3]
      exact hlist hCubicTerms12 hne
    intro p; exact (degreeOf_mul_le p _ _).trans (by rw [degreeOf_C, zero_add]; exact h1 p)
  have hB_of_k (k : Fin 5) (hk : k ≠ 0) : gB G (predSlot5SC 0 k) = 0 := by
    have hv := congrArg (eCoeff ![1, 1, 0]) (hvan k 0 hk)
    rw [eCoeff_zero, eval₂_starCMap_maskK hMA hk, eCoeff_sum] at hv
    have hS0 : ∀ b : Bool, ∀ T : Finset (Fin 3), ¬ (b = true ∧ T = ∅) →
        eCoeff ![1, 1, 0] (rename Sum.inl (gCoeff G (maskK k 0 b T)) *
          (if b then zStarC (C h * hCubicPoly) k 0 (predSlot5SC 0 k) else 1) *
          prodTri (C h * hCubicPoly) k 0 T) = 0 := by
      intro b T hne
      by_cases hg0 : gCoeff G (maskK k 0 b T) = 0
      · simp [hg0, eCoeff_zero]
      · cases b
        · by_cases hT0 : T = ∅
          · subst hT0; simp [prodTri, eCoeff_rename_inl]
          · by_cases hT1 : T.card = 1
            · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hT1
              simp only [Bool.false_eq_true, ↓reduceIte, mul_one, eCoeff_rename_inl_mul]
              suffices h0 : eCoeff ![1, 1, 0] (prodTri (C h * hCubicPoly) k 0 {r}) = 0 by rw [h0, mul_zero]
              refine eCoeff_eq_zero_of_eDeg_lt fun m hm ↦ ?_
              simp only [prodTri, Finset.prod_singleton] at hm
              have hs := zStarC_triSlot_support hHC_MA hk r m hm
              have hex : ∃ r' : Fin 3, r' ≠ r ∧ (![1, 1, 0] : Fin 3 → ℕ) r' = 1 := by fin_cases r <;> decide
              obtain ⟨r', hr'ne, hr'1⟩ := hex
              exact ⟨r', by rw [hs.2 r' hr'ne, hr'1]; omega⟩
            · exfalso; apply hg0
              have hge2 : 2 ≤ T.card := by
                have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
                omega
              by_cases h3 : T.card = 3
              · have hu : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using h3)
                subst hu
                have hm : maskK k 0 false Finset.univ = maskDrop (predSlot5SC 0 k) :=
                  (by decide : ∀ (k' : Fin 5), k' ≠ 0 → maskK k' 0 false Finset.univ = maskDrop (predSlot5SC 0 k')) k hk
                rw [hm]; exact hD _
              · have h2 : T.card = 2 := by
                  have hle : T.card ≤ 3 := by simpa using Finset.card_le_univ T
                  omega
                obtain ⟨r₁, r₂, hr₁₂, rfl⟩ := Finset.card_eq_two.mp h2
                have hm : maskK k 0 false {r₁, r₂} = maskPair (triSlotSC k 0 r₁) (triSlotSC k 0 r₂) :=
                  (by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (a b : Fin 3), a ≠ b →
                    maskK k' 0 false {a, b} = maskPair (triSlotSC k' 0 a) (triSlotSC k' 0 b)) k hk r₁ r₂ hr₁₂
                rw [hm]; change gC G _ _ = 0
                rcases lt_or_gt_of_ne (fun he ↦ hr₁₂ (Fin.succAbove_right_injective he)) with hlt | hgt
                · exact hC _ _ hlt
                · rw [gC_comm]; exact hC _ _ hgt
        · exfalso; apply hg0
          have hTne : T ≠ ∅ := fun h0 ↦ hne ⟨rfl, h0⟩
          have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
          by_cases h3 : T.card = 3
          · have hu : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using h3)
            subst hu
            have hm : maskK k 0 true Finset.univ = maskAll :=
              (by decide : ∀ (k' : Fin 5), k' ≠ 0 → maskK k' 0 true Finset.univ = maskAll) k hk
            rw [hm]; exact hE
          · by_cases h2 : T.card = 2
            · obtain ⟨r_m, hr_m⟩ : ∃ r_m : Fin 3, T = Finset.univ.erase r_m := by
                have hex : ∃ r_m : Fin 3, r_m ∉ T := by
                  by_contra hall; push Not at hall
                  have hu : T = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
                  rw [hu] at h2; simp at h2
                obtain ⟨r_m, hr_m⟩ := hex
                exact ⟨r_m, Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxm ↦ hr_m (hxm ▸ hx), Finset.mem_univ x⟩) (by simp [h2])⟩
              rw [hr_m]
              have hm : maskK k 0 true (Finset.univ.erase r_m) = maskDrop (triSlotSC k 0 r_m) :=
                (by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (rm : Fin 3),
                  maskK k' 0 true (Finset.univ.erase rm) = maskDrop (triSlotSC k' 0 rm)) k hk r_m
              rw [hm]; exact hD _
            · have h1 : T.card = 1 := by
                have hle : T.card ≤ 3 := by simpa using Finset.card_le_univ T
                omega
              obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h1
              have hm : maskK k 0 true {r} = maskPair (predSlot5SC 0 k) (triSlotSC k 0 r) :=
                (by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ (r' : Fin 3),
                  maskK k' 0 true {r'} = maskPair (predSlot5SC 0 k') (triSlotSC k' 0 r')) k hk r
              rw [hm]; change gC G _ _ = 0
              rcases lt_or_gt_of_ne ((by decide : ∀ (k' : Fin 5), k' ≠ 0 → ∀ r' : Fin 3, predSlot5SC 0 k' ≠ triSlotSC k' 0 r') k hk r) with hlt | hgt
              · exact hC _ _ hlt
              · rw [gC_comm]; exact hC _ _ hgt
    rw [Finset.sum_eq_single ∅] at hv
    · rw [add_mul, eCoeff_add] at hv
      have hf0 : eCoeff ![1, 1, 0] (rename Sum.inl (gCoeff G (maskK k 0 false ∅)) * prodTri (C h * hCubicPoly) k 0 ∅) = 0 := by
        simpa using hS0 false ∅ (by simp)
      rw [hf0, add_zero] at hv
      simp only [prodTri, Finset.prod_empty, mul_one, eCoeff_rename_inl_mul] at hv
      have hm : maskK k 0 true ∅ = maskSing (predSlot5SC 0 k) :=
        (by decide : ∀ (k' : Fin 5), k' ≠ 0 → maskK k' 0 true ∅ = maskSing (predSlot5SC 0 k')) k hk
      rw [hm] at hv
      have hz_scale : zStarC (C h * hCubicPoly) k 0 (predSlot5SC 0 k) = C h * zStarC hCubicPoly k 0 (predSlot5SC 0 k) := by
        unfold zStarC; rw [map_mul, rename_C]
      rw [hz_scale, eCoeff_C_mul] at hv
      have hK110_ne : eCoeff ![1, 1, 0] (zStarC (K := K) hCubicPoly k 0 (predSlot5SC 0 k)) ≠ 0 := by
        have hch : zStarC (K := K) hCubicPoly k 0 (predSlot5SC 0 k) =
            evalZSKList (hCubicTerms12.map fun t ↦ (t.1,
              edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.1)),
              edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.1)),
              edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.2)))) := by
          have hHC : hCubicPoly (K := K) =
              (hCubicTerms12.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Pair4 K)).sum := by
            unfold hCubicPoly hCubicTerms12
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
              one_smul, neg_smul, add_zero]; ring
          unfold zStarC evalZSKList; rw [hHC, succAbove_predSlot5SC hk.symm]
          have hgen : ∀ ts : List (Int × Pair4 × Pair4 × Pair4),
              rename (fun p : Pair4 ↦ edge5ToVar7 k 0 (upEdge5 k (pair4Comp p)))
                ((ts.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Pair4 K)).sum) =
              ((ts.map fun t ↦ (t.1 : K) • (X (edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.1))) *
                X (edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.1))) *
                X (edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.2))) : MvPolynomial Var7C K)).sum) := by
            intro ts; induction ts with
            | nil => simp
            | cons t rest ih => simp [ih]
          rw [hgen hCubicTerms12, List.map_map]; rfl
        rw [hch]
        let L110 : List (Int × List (Fin 4)) :=
          (hCubicTerms12.map fun t ↦ (t.1,
            edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.1)),
            edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.1)),
            edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.2)))).filterMap fun t ↦
            (monomECoeffOpt [t.2.1, t.2.2.1, t.2.2.2] 1 1 0).map fun qs ↦ (t.1, qs)
        have heq : eCoeff ![1, 1, 0] (evalZSKList (K := K) (hCubicTerms12.map fun t ↦ (t.1,
            edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.1)),
            edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.1)),
            edge5ToVar7 k 0 (upEdge5 k (pair4Comp t.2.2.2))))) = evalZSKTerms L110 := by
          unfold evalZSKList evalZSKTerms L110
          have hgen : ∀ ts : List (Int × Var7C × Var7C × Var7C),
              eCoeff ![1, 1, 0] ((ts.map fun t ↦ (t.1 : K) • (X t.2.1 * X t.2.2.1 * X t.2.2.2 : MvPolynomial Var7C K)).sum) =
              ((ts.filterMap fun t ↦ (monomECoeffOpt [t.2.1, t.2.2.1, t.2.2.2] 1 1 0).map fun qs ↦ (t.1, qs)).map
                fun t ↦ (t.1 : K) • (t.2.map (X : Fin 4 → MvPolynomial (Fin 4) K)).prod).sum := by
            intro ts; induction ts with
            | nil => simp [eCoeff_zero]
            | cons t rest ih =>
              simp only [List.map_cons, List.sum_cons, List.filterMap_cons, eCoeff_add, ih]
              rw [smul_eq_C_mul, eCoeff_C_mul, eCoeff_X_mul_X_mul_X, eCoeffProd3_eq_evalOptList]
              cases monomECoeffOpt [t.2.1, t.2.2.1, t.2.2.2] 1 1 0 with
              | none => simp [evalOptList]
              | some qs => simp [evalOptList, smul_eq_C_mul]
          exact hgen _
        rw [heq]
        have hex : ∀ (k' : Fin 5), k' ≠ 0 → ∃ f : Fin 4 → Bool,
            let L' := (hCubicTerms12.map fun t ↦ (t.1,
              edge5ToVar7 k' 0 (upEdge5 k' (pair4Comp t.2.1)),
              edge5ToVar7 k' 0 (upEdge5 k' (pair4Comp t.2.2.1)),
              edge5ToVar7 k' 0 (upEdge5 k' (pair4Comp t.2.2.2)))).filterMap fun t ↦
              (monomECoeffOpt [t.2.1, t.2.2.1, t.2.2.2] 1 1 0).map fun qs ↦ (t.1, qs)
            let s := (L'.map fun t ↦ if t.2.all f then t.1 else 0).sum
            s = 1 ∨ s = -1 := by decide
        obtain ⟨f, hf⟩ := hex k hk
        exact evalZSKTerms_ne_zero_of_bool L110 f hf
      exact (mul_eq_zero.mp hv).resolve_right (mul_ne_zero (C_ne_zero.mpr hh) hK110_ne)
    · intro T _ hTne
      rw [add_mul, eCoeff_add]
      have ht := hS0 true T (fun h ↦ hTne h.2)
      have hf := hS0 false T (by simp)
      simp only [↓reduceIte, Bool.false_eq_true, mul_one] at ht hf
      rw [ht, hf, add_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ ∅))
  have hB : ∀ q : Fin 4, gB G q = 0 := fun q ↦ by
    fin_cases q
    · simpa [predSlot5SC] using hB_of_k 1 (by decide)
    · simpa [predSlot5SC] using hB_of_k 2 (by decide)
    · simpa [predSlot5SC] using hB_of_k 3 (by decide)
    · simpa [predSlot5SC] using hB_of_k 4 (by decide)
  -- 5. Kill `gA G = 0` from `eCoeff 0` of `eval₂ C (starCMap (C h * hCubicPoly) 1 0) G = 0`!
  have hA : gA G = 0 := by
    have hv := congrArg (eCoeff (0 : Fin 3 → ℕ)) (hvan 1 0 (by decide))
    rw [eCoeff_zero, eval₂_starCMap_eq_sum_gCoeff hMA 1 0, eCoeff_sum] at hv
    rw [Finset.sum_eq_single maskEmpty] at hv
    · unfold gA
      have hempty : Finset.univ.filter (fun q : Fin 4 ↦ maskEmpty q = true) = ∅ := by decide
      rw [hempty, Finset.prod_empty, mul_one, eCoeff_rename_inl, if_pos rfl] at hv
      exact hv
    · intro S _ hSne
      have hS0 : gCoeff G S = 0 := by
        have h16 : S = maskAll ∨ (∃ q, S = maskDrop q) ∨ (∃ a b, a < b ∧ S = maskPair a b) ∨
            (∃ q, S = maskSing q) ∨ S = maskEmpty := by revert S; decide
        rcases h16 with rfl | ⟨q, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨q, rfl⟩ | rfl
        · exact hE
        · exact hD q
        · exact hC a b hab
        · exact hB q
        · exact False.elim (hSne rfl)
      simp [hS0, eCoeff_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ maskEmpty))
  exact eq_zero_of_all_g16_zero hMA hE hD hC hB hA

end Deg3TI

/-! ## 4. Taylor Hierarchy (`m₀ ∈ {1, 2, 3}`) & Master Theorem `G_all_faces_class` -/

section TaylorHierarchy

variable {K : Type*} [Field K]

/-- Weighted homogeneous part of `P : MvPolynomial σ K` of `wt`-degree `k`. -/
private def wPart {σ : Type*} (wt : σ → ℕ) (k : ℕ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ P.support.filter (fun m ↦ m.sum (fun u d ↦ wt u * d) = k), monomial m (P.coeff m)

private lemma coeff_wPart {σ : Type*} (wt : σ → ℕ) (k : ℕ) (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (wPart wt k P).coeff m = if m.sum (fun u d ↦ wt u * d) = k then P.coeff m else 0 := by
  classical
  unfold wPart; rw [coeff_sum]
  by_cases hmem : m ∈ P.support.filter (fun m' ↦ m'.sum (fun u d ↦ wt u * d) = k)
  · rw [Finset.sum_eq_single m]
    · rw [coeff_monomial, if_pos rfl, if_pos (Finset.mem_filter.mp hmem).2]
    · intro m' _ hne; rw [coeff_monomial, if_neg hne]
    · intro h; exact False.elim (h hmem)
  · have hsum0 : ∑ m' ∈ P.support.filter (fun m' ↦ m'.sum (fun u d ↦ wt u * d) = k),
        (monomial m' (P.coeff m')).coeff m = 0 :=
      Finset.sum_eq_zero fun m' hm' ↦ by
        rw [coeff_monomial, if_neg (fun heq : m' = m ↦ hmem (heq ▸ hm'))]
    rw [hsum0]
    split_ifs with hdeg
    · symm; exact MvPolynomial.notMem_support_iff.mp fun hsup ↦ hmem (Finset.mem_filter.mpr ⟨hsup, hdeg⟩)
    · rfl

private lemma support_wPart_subset {σ : Type*} (wt : σ → ℕ) (k : ℕ) (P : MvPolynomial σ K) :
    (wPart wt k P).support ⊆ P.support := by
  intro m hm
  have hne := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_wPart] at hne
  split_ifs at hne with hdeg
  · exact MvPolynomial.mem_support_iff.mpr hne
  · exact False.elim (hne rfl)

private lemma isMA_wPart {σ : Type*} (wt : σ → ℕ) (k : ℕ) {P : MvPolynomial σ K} (hMA : IsMA P) :
    IsMA (wPart wt k P) := fun u ↦ by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
  exact (monomial_le_degreeOf u (support_wPart_subset wt k P hm)).trans (hMA u)

/-- Indicator `Finsupp` of a `Finset σ`. -/
private def indFS {σ : Type*} [DecidableEq σ] (S : Finset σ) : σ →₀ ℕ :=
  ∑ u ∈ S, Finsupp.single u 1

private lemma indFS_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (u : σ) :
    indFS S u = if u ∈ S then 1 else 0 := by
  unfold indFS
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hua : u = a
    · subst hua; simp [ha]
    · simp [hua, Ne.symm hua]

private lemma indFS_sum {σ : Type*} [DecidableEq σ] (S : Finset σ) :
    (indFS S).sum (fun _ d ↦ d) = S.card := by
  classical
  have hsup : (indFS S).support = S := by
    ext u; rw [Finsupp.mem_support_iff, indFS_apply]; split_ifs with h <;> simp [h]
  rw [Finsupp.sum, hsup]
  calc ∑ u ∈ S, indFS S u = ∑ u ∈ S, (1 : ℕ) := Finset.sum_congr rfl fun u hu ↦ by simp [indFS_apply, hu]
    _ = S.card := by simp

private lemma prod_X_eq_monomial_indFS {σ : Type*} [DecidableEq σ] (S : Finset σ) :
    (∏ u ∈ S, (X u : MvPolynomial σ K)) = monomial (indFS S) 1 := by
  induction S using Finset.induction_on with
  | empty => simp [indFS]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, X, monomial_mul, mul_one]; unfold indFS; rw [Finset.sum_insert ha]

/-- Every multiaffine polynomial `P : MvPolynomial σ K` (`[Fintype σ]`) expands over subsets `S : Finset σ`. -/
private lemma isMA_eq_sum_finset {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ K} (hMA : IsMA P) :
    P = ∑ S : Finset σ, C (P.coeff (indFS S)) * ∏ u ∈ S, X u := by
  ext m; rw [coeff_sum]
  by_cases hm : m ∈ P.support
  · let S₀ : Finset σ := m.support
    have hm_eq : m = indFS S₀ := by
      ext u; rw [indFS_apply]
      by_cases hu : u ∈ m.support
      · rw [if_pos hu]
        have hle : m u ≤ 1 := (monomial_le_degreeOf u hm).trans (hMA u)
        have hne : m u ≠ 0 := Finsupp.mem_support_iff.mp hu
        omega
      · rw [if_neg hu]; exact Finsupp.notMem_support_iff.mp hu
    rw [Finset.sum_eq_single S₀]
    · rw [prod_X_eq_monomial_indFS, C_mul_monomial, mul_one, coeff_monomial, if_pos hm_eq.symm, ← hm_eq]
    · intro S _ hSne
      rw [prod_X_eq_monomial_indFS, C_mul_monomial, mul_one, coeff_monomial, if_neg]
      intro hEq; apply hSne
      ext u
      have := congrArg (fun f : σ →₀ ℕ ↦ f u) (hEq.trans hm_eq)
      simp only [indFS_apply] at this
      split_ifs at this <;> simp_all
    · intro h; exact False.elim (h (Finset.mem_univ S₀))
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm; refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [prod_X_eq_monomial_indFS, C_mul_monomial, mul_one, coeff_monomial]
    split_ifs with hEq
    · rw [hEq, MvPolynomial.notMem_support_iff.mp hm]
    · rfl

/-- Shifting a multiaffine polynomial by `u ↦ 1 + X u` preserves `IsMA` and gives the subset-sum formula for coefficients! -/
private lemma coeff_shift1_indFS {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ K} (hMA : IsMA P) (S : Finset σ) :
    (eval₂ C (fun u : σ ↦ (1 : MvPolynomial σ K) + X u) P).coeff (indFS S) =
      ∑ R ∈ Finset.univ.filter (fun R : Finset σ ↦ S ⊆ R), P.coeff (indFS R) := by
  have hprod_expand (R : Finset σ) :
      (∏ u ∈ R, ((1 : MvPolynomial σ K) + X u)) = ∑ T ∈ R.powerset, ∏ u ∈ T, X u := by
    induction R using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
      · rw [add_mul, one_mul, Finset.mul_sum]
        congr 1; rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
          rw [Finset.prod_insert haT]
        · intro T₁ hT₁ T₂ hT₂ hEq
          have ha1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
          have ha2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun U ↦ U.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]; intro U hU hUimg
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hUimg
        exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a T))
  conv_lhs => rw [isMA_eq_sum_finset hMA]
  rw [eval₂_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_prod]
  have hpe : (∏ u ∈ R, eval₂ C (fun u' : σ ↦ (1 : MvPolynomial σ K) + X u') (X u)) =
      ∑ T ∈ R.powerset, monomial (indFS T) (1 : K) := by
    calc (∏ u ∈ R, eval₂ C (fun u' : σ ↦ (1 : MvPolynomial σ K) + X u') (X u))
        = ∏ u ∈ R, ((1 : MvPolynomial σ K) + X u) := Finset.prod_congr rfl fun u _ ↦ by simp
      _ = ∑ T ∈ R.powerset, ∏ u ∈ T, X u := hprod_expand R
      _ = ∑ T ∈ R.powerset, monomial (indFS T) 1 := Finset.sum_congr rfl fun T _ ↦ prod_X_eq_monomial_indFS T
  rw [hpe, coeff_C_mul, coeff_sum]
  by_cases hSR : S ⊆ R
  · rw [if_pos hSR, Finset.sum_eq_single S]
    · rw [coeff_monomial, if_pos rfl, mul_one]
    · intro T _ hTS; rw [coeff_monomial, if_neg]
      intro hEq; apply hTS; ext u
      have := congrArg (fun f : σ →₀ ℕ ↦ f u) hEq
      simp only [indFS_apply] at this; split_ifs at this <;> simp_all
    · intro h; exact False.elim (h (Finset.mem_powerset.mpr hSR))
  · rw [if_neg hSR]
    have h0 : ∑ T ∈ R.powerset, (monomial (indFS T) (1 : K)).coeff (indFS S) = 0 :=
      Finset.sum_eq_zero fun T hT ↦ by
        rw [coeff_monomial, if_neg]
        intro hEq; apply hSR
        have hTS : T = S := by
          ext u; have := congrArg (fun f : σ →₀ ℕ ↦ f u) hEq
          simp only [indFS_apply] at this; split_ifs at this <;> simp_all
        exact hTS ▸ Finset.mem_powerset.mp hT
    rw [h0, mul_zero]

private lemma isMA_eval₂_shift1_subset {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → Bool) {P : MvPolynomial σ K} (hMA : IsMA P) :
    IsMA (eval₂ C (fun u : σ ↦ if f u then (1 : MvPolynomial σ K) + X u else X u) P) := by
  intro v; rw [isMA_eq_sum_finset hMA, eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [eval₂_mul, eval₂_C, eval₂_prod]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  have hprod_le : ∀ (U : Finset σ),
      (∏ u ∈ U, eval₂ C (fun u' : σ ↦ if f u' then (1 : MvPolynomial σ K) + X u' else X u') (X u)).degreeOf v ≤
        if v ∈ U then 1 else 0 := by
    intro U; induction U using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      refine (degreeOf_mul_le v _ _).trans ?_
      have hfac : (eval₂ C (fun u' : σ ↦ if f u' then (1 : MvPolynomial σ K) + X u' else X u') (X a)).degreeOf v ≤
          if v = a then 1 else 0 := by
        rw [eval₂_X]
        by_cases hfa : f a = true
        · rw [if_pos hfa]
          refine (degreeOf_add_le v 1 (X a)).trans ?_
          rw [degreeOf_one]
          by_cases hva : v = a
          · subst hva; simp [degreeOf_X]
          · simp [degreeOf_X, Ne.symm hva, hva]
        · rw [if_neg hfa]
          by_cases hva : v = a
          · subst hva; simp [degreeOf_X]
          · simp [degreeOf_X, Ne.symm hva, hva]
      by_cases hva : v = a
      · subst hva; rw [if_pos rfl] at hfac; rw [if_neg ha] at ih; rw [if_pos (Finset.mem_insert_self v t)]; omega
      · rw [if_neg hva] at hfac; simp only [Finset.mem_insert, hva, false_or]; omega
  exact (hprod_le S).trans (by split_ifs <;> omega)

private lemma eval₂_C_X_eq_id {σ : Type*} (P : MvPolynomial σ K) :
    eval₂ C (X : σ → MvPolynomial σ K) P = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p u hp => simp [eval₂_mul, eval₂_X, hp]

/-- Möbius inversion bound: for any nonzero multiaffine homogeneous `P₀ : MvPolynomial Pair4 K` of degree `d₀`,
the minimum degree `m₀` of `P₁(δ) = P₀(1 + δ)` satisfies `m₀ ≤ d₀` AND `m₀ ≤ 6 - d₀` (hence `m₀ ≤ 3`)! -/
private lemma minDeg_shift1_le_three {d₀ : ℕ} {P₀ : MvPolynomial Pair4 K}
    (hP₀_ne : P₀ ≠ 0) (hMA : IsMA P₀) (hHom : P₀.IsHomogeneous d₀)
    {m₀ : ℕ} (hm₀_min : ∀ m ∈ (eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀).support,
      m₀ ≤ m.sum (fun _ k ↦ k)) :
    m₀ ≤ 3 := by
  let P₁ := eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀
  -- First `m₀ ≤ d₀`: every monomial in `P₁` has degree `≤ d₀`, and `P₁ ≠ 0`!
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0; apply hP₀_ne
    have hinv : eval₂ C (fun p : Pair4 ↦ X p - (1 : MvPolynomial Pair4 K)) P₁ = P₀ := by
      dsimp only [P₁]; rw [eval₂_C_eval₂_C_h]
      have hid : (fun p : Pair4 ↦ eval₂ C (fun p' : Pair4 ↦ X p' - (1 : MvPolynomial Pair4 K)) (1 + X p)) = X := by
        funext p; simp
      rw [hid, eval₂_C_X_eq_id]
    rw [h0, eval₂_zero] at hinv; exact hinv.symm
  have hP₁_deg : ∀ m ∈ P₁.support, m.sum (fun _ k ↦ k) ≤ d₀ := by
    intro m hm
    have hMA1 : IsMA P₁ := by
      simpa using isMA_eval₂_shift1_subset (fun _ : Pair4 ↦ true) hMA
    let S : Finset Pair4 := m.support
    have hm_eq : m = indFS S := by
      ext p; rw [indFS_apply]
      by_cases hp : p ∈ m.support
      · rw [if_pos hp]
        have hle : m p ≤ 1 := (monomial_le_degreeOf p hm).trans (hMA1 p)
        have hne : m p ≠ 0 := Finsupp.mem_support_iff.mp hp
        omega
      · rw [if_neg hp]; exact Finsupp.notMem_support_iff.mp hp
    rw [hm_eq, indFS_sum]
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [hm_eq, coeff_shift1_indFS hMA] at hne
    obtain ⟨R, hR, hRne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hSR : S ⊆ R := (Finset.mem_filter.mp hR).2
    have hRdeg : R.card = d₀ := by
      have hdeg := hHom hRne
      rw [Finsupp.weight_apply] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      rw [indFS_sum] at hdeg; exact hdeg
    exact (Finset.card_le_card hSR).trans_eq hRdeg
  have hm₀_le_d₀ : m₀ ≤ d₀ := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP₁_ne
    exact (hm₀_min m hm).trans (hP₁_deg m hm)
  -- Second `m₀ ≤ 6 - d₀` by Möbius inversion on `R₀ ∈ P₀.support`!
  obtain ⟨m_orig, hm_orig⟩ := MvPolynomial.support_nonempty.mpr hP₀_ne
  let R₀ : Finset Pair4 := m_orig.support
  have hm_orig_eq : m_orig = indFS R₀ := by
    ext p; rw [indFS_apply]
    by_cases hp : p ∈ m_orig.support
    · rw [if_pos hp]
      have hle : m_orig p ≤ 1 := (monomial_le_degreeOf p hm_orig).trans (hMA p)
      have hne : m_orig p ≠ 0 := Finsupp.mem_support_iff.mp hp
      omega
    · rw [if_neg hp]; exact Finsupp.notMem_support_iff.mp hp
  have hR₀_card : R₀.card = d₀ := by
    have hdeg := hHom (MvPolynomial.mem_support_iff.mp hm_orig)
    rw [hm_orig_eq, Finsupp.weight_apply] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [indFS_sum] at hdeg; exact hdeg
  have hR₀_ne : P₀.coeff (indFS R₀) ≠ 0 := hm_orig_eq ▸ MvPolynomial.mem_support_iff.mp hm_orig
  -- `∑ S ∈ R₀ᶜ.powerset, (-1)^S.card * P₁.coeff (indFS S) = P₀.coeff (indFS R₀)`!
  have hmobius : ∑ S ∈ (R₀ᶜ : Finset Pair4).powerset, ((-1 : K) ^ S.card) * P₁.coeff (indFS S) =
      P₀.coeff (indFS R₀) := by
    calc ∑ S ∈ (R₀ᶜ : Finset Pair4).powerset, ((-1 : K) ^ S.card) * P₁.coeff (indFS S)
        = ∑ S ∈ (R₀ᶜ : Finset Pair4).powerset, ∑ R ∈ Finset.univ.filter (fun R : Finset Pair4 ↦ S ⊆ R),
            ((-1 : K) ^ S.card) * P₀.coeff (indFS R) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [coeff_shift1_indFS hMA, Finset.mul_sum]
      _ = ∑ S ∈ (R₀ᶜ : Finset Pair4).powerset, ∑ R : Finset Pair4,
            if S ⊆ R then ((-1 : K) ^ S.card) * P₀.coeff (indFS R) else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_filter]
      _ = ∑ R : Finset Pair4, ∑ S ∈ (R₀ᶜ : Finset Pair4).powerset,
            if S ⊆ R then ((-1 : K) ^ S.card) * P₀.coeff (indFS R) else 0 := Finset.sum_comm
      _ = ∑ R : Finset Pair4, (∑ S ∈ (R ∩ R₀ᶜ).powerset, (-1 : K) ^ S.card) * P₀.coeff (indFS R) := by
          refine Finset.sum_congr rfl fun R _ ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]; tauto
      _ = P₀.coeff (indFS R₀) := by
          rw [Finset.sum_eq_single R₀]
          · simp
          · intro R _ hRne
            by_cases hR0 : P₀.coeff (indFS R) = 0
            · rw [hR0, mul_zero]
            · have hRcard : R.card = d₀ := by
                have hdeg := hHom hR0
                rw [Finsupp.weight_apply] at hdeg
                simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
                rw [indFS_sum] at hdeg; exact hdeg
              have hne_inter : (R ∩ R₀ᶜ).Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty
                have hsub : R ⊆ R₀ := by
                  intro p hp; by_contra hp0
                  have : p ∈ R ∩ R₀ᶜ := Finset.mem_inter.mpr ⟨hp, Finset.mem_compl.mpr hp0⟩
                  rw [hempty] at this; exact Finset.notMem_empty p this
                exact hRne (Finset.eq_of_subset_of_card_le hsub (by omega))
              have hpow0 : ∑ S ∈ (R ∩ R₀ᶜ).powerset, (-1 : K) ^ S.card = 0 := by
                obtain ⟨a, ha⟩ := hne_inter
                let U := (R ∩ R₀ᶜ).erase a
                have haU : a ∉ U := Finset.notMem_erase a _
                have hUeq : insert a U = R ∩ R₀ᶜ := Finset.insert_erase ha
                rw [← hUeq, Finset.powerset_insert, Finset.sum_union]
                · rw [Finset.sum_image]
                  · rw [← Finset.sum_add_distrib]
                    refine Finset.sum_eq_zero fun T hT ↦ ?_
                    have haT : a ∉ T := fun h ↦ haU (Finset.mem_powerset.mp hT h)
                    rw [Finset.card_insert_of_notMem haT, pow_succ]; ring
                  · intro T₁ hT₁ T₂ hT₂ hEq
                    have ha1 : a ∉ T₁ := fun h ↦ haU (Finset.mem_powerset.mp hT₁ h)
                    have ha2 : a ∉ T₂ := fun h ↦ haU (Finset.mem_powerset.mp hT₂ h)
                    have := congrArg (fun V ↦ V.erase a) hEq
                    simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
                · rw [Finset.disjoint_left]; intro V hV hVimg
                  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hVimg
                  exact haU (Finset.mem_powerset.mp hV (Finset.mem_insert_self a T))
              rw [hpow0, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ R₀))
  have hm₀_le_comp : m₀ ≤ 6 - d₀ := by
    by_contra hgt; push Not at hgt
    have h0 : ∑ S ∈ (R₀ᶜ : Finset Pair4).powerset, ((-1 : K) ^ S.card) * P₁.coeff (indFS S) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hScard : S.card ≤ 6 - d₀ := by
        have hsub : S ⊆ R₀ᶜ := Finset.mem_powerset.mp hS
        have hcomp : R₀ᶜ.card = 6 - d₀ := by
          rw [Finset.card_compl, hR₀_card]
          have : Fintype.card Pair4 = 6 := by decide
          omega
        exact (Finset.card_le_card hsub).trans_eq hcomp
      have hc0 : P₁.coeff (indFS S) = 0 := by
        by_contra hne
        have hmin := hm₀_min (indFS S) (MvPolynomial.mem_support_iff.mpr hne)
        rw [indFS_sum] at hmin; omega
      rw [hc0, mul_zero]
    rw [hmobius] at h0; exact hR₀_ne h0
  omega

/-- Univariate polynomial `eval (fun p ↦ C (a p) + C (b p) * X) P` vanishes identically when its values vanish
at all `c ≠ -1` (`[Infinite K]`). -/
private lemma poly_eq_zero_of_eval_ne_neg_one [Infinite K] (f : Polynomial K)
    (h : ∀ c : K, c ≠ -1 → f.eval c = 0) : f = 0 := by
  have hmul : (Polynomial.X + Polynomial.C (1 : K)) * f = 0 := by
    refine Polynomial.funext fun c ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
    by_cases hc : c = -1
    · rw [hc]; ring
    · rw [h c hc, mul_zero]
  have hne : (Polynomial.X + Polynomial.C (1 : K)) ≠ 0 := by
    intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0; simp [Polynomial.coeff_one] at this
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Evaluation of `eval₂ Polynomial.C (fun u ↦ Polynomial.C (f u) * Polynomial.X ^ (wt u)) P` extracts `wPart`! -/
private lemma coeff_eval₂_poly_wt {σ : Type*} (wt : σ → ℕ) (P : MvPolynomial σ K) (f : σ → K) (k : ℕ) :
    (eval₂ Polynomial.C (fun u ↦ Polynomial.C (f u) * Polynomial.X ^ (wt u)) P).coeff k =
      MvPolynomial.eval f (wPart wt k P) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [eval₂_sum, Polynomial.finsetSum_coeff]
  unfold wPart; rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval₂_monomial, eval_monomial]
  have hprod_all : ∀ m' : σ →₀ ℕ,
      (m'.prod fun u d ↦ (Polynomial.C (f u) * Polynomial.X ^ wt u) ^ d) =
      Polynomial.C (m'.prod fun u d ↦ f u ^ d) * Polynomial.X ^ (m'.sum fun u d ↦ wt u * d) := by
    intro m'; induction m' using Finsupp.induction with
    | zero => simp
    | single_add u d m hu hd ih =>
      have hp1 : (Finsupp.single u d).prod (fun x e ↦ (Polynomial.C (f x) * Polynomial.X ^ wt x) ^ e) =
          (Polynomial.C (f u) * Polynomial.X ^ wt u) ^ d := Finsupp.prod_single_index (pow_zero _)
      have hp2 : (Finsupp.single u d).prod (fun x e ↦ f x ^ e) = f u ^ d :=
        Finsupp.prod_single_index (pow_zero _)
      have hs1 : (Finsupp.single u d).sum (fun x e ↦ wt x * e) = wt u * d :=
        Finsupp.sum_single_index (mul_zero _)
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp1,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp2,
        Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _), hs1, ih]
      rw [mul_pow, ← map_pow, ← pow_mul, map_mul, pow_add]; ring
  rw [hprod_all m, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m.sum (fun u d ↦ wt u * d) = k
  · simp [h]
  · simp [h, Ne.symm h]

private lemma eval_smul_of_isHomogeneous {σ : Type*} {d₀ : ℕ} {P : MvPolynomial σ K}
    (hHom : P.IsHomogeneous d₀) (a : K) (f : σ → K) :
    MvPolynomial.eval (a • f) P = a ^ d₀ * MvPolynomial.eval f P := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, eval_monomial]
  have hdeg : m.sum (fun _ k ↦ k) = d₀ := by
    have h := hHom (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at h; simpa using h
  have hprod_all : ∀ m' : σ →₀ ℕ,
      (m'.prod fun u k ↦ (a * f u) ^ k) = a ^ (m'.sum fun _ k ↦ k) * m'.prod (fun u k ↦ f u ^ k) := by
    intro m'; induction m' using Finsupp.induction with
    | zero => simp
    | single_add u k m hu hk ih =>
      have hp1 : (Finsupp.single u k).prod (fun x e ↦ (a * f x) ^ e) = (a * f u) ^ k :=
        Finsupp.prod_single_index (pow_zero _)
      have hp2 : (Finsupp.single u k).prod (fun x e ↦ f x ^ e) = f u ^ k :=
        Finsupp.prod_single_index (pow_zero _)
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp1,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp2,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih, mul_pow, pow_add]; ring
  have hpi : (m.prod fun u k ↦ (a • f) u ^ k) = m.prod fun u k ↦ (a * f u) ^ k := rfl
  rw [hpi, hprod_all m, hdeg]; ring

/-- Simultaneous TI property of `Q = wPart 1 m₀ P₁` (`P₁(δ) = P₀(1 + δ)` for homogeneous `P₀` with `P₀(1) = 0`)! -/
private lemma shift1_wPart_ti [Infinite K] {d₀ m₀ : ℕ} {P₀ : MvPolynomial Pair4 K}
    (hMA : IsMA P₀) (hHom : P₀.IsHomogeneous d₀) (hP₀_1 : MvPolynomial.eval (fun _ ↦ 1) P₀ = 0)
    (hm₀_min : ∀ m ∈ (eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀).support,
      m₀ ≤ m.sum (fun _ k ↦ k)) :
    let P₁ := eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀
    let Q := wPart (fun _ : Pair4 ↦ 1) m₀ P₁
    MvPolynomial.eval (fun _ ↦ (1 : K)) Q = 0 ∧
    (2 ≤ m₀ → ∀ p : Pair4, MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p Q) = 0) ∧
    (3 ≤ m₀ → ∀ p q : Pair4, p ≠ q → MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (pderiv q Q)) = 0) := by
  intro P₁ Q
  have hP₁_MA : IsMA P₁ := by simpa [P₁] using isMA_eval₂_shift1_subset (fun _ : Pair4 ↦ true) hMA
  -- Key scaling identity: for any `c ≠ -1` and `δ : Pair4 → K`, the polynomial
  -- `g(t) := eval₂ Polynomial.C (fun p ↦ C c + C (δ p) * X) P₁` has `coeff r g = 0` for all `r < m₀`!
  have hscale_zero (c : K) (hc : c ≠ -1) (δ : Pair4 → K) (r : ℕ) (hr : r < m₀) :
      (eval₂ Polynomial.C (fun p : Pair4 ↦ Polynomial.C c + Polynomial.C (δ p) * Polynomial.X) P₁).coeff r = 0 := by
    have ha : 1 + c ≠ 0 := fun h ↦ hc (by linear_combination h)
    let g₁ : Polynomial K := eval₂ Polynomial.C (fun p : Pair4 ↦ Polynomial.C c + Polynomial.C (δ p) * Polynomial.X) P₁
    let g₂ : Polynomial K := Polynomial.C ((1 + c) ^ d₀) *
      eval₂ Polynomial.C (fun p : Pair4 ↦ Polynomial.C (δ p / (1 + c)) * Polynomial.X) P₁
    have hg_eq : g₁ = g₂ := by
      refine Polynomial.funext fun t ↦ ?_
      dsimp only [g₁, g₂, P₁]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hev1 : Polynomial.eval t (eval₂ Polynomial.C (fun p : Pair4 ↦ Polynomial.C c + Polynomial.C (δ p) * Polynomial.X)
            (eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀)) =
          MvPolynomial.eval (fun p ↦ (1 + c) + δ p * t) P₀ := by
        rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
        have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
        rw [hid]
        change MvPolynomial.eval (fun i ↦ Polynomial.evalRingHom t (Polynomial.C c + Polynomial.C (δ i) * Polynomial.X))
          (eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀) = _
        rw [MvPolynomial.eval_eval₂]
        have hid2 : (MvPolynomial.eval (fun i : Pair4 ↦ Polynomial.evalRingHom t (Polynomial.C c + Polynomial.C (δ i) * Polynomial.X))).comp C = RingHom.id K := by ext x; simp
        rw [hid2]; change MvPolynomial.eval _ P₀ = _
        refine congrArg (fun f ↦ MvPolynomial.eval f P₀) (funext fun p ↦ ?_); simp; ring
      have hev2 : Polynomial.eval t (eval₂ Polynomial.C (fun p : Pair4 ↦ Polynomial.C (δ p / (1 + c)) * Polynomial.X)
            (eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀)) =
          MvPolynomial.eval (fun p ↦ 1 + (δ p / (1 + c)) * t) P₀ := by
        rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
        have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
        rw [hid]
        change MvPolynomial.eval (fun i ↦ Polynomial.evalRingHom t (Polynomial.C (δ i / (1 + c)) * Polynomial.X))
          (eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀) = _
        rw [MvPolynomial.eval_eval₂]
        have hid2 : (MvPolynomial.eval (fun i : Pair4 ↦ Polynomial.evalRingHom t (Polynomial.C (δ i / (1 + c)) * Polynomial.X))).comp C = RingHom.id K := by ext x; simp
        rw [hid2]; change MvPolynomial.eval _ P₀ = _
        refine congrArg (fun f ↦ MvPolynomial.eval f P₀) (funext fun p ↦ ?_); simp
      rw [hev1, hev2]
      have hsc : (fun p : Pair4 ↦ (1 + c) + δ p * t) = (1 + c) • (fun p : Pair4 ↦ 1 + (δ p / (1 + c)) * t) := by
        funext p; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha]
      rw [hsc, eval_smul_of_isHomogeneous hHom]
    change g₁.coeff r = 0
    rw [hg_eq, Polynomial.coeff_C_mul]
    have hcoeff_r : (eval₂ Polynomial.C (fun p : Pair4 ↦ Polynomial.C (δ p / (1 + c)) * Polynomial.X) P₁).coeff r =
        MvPolynomial.eval (fun p ↦ δ p / (1 + c)) (wPart (fun _ ↦ 1) r P₁) := by
      simpa using coeff_eval₂_poly_wt (fun _ : Pair4 ↦ 1) P₁ (fun p ↦ δ p / (1 + c)) r
    rw [hcoeff_r]
    have hw0 : wPart (fun _ : Pair4 ↦ 1) r P₁ = 0 := by
      ext m; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero]
      split_ifs with hdeg
      · by_contra hne
        have hmin := hm₀_min m (MvPolynomial.mem_support_iff.mpr hne)
        simp only [one_mul] at hdeg; omega
      · rfl
    rw [hw0, map_zero, mul_zero]
  -- Helper: `pderiv` commutes with `wPart (fun _ ↦ 1)` (shifting degree by `-1`)!
  have hcoeff_const (R : MvPolynomial Pair4 K) (k : ℕ) :
      (eval₂ Polynomial.C (fun _ : Pair4 ↦ Polynomial.X) R).coeff k =
        MvPolynomial.eval (fun _ ↦ (1 : K)) (wPart (fun _ ↦ 1) k R) := by
    simpa using coeff_eval₂_poly_wt (fun _ : Pair4 ↦ 1) R (fun _ ↦ (1 : K)) k
  have hpderiv_wPart (p : Pair4) (R : MvPolynomial Pair4 K) (k : ℕ) (hk : 1 ≤ k) :
      wPart (fun _ : Pair4 ↦ 1) (k - 1) (pderiv p R) = pderiv p (wPart (fun _ : Pair4 ↦ 1) k R) := by
    ext m; rw [coeff_wPart, coeff_pderiv, coeff_pderiv, coeff_wPart]
    have hsum_add : (m + Finsupp.single p 1).sum (fun _ d ↦ 1 * d) = m.sum (fun _ d ↦ 1 * d) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
        Finsupp.sum_single_index (mul_zero _), mul_one]
    rw [hsum_add]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · simp
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `eval 1 Q = 0` from `P₁(const c) = 0` for all `c`!
    have hpoly0 : eval₂ Polynomial.C (fun _ : Pair4 ↦ Polynomial.X) P₁ = 0 := by
      refine Polynomial.funext fun c ↦ ?_
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id K := by ext x; simp
      rw [hid]; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X]
      change MvPolynomial.eval (fun _ ↦ c) P₁ = 0
      dsimp only [P₁]; rw [MvPolynomial.eval_eval₂]
      have hid2 : (MvPolynomial.eval (fun _ : Pair4 ↦ c)).comp C = RingHom.id K := by ext x; simp
      rw [hid2]; simp only [map_add, map_one, eval_X]
      change MvPolynomial.eval (fun _ ↦ 1 + c) P₀ = 0
      have hsc : (fun _ : Pair4 ↦ (1 + c : K)) = (1 + c) • (fun _ : Pair4 ↦ (1 : K)) := by funext _; simp
      rw [hsc, eval_smul_of_isHomogeneous hHom, hP₀_1, mul_zero]
    have := congrArg (fun f : Polynomial K ↦ f.coeff m₀) hpoly0
    rw [hcoeff_const, Polynomial.coeff_zero] at this; exact this
  · -- Part 2: `2 ≤ m₀ → ∀ p, eval 1 (pderiv p Q) = 0`!
    intro hm2 p
    have hpderiv_prod_notMem (a : Pair4) (U : Finset Pair4) (ha : a ∉ U) :
        pderiv a (∏ r ∈ U, (X r : MvPolynomial Pair4 K)) = 0 := by
      induction U using Finset.induction_on with
      | empty => simp
      | insert b t hbt ih =>
        have hab : a ≠ b := fun h ↦ ha (h ▸ Finset.mem_insert_self b t)
        have hat : a ∉ t := fun h ↦ ha (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hbt, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (Ne.symm hab),
          ih hat, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
    have hpderiv_prod_mem (a : Pair4) (U : Finset Pair4) (ha : a ∈ U) :
        pderiv a (∏ r ∈ U, (X r : MvPolynomial Pair4 K)) = ∏ r ∈ U.erase a, X r := by
      rw [← Finset.mul_prod_erase U _ ha, Derivation.leibniz, pderiv_X_self,
        hpderiv_prod_notMem a (U.erase a) (Finset.notMem_erase a U), smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
    have hpoly0 : eval₂ Polynomial.C (fun _ : Pair4 ↦ Polynomial.X) (pderiv p P₁) = 0 := by
      refine poly_eq_zero_of_eval_ne_neg_one _ fun c hc ↦ ?_
      have h1 := hscale_zero c hc (Pi.single p 1) 1 (by omega)
      -- Since `P₁` is multiaffine, `[t^1] P₁(const c + t * e_p) = (pderiv p P₁)(const c)`!
      have hlin : (eval₂ Polynomial.C (fun q : Pair4 ↦ Polynomial.C c + Polynomial.C ((Pi.single p (1 : K) : Pair4 → K) q) * Polynomial.X) P₁).coeff 1 =
          MvPolynomial.eval (fun _ ↦ c) (pderiv p P₁) := by
        conv_lhs => rw [isMA_eq_sum_finset hP₁_MA]
        conv_rhs => rw [isMA_eq_sum_finset hP₁_MA]
        rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [eval₂_mul, eval₂_C, eval₂_prod, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C]
        by_cases hpS : p ∈ S
        · have hpe : (∏ q ∈ S, eval₂ Polynomial.C (fun q' : Pair4 ↦ Polynomial.C c + Polynomial.C ((Pi.single p (1 : K) : Pair4 → K) q') * Polynomial.X) (X q)) =
              (Polynomial.C c + Polynomial.X) * Polynomial.C (c ^ (S.erase p).card) := by
            rw [← Finset.mul_prod_erase S _ hpS, eval₂_X, Pi.single_eq_same, map_one, one_mul]
            congr 1
            calc ∏ q ∈ S.erase p, eval₂ Polynomial.C (fun q' : Pair4 ↦ Polynomial.C c + Polynomial.C ((Pi.single p (1 : K) : Pair4 → K) q') * Polynomial.X) (X q)
                = ∏ q ∈ S.erase p, Polynomial.C c := Finset.prod_congr rfl fun q hq ↦ by
                  rw [eval₂_X, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hq), map_zero, zero_mul, add_zero]
              _ = Polynomial.C (c ^ (S.erase p).card) := by rw [Finset.prod_const, map_pow]
          rw [hpe, ← mul_assoc, mul_comm (Polynomial.C (P₁.coeff (indFS S))), mul_assoc,
            mul_comm (Polynomial.C c + Polynomial.X), ← map_mul,
            Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
          simp only [one_ne_zero, ↓reduceIte, zero_add, mul_one]
          rw [hpderiv_prod_mem p S hpS, map_prod]; simp [Finset.prod_const, mul_comm]
        · have hpe : (∏ q ∈ S, eval₂ Polynomial.C (fun q' : Pair4 ↦ Polynomial.C c + Polynomial.C ((Pi.single p (1 : K) : Pair4 → K) q') * Polynomial.X) (X q)) =
              Polynomial.C (c ^ S.card) := by
            calc ∏ q ∈ S, eval₂ Polynomial.C (fun q' : Pair4 ↦ Polynomial.C c + Polynomial.C ((Pi.single p (1 : K) : Pair4 → K) q') * Polynomial.X) (X q)
                = ∏ q ∈ S, Polynomial.C c := Finset.prod_congr rfl fun q hq ↦ by
                  have hqp : q ≠ p := fun h ↦ hpS (h ▸ hq)
                  rw [eval₂_X, Pi.single_eq_of_ne hqp, map_zero, zero_mul, add_zero]
              _ = Polynomial.C (c ^ S.card) := by rw [Finset.prod_const, map_pow]
          rw [hpe, ← map_mul, Polynomial.coeff_C, if_neg one_ne_zero, hpderiv_prod_notMem p S hpS, map_zero, mul_zero]
      rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id K := by ext x; simp
      rw [hid]; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X]
      change MvPolynomial.eval (fun _ ↦ c) (pderiv p P₁) = 0
      rw [← hlin]; exact h1
    have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff (m₀ - 1)) hpoly0
    rw [hcoeff_const, hpderiv_wPart p P₁ m₀ (by omega), Polynomial.coeff_zero] at hcoeff
    exact hcoeff
  · -- Part 3: `3 ≤ m₀ → ∀ p ≠ q, eval 1 (pderiv p (pderiv q Q)) = 0`!
    intro hm3 p q hpq
    have hpderiv_prod_notMem (a : Pair4) (U : Finset Pair4) (ha : a ∉ U) :
        pderiv a (∏ r ∈ U, (X r : MvPolynomial Pair4 K)) = 0 := by
      induction U using Finset.induction_on with
      | empty => simp
      | insert b t hbt ih =>
        have hab : a ≠ b := fun h ↦ ha (h ▸ Finset.mem_insert_self b t)
        have hat : a ∉ t := fun h ↦ ha (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hbt, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (Ne.symm hab),
          ih hat, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
    have hpderiv_prod_mem (a : Pair4) (U : Finset Pair4) (ha : a ∈ U) :
        pderiv a (∏ r ∈ U, (X r : MvPolynomial Pair4 K)) = ∏ r ∈ U.erase a, X r := by
      rw [← Finset.mul_prod_erase U _ ha, Derivation.leibniz, pderiv_X_self,
        hpderiv_prod_notMem a (U.erase a) (Finset.notMem_erase a U), smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
    have hpoly0 : eval₂ Polynomial.C (fun _ : Pair4 ↦ Polynomial.X) (pderiv p (pderiv q P₁)) = 0 := by
      refine poly_eq_zero_of_eval_ne_neg_one _ fun c hc ↦ ?_
      let δ : Pair4 → K := fun r ↦ if r = p ∨ r = q then 1 else 0
      have h2 := hscale_zero c hc δ 2 (by omega)
      have hquad : (eval₂ Polynomial.C (fun r : Pair4 ↦ Polynomial.C c + Polynomial.C (δ r) * Polynomial.X) P₁).coeff 2 =
          MvPolynomial.eval (fun _ ↦ c) (pderiv p (pderiv q P₁)) := by
        conv_lhs => rw [isMA_eq_sum_finset hP₁_MA]
        conv_rhs => rw [isMA_eq_sum_finset hP₁_MA]
        rw [eval₂_sum, Polynomial.finsetSum_coeff, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [eval₂_mul, eval₂_C, eval₂_prod]
        have hpd_C (R : MvPolynomial Pair4 K) : pderiv p (pderiv q (C (P₁.coeff (indFS S)) * R)) =
            C (P₁.coeff (indFS S)) * pderiv p (pderiv q R) := by
          rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
            Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
        rw [hpd_C, map_mul, eval_C]
        by_cases hboth : p ∈ S ∧ q ∈ S
        · obtain ⟨hpS, hqS⟩ := hboth
          have hp_er : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hpq, hpS⟩
          have hpe : (∏ r ∈ S, eval₂ Polynomial.C (fun r' : Pair4 ↦ Polynomial.C c + Polynomial.C (δ r') * Polynomial.X) (X r)) =
              (Polynomial.C c + Polynomial.X) * (Polynomial.C c + Polynomial.X) *
                Polynomial.C (c ^ ((S.erase q).erase p).card) := by
            rw [← Finset.mul_prod_erase S _ hqS, ← Finset.mul_prod_erase (S.erase q) _ hp_er,
              eval₂_X, eval₂_X, ← mul_assoc]
            have hdq : δ q = 1 := by simp [δ]
            have hdp : δ p = 1 := by simp [δ]
            rw [hdq, hdp, map_one, one_mul]
            congr 1
            calc ∏ r ∈ (S.erase q).erase p, eval₂ Polynomial.C (fun r' : Pair4 ↦ Polynomial.C c + Polynomial.C (δ r') * Polynomial.X) (X r)
                = ∏ r ∈ (S.erase q).erase p, Polynomial.C c := Finset.prod_congr rfl fun r hr ↦ by
                  have hrp : r ≠ p := Finset.ne_of_mem_erase hr
                  have hrq : r ≠ q := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
                  rw [eval₂_X]; simp [δ, hrp, hrq]
              _ = Polynomial.C (c ^ ((S.erase q).erase p).card) := by rw [Finset.prod_const, map_pow]
          rw [hpe, show Polynomial.C (P₁.coeff (indFS S)) *
              ((Polynomial.C c + Polynomial.X) * (Polynomial.C c + Polynomial.X) * Polynomial.C (c ^ ((S.erase q).erase p).card)) =
              Polynomial.C (P₁.coeff (indFS S) * c ^ ((S.erase q).erase p).card) *
              (Polynomial.C (c * c) + Polynomial.C (2 * c) * Polynomial.X + Polynomial.X ^ 2) by
              simp only [map_mul, map_ofNat]; ring]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow]
          simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add,
            show (2 : ℕ) - 1 ≠ 0 by decide, mul_zero, mul_one]
          rw [hpderiv_prod_mem q S hqS, hpderiv_prod_mem p (S.erase q) hp_er, map_prod]
          simp [Finset.prod_const]
        · -- At least one of `p, q` is missing from `S`, so the product has `X`-degree `≤ 1` and `pderiv p (pderiv q _) = 0`!
          have hpd0 : pderiv p (pderiv q (∏ r ∈ S, (X r : MvPolynomial Pair4 K))) = 0 := by
            by_cases hqS : q ∈ S
            · have hpS : p ∉ S := fun h ↦ hboth ⟨h, hqS⟩
              rw [hpderiv_prod_mem q S hqS, hpderiv_prod_notMem p (S.erase q) (fun h ↦ hpS (Finset.mem_of_mem_erase h))]
            · rw [hpderiv_prod_notMem q S hqS, map_zero]
          rw [hpd0, map_zero, mul_zero]
          have hdeg_le : (∏ r ∈ S, eval₂ Polynomial.C (fun r' : Pair4 ↦ Polynomial.C c + Polynomial.C (δ r') * Polynomial.X) (X r)).natDegree ≤ 1 := by
            by_cases hqS : q ∈ S
            · have hpS : p ∉ S := fun h ↦ hboth ⟨h, hqS⟩
              rw [← Finset.mul_prod_erase S _ hqS, eval₂_X]
              have hdq : δ q = 1 := by simp [δ]
              rw [hdq, map_one, one_mul]
              have hrest : (∏ r ∈ S.erase q, eval₂ Polynomial.C (fun r' : Pair4 ↦ Polynomial.C c + Polynomial.C (δ r') * Polynomial.X) (X r)) =
                  Polynomial.C (c ^ (S.erase q).card) := by
                calc ∏ r ∈ S.erase q, _ = ∏ r ∈ S.erase q, Polynomial.C c := Finset.prod_congr rfl fun r hr ↦ by
                      have hrq : r ≠ q := Finset.ne_of_mem_erase hr
                      have hrp : r ≠ p := fun h ↦ hpS (h ▸ Finset.mem_of_mem_erase hr)
                      rw [eval₂_X]; simp [δ, hrp, hrq]
                  _ = Polynomial.C (c ^ (S.erase q).card) := by rw [Finset.prod_const, map_pow]
              rw [hrest]
              exact (Polynomial.natDegree_mul_le).trans (by
                rw [Polynomial.natDegree_C, add_zero]
                exact (Polynomial.natDegree_add_le _ _).trans (by simp))
            · by_cases hpS : p ∈ S
              · rw [← Finset.mul_prod_erase S _ hpS, eval₂_X]
                have hdp : δ p = 1 := by simp [δ]
                rw [hdp, map_one, one_mul]
                have hrest : (∏ r ∈ S.erase p, eval₂ Polynomial.C (fun r' : Pair4 ↦ Polynomial.C c + Polynomial.C (δ r') * Polynomial.X) (X r)) =
                    Polynomial.C (c ^ (S.erase p).card) := by
                  calc ∏ r ∈ S.erase p, _ = ∏ r ∈ S.erase p, Polynomial.C c := Finset.prod_congr rfl fun r hr ↦ by
                        have hrp : r ≠ p := Finset.ne_of_mem_erase hr
                        have hrq : r ≠ q := fun h ↦ hqS (h ▸ Finset.mem_of_mem_erase hr)
                        rw [eval₂_X]; simp [δ, hrp, hrq]
                    _ = Polynomial.C (c ^ (S.erase p).card) := by rw [Finset.prod_const, map_pow]
                rw [hrest]
                exact (Polynomial.natDegree_mul_le).trans (by
                  rw [Polynomial.natDegree_C, add_zero]
                  exact (Polynomial.natDegree_add_le _ _).trans (by simp))
              · have hrest : (∏ r ∈ S, eval₂ Polynomial.C (fun r' : Pair4 ↦ Polynomial.C c + Polynomial.C (δ r') * Polynomial.X) (X r)) =
                    Polynomial.C (c ^ S.card) := by
                  calc ∏ r ∈ S, _ = ∏ r ∈ S, Polynomial.C c := Finset.prod_congr rfl fun r hr ↦ by
                        have hrp : r ≠ p := fun h ↦ hpS (h ▸ hr)
                        have hrq : r ≠ q := fun h ↦ hqS (h ▸ hr)
                        rw [eval₂_X]; simp [δ, hrp, hrq]
                    _ = Polynomial.C (c ^ S.card) := by rw [Finset.prod_const, map_pow]
                rw [hrest, Polynomial.natDegree_C]; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id K := by ext x; simp
      rw [hid]; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X]
      change MvPolynomial.eval (fun _ ↦ c) (pderiv p (pderiv q P₁)) = 0
      rw [← hquad]; exact h2
    have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff (m₀ - 2)) hpoly0
    rw [hcoeff_const] at hcoeff
    have h1 := hpderiv_wPart p (pderiv q P₁) (m₀ - 1) (by omega)
    have h2 := hpderiv_wPart q P₁ m₀ (by omega)
    rw [show m₀ - 1 - 1 = m₀ - 2 by omega] at h1
    rw [h1, h2, Polynomial.coeff_zero] at hcoeff
    exact hcoeff

/-- Lowest `t`-degree extraction for `eval₂ Polynomial.C`: if `f u` has `coeff k = 0` for `k < wt u` and `P` has
min `wt`-degree `≥ k₀`, then `coeff k₀` of `eval₂ C f P` equals `eval (fun u ↦ (f u).coeff (wt u)) (wPart wt k₀ P)`! -/
private lemma coeff_eval₂_poly_of_min_wdeg {σ : Type*} (wt : σ → ℕ) (k₀ : ℕ)
    (P : MvPolynomial σ K) (hmin : ∀ m ∈ P.support, k₀ ≤ m.sum (fun u d ↦ wt u * d))
    (f : σ → Polynomial K) (hf : ∀ u k, k < wt u → (f u).coeff k = 0) :
    (eval₂ Polynomial.C f P).coeff k₀ =
      MvPolynomial.eval (fun u ↦ (f u).coeff (wt u)) (wPart wt k₀ P) := by
  classical
  have hpow_min (u : σ) (d : ℕ) :
      (∀ k < wt u * d, ((f u) ^ d).coeff k = 0) ∧ ((f u) ^ d).coeff (wt u * d) = (f u).coeff (wt u) ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, pow_succ, mul_add, mul_one]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < wt u * d
        · rw [ih.1 ab.1 h1, zero_mul]
        · rw [hf u ab.2 (by omega), mul_zero]
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (wt u * d, wt u)]
        · rw [ih.2]
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 < wt u * d
          · rw [ih.1 ab.1 h1, zero_mul]
          · by_cases h2 : ab.2 < wt u
            · rw [hf u ab.2 h2, mul_zero]
            · exact False.elim (hne (Prod.ext (by omega) (by omega)))
        · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  have hprod_min (m : σ →₀ ℕ) :
      (∀ k < m.sum (fun u d ↦ wt u * d), (m.prod fun u d ↦ (f u) ^ d).coeff k = 0) ∧
      (m.prod fun u d ↦ (f u) ^ d).coeff (m.sum fun u d ↦ wt u * d) =
        m.prod fun u d ↦ ((f u).coeff (wt u)) ^ d := by
    induction m using Finsupp.induction with
    | zero => simp
    | single_add u d m hu hd ih =>
      have hp1 : (Finsupp.single u d).prod (fun x e ↦ (f x) ^ e) = (f u) ^ d :=
        Finsupp.prod_single_index (pow_zero _)
      have hp2 : (Finsupp.single u d).prod (fun x e ↦ ((f x).coeff (wt x)) ^ e) = ((f u).coeff (wt u)) ^ d :=
        Finsupp.prod_single_index (pow_zero _)
      have hs1 : (Finsupp.single u d).sum (fun x e ↦ wt x * e) = wt u * d :=
        Finsupp.sum_single_index (mul_zero _)
      have hs_add : (Finsupp.single u d + m).sum (fun u d ↦ wt u * d) = wt u * d + m.sum (fun u d ↦ wt u * d) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _), hs1]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp1,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp2, hs_add]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < wt u * d
        · rw [(hpow_min u d).1 ab.1 h1, zero_mul]
        · rw [ih.1 ab.2 (by omega), mul_zero]
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (wt u * d, m.sum fun u d ↦ wt u * d)]
        · rw [(hpow_min u d).2, ih.2]
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 < wt u * d
          · rw [(hpow_min u d).1 ab.1 h1, zero_mul]
          · by_cases h2 : ab.2 < m.sum fun u d ↦ wt u * d
            · rw [ih.1 ab.2 h2, mul_zero]
            · exact False.elim (hne (Prod.ext (by omega) (by omega)))
        · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [eval₂_sum, Polynomial.finsetSum_coeff]
  unfold wPart; rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval₂_monomial, Polynomial.coeff_C_mul]
  have hge := hmin m hm
  by_cases heq : m.sum (fun u d ↦ wt u * d) = k₀
  · rw [if_pos heq, ← heq, (hprod_min m).2, eval_monomial]
  · rw [if_neg heq, (hprod_min m).1 k₀ (by omega), mul_zero]

/-- Master Section 4 Theorem (`G_all_faces_class`):
For ANY nonzero multiaffine homogeneous `P₀ : MvPolynomial Pair4 K` of degree `1 ≤ d₀ ≤ 5` with
`MvPolynomial.eval (fun _ ↦ 1) P₀ = 0`, and ANY multiaffine `G : MvPolynomial (Fin 4 ⊕ Fin 4) K`
which is weighted-homogeneous of degree `D` (`wt(inl q) = 1`, `wt(inr q) = d₀`) satisfying:
- `hinv : ∀ i : Fin 5, upperDy P₀ G i = upperDy P₀ G 0`
- `hconst : ∀ (c : K) (Z : Fin 4 → K), MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G = 0`
EITHER `G = 0`, OR `d₀ = 1` and `∃ lam μ : K, lam ≠ 0 ∧ μ ≠ 0 ∧ P₀ = C lam * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) ∧ G = C μ * gExcLinear lam`! -/
theorem G_all_faces_class [CharZero K] {d₀ D : ℕ} (hd1 : 1 ≤ d₀) (hd5 : d₀ ≤ 5)
    {P₀ : MvPolynomial Pair4 K} (hP₀_ne : P₀ ≠ 0) (hMA_P : IsMA P₀) (hHom_P : P₀.IsHomogeneous d₀)
    (hP₀_1 : MvPolynomial.eval (fun _ ↦ 1) P₀ = 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA_G : IsMA G)
    (hHom_G : ∀ m ∈ G.support, m.sum (fun u k ↦ (match u with | Sum.inl _ => 1 | Sum.inr _ => d₀) * k) = D)
    (hinv : ∀ i : Fin 5, upperDy P₀ G i = upperDy P₀ G 0)
    (hconst : ∀ (c : K) (Z : Fin 4 → K), MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G = 0) :
    G = 0 ∨ (d₀ = 1 ∧ ∃ lam μ : K, lam ≠ 0 ∧ μ ≠ 0 ∧
      P₀ = C lam * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) ∧ G = C μ * gExcLinear lam) := by
  have hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap P₀ k i) G = 0 :=
    fun k i hki ↦ eval₂_starCMap_eq_zero_of_upperDy_eq hconst (fun a b ↦ (hinv a).trans (hinv b).symm) hki
  -- Helper: any homogeneous degree-1 polynomial on `Pair4` equals `linP0 c`!
  have hdeg1_eq (R : MvPolynomial Pair4 K) (hH : R.IsHomogeneous 1) :
      R = linP0 (fun p ↦ R.coeff (Finsupp.single p 1)) := by
    ext m; unfold linP0; rw [coeff_sum]
    by_cases hm : m ∈ R.support
    · have h1 : m.sum (fun _ d ↦ d) = 1 := by
        have h := hH (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply] at h; simpa using h
      obtain ⟨p, hp⟩ : ∃ p : Pair4, m = Finsupp.single p 1 := by
        have hmne0 : m ≠ 0 := fun h0 ↦ by rw [h0] at h1; simp at h1
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hmne0
        have hmp : 1 ≤ m p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hle : m p ≤ m.sum (fun _ d ↦ d) :=
          Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hp
        have hmp1 : m p = 1 := by omega
        refine ⟨p, ?_⟩; ext q
        by_cases hqp : q = p
        · subst hqp; simp [hmp1]
        · rw [Finsupp.single_eq_of_ne hqp]
          by_contra hq0
          have hqmem : q ∈ m.support := Finsupp.mem_support_iff.mpr hq0
          have hsum2 : m p + m q ≤ m.sum (fun _ d ↦ d) := by
            have hsub : ({p, q} : Finset Pair4) ⊆ m.support := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hp
              · rw [Finset.mem_singleton.mp hx']; exact hqmem
            calc m p + m q = ∑ x ∈ ({p, q} : Finset Pair4), m x := by rw [Finset.sum_pair (Ne.symm hqp)]
              _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum_of_subset hsub
          omega
      subst hp
      rw [Finset.sum_eq_single p]
      · rw [C_mul_X_eq_monomial, coeff_monomial, if_pos rfl]
      · intro q _ hqp; rw [C_mul_X_eq_monomial, coeff_monomial, if_neg]
        intro hEq; apply hqp
        have := congrArg (fun f : Pair4 →₀ ℕ ↦ f q) hEq; simp [Finsupp.single_apply] at this
        exact this.symm
      · intro h; exact False.elim (h (Finset.mem_univ p))
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [C_mul_X_eq_monomial, coeff_monomial]
      split_ifs with hEq
      · exact MvPolynomial.notMem_support_iff.mp (hEq ▸ hm)
      · rfl
  -- Branch 1: `d₀ = 1` → apply `star_c_class_linear` directly to `(P₀, G)`!
  by_cases hd01 : d₀ = 1
  · subst hd01
    let c : Pair4 → K := fun p ↦ P₀.coeff (Finsupp.single p 1)
    have hP₀_lin : P₀ = linP0 c := hdeg1_eq P₀ hHom_P
    have hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0 := by
      have h := hP₀_1; rw [hP₀_lin] at h; unfold linP0 at h
      have huniv : (Finset.univ : Finset Pair4) = {p01, p02, p03, p12, p13, p23} := by decide
      rw [huniv] at h; simp [add_assoc] at h; linear_combination h
    have hne : ∃ p : Pair4, c p ≠ 0 := by
      by_contra hall; push Not at hall; apply hP₀_ne
      rw [hP₀_lin]; unfold linP0; exact Finset.sum_eq_zero fun p _ ↦ by simp [hall p]
    rw [hP₀_lin] at hvan
    rcases star_c_class_linear hsum hne hMA_G hvan with hG0 | ⟨h02, h03, h12, h13, h23, h01, μ, hG⟩
    · exact Or.inl hG0
    · by_cases hμ : μ = 0
      · left; rw [hG, hμ, C_0, zero_mul]
      · right; refine ⟨rfl, c p01, μ, h01, hμ, ?_, hG⟩
        rw [hP₀_lin]; unfold linP0
        have huniv : (Finset.univ : Finset Pair4) = {p01, p02, p03, p12, p13, p23} := by decide
        rw [huniv]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show p01 ≠ p02 by decide, show p01 ≠ p03 by decide, show p01 ≠ p12 by decide,
          show p01 ≠ p13 by decide, show p01 ≠ p23 by decide, show p02 ≠ p03 by decide,
          show p02 ≠ p12 by decide, show p02 ≠ p13 by decide, show p02 ≠ p23 by decide,
          show p03 ≠ p12 by decide, show p03 ≠ p13 by decide, show p03 ≠ p23 by decide,
          show p12 ≠ p13 by decide, show p12 ≠ p23 by decide, show p13 ≠ p23 by decide,
          or_self, not_false_eq_true, h02, h03, h12, h13, h23, C_0, zero_mul, add_zero, zero_add, map_neg]
        change C (c p01) * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h + -(C (c p01)) * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = C (c p01) * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h); ring
  -- Branch 2: `2 ≤ d₀ ≤ 5` → prove `G = 0` via Taylor shift `(P₁, G₁)` and `m₀ ∈ {1, 2, 3}`!
  left; by_contra hG_ne
  let P₁ : MvPolynomial Pair4 K := eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0; apply hP₀_ne
    have hi : eval₂ C (fun p : Pair4 ↦ X p - (1 : MvPolynomial Pair4 K)) P₁ = P₀ := by
      dsimp only [P₁]; rw [eval₂_C_eval₂_C_h]
      have hid : (fun p : Pair4 ↦ eval₂ C (fun p' : Pair4 ↦ X p' - (1 : MvPolynomial Pair4 K)) (1 + X p)) = X := by
        funext p; simp
      rw [hid, eval₂_C_X_eq_id]
    rw [h0, eval₂_zero] at hi; exact hi.symm
  have hP₁_MA : IsMA P₁ := by simpa [P₁] using isMA_eval₂_shift1_subset (fun _ : Pair4 ↦ true) hMA_P
  have hP₁_0 : P₁.coeff 0 = 0 := by
    have h0 : P₁.coeff 0 = MvPolynomial.eval 0 P₁ := by
      have := congrArg (fun φ : MvPolynomial Pair4 K →+* K ↦ φ P₁) MvPolynomial.eval_zero
      exact this.symm
    rw [h0]; dsimp only [P₁]; rw [MvPolynomial.eval_eval₂]
    have hid : (MvPolynomial.eval (0 : Pair4 → K)).comp C = RingHom.id K := by ext c; simp
    rw [hid]; simp only [map_add, map_one, eval_X, Pi.zero_apply, add_zero]
    exact hP₀_1
  let m₀ : ℕ := P₁.support.inf' (MvPolynomial.support_nonempty.mpr hP₁_ne) (fun m ↦ m.sum (fun _ k ↦ k))
  have hm₀_min : ∀ m ∈ P₁.support, m₀ ≤ m.sum (fun _ k ↦ k) := fun m hm ↦ Finset.inf'_le _ hm
  obtain ⟨m_minP, hm_minP_mem, hm_minP_eq⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hP₁_ne) (fun m ↦ m.sum (fun _ k ↦ k))
  have hm₀_ge1 : 1 ≤ m₀ := by
    by_contra hlt
    have hm0 : m₀ = 0 := by omega
    have hsum0 : m_minP.sum (fun _ k ↦ k) = 0 := hm_minP_eq.symm.trans hm0
    have hmeq0 : m_minP = 0 := by
      ext p; by_contra hp
      have hppos : 1 ≤ m_minP p := Nat.pos_of_ne_zero hp
      have hle : m_minP p ≤ ∑ x ∈ m_minP.support, m_minP x :=
        Finset.single_le_sum (f := fun x ↦ m_minP x) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hp)
      rw [Finsupp.sum] at hsum0; omega
    exact MvPolynomial.mem_support_iff.mp hm_minP_mem (hmeq0 ▸ hP₁_0)
  have hm₀_le3 : m₀ ≤ 3 := minDeg_shift1_le_three hP₀_ne hMA_P hHom_P hm₀_min
  let Q : MvPolynomial Pair4 K := wPart (fun _ : Pair4 ↦ 1) m₀ P₁
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun R : MvPolynomial Pair4 K ↦ R.coeff m_minP) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_wPart, if_pos (by simpa [one_mul] using hm_minP_eq.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp hm_minP_mem hc
  have hQ_MA : IsMA Q := isMA_wPart (fun _ ↦ 1) m₀ hP₁_MA
  have hQ_Hom : Q.IsHomogeneous m₀ := fun m hne ↦ by
    rw [coeff_wPart] at hne
    split_ifs at hne with hdeg
    · simpa [Finsupp.weight_apply, one_mul] using hdeg
    · exact False.elim (hne rfl)
  have hQ_ti := shift1_wPart_ti hMA_P hHom_P hP₀_1 hm₀_min
  -- Now shift `G`: `G₁(δs, Z) := G(1 + δs, Z)` and take min `wt1`-degree part `G_low`!
  let G₁ : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
    eval₂ C (Sum.elim (fun q ↦ (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X (Sum.inl q)) (fun q ↦ X (Sum.inr q))) G
  have hG₁_ne : G₁ ≠ 0 := by
    intro h0; apply hG_ne
    have hi : eval₂ C (Sum.elim (fun q ↦ X (Sum.inl q) - (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K)) (fun q ↦ X (Sum.inr q))) G₁ = G := by
      dsimp only [G₁]; rw [eval₂_C_eval₂_C_h]
      have hid : (fun u : Fin 4 ⊕ Fin 4 ↦ eval₂ C (Sum.elim (fun q ↦ X (Sum.inl q) - 1) (fun q ↦ X (Sum.inr q)))
          (Sum.elim (fun q ↦ (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X (Sum.inl q)) (fun q ↦ X (Sum.inr q)) u)) = X := by
        funext u; rcases u with q | q <;> simp
      rw [hid, eval₂_C_X_eq_id]
    rw [h0, eval₂_zero] at hi; exact hi.symm
  have hG₁_MA : IsMA G₁ := by
    have h := isMA_eval₂_shift1_subset (fun u : Fin 4 ⊕ Fin 4 ↦ match u with | Sum.inl _ => true | Sum.inr _ => false) hMA_G
    have heq : (fun u : Fin 4 ⊕ Fin 4 ↦ if (match u with | Sum.inl _ => true | Sum.inr _ => false) then (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X u else X u) =
        Sum.elim (fun q ↦ 1 + X (Sum.inl q)) (fun q ↦ X (Sum.inr q)) := by
      funext u; rcases u with q | q <;> rfl
    rw [heq] at h; exact h
  let wt1 : Fin 4 ⊕ Fin 4 → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ m₀)
  let k₀ : ℕ := G₁.support.inf' (MvPolynomial.support_nonempty.mpr hG₁_ne) (fun m ↦ m.sum (fun u d ↦ wt1 u * d))
  have hk₀_min : ∀ m ∈ G₁.support, k₀ ≤ m.sum (fun u d ↦ wt1 u * d) := fun m hm ↦ Finset.inf'_le _ hm
  obtain ⟨m_minG, hm_minG_mem, hm_minG_eq⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hG₁_ne) (fun m ↦ m.sum (fun u d ↦ wt1 u * d))
  let G_low : MvPolynomial (Fin 4 ⊕ Fin 4) K := wPart wt1 k₀ G₁
  have hGlow_ne : G_low ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff m_minG) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_wPart, if_pos hm_minG_eq.symm] at hc
    exact MvPolynomial.mem_support_iff.mp hm_minG_mem hc
  have hGlow_MA : IsMA G_low := isMA_wPart wt1 k₀ hG₁_MA
  -- Prove `hGlow_const`: `∀ c Z, eval (Sum.elim (const c) Z) G_low = 0`!
  have hGlow_const (c : K) (Z : Fin 4 → K) : MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G_low = 0 := by
    have hpoly0 : eval₂ Polynomial.C (fun u : Fin 4 ⊕ Fin 4 ↦
        Polynomial.C (Sum.elim (fun _ ↦ c) Z u) * Polynomial.X ^ (wt1 u)) G₁ = 0 := by
      refine Polynomial.funext fun t ↦ ?_
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
      rw [hid]; change MvPolynomial.eval _ G₁ = 0
      dsimp only [G₁]; rw [MvPolynomial.eval_eval₂]
      have hid2 : ∀ (v : Fin 4 ⊕ Fin 4 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext x; simp
      rw [hid2]; change MvPolynomial.eval _ G = 0
      have hfn : (fun s : Fin 4 ⊕ Fin 4 ↦ MvPolynomial.eval
          (fun i ↦ Polynomial.evalRingHom t (Polynomial.C (Sum.elim (fun _ ↦ c) Z i) * Polynomial.X ^ wt1 i))
          (Sum.elim (fun q ↦ (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X (Sum.inl q)) (fun q ↦ X (Sum.inr q)) s)) =
          Sum.elim (fun _ ↦ 1 + c * t) (fun q ↦ Z q * t ^ m₀) := by
        funext u; rcases u with q | q <;> simp [wt1]
      rw [hfn]; exact hconst (1 + c * t) (fun q ↦ Z q * t ^ m₀)
    have hc := congrArg (fun f : Polynomial K ↦ f.coeff k₀) hpoly0
    rw [coeff_eval₂_poly_wt, Polynomial.coeff_zero] at hc; exact hc
  -- Prove `hGlow_inv`: `∀ i, upperDy Q G_low i = upperDy Q G_low 0`!
  have hGlow_inv (i : Fin 5) : upperDy Q G_low i = upperDy Q G_low 0 := by
    refine MvPolynomial.funext fun e ↦ ?_
    let f_ed (j : Fin 5) : Fin 4 ⊕ Fin 4 → Polynomial K :=
      Sum.elim (fun q ↦ Polynomial.C (e (starEdge5 j q)) * Polynomial.X)
        (fun q ↦ eval₂ Polynomial.C (fun p ↦ Polynomial.C (e (upEdge5 (j.succAbove q) (pair4Comp p))) * Polynomial.X) P₁)
    have hf_eq (j : Fin 5) :
        eval₂ Polynomial.C (fun ed : Edge5 ↦ Polynomial.C (1 : K) + Polynomial.C (e ed) * Polynomial.X) (upperDy P₀ G j) =
        eval₂ Polynomial.C (f_ed j) G₁ := by
      refine Polynomial.funext fun t ↦ ?_
      rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
      rw [hid]; change MvPolynomial.eval _ (upperDy P₀ G j) = MvPolynomial.eval _ G₁
      unfold upperDy; dsimp only [G₁]
      rw [MvPolynomial.eval_eval₂, MvPolynomial.eval_eval₂]
      have hid_ed : ∀ (v : Edge5 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext x; simp
      have hid_s : ∀ (v : Fin 4 ⊕ Fin 4 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext x; simp
      have hid_p : ∀ (v : Pair4 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext x; simp
      rw [hid_ed, hid_s]; change MvPolynomial.eval _ G = MvPolynomial.eval _ G
      refine congrArg (fun g ↦ MvPolynomial.eval g G) (funext fun u ↦ ?_)
      rcases u with q | q
      · simp [f_ed]
      · simp only [Sum.elim_inr, f_ed, lowerZEdge5, eval_rename, eval_X]
        rw [MvPolynomial.hom_eval₂, hid]
        change MvPolynomial.eval _ P₀ = MvPolynomial.eval _ P₁
        dsimp only [P₁]; rw [MvPolynomial.eval_eval₂, hid_p]
        change MvPolynomial.eval _ P₀ = MvPolynomial.eval _ P₀
        refine congrArg (fun g ↦ MvPolynomial.eval g P₀) (funext fun p ↦ ?_); simp
    have hf_min (j : Fin 5) (u : Fin 4 ⊕ Fin 4) (k : ℕ) (hk : k < wt1 u) : (f_ed j u).coeff k = 0 := by
      rcases u with q | q
      · have hk0 : k = 0 := by dsimp [wt1] at hk; omega
        subst hk0; simp [f_ed]
      · dsimp only [wt1, Sum.elim_inr] at hk
        dsimp only [f_ed, Sum.elim_inr]
        have hc := coeff_eval₂_poly_wt (fun _ : Pair4 ↦ 1) P₁ (fun p ↦ e (upEdge5 (j.succAbove q) (pair4Comp p))) k
        simp only [pow_one] at hc; rw [hc]
        have hw0 : wPart (fun _ : Pair4 ↦ 1) k P₁ = 0 := by
          ext m; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero]
          split_ifs with hdeg
          · by_contra hne
            have hmin := hm₀_min m (MvPolynomial.mem_support_iff.mpr hne)
            simp only [one_mul] at hdeg; omega
          · rfl
        rw [hw0, map_zero]
    have hf_lead (j : Fin 5) :
        (fun u ↦ (f_ed j u).coeff (wt1 u)) =
        Sum.elim (fun q ↦ e (starEdge5 j q)) (fun q ↦ MvPolynomial.eval e (lowerZEdge5 Q (j.succAbove q))) := by
      funext u; rcases u with q | q
      · simp [f_ed, wt1]
      · simp only [Sum.elim_inr, f_ed, wt1, lowerZEdge5, eval_rename]
        have hc := coeff_eval₂_poly_wt (fun _ : Pair4 ↦ 1) P₁ (fun p ↦ e (upEdge5 (j.succAbove q) (pair4Comp p))) m₀
        simp only [pow_one] at hc; exact hc
    have heq := congrArg (fun R : MvPolynomial Edge5 K ↦
      (eval₂ Polynomial.C (fun ed : Edge5 ↦ Polynomial.C (1 : K) + Polynomial.C (e ed) * Polynomial.X) R).coeff k₀) (hinv i)
    rw [hf_eq i, hf_eq 0, coeff_eval₂_poly_of_min_wdeg wt1 k₀ G₁ hk₀_min (f_ed i) (hf_min i),
      coeff_eval₂_poly_of_min_wdeg wt1 k₀ G₁ hk₀_min (f_ed 0) (hf_min 0), hf_lead i, hf_lead 0] at heq
    have hev_up (j : Fin 5) :
        MvPolynomial.eval e (upperDy Q G_low j) =
        MvPolynomial.eval (Sum.elim (fun q ↦ e (starEdge5 j q))
          (fun q ↦ MvPolynomial.eval e (lowerZEdge5 Q (j.succAbove q)))) G_low := by
      unfold upperDy; rw [MvPolynomial.eval_eval₂]
      have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext x; simp
      rw [hid]; change MvPolynomial.eval _ G_low = _
      refine congrArg (fun g ↦ MvPolynomial.eval g G_low) (funext fun u ↦ ?_)
      rcases u with q | q <;> simp
    rw [hev_up i, hev_up 0]; exact heq
  have hGlow_van : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap Q k i) G_low = 0 :=
    fun k i hki ↦ eval₂_starCMap_eq_zero_of_upperDy_eq hGlow_const (fun a b ↦ (hGlow_inv a).trans (hGlow_inv b).symm) hki
  -- Dispatch on `m₀ ∈ {1, 2, 3}`!
  have hQ_deg (k : ℕ) (hk : m₀ = k) : ∀ s ∈ Q.support, ∑ p : Pair4, s p = k := fun s hs ↦ by
    have h := (hk ▸ hQ_Hom) (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h
    simpa using h
  have hm3 : m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 := by omega
  rcases hm3 with hm1 | hm2 | hm3
  · -- `m₀ = 1`: `star_c_class_linear` ⇒ `G_low = C μ * gExcLinear lam` ⇒ `hGlow_const 0 ![1, 0, 1, 0]` kills `μ = 0` in 1 line!
    have hQ_Hom1 : Q.IsHomogeneous 1 := hm1 ▸ hQ_Hom
    let c : Pair4 → K := fun p ↦ Q.coeff (Finsupp.single p 1)
    have hQ_lin : Q = linP0 c := hdeg1_eq Q hQ_Hom1
    have hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0 := by
      have h : MvPolynomial.eval (fun _ ↦ (1 : K)) Q = 0 := hQ_ti.1
      rw [hQ_lin] at h; unfold linP0 at h
      have huniv : (Finset.univ : Finset Pair4) = {p01, p02, p03, p12, p13, p23} := by decide
      rw [huniv] at h; simp at h; linear_combination h
    have hne : ∃ p : Pair4, c p ≠ 0 := by
      by_contra hall; push Not at hall; apply hQ_ne
      rw [hQ_lin]; unfold linP0; exact Finset.sum_eq_zero fun p _ ↦ by simp [hall p]
    rw [hQ_lin] at hGlow_van
    rcases star_c_class_linear hsum hne hGlow_MA hGlow_van with h0 | ⟨_, _, _, _, _, _, μ, hGlow_eq⟩
    · exact hGlow_ne h0
    · have hμ : μ = 0 := by
        have h0 := hGlow_const 0 ![1, 0, 1, 0]
        rw [hGlow_eq] at h0; unfold gExcLinear at h0
        simp only [map_mul, map_sub, map_add, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr] at h0
        norm_num at h0; exact h0
      exact hGlow_ne (by rw [hGlow_eq, hμ, C_0, zero_mul])
  · -- `m₀ = 2`: `star_c_class_deg2_ti` kills `G_low = 0` immediately!
    have hti1 : ∀ p : Pair4, MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p Q) = 0 := hQ_ti.2.1 (by omega)
    exact hGlow_ne (star_c_class_deg2_ti hQ_MA hQ_ne (hQ_deg 2 hm2) hti1 hGlow_MA hGlow_van)
  · -- `m₀ = 3`: `star_c_class_deg3_ti` + `kill_G_of_hCubic` kills `G_low = 0` immediately!
    have hti2 : ∀ p q : Pair4, p ≠ q → MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (pderiv q Q)) = 0 :=
      hQ_ti.2.2 (by omega)
    rcases star_c_class_deg3_ti hQ_MA (hQ_deg 3 hm3) hti2 hGlow_MA hGlow_van with h0 | ⟨h, hQ_hc⟩
    · exact hGlow_ne h0
    · have hh_ne : h ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_hc, h0, C_0, zero_mul])
      rw [hQ_hc] at hGlow_inv hGlow_van
      exact hGlow_ne (kill_G_of_hCubic hh_ne hGlow_MA hGlow_inv hGlow_van)

/-- Unconditional pure-`dy` kill: since `hconst 0 ![1, 0, 1, 0]` also kills `gExcLinear` when `d₀ = 1`,
`G = 0` holds unconditionally for ALL `1 ≤ d₀ ≤ 5`! -/
theorem G_all_faces_eq_zero [CharZero K] {d₀ D : ℕ} (hd1 : 1 ≤ d₀) (hd5 : d₀ ≤ 5)
    {P₀ : MvPolynomial Pair4 K} (hP₀_ne : P₀ ≠ 0) (hMA_P : IsMA P₀) (hHom_P : P₀.IsHomogeneous d₀)
    (hP₀_1 : MvPolynomial.eval (fun _ ↦ 1) P₀ = 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA_G : IsMA G)
    (hHom_G : ∀ m ∈ G.support, m.sum (fun u k ↦ (match u with | Sum.inl _ => 1 | Sum.inr _ => d₀) * k) = D)
    (hinv : ∀ i : Fin 5, upperDy P₀ G i = upperDy P₀ G 0)
    (hconst : ∀ (c : K) (Z : Fin 4 → K), MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G = 0) :
    G = 0 := by
  rcases G_all_faces_class hd1 hd5 hP₀_ne hMA_P hHom_P hP₀_1 hMA_G hHom_G hinv hconst with h0 | ⟨_, lam, μ, _, hμ, _, hG⟩
  · exact h0
  · exfalso; apply hμ
    have h := hconst 0 ![1, 0, 1, 0]
    rw [hG] at h; unfold gExcLinear at h
    simp only [map_mul, map_sub, map_add, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr] at h
    norm_num at h; exact h

/-- `hconst`-free classification when `∀ i, upperDy P₀ G i = 0` (used for the `H3` branch of `Btop3_eq_zero`)! -/
theorem G_all_faces_class_of_upperDy_zero [CharZero K] {d₀ D : ℕ} (hd1 : 1 ≤ d₀) (hd5 : d₀ ≤ 5)
    {P₀ : MvPolynomial Pair4 K} (hP₀_ne : P₀ ≠ 0) (hMA_P : IsMA P₀) (hHom_P : P₀.IsHomogeneous d₀)
    (hP₀_1 : MvPolynomial.eval (fun _ ↦ 1) P₀ = 0)
    {G : MvPolynomial (Fin 4 ⊕ Fin 4) K} (hMA_G : IsMA G)
    (hHom_G : ∀ m ∈ G.support, m.sum (fun u k ↦ (match u with | Sum.inl _ => 1 | Sum.inr _ => d₀) * k) = D)
    (hzero : ∀ i : Fin 5, upperDy P₀ G i = 0) :
    G = 0 ∨ (d₀ = 1 ∧ ∃ lam μ : K, lam ≠ 0 ∧ μ ≠ 0 ∧
      P₀ = C lam * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h) ∧ G = C μ * gExcLinear lam) := by
  have hvan : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap P₀ k i) G = 0 :=
    fun k i hki ↦ eval₂_starCMap_eq_zero_of_upperDy_zero hzero hki
  have hdeg1_eq (R : MvPolynomial Pair4 K) (hH : R.IsHomogeneous 1) :
      R = linP0 (fun p ↦ R.coeff (Finsupp.single p 1)) := by
    ext m; unfold linP0; rw [coeff_sum]
    by_cases hm : m ∈ R.support
    · have h1 : m.sum (fun _ d ↦ d) = 1 := by
        have h := hH (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply] at h; simpa using h
      obtain ⟨p, hp⟩ : ∃ p : Pair4, m = Finsupp.single p 1 := by
        have hmne0 : m ≠ 0 := fun h0 ↦ by rw [h0] at h1; simp at h1
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hmne0
        have hmp : 1 ≤ m p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hle : m p ≤ ∑ x ∈ m.support, m x :=
          Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hp
        have hmp1 : m p = 1 := by rw [Finsupp.sum] at h1; omega
        refine ⟨p, ?_⟩; ext q
        by_cases hqp : q = p
        · subst hqp; simp [hmp1]
        · rw [Finsupp.single_eq_of_ne hqp]
          by_contra hq0
          have hqmem : q ∈ m.support := Finsupp.mem_support_iff.mpr hq0
          have hsum2 : m p + m q ≤ ∑ x ∈ m.support, m x := by
            have hsub : ({p, q} : Finset Pair4) ⊆ m.support := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hp
              · rw [Finset.mem_singleton.mp hx']; exact hqmem
            calc m p + m q = ∑ x ∈ ({p, q} : Finset Pair4), m x := by rw [Finset.sum_pair (Ne.symm hqp)]
              _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum_of_subset hsub
          rw [Finsupp.sum] at h1; omega
      subst hp
      rw [Finset.sum_eq_single p]
      · rw [C_mul_X_eq_monomial, coeff_monomial, if_pos rfl]
      · intro q _ hqp; rw [C_mul_X_eq_monomial, coeff_monomial, if_neg]
        intro hEq; apply hqp
        have := congrArg (fun f : Pair4 →₀ ℕ ↦ f q) hEq; simp [Finsupp.single_apply] at this
        exact this.symm
      · intro h; exact False.elim (h (Finset.mem_univ p))
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [C_mul_X_eq_monomial, coeff_monomial]
      split_ifs with hEq
      · exact MvPolynomial.notMem_support_iff.mp (hEq ▸ hm)
      · rfl
  by_cases hd01 : d₀ = 1
  · subst hd01
    let c : Pair4 → K := fun p ↦ P₀.coeff (Finsupp.single p 1)
    have hP₀_lin : P₀ = linP0 c := hdeg1_eq P₀ hHom_P
    have hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0 := by
      have h := hP₀_1; rw [hP₀_lin] at h; unfold linP0 at h
      have huniv : (Finset.univ : Finset Pair4) = {p01, p02, p03, p12, p13, p23} := by decide
      rw [huniv] at h; simp at h; linear_combination h
    have hne : ∃ p : Pair4, c p ≠ 0 := by
      by_contra hall; push Not at hall; apply hP₀_ne
      rw [hP₀_lin]; unfold linP0; exact Finset.sum_eq_zero fun p _ ↦ by simp [hall p]
    rw [hP₀_lin] at hvan
    rcases star_c_class_linear hsum hne hMA_G hvan with hG0 | ⟨h02, h03, h12, h13, h23, h01, μ, hG⟩
    · exact Or.inl hG0
    · by_cases hμ : μ = 0
      · left; rw [hG, hμ, C_0, zero_mul]
      · right; refine ⟨rfl, c p01, μ, h01, hμ, ?_, hG⟩
        rw [hP₀_lin]; unfold linP0
        have huniv : (Finset.univ : Finset Pair4) = {p01, p02, p03, p12, p13, p23} := by decide
        rw [huniv]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show p01 ≠ p02 by decide, show p01 ≠ p03 by decide, show p01 ≠ p12 by decide,
          show p01 ≠ p13 by decide, show p01 ≠ p23 by decide, show p02 ≠ p03 by decide,
          show p02 ≠ p12 by decide, show p02 ≠ p13 by decide, show p02 ≠ p23 by decide,
          show p03 ≠ p12 by decide, show p03 ≠ p13 by decide, show p03 ≠ p23 by decide,
          show p12 ≠ p13 by decide, show p12 ≠ p23 by decide, show p13 ≠ p23 by decide,
          or_self, not_false_eq_true, h02, h03, h12, h13, h23, C_0, zero_mul, zero_add, map_neg]
        change C (c p01) * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h + -(C (c p01)) * X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h = C (c p01) * (X _p_GlobalO1Branch2W2_World2N0StarCHigher_p01h - X _p_GlobalO1Branch2W2_World2N0StarCHigher_p23h); ring
  -- Branch 2 (`2 ≤ d₀ ≤ 5`): Taylor shift `(P₁, G₁)` gives `∀ i, upperDy Q G_low i = 0`!
  left; by_contra hG_ne
  let P₁ : MvPolynomial Pair4 K := eval₂ C (fun p : Pair4 ↦ (1 : MvPolynomial Pair4 K) + X p) P₀
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0; apply hP₀_ne
    have hi : eval₂ C (fun p : Pair4 ↦ X p - (1 : MvPolynomial Pair4 K)) P₁ = P₀ := by
      dsimp only [P₁]; rw [eval₂_C_eval₂_C_h]
      have hid : (fun p : Pair4 ↦ eval₂ C (fun p' : Pair4 ↦ X p' - (1 : MvPolynomial Pair4 K)) (1 + X p)) = X := by
        funext p; simp
      rw [hid, eval₂_C_X_eq_id]
    rw [h0, eval₂_zero] at hi; exact hi.symm
  have hP₁_MA : IsMA P₁ := by simpa [P₁] using isMA_eval₂_shift1_subset (fun _ : Pair4 ↦ true) hMA_P
  have hP₁_0 : P₁.coeff 0 = 0 := by
    have h0 : P₁.coeff 0 = MvPolynomial.eval 0 P₁ := by
      have := congrArg (fun φ : MvPolynomial Pair4 K →+* K ↦ φ P₁) MvPolynomial.eval_zero
      exact this.symm
    rw [h0]; dsimp only [P₁]; rw [MvPolynomial.eval_eval₂]
    have hid : (MvPolynomial.eval (0 : Pair4 → K)).comp C = RingHom.id K := by ext c; simp
    rw [hid]; simp only [map_add, map_one, eval_X, Pi.zero_apply, add_zero]; exact hP₀_1
  let m₀ : ℕ := P₁.support.inf' (MvPolynomial.support_nonempty.mpr hP₁_ne) (fun m ↦ m.sum (fun _ k ↦ k))
  have hm₀_min : ∀ m ∈ P₁.support, m₀ ≤ m.sum (fun _ k ↦ k) := fun m hm ↦ Finset.inf'_le _ hm
  obtain ⟨m_minP, hm_minP_mem, hm_minP_eq⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hP₁_ne) (fun m ↦ m.sum (fun _ k ↦ k))
  have hm₀_ge1 : 1 ≤ m₀ := by
    by_contra hlt; have hm0 : m₀ = 0 := by omega
    have hsum0 : m_minP.sum (fun _ k ↦ k) = 0 := hm_minP_eq.symm.trans hm0
    have hmeq0 : m_minP = 0 := by
      ext p; by_contra hp
      have hppos : 1 ≤ m_minP p := Nat.pos_of_ne_zero hp
      have hle : m_minP p ≤ ∑ x ∈ m_minP.support, m_minP x :=
        Finset.single_le_sum (f := fun x ↦ m_minP x) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hp)
      rw [Finsupp.sum] at hsum0; omega
    exact MvPolynomial.mem_support_iff.mp hm_minP_mem (hmeq0 ▸ hP₁_0)
  have hm₀_le3 : m₀ ≤ 3 := minDeg_shift1_le_three hP₀_ne hMA_P hHom_P hm₀_min
  let Q : MvPolynomial Pair4 K := wPart (fun _ : Pair4 ↦ 1) m₀ P₁
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun R : MvPolynomial Pair4 K ↦ R.coeff m_minP) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_wPart, if_pos (by simpa [one_mul] using hm_minP_eq.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp hm_minP_mem hc
  have hQ_MA : IsMA Q := isMA_wPart (fun _ ↦ 1) m₀ hP₁_MA
  have hQ_Hom : Q.IsHomogeneous m₀ := fun m hne ↦ by
    rw [coeff_wPart] at hne; split_ifs at hne with hdeg
    · simpa [Finsupp.weight_apply, one_mul] using hdeg
    · exact False.elim (hne rfl)
  have hQ_ti := shift1_wPart_ti hMA_P hHom_P hP₀_1 hm₀_min
  let G₁ : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
    eval₂ C (Sum.elim (fun q ↦ (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X (Sum.inl q)) (fun q ↦ X (Sum.inr q))) G
  have hG₁_ne : G₁ ≠ 0 := by
    intro h0; apply hG_ne
    have hi : eval₂ C (Sum.elim (fun q ↦ X (Sum.inl q) - (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K)) (fun q ↦ X (Sum.inr q))) G₁ = G := by
      dsimp only [G₁]; rw [eval₂_C_eval₂_C_h]
      have hid : (fun u : Fin 4 ⊕ Fin 4 ↦ eval₂ C (Sum.elim (fun q ↦ X (Sum.inl q) - 1) (fun q ↦ X (Sum.inr q)))
          (Sum.elim (fun q ↦ (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X (Sum.inl q)) (fun q ↦ X (Sum.inr q)) u)) = X := by
        funext u; rcases u with q | q <;> simp
      rw [hid, eval₂_C_X_eq_id]
    rw [h0, eval₂_zero] at hi; exact hi.symm
  have hG₁_MA : IsMA G₁ := by
    have h := isMA_eval₂_shift1_subset (fun u : Fin 4 ⊕ Fin 4 ↦ match u with | Sum.inl _ => true | Sum.inr _ => false) hMA_G
    have heq : (fun u : Fin 4 ⊕ Fin 4 ↦ if (match u with | Sum.inl _ => true | Sum.inr _ => false) then (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X u else X u) =
        Sum.elim (fun q ↦ 1 + X (Sum.inl q)) (fun q ↦ X (Sum.inr q)) := by
      funext u; rcases u with q | q <;> rfl
    rw [heq] at h; exact h
  let wt1 : Fin 4 ⊕ Fin 4 → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ m₀)
  let k₀ : ℕ := G₁.support.inf' (MvPolynomial.support_nonempty.mpr hG₁_ne) (fun m ↦ m.sum (fun u d ↦ wt1 u * d))
  have hk₀_min : ∀ m ∈ G₁.support, k₀ ≤ m.sum (fun u d ↦ wt1 u * d) := fun m hm ↦ Finset.inf'_le _ hm
  obtain ⟨m_minG, hm_minG_mem, hm_minG_eq⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hG₁_ne) (fun m ↦ m.sum (fun u d ↦ wt1 u * d))
  let G_low : MvPolynomial (Fin 4 ⊕ Fin 4) K := wPart wt1 k₀ G₁
  have hGlow_ne : G_low ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff m_minG) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_wPart, if_pos hm_minG_eq.symm] at hc
    exact MvPolynomial.mem_support_iff.mp hm_minG_mem hc
  have hGlow_MA : IsMA G_low := isMA_wPart wt1 k₀ hG₁_MA
  -- Prove `∀ i, upperDy Q G_low i = 0` directly from `hzero i`!
  have hGlow_zero (i : Fin 5) : upperDy Q G_low i = 0 := by
    refine MvPolynomial.funext fun e ↦ ?_; rw [map_zero]
    let f_ed : Fin 4 ⊕ Fin 4 → Polynomial K :=
      Sum.elim (fun q ↦ Polynomial.C (e (starEdge5 i q)) * Polynomial.X)
        (fun q ↦ eval₂ Polynomial.C (fun p ↦ Polynomial.C (e (upEdge5 (i.succAbove q) (pair4Comp p))) * Polynomial.X) P₁)
    have hf_eq :
        eval₂ Polynomial.C (fun ed : Edge5 ↦ Polynomial.C (1 : K) + Polynomial.C (e ed) * Polynomial.X) (upperDy P₀ G i) =
        eval₂ Polynomial.C f_ed G₁ := by
      refine Polynomial.funext fun t ↦ ?_
      rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
      rw [hid]; change MvPolynomial.eval _ (upperDy P₀ G i) = MvPolynomial.eval _ G₁
      unfold upperDy; dsimp only [G₁]
      rw [MvPolynomial.eval_eval₂, MvPolynomial.eval_eval₂]
      have hid_ed : ∀ (v : Edge5 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext x; simp
      have hid_s : ∀ (v : Fin 4 ⊕ Fin 4 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext x; simp
      have hid_p : ∀ (v : Pair4 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext x; simp
      rw [hid_ed, hid_s]; change MvPolynomial.eval _ G = MvPolynomial.eval _ G
      refine congrArg (fun g ↦ MvPolynomial.eval g G) (funext fun u ↦ ?_)
      rcases u with q | q
      · simp [f_ed]
      · simp only [Sum.elim_inr, f_ed, lowerZEdge5, eval_rename, eval_X]
        rw [MvPolynomial.hom_eval₂, hid]
        change MvPolynomial.eval _ P₀ = MvPolynomial.eval _ P₁
        dsimp only [P₁]; rw [MvPolynomial.eval_eval₂, hid_p]
        change MvPolynomial.eval _ P₀ = MvPolynomial.eval _ P₀
        refine congrArg (fun g ↦ MvPolynomial.eval g P₀) (funext fun p ↦ ?_); simp
    have hf_min (u : Fin 4 ⊕ Fin 4) (k : ℕ) (hk : k < wt1 u) : (f_ed u).coeff k = 0 := by
      rcases u with q | q
      · have hk0 : k = 0 := by dsimp [wt1] at hk; omega
        subst hk0; simp [f_ed]
      · dsimp only [wt1, Sum.elim_inr] at hk; dsimp only [f_ed, Sum.elim_inr]
        have hc := coeff_eval₂_poly_wt (fun _ : Pair4 ↦ 1) P₁ (fun p ↦ e (upEdge5 (i.succAbove q) (pair4Comp p))) k
        simp only [pow_one] at hc; rw [hc]
        have hw0 : wPart (fun _ : Pair4 ↦ 1) k P₁ = 0 := by
          ext m; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero]
          split_ifs with hdeg
          · by_contra hne
            have hmin := hm₀_min m (MvPolynomial.mem_support_iff.mpr hne)
            simp only [one_mul] at hdeg; omega
          · rfl
        rw [hw0, map_zero]
    have hf_lead :
        (fun u ↦ (f_ed u).coeff (wt1 u)) =
        Sum.elim (fun q ↦ e (starEdge5 i q)) (fun q ↦ MvPolynomial.eval e (lowerZEdge5 Q (i.succAbove q))) := by
      funext u; rcases u with q | q
      · simp [f_ed, wt1]
      · simp only [Sum.elim_inr, f_ed, wt1, lowerZEdge5, eval_rename]
        have hc := coeff_eval₂_poly_wt (fun _ : Pair4 ↦ 1) P₁ (fun p ↦ e (upEdge5 (i.succAbove q) (pair4Comp p))) m₀
        simp only [pow_one] at hc; exact hc
    have heq := congrArg (fun R : MvPolynomial Edge5 K ↦
      (eval₂ Polynomial.C (fun ed : Edge5 ↦ Polynomial.C (1 : K) + Polynomial.C (e ed) * Polynomial.X) R).coeff k₀) (hzero i)
    rw [eval₂_zero, Polynomial.coeff_zero, hf_eq,
      coeff_eval₂_poly_of_min_wdeg wt1 k₀ G₁ hk₀_min f_ed hf_min, hf_lead] at heq
    have hev_up :
        MvPolynomial.eval e (upperDy Q G_low i) =
        MvPolynomial.eval (Sum.elim (fun q ↦ e (starEdge5 i q))
          (fun q ↦ MvPolynomial.eval e (lowerZEdge5 Q (i.succAbove q)))) G_low := by
      unfold upperDy; rw [MvPolynomial.eval_eval₂]
      have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext x; simp
      rw [hid]; change MvPolynomial.eval _ G_low = _
      refine congrArg (fun g ↦ MvPolynomial.eval g G_low) (funext fun u ↦ ?_)
      rcases u with q | q <;> simp
    rw [hev_up]; exact heq
  have hGlow_van : ∀ k i : Fin 5, k ≠ i → eval₂ C (starCMap Q k i) G_low = 0 :=
    fun k i hki ↦ eval₂_starCMap_eq_zero_of_upperDy_zero hGlow_zero hki
  have hQ_deg (k : ℕ) (hk : m₀ = k) : ∀ s ∈ Q.support, ∑ p : Pair4, s p = k := fun s hs ↦ by
    have h := (hk ▸ hQ_Hom) (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h
    simpa using h
  have hm3 : m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 := by omega
  rcases hm3 with hm1 | hm2 | hm3
  · -- `m₀ = 1` and `2 ≤ d₀ ≤ 5`: `2 * d₀ ≤ D ≤ 4` forces `D = 4`, so `gA G = C a * s₀ s₁ s₂ s₃`,
    -- and `eval (const 1) (upperDy P₀ G 0) = 0` kills `a = 0`, contradicting `gA G ≠ 0`!
    have hQ_Hom1 : Q.IsHomogeneous 1 := hm1 ▸ hQ_Hom
    let c : Pair4 → K := fun p ↦ Q.coeff (Finsupp.single p 1)
    have hQ_lin : Q = linP0 c := hdeg1_eq Q hQ_Hom1
    have hsum : c p01 + c p02 + c p03 + c p12 + c p13 + c p23 = 0 := by
      have h : MvPolynomial.eval (fun _ ↦ (1 : K)) Q = 0 := hQ_ti.1
      rw [hQ_lin] at h; unfold linP0 at h
      have huniv : (Finset.univ : Finset Pair4) = {p01, p02, p03, p12, p13, p23} := by decide
      rw [huniv] at h; simp at h; linear_combination h
    have hne : ∃ p : Pair4, c p ≠ 0 := by
      by_contra hall; push Not at hall; apply hQ_ne
      rw [hQ_lin]; unfold linP0; exact Finset.sum_eq_zero fun p _ ↦ by simp [hall p]
    rw [hQ_lin] at hGlow_van
    rcases star_c_class_linear hsum hne hGlow_MA hGlow_van with h0 | ⟨_, _, _, _, _, h01, μ, hGlow_eq⟩
    · exact hGlow_ne h0
    · have hμ : μ ≠ 0 := fun h0 ↦ hGlow_ne (by rw [hGlow_eq, h0, C_0, zero_mul])
      have hgCoeff_shift (S : Fin 4 → Bool) (h0 : gCoeff G S = 0) : gCoeff G_low S = 0 := by
        have hG₁_S0 : gCoeff G₁ S = 0 := by
          have hdecomp := eval₂_eq_sum_gCoeff hMA_G
            (Sum.elim (fun q ↦ (1 : MvPolynomial (Fin 4 ⊕ Fin 4) K) + X (Sum.inl q)) (fun q ↦ X (Sum.inr q)))
          have hG₁_eq : G₁ = ∑ S' : Fin 4 → Bool,
              rename Sum.inl (eval₂ C (fun q : Fin 4 ↦ (1 : MvPolynomial (Fin 4) K) + X q) (gCoeff G S')) *
              ∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S' q = true), X (Sum.inr q) := by
            dsimp only [G₁]; rw [hdecomp]; refine Finset.sum_congr rfl fun S' _ ↦ ?_
            congr 1; rw [rename_eq_eval₂, eval₂_C_eval₂_C_h]; congr 1; funext q; simp
          ext ms; rw [coeff_gCoeff, AddMonoidAlgebra.coeff_zero]
          have hm0 : G₁.coeff (mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0)) =
              (eval₂ C (fun q : Fin 4 ↦ (1 : MvPolynomial (Fin 4) K) + X q) (gCoeff G S)).coeff ms := by
            rw [hG₁_eq, coeff_sum, Finset.sum_eq_single S]
            · have hprod_mon : (∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S q = true), (X (Sum.inr q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)) =
                  monomial (mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0)) 1 := by
                rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
                simp only [mkFinsuppSum_inl, pow_zero, Finset.prod_const_one, one_mul, mkFinsuppSum_inr]
                rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun q _ ↦ by cases S q <;> simp
              have hle0 : mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) ≤
                  mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0) := fun u ↦ by rcases u with q | q <;> simp
              rw [hprod_mon, coeff_mul_monomial', if_pos hle0, mul_one]
              have hsub : mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if S q then 1 else 0) -
                  mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S q then 1 else 0) = Finsupp.mapDomain Sum.inl ms := by
                ext u; rcases u with q | q
                · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                · simp only [Finsupp.tsub_apply, mkFinsuppSum_inr, tsub_self]
                  symm; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
              rw [hsub, coeff_rename_mapDomain _ Sum.inl_injective]
            · intro S' _ hS'ne
              have hprod_mon : (∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ S' q = true), (X (Sum.inr q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)) =
                  monomial (mkFinsuppSum (fun _ ↦ 0) (fun q ↦ if S' q then 1 else 0)) 1 := by
                rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
                simp only [mkFinsuppSum_inl, pow_zero, Finset.prod_const_one, one_mul, mkFinsuppSum_inr]
                rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun q _ ↦ by cases S' q <;> simp
              rw [hprod_mon, coeff_mul_monomial']
              split_ifs with hle
              · rw [mul_one, MvPolynomial.coeff_rename_eq_zero]
                intro s hs; exfalso; apply hS'ne; funext q
                have hq_sub := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr q)) hs
                rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)] at hq_sub
                have hle_q := hle (Sum.inr q)
                simp only [Finsupp.tsub_apply, mkFinsuppSum_inr] at hq_sub hle_q
                cases h1' : S' q <;> cases h2' : S q
                · rfl
                · simp [h1', h2'] at hq_sub
                · simp [h1', h2'] at hle_q
                · rfl
              · rfl
            · intro h; exact False.elim (h (Finset.mem_univ S))
          rw [hm0, h0, eval₂_zero, AddMonoidAlgebra.coeff_zero]
        ext ms; rw [coeff_gCoeff, coeff_wPart, AddMonoidAlgebra.coeff_zero]
        split_ifs
        · have hc := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff ms) hG₁_S0
          rw [coeff_gCoeff, AddMonoidAlgebra.coeff_zero] at hc; exact hc
        · rfl
      have hgA_ne : gA G ≠ 0 := fun h0 ↦ by
        have hlow0 : gA G_low = 0 := hgCoeff_shift maskEmpty h0
        have hev := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) hlow0
        rw [map_zero] at hev
        have hgA_eq : gA G_low = C (μ * c p01 * c p01) * (X 0 - X 1) * (X 2 - X 3) := by
          have hcoeff_eval (R : MvPolynomial (Fin 4 ⊕ Fin 4) K) (hR : IsMA R) :
              eval₂ C (Sum.elim X (fun _ ↦ (0 : MvPolynomial (Fin 4) K))) R = gA R := by
            rw [eval₂_eq_sum_gCoeff hR, Finset.sum_eq_single maskEmpty]
            · have hem : Finset.univ.filter (fun q : Fin 4 ↦ maskEmpty q = true) = ∅ := by decide
              rw [hem, Finset.prod_empty, mul_one]; exact eval₂_C_X_eq_id _
            · intro S _ hSne
              obtain ⟨q, hq⟩ : ∃ q : Fin 4, S q = true := by
                by_contra hall; push Not at hall; apply hSne; funext q
                cases h : S q
                · rfl
                · exact False.elim (hall q h)
              rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩) rfl, mul_zero]
            · intro h; exact False.elim (h (Finset.mem_univ maskEmpty))
          rw [← hcoeff_eval G_low hGlow_MA, hGlow_eq]; unfold gExcLinear
          simp only [eval₂_mul, eval₂_sub, eval₂_add, eval₂_C, eval₂_X, Sum.elim_inl, Sum.elim_inr, map_mul]; ring
        rw [hgA_eq] at hev; simp only [map_mul, map_sub, eval_C, eval_X] at hev
        norm_num at hev
        rcases hev with h | h
        · exact hμ h
        · exact h01 h
      have hD_le4 : D ≤ 4 := by
        obtain ⟨ms, hms⟩ := MvPolynomial.support_nonempty.mpr hgA_ne
        have hne := MvPolynomial.mem_support_iff.mp hms; unfold gA at hne; rw [coeff_gCoeff] at hne
        have hdeg := hHom_G _ (MvPolynomial.mem_support_iff.mpr hne)
        have hsum_le : (mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if maskEmpty q then 1 else 0)).sum
            (fun u k ↦ (match u with | Sum.inl _ => 1 | Sum.inr _ => d₀) * k) ≤ 4 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ mul_zero _), Fintype.sum_sum_type]
          simp only [mkFinsuppSum_inl, mkFinsuppSum_inr, maskEmpty, Bool.false_eq_true, ↓reduceIte,
            mul_zero, Finset.sum_const_zero, add_zero, one_mul]
          have hms_le (q : Fin 4) : ms q ≤ 1 := (monomial_le_degreeOf q hms).trans (isMA_gCoeff hMA_G maskEmpty q)
          calc ∑ q : Fin 4, ms q ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun q _ ↦ hms_le q
            _ = 4 := by simp
        omega
      have hgC02_ne : gC G 0 2 ≠ 0 := by
        intro h0
        have hlow0 : gC G_low 0 2 = 0 := hgCoeff_shift (maskPair 0 2) h0
        have hm_eq : mkFinsuppSum (fun _ : Fin 4 ↦ 0) (fun q : Fin 4 ↦ if maskPair 0 2 q then 1 else 0) =
            (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1 : Fin 4 ⊕ Fin 4 →₀ ℕ) := by
          ext u; rcases u with q | q
          · simp
          · fin_cases q <;> simp [mkFinsuppSum_inr, maskPair, Finsupp.add_apply, Finsupp.single_apply]
        have hc0 : G_low.coeff (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1) = 0 := by
          have hc := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff 0) hlow0
          unfold gC at hc; rw [AddMonoidAlgebra.coeff_zero, coeff_gCoeff] at hc
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hc
          rwa [← hm_eq]
        have hpd0 : MvPolynomial.eval (0 : Fin 4 ⊕ Fin 4 → K)
            (pderiv (Sum.inr 0) (pderiv (Sum.inr 2) G_low)) = 0 := by
          have he0 : MvPolynomial.eval (0 : Fin 4 ⊕ Fin 4 → K)
              (pderiv (Sum.inr 0) (pderiv (Sum.inr 2) G_low)) =
              (pderiv (Sum.inr 0) (pderiv (Sum.inr 2) G_low)).coeff 0 :=
            congrArg (fun φ : MvPolynomial (Fin 4 ⊕ Fin 4) K →+* K ↦ φ _) MvPolynomial.eval_zero
          rw [he0, coeff_pderiv, coeff_pderiv]
          simp only [zero_add, Finsupp.add_apply, Finsupp.single_apply,
            show (Sum.inr 0 : Fin 4 ⊕ Fin 4) ≠ Sum.inr 2 by decide,
            show (Sum.inr 2 : Fin 4 ⊕ Fin 4) ≠ Sum.inr 0 by decide,
            ↓reduceIte, add_zero, zero_add, Nat.cast_one, mul_one]
          rw [hc0]; simp
        rw [hGlow_eq] at hpd0; unfold gExcLinear at hpd0
        simp only [Derivation.leibniz, map_sub, map_add, pderiv_C, pderiv_X, smul_eq_mul,
          Pi.single_apply, map_mul, eval_C, eval_X, eval_zero, Pi.zero_apply] at hpd0
        norm_num at hpd0
        exact hμ hpd0
      have h2d₀_le : 2 * d₀ ≤ D := by
        obtain ⟨ms, hms⟩ := MvPolynomial.support_nonempty.mpr hgC02_ne
        have hne := MvPolynomial.mem_support_iff.mp hms; unfold gC at hne; rw [coeff_gCoeff] at hne
        have hdeg := hHom_G _ (MvPolynomial.mem_support_iff.mpr hne)
        have hsum_ge : 2 * d₀ ≤ (mkFinsuppSum (fun q ↦ ms q) (fun q ↦ if maskPair 0 2 q then 1 else 0)).sum
            (fun u k ↦ (match u with | Sum.inl _ => 1 | Sum.inr _ => d₀) * k) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ mul_zero _), Fintype.sum_sum_type]
          simp only [mkFinsuppSum_inl, mkFinsuppSum_inr]
          have hpair : ∑ q : Fin 4, d₀ * (if maskPair 0 2 q then 1 else 0) = 2 * d₀ := by
            rw [Fin.sum_univ_four]; simp [maskPair]; ring
          omega
        omega
      have hD4 : D = 4 := by omega
      have hgA_hom4 : ∀ ms ∈ (gA G).support, ms = indFS Finset.univ := fun ms hms ↦ by
        have hne := MvPolynomial.mem_support_iff.mp hms; unfold gA at hne; rw [coeff_gCoeff] at hne
        have hdeg := hHom_G _ (MvPolynomial.mem_support_iff.mpr hne)
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ mul_zero _), Fintype.sum_sum_type] at hdeg
        simp only [mkFinsuppSum_inl, mkFinsuppSum_inr, maskEmpty, Bool.false_eq_true, ↓reduceIte,
          mul_zero, Finset.sum_const_zero, add_zero, one_mul, hD4] at hdeg
        have hle (q : Fin 4) : ms q ≤ 1 := (monomial_le_degreeOf q hms).trans (isMA_gCoeff hMA_G maskEmpty q)
        ext q; rw [indFS_apply, if_pos (Finset.mem_univ q)]
        rw [Fin.sum_univ_four] at hdeg
        have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
        fin_cases q
        · change ms 0 = 1; omega
        · change ms 1 = 1; omega
        · change ms 2 = 1; omega
        · change ms 3 = 1; omega
      have hgA_eq : gA G = monomial (indFS (Finset.univ : Finset (Fin 4))) ((gA G).coeff (indFS Finset.univ)) := by
        ext ms; rw [coeff_monomial]
        by_cases h : ms = indFS Finset.univ
        · rw [if_pos h.symm, h]
        · rw [if_neg (Ne.symm h)]; exact MvPolynomial.notMem_support_iff.mp fun hm ↦ h (hgA_hom4 ms hm)
      -- Evaluate `upperDy P₀ G 0 = 0` at `const 1` (since `P₀(const 1) = 0`, this gives `eval 1 (gA G) = 0`)!
      have hconst10 : MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : K)) (gA G) = 0 := by
        have h := congrArg (MvPolynomial.eval (fun _ : Edge5 ↦ (1 : K))) (hzero 0)
        rw [map_zero] at h; unfold upperDy at h; rw [MvPolynomial.eval_eval₂] at h
        have hid : (MvPolynomial.eval (fun _ : Edge5 ↦ (1 : K))).comp C = RingHom.id K := by ext x; simp
        rw [hid] at h; change MvPolynomial.eval _ G = 0 at h
        have hfn : (fun u : Fin 4 ⊕ Fin 4 ↦ MvPolynomial.eval (fun _ : Edge5 ↦ (1 : K))
            (Sum.elim (fun q ↦ (X (starEdge5 0 q) : MvPolynomial Edge5 K))
              (fun q ↦ lowerZEdge5 P₀ ((0 : Fin 5).succAbove q)) u)) =
            Sum.elim (fun _ : Fin 4 ↦ (1 : K)) (0 : Fin 4 → K) := by
          funext u; rcases u with q | q
          · simp
          · simp only [Sum.elim_inr, lowerZEdge5, eval_rename]; exact hP₀_1
        rw [hfn] at h
        have heq : MvPolynomial.eval (Sum.elim (fun _ : Fin 4 ↦ (1 : K)) (0 : Fin 4 → K)) G =
            MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : K)) (gA G) := by
          conv_lhs => rw [isMA_decomp_gCoeff hMA_G]
          rw [map_sum, Finset.sum_eq_single maskEmpty]
          · have hem : Finset.univ.filter (fun q : Fin 4 ↦ maskEmpty q = true) = ∅ := by decide
            rw [hem, Finset.prod_empty, mul_one, eval_rename]; rfl
          · intro S _ hSne
            obtain ⟨q, hq⟩ : ∃ q : Fin 4, S q = true := by
              by_contra hall; push Not at hall; apply hSne; funext q
              cases h : S q
              · rfl
              · exact False.elim (hall q h)
            rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩) (by simp), mul_zero]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ maskEmpty))
        rw [← heq]; exact h
      rw [hgA_eq, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hconst10
      simp only [one_pow, Finset.prod_const_one, mul_one] at hconst10
      rw [hconst10, monomial_zero] at hgA_eq
      exact hgA_ne hgA_eq
  · have hti1 : ∀ p : Pair4, MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p Q) = 0 := hQ_ti.2.1 (by omega)
    exact hGlow_ne (star_c_class_deg2_ti hQ_MA hQ_ne (hQ_deg 2 hm2) hti1 hGlow_MA hGlow_van)
  · have hti2 : ∀ p q : Pair4, p ≠ q → MvPolynomial.eval (fun _ ↦ (1 : K)) (pderiv p (pderiv q Q)) = 0 :=
      hQ_ti.2.2 (by omega)
    rcases star_c_class_deg3_ti hQ_MA (hQ_deg 3 hm3) hti2 hGlow_MA hGlow_van with h0 | ⟨h, hQ_hc⟩
    · exact hGlow_ne h0
    · have hh_ne : h ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_hc, h0, C_0, zero_mul])
      rw [hQ_hc] at hGlow_zero hGlow_van
      exact hGlow_ne (kill_G_of_hCubic hh_ne hGlow_MA (fun i ↦ (hGlow_zero i).trans (hGlow_zero 0).symm) hGlow_van)

end TaylorHierarchy

end IntegrableSystems.BHCC.GlobalO1Branch2W2
