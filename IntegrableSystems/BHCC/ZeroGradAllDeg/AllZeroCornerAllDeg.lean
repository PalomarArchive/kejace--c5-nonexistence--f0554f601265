module

public import IntegrableSystems.BHCC.ZeroGradAllDeg.Defs

/-!
# All-Degree Exclusion of the All-Zero Corner `r = (0, 0, 0, 0)`

Proves unconditionally, for EVERY multiaffine `Consistent5` polynomial `P` of ANY degree `d ≤ 16`
over any infinite field `K` (`[Field K] [Infinite K]`):
if `eval 0 P = 0` and `∀ v, eval 0 (pderiv v P) = segreGrad 0 (vtxBit v)` (i.e., `r = (0,0,0,0)`),
then `P` cannot be both `Irreducible` and full-support (`all_zero_corner_allDeg_false`).

## Proof Structure (100% Certificate-Free, All Degrees)
Assume for contradiction that `∃ n ≥ 1, phiPart P n ≠ 0`, and let `d ≥ 2` be minimal with
`Phi_d := phiPart P d ≠ 0`. Then `Phi_d` is homogeneous of degree `d`, independent of `top4V`,
and multiaffine in all 15 variables `X_0, …, X_14`.
Let `k := min { |S ∩ W_3| : S ∈ supp(Phi_d) } ∈ {0, 1, 2, 3, 4}`.
1. `k = 0` (order `d`): `upperCoeffPoly P i d` is pure `W_{≤2}` for every `i : Fin 5`;
   equating across `i` forces every `W_{≤2}` variable to vanish from `Phi_d^{(0)}`, contradiction.
2. `k = 1` (order `2d - 1`): differentiating `upperCoeffPoly P b (2d-1) = upperCoeffPoly P a (2d-1)`
   w.r.t. `wStar a b` gives `F_q(U_{b,init}) * G_q(L_a') = F_q(U_{a,init}) * G_q(L_b') ≠ 0`;
   every `w ∈ Q_{01}` is absent from the RHS, killing every `W_{≤2}` variable from `F_q`,
   contradicting `deg F_q = d - 1 ≥ 1`.
3. `k ∈ {2, 3, 4}` (order `N = d + k * (d - 1)`): pick `I ⊆ Fin 4` of size `k` with `F_I ≠ 0`,
   `q₀ = min I`, `q₁ = max I`, `b = q₀.castSucc`, `a = q₁.succ`, `J = {q.succ : q ∈ I}`.
   Differentiating `upperCoeffPoly P b N` w.r.t. `{wStar c b : c ∈ J}` extracts the exact product
   `L = F_I(U_{b,init}) * ∏_{c ∈ J} G_{q₀}(L_c') ≠ 0`. Iterating `topCoeff` on `L` yields a
   monomial `M ∈ (upperCoeffPoly P b N).support` that either uses `k + 1` distinct `wStar j a`
   (when `I` is non-contiguous) or uses all `k` of `wStar j a` (`j ∈ I`) with exponent `≥ 2`
   at `wStar (q₀.succ) a` (when `I` is contiguous). On `U_a`, the order bound `m + (d - 1) k(s) ≤ N`
   and multiaffineness of `Phi_d` force `(upperCoeffPoly P a N).coeff M = 0`, contradiction!

Hence `∀ n ≥ 1, phiPart P n = 0`, contradicting `Irreducible P ∧ FullSupport P` via
`false_of_phiPart_indep_var`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ZeroGradAllDeg

open Cube MvPolynomial ConstantGradient PolynomialSource
  IntegrableSystems.BHCC IntegrableSystems.BHCC.QuadricCert

section BitHelpers

/-- The weight-3 vertex of the 5-cube with bits `a` and `b` equal to `false` and all other bits `true`. -/
def wStar (a b : Fin 5) : Fin 32 :=
  vtx5Bit (fun k ↦ decide (k ≠ a ∧ k ≠ b))

/-- Initial-vertex index (`Fin 26`) of `wStar a b` (valid whenever `a ≠ b`). -/
def wStarIdx (a b : Fin 5) : Fin 26 :=
  (initIdxOpt (wStar a b)).getD 0

theorem initIdxOpt_wStar (a b : Fin 5) (hab : a ≠ b) :
    initIdxOpt (wStar a b) = some (wStarIdx a b) := by
  revert a b hab; decide

theorem wStar_symm (a b : Fin 5) : wStar a b = wStar b a := by
  revert a b; decide

theorem wStarIdx_symm (a b : Fin 5) : wStarIdx a b = wStarIdx b a := by
  revert a b; decide

theorem wStarIdx_inj (b : Fin 5) {c1 c2 : Fin 5} (h1 : c1 ≠ b) (h2 : c2 ≠ b)
    (h : wStarIdx c1 b = wStarIdx c2 b) : c1 = c2 := by
  revert b c1 c2 h1 h2 h; decide

theorem insertBit_lagIdx_false (c : Fin 5) (q : Fin 4) :
    insertBit (lagIdx q) c false = wStar c (c.succAbove q) := by
  revert c q; decide

theorem insertBit_lagIdx_true (i : Fin 5) (q : Fin 4) :
    insertBit (lagIdx q) i true = w4Bit (i.succAbove q) := by
  revert i q; decide

theorem vtxBit_lagW3 (q : Fin 4) : vtxBit (lagW3 q) = lagIdx q := by
  revert q; decide

theorem lagW3_injective : Function.Injective lagW3 := by
  intro q1 q2 h
  have h1 := congrArg vtxBit h
  rw [vtxBit_lagW3, vtxBit_lagW3] at h1
  revert q1 q2 h1; decide

theorem lagW3_ne_top4V (q : Fin 4) : lagW3 q ≠ top4V := by
  intro h
  have h1 := congrArg vtxBit h
  rw [vtxBit_lagW3, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx]] at h1
  revert q h1; decide

theorem missBit_w4Bit (j : Fin 5) : missBit (w4Bit j) = j := by
  revert j; decide

theorem initIdxOpt_w4Bit (j : Fin 5) : initIdxOpt (w4Bit j) = none := by
  revert j; decide

theorem w4Bit_ne_31 (j : Fin 5) : w4Bit j ≠ 31 := by
  revert j; decide

theorem initIdxOpt_insertBit_true_isSome {v : Fin 16} (hv15 : v ≠ 15)
    (hnotW3 : ∀ q : Fin 4, v ≠ lagIdx q) (i : Fin 5) :
    (initIdxOpt (insertBit v i true)).isSome = true := by
  revert v hv15 hnotW3 i; decide

theorem insertBit_true_ne_wStar (v : Fin 16) (i a b : Fin 5) (h : i = a ∨ i = b) :
    insertBit v i true ≠ wStar a b := by
  revert v i a b h; decide

theorem insertBit_false_eq_wStar_iff (v : Fin 16) (c a b : Fin 5) (hab : a ≠ b) :
    insertBit v c false = wStar a b ↔
      (c = a ∧ ∃ q : Fin 4, c.succAbove q = b ∧ v = lagIdx q) ∨
      (c = b ∧ ∃ q : Fin 4, c.succAbove q = a ∧ v = lagIdx q) := by
  revert v c a b hab; decide

theorem insertBit_false_ne_wStar_of_ne (v : Fin 16) (c a b : Fin 5) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) : insertBit v c false ≠ wStar a b := by
  intro h
  rcases (insertBit_false_eq_wStar_iff v c a b hab).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hca rfl
  · exact hcb rfl

theorem insertBit_true_injective (i : Fin 5) : Function.Injective (fun v : Fin 16 ↦ insertBit v i true) := by
  revert i; decide

theorem insertBit_false_injective (j : Fin 5) : Function.Injective (fun v : Fin 16 ↦ insertBit v j false) := by
  revert j; decide

theorem initIdxOpt_inj {w1 w2 : Fin 32} {idx : Fin 26}
    (h1 : initIdxOpt w1 = some idx) (h2 : initIdxOpt w2 = some idx) : w1 = w2 := by
  rw [← (initIdxOpt_some_iff w1 idx).mp h1, (initIdxOpt_some_iff w2 idx).mp h2]

theorem initIdxOpt_insertBit_low_eq_wStarIdx_iff (v : Fin 16) (c a b : Fin 5) (hab : a ≠ b) :
    initIdxOpt (insertBit v c false) = some (wStarIdx a b) ↔
      (c = a ∧ ∃ q : Fin 4, c.succAbove q = b ∧ v = lagIdx q) ∨
      (c = b ∧ ∃ q : Fin 4, c.succAbove q = a ∧ v = lagIdx q) := by
  rw [← insertBit_false_eq_wStar_iff v c a b hab]
  constructor
  · intro h
    exact initIdxOpt_inj h (initIdxOpt_wStar a b hab)
  · intro h
    rw [h, initIdxOpt_wStar a b hab]

theorem initIdxOpt_insertBit_true_ne_wStarIdx (v : Fin 16) (i a b : Fin 5) (hab : a ≠ b)
    (h : i = a ∨ i = b) : initIdxOpt (insertBit v i true) ≠ some (wStarIdx a b) := by
  intro heq
  exact insertBit_true_ne_wStar v i a b h (initIdxOpt_inj heq (initIdxOpt_wStar a b hab))

end BitHelpers

section TopCoeff

variable {σ K : Type*} [Field K] [DecidableEq σ]

/-- Coefficient polynomial of the highest power `x ^ (f.degreeOf x)` in `f`. -/
noncomputable def topCoeff (x : σ) (f : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ f.support.filter (fun m ↦ m x = f.degreeOf x),
    monomial (m - Finsupp.single x (f.degreeOf x)) (f.coeff m)

theorem coeff_topCoeff (x : σ) (f : MvPolynomial σ K) (d : σ →₀ ℕ) :
    (topCoeff x f).coeff d =
      if d x = 0 then f.coeff (d + Finsupp.single x (f.degreeOf x)) else 0 := by
  classical
  unfold topCoeff
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hdx : d x = 0
  · rw [ite_eq_left hdx]
    set m0 := d + Finsupp.single x (f.degreeOf x)
    have hm0x : m0 x = f.degreeOf x := by simp [m0, hdx]
    have hm0sub : m0 - Finsupp.single x (f.degreeOf x) = d := by
      ext u
      by_cases hu : u = x
      · subst hu; simp [m0, hdx]
      · simp [m0]
    by_cases hm0 : m0 ∈ f.support
    · rw [Finset.sum_eq_single m0]
      · simp [hm0sub]
      · intro m hm hne
        rw [ite_eq_right]
        intro hsub
        apply hne
        have hmx : m x = f.degreeOf x := (Finset.mem_filter.mp hm).2
        ext u
        by_cases hu : u = x
        · subst hu; rw [hmx, hm0x]
        · have hu' := congrArg (fun g : σ →₀ ℕ ↦ g u) hsub
          simp [hu] at hu'
          simp [m0, hu, hu']
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hm0, hm0x⟩) hnot
    · have h0 : f.coeff m0 = 0 := notMem_support_iff.mp hm0
      rw [h0]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [ite_eq_right]
      intro hsub
      have hmx : m x = f.degreeOf x := (Finset.mem_filter.mp hm).2
      have hmeq : m = m0 := by
        ext u
        by_cases hu : u = x
        · subst hu; rw [hmx, hm0x]
        · have hu' := congrArg (fun g : σ →₀ ℕ ↦ g u) hsub
          simp [hu] at hu'
          simp [m0, hu, hu']
      exact hm0 (hmeq ▸ (Finset.mem_filter.mp hm).1)
  · rw [ite_eq_right hdx]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [ite_eq_right]
    intro hsub
    have hmx : m x = f.degreeOf x := (Finset.mem_filter.mp hm).2
    have hsubx := congrArg (fun g : σ →₀ ℕ ↦ g x) hsub
    simp [hmx] at hsubx
    exact hdx hsubx.symm

theorem degreeOf_topCoeff_self (x : σ) (f : MvPolynomial σ K) :
    (topCoeff x f).degreeOf x = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun d hd ↦ ?_
  have hne : (topCoeff x f).coeff d ≠ 0 := mem_support_iff.mp hd
  rw [coeff_topCoeff] at hne
  split_ifs at hne with hdx
  · exact le_of_eq hdx
  · exact absurd rfl hne

theorem topCoeff_ne_zero {x : σ} {f : MvPolynomial σ K} (hf : f ≠ 0) :
    topCoeff x f ≠ 0 := by
  classical
  have hne : f.support.Nonempty := support_nonempty.mpr hf
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (fun m ↦ m x) hne
  have hdeg : f.degreeOf x = m x := by
    rw [degreeOf_eq_sup]
    exact le_antisymm (Finset.sup_le fun d hd ↦ hmax d hd)
      (Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d x) hm)
  intro h0
  let d := m - Finsupp.single x (f.degreeOf x)
  have hdx : d x = 0 := by simp [d, hdeg]
  have hadd : d + Finsupp.single x (f.degreeOf x) = m := by
    ext u
    by_cases hu : u = x
    · subst hu; simp [d, hdeg]
    · simp [d, hu]
  have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff d) h0
  rw [coeff_topCoeff, ite_eq_left hdx, hadd, AddMonoidAlgebra.coeff_zero] at hc
  exact mem_support_iff.mp hm hc

theorem topCoeff_mul {x : σ} {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    topCoeff x (f * g) = topCoeff x f * topCoeff x g := by
  classical
  ext d
  rw [coeff_topCoeff, coeff_mul, degreeOf_mul_eq hf hg]
  by_cases hdx : d x = 0
  · rw [ite_eq_left hdx, coeff_mul]
    set df := f.degreeOf x
    set dg := g.degreeOf x
    refine Finset.sum_bij_ne_zero (fun ab _ _ ↦ (ab.1 - Finsupp.single x df, ab.2 - Finsupp.single x dg))
      ?_ ?_ ?_ ?_
    · intro ab hab hne
      have habs : ab.1 + ab.2 = d + Finsupp.single x (df + dg) := Finset.mem_antidiagonal.mp hab
      have hf0 : f.coeff ab.1 ≠ 0 := left_ne_zero_of_mul hne
      have hg0 : g.coeff ab.2 ≠ 0 := right_ne_zero_of_mul hne
      have h1le : ab.1 x ≤ df := monomial_le_degreeOf x (mem_support_iff.mpr hf0)
      have h2le : ab.2 x ≤ dg := monomial_le_degreeOf x (mem_support_iff.mpr hg0)
      have hsumx : ab.1 x + ab.2 x = df + dg := by
        have := congrArg (fun h : σ →₀ ℕ ↦ h x) habs
        simpa [hdx] using this
      have h1eq : ab.1 x = df := by omega
      have h2eq : ab.2 x = dg := by omega
      refine Finset.mem_antidiagonal.mpr ?_
      ext u
      have hu := congrArg (fun h : σ →₀ ℕ ↦ h u) habs
      by_cases hux : u = x
      · subst hux; simp [h1eq, h2eq, hdx]
      · simpa [hux] using hu
    · intro ab1 hab1 hne1 ab2 hab2 hne2 heq
      have h11 : ab1.1 x = df := by
        have habs := Finset.mem_antidiagonal.mp hab1
        have h1le := monomial_le_degreeOf x (mem_support_iff.mpr (left_ne_zero_of_mul hne1))
        have h2le := monomial_le_degreeOf x (mem_support_iff.mpr (right_ne_zero_of_mul hne1))
        have hsumx := congrArg (fun h : σ →₀ ℕ ↦ h x) habs
        simp [hdx] at hsumx; omega
      have h12 : ab1.2 x = dg := by
        have habs := Finset.mem_antidiagonal.mp hab1
        have hsumx := congrArg (fun h : σ →₀ ℕ ↦ h x) habs
        simp [hdx, h11] at hsumx; omega
      have h21 : ab2.1 x = df := by
        have habs := Finset.mem_antidiagonal.mp hab2
        have h1le := monomial_le_degreeOf x (mem_support_iff.mpr (left_ne_zero_of_mul hne2))
        have h2le := monomial_le_degreeOf x (mem_support_iff.mpr (right_ne_zero_of_mul hne2))
        have hsumx := congrArg (fun h : σ →₀ ℕ ↦ h x) habs
        simp [hdx] at hsumx; omega
      have h22 : ab2.2 x = dg := by
        have habs := Finset.mem_antidiagonal.mp hab2
        have hsumx := congrArg (fun h : σ →₀ ℕ ↦ h x) habs
        simp [hdx, h21] at hsumx; omega
      have heq1 := congrArg Prod.fst heq
      have heq2 := congrArg Prod.snd heq
      refine Prod.ext ?_ ?_
      · ext u
        by_cases hux : u = x
        · subst hux; rw [h11, h21]
        · have := congrArg (fun h : σ →₀ ℕ ↦ h u) heq1
          simpa [hux] using this
      · ext u
        by_cases hux : u = x
        · subst hux; rw [h12, h22]
        · have := congrArg (fun h : σ →₀ ℕ ↦ h u) heq2
          simpa [hux] using this
    · intro pq hpq hne
      have hpqs : pq.1 + pq.2 = d := Finset.mem_antidiagonal.mp hpq
      have h1x : pq.1 x = 0 := by
        have := congrArg (fun h : σ →₀ ℕ ↦ h x) hpqs
        simp [hdx] at this; omega
      have h2x : pq.2 x = 0 := by
        have := congrArg (fun h : σ →₀ ℕ ↦ h x) hpqs
        simp [hdx] at this; omega
      rw [coeff_topCoeff, ite_eq_left h1x, coeff_topCoeff, ite_eq_left h2x] at hne
      refine ⟨(pq.1 + Finsupp.single x df, pq.2 + Finsupp.single x dg), ?_, hne, ?_⟩
      · refine Finset.mem_antidiagonal.mpr ?_
        ext u
        have hu := congrArg (fun h : σ →₀ ℕ ↦ h u) hpqs
        by_cases hux : u = x
        · subst hux; simp [h1x, h2x, hdx]
        · simpa [hux] using hu
      · refine Prod.ext ?_ ?_
        · ext u; by_cases hux : u = x <;> simp [hux, h1x]
        · ext u; by_cases hux : u = x <;> simp [hux, h2x]
    · intro ab hab hne
      have habs : ab.1 + ab.2 = d + Finsupp.single x (df + dg) := Finset.mem_antidiagonal.mp hab
      have h1le := monomial_le_degreeOf x (mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have h2le := monomial_le_degreeOf x (mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have hsumx := congrArg (fun h : σ →₀ ℕ ↦ h x) habs
      simp [hdx] at hsumx
      have h1eq : ab.1 x = df := by omega
      have h2eq : ab.2 x = dg := by omega
      have hs1x : (ab.1 - Finsupp.single x df) x = 0 := by simp [h1eq]
      have hs2x : (ab.2 - Finsupp.single x dg) x = 0 := by simp [h2eq]
      have hrec1 : ab.1 - Finsupp.single x df + Finsupp.single x df = ab.1 := by
        ext u; by_cases hux : u = x <;> simp [hux, h1eq]
      have hrec2 : ab.2 - Finsupp.single x dg + Finsupp.single x dg = ab.2 := by
        ext u; by_cases hux : u = x <;> simp [hux, h2eq]
      rw [coeff_topCoeff, ite_eq_left hs1x, coeff_topCoeff, ite_eq_left hs2x, hrec1, hrec2]
  · rw [ite_eq_right hdx, coeff_mul]
    symm
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpqs : pq.1 + pq.2 = d := Finset.mem_antidiagonal.mp hpq
    have hsumx : pq.1 x + pq.2 x = d x := by
      have := congrArg (fun h : σ →₀ ℕ ↦ h x) hpqs
      simpa using this
    by_cases h1 : pq.1 x = 0
    · have h2 : pq.2 x ≠ 0 := by omega
      rw [coeff_topCoeff x g, ite_eq_right h2, mul_zero]
    · rw [coeff_topCoeff x f, ite_eq_right h1, zero_mul]

theorem topCoeff_eq_self_of_degreeOf_zero {x : σ} {f : MvPolynomial σ K} (h0 : f.degreeOf x = 0) :
    topCoeff x f = f := by
  classical
  ext d
  rw [coeff_topCoeff, h0, Finsupp.single_zero, add_zero]
  by_cases hdx : d x = 0
  · simp [hdx]
  · simp only [hdx, ite_false]
    symm
    by_contra hne
    have := (monomial_le_degreeOf x (mem_support_iff.mpr hne)).trans_eq h0
    omega

theorem topCoeff_eq_pderiv_of_degreeOf_eq_one {x : σ} {f : MvPolynomial σ K}
    (h1 : f.degreeOf x = 1) : topCoeff x f = pderiv x f := by
  classical
  ext d
  rw [coeff_topCoeff, h1, coeff_pderiv]
  by_cases hdx : d x = 0
  · simp [hdx]
  · simp only [hdx, ite_false]
    symm
    have h0 : f.coeff (d + Finsupp.single x 1) = 0 := by
      by_contra hne
      have hle := (monomial_le_degreeOf x (mem_support_iff.mpr hne)).trans_eq h1
      simp at hle
      omega
    rw [h0, zero_mul]

theorem mem_support_of_mem_support_topCoeff {x : σ} {f : MvPolynomial σ K} {d : σ →₀ ℕ}
    (hd : d ∈ (topCoeff x f).support) :
    d + Finsupp.single x (f.degreeOf x) ∈ f.support := by
  have hne : (topCoeff x f).coeff d ≠ 0 := mem_support_iff.mp hd
  rw [coeff_topCoeff] at hne
  split_ifs at hne with hdx
  · exact mem_support_iff.mpr hne
  · exact absurd rfl hne

theorem topCoeff_prod {ι : Type*} (x : σ) (s : Finset ι) (F : ι → MvPolynomial σ K)
    (hF : ∀ i ∈ s, F i ≠ 0) :
    topCoeff x (∏ i ∈ s, F i) = ∏ i ∈ s, topCoeff x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact topCoeff_eq_self_of_degreeOf_zero (degreeOf_one x)
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha : F a ≠ 0 := hF a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, F i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [topCoeff_mul ha hs, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

omit [DecidableEq σ] in
theorem degreeOf_prod_eq {ι : Type*} (x : σ) (s : Finset ι) (F : ι → MvPolynomial σ K)
    (hF : ∀ i ∈ s, F i ≠ 0) :
    (∏ i ∈ s, F i).degreeOf x = ∑ i ∈ s, (F i).degreeOf x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : F a ≠ 0 := hF a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, F i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [degreeOf_mul_eq ha hs, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Iterated `topCoeff` along a list of variables preserves nonzeroness and yields a monomial in `f.support`
whose exponents at each variable in the list are bounded below by the step degrees! -/
noncomputable def iterTopCoeff : List σ → MvPolynomial σ K → MvPolynomial σ K
  | [], f => f
  | x :: xs, f => iterTopCoeff xs (topCoeff x f)

theorem iterTopCoeff_ne_zero (xs : List σ) {f : MvPolynomial σ K} (hf : f ≠ 0) :
    iterTopCoeff xs f ≠ 0 := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih => exact ih (topCoeff_ne_zero hf)

theorem exists_support_ge_of_iterTopCoeff (xs : List σ) (hnd : xs.Nodup)
    {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ m ∈ f.support,
      ∀ (i : Fin xs.length),
        (iterTopCoeff (xs.take i.1) f).degreeOf (xs.get i) ≤ m (xs.get i) := by
  induction xs generalizing f with
  | nil =>
    obtain ⟨m, hm⟩ := support_nonempty.mpr hf
    exact ⟨m, hm, fun i ↦ Fin.elim0 i⟩
  | cons x xs ih =>
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    obtain ⟨d, hd, hge⟩ := ih hnd_xs (topCoeff_ne_zero hf)
    refine ⟨d + Finsupp.single x (f.degreeOf x), mem_support_of_mem_support_topCoeff hd, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [iterTopCoeff]
    · intro j
      have hjne : x ≠ xs[j.1] := fun heq ↦ hx_not (heq ▸ List.getElem_mem j.2)
      have h := hge j
      simpa [iterTopCoeff, Finsupp.add_apply, Finsupp.single_apply, hjne] using h

end TopCoeff

section AllZeroAnalysis

variable {K : Type*} [Field K]

/-- General chain rule for `pderiv` through `eval₂ C f`. -/
theorem pderiv_eval₂_eq_sum {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
    (R : MvPolynomial ι K) (f : ι → MvPolynomial τ K) (x : τ) :
    pderiv x (eval₂ C f R) = ∑ v : ι, eval₂ C f (pderiv v R) * pderiv x (f v) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p1 p2 h1 h2 =>
    simp only [eval₂_add, map_add, h1, h2, add_mul, Finset.sum_add_distrib]
  | mul_X p v hp =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, hp]
    have hsplit : ∑ u : ι, eval₂ C f (p * pderiv u (X v) + X v * pderiv u p) * pderiv x (f u) =
        (∑ u : ι, eval₂ C f p * eval₂ C f (pderiv u (X v)) * pderiv x (f u)) +
        (∑ u : ι, f v * eval₂ C f (pderiv u p) * pderiv x (f u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [eval₂_add, eval₂_mul, eval₂_X]; ring
    rw [hsplit]
    have h1 : (∑ u : ι, eval₂ C f p * eval₂ C f (pderiv u (X v)) * pderiv x (f u)) =
        eval₂ C f p * pderiv x (f v) := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [pderiv_X_of_ne (Ne.symm huv)]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    have h2 : (∑ u : ι, f v * eval₂ C f (pderiv u p) * pderiv x (f u)) =
        f v * ∑ u : ι, eval₂ C f (pderiv u p) * pderiv x (f u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; ring
    rw [h1, h2]

/-- Weight-3 (`W_3`) degree of a monomial `s : Vertex 4 →₀ ℕ`. -/
def w3Deg (s : Vertex 4 →₀ ℕ) : ℕ :=
  ∑ q : Fin 4, s (lagW3 q)

/-- Upper-face initial-vertex variable map on `W_{≤2}` (`0` on `W_3 ∪ {top4V}`). -/
noncomputable def upInitPoly (i : Fin 5) : Vertex 4 → MvPolynomial (Fin 26) K :=
  fun v ↦ match initIdxOpt (insertBit (vtxBit v) i true) with | some idx => X idx | none => 0

theorem upInitPoly_lagW3 (i : Fin 5) (q : Fin 4) : (upInitPoly i (lagW3 q) : MvPolynomial (Fin 26) K) = 0 := by
  unfold upInitPoly
  rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit]

theorem upInitPoly_top4V (i : Fin 5) : (upInitPoly i top4V : MvPolynomial (Fin 26) K) = 0 := by
  unfold upInitPoly
  have h15 : vtxBit top4V = 15 := by rw [← vtx_top, vtxBit_vtx]
  have h31 : ∀ j : Fin 5, insertBit 15 j true = 31 := by decide
  have hnone : initIdxOpt 31 = none := by decide
  rw [h15, h31 i, hnone]

theorem degreeOf_upInitPoly_wStarIdx (i a b : Fin 5) (hab : a ≠ b) (h : i = a ∨ i = b)
    (v : Vertex 4) : (upInitPoly i v : MvPolynomial (Fin 26) K).degreeOf (wStarIdx a b) = 0 := by
  unfold upInitPoly
  cases ho : initIdxOpt (insertBit (vtxBit v) i true) with
  | none => simp
  | some idx =>
    have hne : idx ≠ wStarIdx a b := by
      intro heq; subst heq
      exact initIdxOpt_insertBit_true_ne_wStarIdx (vtxBit v) i a b hab h ho
    rw [degreeOf_X, ite_eq_right (Ne.symm hne)]

theorem degreeOf_prod_upInitPoly_wStarIdx (i a b : Fin 5) (hab : a ≠ b) (h : i = a ∨ i = b)
    (t : Finset (Vertex 4)) (s : Vertex 4 →₀ ℕ) :
    (∏ v ∈ t, (upInitPoly i v : MvPolynomial (Fin 26) K) ^ s v).degreeOf (wStarIdx a b) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert v t hvt iht =>
    rw [Finset.prod_insert hvt]
    have hpow : ((upInitPoly i v : MvPolynomial (Fin 26) K) ^ s v).degreeOf (wStarIdx a b) = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_upInitPoly_wStarIdx i a b hab h v, mul_zero]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hpow, iht]))

theorem degreeOf_lowPolyMap_wStarIdx_of_ne (c a b : Fin 5) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (v : Vertex 4) :
    (lowPolyMap c v : MvPolynomial (Fin 26) K).degreeOf (wStarIdx a b) = 0 := by
  unfold lowPolyMap
  cases ho : initIdxOpt (insertBit (vtxBit v) c false) with
  | none => simp
  | some idx =>
    have hne : idx ≠ wStarIdx a b := by
      intro heq; subst heq
      exact insertBit_false_ne_wStar_of_ne (vtxBit v) c a b hab hca hcb
        (initIdxOpt_inj ho (initIdxOpt_wStar a b hab))
    rw [degreeOf_X, ite_eq_right (Ne.symm hne)]

theorem lowPolyMap_lagW3 (c : Fin 5) (q : Fin 4) :
    (lowPolyMap c (lagW3 q) : MvPolynomial (Fin 26) K) = X (wStarIdx c (c.succAbove q)) := by
  unfold lowPolyMap
  rw [vtxBit_lagW3, insertBit_lagIdx_false, initIdxOpt_wStar c (c.succAbove q) (Fin.succAbove_ne c q).symm]

/-- Differentiating `eval₂ C (lowPolyMap c) Q` w.r.t. `wStarIdx c (c.succAbove q)` is
`eval₂ C (lowPolyMap c) (pderiv (lagW3 q) Q)` whenever `Q.degreeOf top4V = 0`! -/
theorem pderiv_eval₂_lowPolyMap {Q : MvPolynomial (Vertex 4) K} (_hQ : Q.degreeOf top4V = 0)
    (c : Fin 5) (q : Fin 4) :
    pderiv (wStarIdx c (c.succAbove q)) (eval₂ C (lowPolyMap c) Q) =
      eval₂ C (lowPolyMap c) (pderiv (lagW3 q) Q) := by
  classical
  rw [pderiv_eval₂_eq_sum Q (lowPolyMap c) (wStarIdx c (c.succAbove q))]
  rw [Finset.sum_eq_single (lagW3 q)]
  · rw [lowPolyMap_lagW3, pderiv_X_self, mul_one]
  · intro v _ hvq
    have hpd0 : pderiv (wStarIdx c (c.succAbove q)) (lowPolyMap c v : MvPolynomial (Fin 26) K) = 0 := by
      unfold lowPolyMap
      cases ho : initIdxOpt (insertBit (vtxBit v) c false) with
      | none => simp
      | some idx =>
        have hne : idx ≠ wStarIdx c (c.succAbove q) := by
          intro heq; subst heq
          rcases (initIdxOpt_insertBit_low_eq_wStarIdx_iff (vtxBit v) c c (c.succAbove q)
            (Fin.succAbove_ne c q).symm).mp ho with ⟨_, q', hq', hv'⟩ | ⟨hcb, _⟩
          · have hqq : q' = q := Fin.succAbove_right_injective hq'
            subst hqq
            exact hvq (by rw [← vtx_vtxBit v, hv', ← vtxBit_lagW3, vtx_vtxBit])
          · exact (Fin.succAbove_ne c q) hcb.symm
        dsimp only
        rw [pderiv_X_of_ne hne]
    rw [hpd0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ (lagW3 q)) hnot

/-- `degreeOf (wStarIdx a b) (eval₂ C (lowPolyMap c) Q) = 0` when `c ≠ a` and `c ≠ b`. -/
theorem degreeOf_eval₂_lowPolyMap_wStarIdx_of_ne (Q : MvPolynomial (Vertex 4) K)
    (c a b : Fin 5) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (eval₂ C (lowPolyMap c) Q).degreeOf (wStarIdx a b) = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C k => simp
  | add p1 p2 h1 h2 =>
    rw [eval₂_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by rw [h1, h2]; simp))
  | mul_X p v hp =>
    rw [eval₂_mul, eval₂_X]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans
      (by rw [hp, degreeOf_lowPolyMap_wStarIdx_of_ne c a b hab hca hcb v]))

/-- `degreeOf (wStarIdx c (c.succAbove q)) (eval₂ C (lowPolyMap c) Q) = Q.degreeOf (lagW3 q)`
whenever `Q.degreeOf top4V = 0`! -/
theorem degreeOf_eval₂_lowPolyMap_eq {Q : MvPolynomial (Vertex 4) K} (hQ : Q.degreeOf top4V = 0)
    (c : Fin 5) (q : Fin 4) :
    (eval₂ C (lowPolyMap c) Q).degreeOf (wStarIdx c (c.succAbove q)) = Q.degreeOf (lagW3 q) := by
  classical
  -- `lowPolyMap c` maps `Vertex 4 \ {top4V}` injectively to `Fin 26` variables `X (idx v)`!
  let idxOf : Vertex 4 → Fin 26 := fun v ↦ (initIdxOpt (insertBit (vtxBit v) c false)).getD 0
  have hidx_eq : ∀ v ≠ top4V, initIdxOpt (insertBit (vtxBit v) c false) = some (idxOf v) := by
    intro v hvt
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have hlt : weight (vtx5 (insertBit (vtxBit v) c false)) < 4 :=
      insertBit_false_lt_top (vtxBit v) hv15 c
    have his : (initIdxOpt (insertBit (vtxBit v) c false)).isSome = true := by
      have hall : ∀ (b : Fin 16) (j : Fin 5), b ≠ 15 → (initIdxOpt (insertBit b j false)).isSome = true := by decide
      exact hall (vtxBit v) c hv15
    rcases Option.isSome_iff_exists.mp his with ⟨idx, hidx⟩
    simp [idxOf, hidx]
  have hidx_inj : ∀ u1 u2, u1 ≠ top4V → u2 ≠ top4V → idxOf u1 = idxOf u2 → u1 = u2 := by
    intro u1 u2 h1 h2 heq
    have hw := initIdxOpt_inj (hidx_eq u1 h1) (heq ▸ hidx_eq u2 h2)
    have hv := insertBit_false_injective c hw
    rw [← vtx_vtxBit u1, ← vtx_vtxBit u2, hv]
  have hidx_lag : idxOf (lagW3 q) = wStarIdx c (c.succAbove q) := by
    simp [idxOf, vtxBit_lagW3, insertBit_lagIdx_false,
      initIdxOpt_wStar c (c.succAbove q) (Fin.succAbove_ne c q).symm]
  -- Now compare `eval₂ C (lowPolyMap c) Q` directly with `rename idxOf Q`!
  have hren : eval₂ C (lowPolyMap c) Q = rename idxOf Q := by
    rw [Q.as_sum, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval₂_monomial, rename_monomial, monomial_eq]
    congr 1
    rw [Finsupp.prod, Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add]), Finsupp.prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    congr 1
    have hvt : v ≠ top4V := by
      intro h; subst h
      have hpos : 0 < s top4V := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := (monomial_le_degreeOf top4V hs).trans_eq hQ
      omega
    unfold lowPolyMap
    rw [hidx_eq v hvt]
  rw [hren, ← hidx_lag]
  -- Compute `(rename idxOf Q).coeff (Finsupp.mapDomain idxOf s)` via `support`!
  have hcoeff_eq : ∀ s : Vertex 4 →₀ ℕ, s top4V = 0 →
      (rename idxOf Q).coeff (Finsupp.mapDomain idxOf s) = Q.coeff s := by
    intro s hs0
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, coeff_sum]
    by_cases hs : s ∈ Q.support
    · rw [Finset.sum_eq_single s]
      · simp [rename_monomial, coeff_monomial]
      · intro t ht hts
        rw [rename_monomial, coeff_monomial, ite_eq_right]
        intro hmap
        apply hts
        have ht0 : t top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V ht).trans_eq hQ)
        ext v
        by_cases hvt : v = top4V
        · subst hvt; rw [ht0, hs0]
        · have hv := congrArg (fun g : Fin 26 →₀ ℕ ↦ g (idxOf v)) hmap
          have hmt : ∀ (m : Vertex 4 →₀ ℕ), m top4V = 0 → Finsupp.mapDomain idxOf m (idxOf v) = m v := by
            intro m hm0
            rw [Finsupp.mapDomain_apply, Finsupp.sum]
            by_cases hmv : v ∈ m.support
            · rw [Finset.sum_eq_single v]
              · exact Finsupp.single_eq_same
              · intro u hu huv
                have hut : u ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hm0)
                rw [Finsupp.single_apply, ite_eq_right]
                exact fun h ↦ huv (hidx_inj u v hut hvt h)
              · intro hnot; exact absurd hmv hnot
            · rw [Finsupp.notMem_support_iff.mp hmv]
              refine Finset.sum_eq_zero fun u hu ↦ ?_
              have hut : u ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hm0)
              have huv : u ≠ v := fun h ↦ hmv (h ▸ hu)
              rw [Finsupp.single_apply, ite_eq_right]
              exact fun h ↦ huv (hidx_inj u v hut hvt h)
          rw [hmt t ht0, hmt s hs0] at hv
          exact hv
      · intro hnot; exact absurd hs hnot
    · rw [notMem_support_iff.mp hs]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [rename_monomial, coeff_monomial, ite_eq_right]
      intro hmap
      have ht0 : t top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V ht).trans_eq hQ)
      have hts : t = s := by
        ext v
        by_cases hvt : v = top4V
        · subst hvt; rw [ht0, hs0]
        · have hv := congrArg (fun g : Fin 26 →₀ ℕ ↦ g (idxOf v)) hmap
          have hmt : ∀ (m : Vertex 4 →₀ ℕ), m top4V = 0 → Finsupp.mapDomain idxOf m (idxOf v) = m v := by
            intro m hm0
            rw [Finsupp.mapDomain_apply, Finsupp.sum]
            by_cases hmv : v ∈ m.support
            · rw [Finset.sum_eq_single v]
              · exact Finsupp.single_eq_same
              · intro u hu huv
                have hut : u ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hm0)
                rw [Finsupp.single_apply, ite_eq_right]
                exact fun h ↦ huv (hidx_inj u v hut hvt h)
              · intro hnot; exact absurd hmv hnot
            · rw [Finsupp.notMem_support_iff.mp hmv]
              refine Finset.sum_eq_zero fun u hu ↦ ?_
              have hut : u ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hm0)
              have huv : u ≠ v := fun h ↦ hmv (h ▸ hu)
              rw [Finsupp.single_apply, ite_eq_right]
              exact fun h ↦ huv (hidx_inj u v hut hvt h)
          rw [hmt t ht0, hmt s hs0] at hv
          exact hv
      exact hs (hts ▸ ht)
  have hmap_apply : ∀ s : Vertex 4 →₀ ℕ, s top4V = 0 →
      Finsupp.mapDomain idxOf s (idxOf (lagW3 q)) = s (lagW3 q) := by
    intro s hs0
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    by_cases hmv : lagW3 q ∈ s.support
    · rw [Finset.sum_eq_single (lagW3 q)]
      · exact Finsupp.single_eq_same
      · intro u hu huv
        have hut : u ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hs0)
        rw [Finsupp.single_apply, ite_eq_right]
        exact fun h ↦ huv (hidx_inj u (lagW3 q) hut (lagW3_ne_top4V q) h)
      · intro hnot; exact absurd hmv hnot
    · rw [Finsupp.notMem_support_iff.mp hmv]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hut : u ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hs0)
      have huv : u ≠ lagW3 q := fun h ↦ hmv (h ▸ hu)
      rw [Finsupp.single_apply, ite_eq_right]
      exact fun h ↦ huv (hidx_inj u (lagW3 q) hut (lagW3_ne_top4V q) h)
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun d hd ↦ ?_
    have hne : (rename idxOf Q).coeff d ≠ 0 := mem_support_iff.mp hd
    rw [Q.as_sum, map_sum, coeff_sum] at hne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [rename_monomial, coeff_monomial] at hcs
    split_ifs at hcs with hds
    · subst hds
      have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hQ)
      rw [hmap_apply s hs0]
      exact Finset.le_sup (f := fun m : Vertex 4 →₀ ℕ ↦ m (lagW3 q)) hs
    · exact absurd rfl hcs
  · refine Finset.sup_le fun s hs ↦ ?_
    have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hQ)
    have hmem : Finsupp.mapDomain idxOf s ∈ (rename idxOf Q).support := by
      rw [mem_support_iff, hcoeff_eq s hs0]
      exact mem_support_iff.mp hs
    rw [← hmap_apply s hs0]
    exact Finset.le_sup (f := fun d : Fin 26 →₀ ℕ ↦ d (idxOf (lagW3 q))) hmem

/-- `eval₂ C (lowPolyMap c) Q ≠ 0` whenever `Q ≠ 0` and `Q.degreeOf top4V = 0`. -/
theorem eval₂_lowPolyMap_ne_zero {Q : MvPolynomial (Vertex 4) K} (hQ : Q.degreeOf top4V = 0)
    (hQne : Q ≠ 0) (c : Fin 5) : eval₂ C (lowPolyMap c) Q ≠ 0 := by
  classical
  -- Reuse the exact injectivity of `lowPolyMap c` on `Vertex 4 \ {top4V}`:
  intro h0
  -- Evaluate at `e` built from any `x : Vertex 4 → K`? Even simpler: `eval₂ C (lowPolyMap c) Q = 0`
  -- implies `∀ a : Vertex 4 → K, eval a Q = 0`? Only for infinite K! Better: use `coeff_eval₂` directly
  -- by finding a right inverse `f : Fin 26 → Vertex 4`!
  let lift : Fin 26 → MvPolynomial (Vertex 4) K := fun idx ↦
    let w := initBit idx
    if vtx5 w c = false then X (vtx (vtxBit (fun q : Fin 4 ↦ vtx5 w (c.succAbove q)))) else 0
  have hcomp : ∀ v ≠ top4V, eval₂ C lift (lowPolyMap c v) = X v := by
    intro v hvt
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have his : (initIdxOpt (insertBit (vtxBit v) c false)).isSome = true := by
      have hall : ∀ (b : Fin 16) (j : Fin 5), b ≠ 15 → (initIdxOpt (insertBit b j false)).isSome = true := by decide
      exact hall (vtxBit v) c hv15
    rcases Option.isSome_iff_exists.mp his with ⟨idx, hidx⟩
    unfold lowPolyMap
    rw [hidx, eval₂_X]
    have hw : initBit idx = insertBit (vtxBit v) c false := (initIdxOpt_some_iff _ _).mp hidx
    dsimp only [lift]
    rw [hw]
    have hbit : vtx5 (insertBit (vtxBit v) c false) c = false := by
      rw [vtx5_insertBit]; simp
    rw [ite_eq_left hbit]
    congr 1
    rw [vtx_vtxBit]
    funext q
    rw [vtx5_insertBit, Fin.insertNth_apply_succAbove, vtx_vtxBit]
  have hev : eval₂ C lift (eval₂ C (lowPolyMap c) Q) = Q := by
    rw [Q.as_sum, eval₂_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval₂_monomial, eval₂_mul, eval₂_C, monomial_eq]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, eval₂_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [eval₂_pow]
    congr 1
    have hvt : v ≠ top4V := by
      intro h; subst h
      have hpos : 0 < s top4V := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := (monomial_le_degreeOf top4V hs).trans_eq hQ
      omega
    exact hcomp v hvt
  rw [h0, eval₂_zero] at hev
  exact hQne hev.symm

/-- `eval₂ C (upInitPoly i) Q ≠ 0` whenever `Q ≠ 0`, `Q.degreeOf top4V = 0`, and `∀ q, Q.degreeOf (lagW3 q) = 0`. -/
theorem eval₂_upInitPoly_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hQtop : Q.degreeOf top4V = 0) (hQW3 : ∀ q : Fin 4, Q.degreeOf (lagW3 q) = 0)
    (hQne : Q ≠ 0) (i : Fin 5) : eval₂ C (upInitPoly i) Q ≠ 0 := by
  classical
  intro h0
  let lift : Fin 26 → MvPolynomial (Vertex 4) K := fun idx ↦
    let w := initBit idx
    if vtx5 w i = true then X (fun q : Fin 4 ↦ vtx5 w (i.succAbove q)) else 0
  have hcomp : ∀ v, v ≠ top4V → (∀ q : Fin 4, v ≠ lagW3 q) → eval₂ C lift (upInitPoly i v) = X v := by
    intro v hvt hnotW3
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have hvnot : ∀ q : Fin 4, vtxBit v ≠ lagIdx q := fun q h ↦
      hnotW3 q (by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit])
    have his := initIdxOpt_insertBit_true_isSome hv15 hvnot i
    rcases Option.isSome_iff_exists.mp his with ⟨idx, hidx⟩
    unfold upInitPoly
    rw [hidx, eval₂_X]
    have hw : initBit idx = insertBit (vtxBit v) i true := (initIdxOpt_some_iff _ _).mp hidx
    dsimp only [lift]
    rw [hw]
    have hbit : vtx5 (insertBit (vtxBit v) i true) i = true := by
      rw [vtx5_insertBit]; simp
    rw [ite_eq_left hbit]
    congr 1
    funext q
    rw [vtx5_insertBit, Fin.insertNth_apply_succAbove, vtx_vtxBit]
  have hev : eval₂ C lift (eval₂ C (upInitPoly i) Q) = Q := by
    rw [Q.as_sum, eval₂_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval₂_monomial, eval₂_mul, eval₂_C, monomial_eq]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, eval₂_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [eval₂_pow]
    congr 1
    have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hvt : v ≠ top4V := by
      intro h; subst h
      have hle := (monomial_le_degreeOf top4V hs).trans_eq hQtop
      omega
    have hnotW3 : ∀ q : Fin 4, v ≠ lagW3 q := by
      intro q h; subst h
      have hle := (monomial_le_degreeOf (lagW3 q) hs).trans_eq (hQW3 q)
      omega
    exact hcomp v hvt hnotW3
  rw [h0, eval₂_zero] at hev
  exact hQne hev.symm

/-- Power-series order lower bound for a product of series with known vanishing orders. -/
private theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {f : PowerSeries R} {a : ℕ}
    (hf : ∀ n < a, PowerSeries.coeff n f = 0) (e : ℕ) :
    ∀ n < e * a, PowerSeries.coeff n (f ^ e) = 0 := by
  induction e with
  | zero => intro n hn; simp at hn
  | succ e ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hpq
    by_cases h1 : pq.1 < e * a
    · rw [ih pq.1 h1, zero_mul]
    · have h2 : pq.2 < a := by
        rw [Nat.succ_mul] at hn; omega
      rw [hf pq.2 h2, mul_zero]

private theorem coeff_pow_eq_of_lt {R : Type*} [CommSemiring R] {f : PowerSeries R} {a : ℕ}
    (_ha : 1 ≤ a) (hf : ∀ n < a, PowerSeries.coeff n f = 0) (e : ℕ) :
    PowerSeries.coeff (e * a) (f ^ e) = (PowerSeries.coeff a f) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (e * a, a)]
    · rw [ih]
    · intro pq hpq hne
      have hsum := Finset.mem_antidiagonal.mp hpq
      rw [Nat.succ_mul] at hsum
      by_cases h1 : pq.1 < e * a
      · rw [coeff_pow_eq_zero_of_lt hf e pq.1 h1, zero_mul]
      · have h2 : pq.2 < a := by
          by_contra hge
          have h1' : pq.1 = e * a := by omega
          exact hne (Prod.ext h1' (by omega))
        rw [hf pq.2 h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.succ_mul e a).symm) hnot

private theorem coeff_finset_prod_eq_zero_of_lt {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (F : ι → PowerSeries R) (ord : ι → ℕ)
    (hF : ∀ i ∈ s, ∀ n < ord i, PowerSeries.coeff n (F i) = 0) :
    ∀ n < ∑ i ∈ s, ord i, PowerSeries.coeff n (∏ i ∈ s, F i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n hn; simp at hn
  | @insert a s has ih =>
    intro n hn
    rw [Finset.sum_insert has] at hn
    rw [Finset.prod_insert has, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hpq
    by_cases h1 : pq.1 < ord a
    · rw [hF a (Finset.mem_insert_self a s) pq.1 h1, zero_mul]
    · rw [ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) pq.2 (by omega), mul_zero]

private theorem coeff_finset_prod_eq_of_lt {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (F : ι → PowerSeries R) (ord : ι → ℕ)
    (hF : ∀ i ∈ s, ∀ n < ord i, PowerSeries.coeff n (F i) = 0) :
    PowerSeries.coeff (∑ i ∈ s, ord i) (∏ i ∈ s, F i) =
      ∏ i ∈ s, PowerSeries.coeff (ord i) (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, Finset.prod_insert has,
      PowerSeries.coeff_mul, Finset.sum_eq_single (ord a, ∑ i ∈ s, ord i)]
    · rw [ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
    · intro pq hpq hne
      have hsum := Finset.mem_antidiagonal.mp hpq
      by_cases h1 : pq.1 < ord a
      · rw [hF a (Finset.mem_insert_self a s) pq.1 h1, zero_mul]
      · have h2 : pq.2 < ∑ i ∈ s, ord i := by
          by_contra hge
          have h1' : pq.1 = ord a := by omega
          exact hne (Prod.ext h1' (by omega))
        rw [coeff_finset_prod_eq_zero_of_lt s F ord (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) pq.2 h2,
          mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : ord a + ∑ i ∈ s, ord i = ord a + ∑ i ∈ s, ord i)) hnot

/-- Exact order-lower-bound and top-order formula for a single monomial `s` evaluated on `upFaceSeries P i`
when `∀ m < d, phiPart P m = 0` (`d ≥ 2`). -/
theorem coeff_eval₂_upFaceSeries_monomial_lt {P : MvPolynomial (Vertex 4) K} {d : ℕ}
    (hd2 : 2 ≤ d) (hmin : ∀ m < d, phiPart P m = 0) (i : Fin 5)
    {s : Vertex 4 →₀ ℕ} (hstop : s top4V = 0) (a : K) {N : ℕ}
    (hN : N < s.degree + (d - 1) * w3Deg s) :
    PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (monomial s a)) = 0 := by
  classical
  rw [eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul, Finsupp.prod]
  suffices h0 : PowerSeries.coeff N (∏ v ∈ s.support, upFaceSeries P i v ^ s v) = 0 by
    rw [h0, mul_zero]
  let ord : Vertex 4 → ℕ := fun v ↦
    if ∃ q : Fin 4, v = lagW3 q then s v * d else s v
  have hord_sum : ∑ v ∈ s.support, ord v = s.degree + (d - 1) * w3Deg s := by
    have hsplit : ∑ v ∈ s.support, ord v =
        (∑ v ∈ s.support, s v) + (d - 1) * ∑ v ∈ s.support, (if ∃ q : Fin 4, v = lagW3 q then s v else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [ord]
      split_ifs
      · have := Nat.sub_add_cancel (show 1 ≤ d by omega)
        calc s v * d = s v * (1 + (d - 1)) := by rw [add_comm, this]
          _ = s v + (d - 1) * s v := by ring
      · simp
    rw [hsplit]
    congr 1
    congr 1
    -- Show `∑ v ∈ s.support, (if ∃ q, v = lagW3 q then s v else 0) = ∑ q : Fin 4, s (lagW3 q)`
    rw [← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun v hv _ ↦ Classical.choose (Finset.mem_filter.mp hv).2) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro v1 hv1 _ v2 hv2 _ heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hv1).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hv2).2
      rw [h1, h2, heq]
    · intro q _ hq0
      have hmem : lagW3 q ∈ s.support.filter (fun v ↦ ∃ q' : Fin 4, v = lagW3 q') :=
        Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hq0, ⟨q, rfl⟩⟩
      refine ⟨lagW3 q, hmem, hq0, ?_⟩
      exact lagW3_injective (Classical.choose_spec (Finset.mem_filter.mp hmem).2).symm
    · intro v hv _
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hv).2
      rw [← h1]
  refine coeff_finset_prod_eq_zero_of_lt s.support (fun v ↦ upFaceSeries P i v ^ s v) ord ?_ N
    (hord_sum ▸ hN)
  intro v hv
  dsimp only [ord]
  by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
  · rw [ite_eq_left hw3]
    obtain ⟨q, rfl⟩ := hw3
    refine coeff_pow_eq_zero_of_lt (a := d) ?_ (s (lagW3 q))
    intro n hn
    unfold upFaceSeries
    dsimp only
    rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
      PowerSeries.coeff_mk]
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ite_false, lowerPoly, hmin (n + 1) hn, eval₂_zero]
  · rw [ite_eq_right hw3]
    have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ hstop)
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have hvnot : ∀ q : Fin 4, vtxBit v ≠ lagIdx q := fun q h ↦
      hw3 ⟨q, by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit]⟩
    rcases Option.isSome_iff_exists.mp (initIdxOpt_insertBit_true_isSome hv15 hvnot i) with ⟨idx, hidx⟩
    intro n hn
    unfold upFaceSeries
    dsimp only
    rw [hidx, mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- Exact top-order formula when `N = s.degree + (d - 1) * w3Deg s`! -/
theorem coeff_eval₂_upFaceSeries_monomial_eq {P : MvPolynomial (Vertex 4) K} {d : ℕ}
    (hd2 : 2 ≤ d) (hmin : ∀ m < d, phiPart P m = 0) (i : Fin 5)
    {s : Vertex 4 →₀ ℕ} (hstop : s top4V = 0) (a : K) :
    PowerSeries.coeff (s.degree + (d - 1) * w3Deg s)
        (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (monomial s a)) =
      C a * (∏ v ∈ s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q), upInitPoly i v ^ s v) *
        (∏ q : Fin 4, lowerPoly P (i.succAbove q) d ^ s (lagW3 q)) := by
  classical
  rw [eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul, Finsupp.prod]
  let ord : Vertex 4 → ℕ := fun v ↦
    if ∃ q : Fin 4, v = lagW3 q then s v * d else s v
  have hord_sum : ∑ v ∈ s.support, ord v = s.degree + (d - 1) * w3Deg s := by
    have hsplit : ∑ v ∈ s.support, ord v =
        (∑ v ∈ s.support, s v) + (d - 1) * ∑ v ∈ s.support, (if ∃ q : Fin 4, v = lagW3 q then s v else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [ord]
      split_ifs
      · have := Nat.sub_add_cancel (show 1 ≤ d by omega)
        calc s v * d = s v * (1 + (d - 1)) := by rw [add_comm, this]
          _ = s v + (d - 1) * s v := by ring
      · simp
    rw [hsplit]
    congr 1; congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun v hv _ ↦ Classical.choose (Finset.mem_filter.mp hv).2) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro v1 hv1 _ v2 hv2 _ heq
      rw [Classical.choose_spec (Finset.mem_filter.mp hv1).2,
          Classical.choose_spec (Finset.mem_filter.mp hv2).2, heq]
    · intro q _ hq0
      have hmem : lagW3 q ∈ s.support.filter (fun v ↦ ∃ q' : Fin 4, v = lagW3 q') :=
        Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hq0, ⟨q, rfl⟩⟩
      exact ⟨lagW3 q, hmem, hq0, lagW3_injective (Classical.choose_spec (Finset.mem_filter.mp hmem).2).symm⟩
    · intro v hv _
      rw [← Classical.choose_spec (Finset.mem_filter.mp hv).2]
  rw [← hord_sum, coeff_finset_prod_eq_of_lt s.support (fun v ↦ upFaceSeries P i v ^ s v) ord]
  · rw [mul_assoc]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not s.support (fun v ↦ ∃ q : Fin 4, v = lagW3 q), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hnot : ¬∃ q : Fin 4, v = lagW3 q := (Finset.mem_filter.mp hv).2
      have hvs : v ∈ s.support := (Finset.mem_filter.mp hv).1
      have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hvs (h ▸ hstop)
      have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
      have hvnot : ∀ q : Fin 4, vtxBit v ≠ lagIdx q := fun q h ↦
        hnot ⟨q, by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit]⟩
      rcases Option.isSome_iff_exists.mp (initIdxOpt_insertBit_true_isSome hv15 hvnot i) with ⟨idx, hidx⟩
      dsimp only [ord]
      rw [ite_eq_right hnot]
      unfold upFaceSeries upInitPoly
      dsimp only
      rw [hidx, mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow]
      dsimp only
      rw [ite_eq_left rfl]
    · -- `W_3` product matches `∏ q : Fin 4, lowerPoly P (i.succAbove q) d ^ s (lagW3 q)`!
      refine Finset.prod_bij_ne_one (fun v hv _ ↦ Classical.choose (Finset.mem_filter.mp hv).2) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro v1 hv1 _ v2 hv2 _ heq
        rw [Classical.choose_spec (Finset.mem_filter.mp hv1).2,
            Classical.choose_spec (Finset.mem_filter.mp hv2).2, heq]
      · intro q _ hne
        have hq0 : s (lagW3 q) ≠ 0 := by
          intro h0; rw [h0, pow_zero] at hne; exact hne rfl
        have hmem : lagW3 q ∈ s.support.filter (fun v ↦ ∃ q' : Fin 4, v = lagW3 q') :=
          Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hq0, ⟨q, rfl⟩⟩
        refine ⟨lagW3 q, hmem, ?_, lagW3_injective (Classical.choose_spec (Finset.mem_filter.mp hmem).2).symm⟩
        intro h1
        apply hne
        have hval : PowerSeries.coeff (ord (lagW3 q)) (upFaceSeries P i (lagW3 q) ^ s (lagW3 q)) =
            lowerPoly P (i.succAbove q) d ^ s (lagW3 q) := by
          dsimp only [ord]
          rw [ite_eq_left ⟨q, rfl⟩]
          rw [coeff_pow_eq_of_lt (by omega) (fun n hn ↦ ?_)]
          · unfold upFaceSeries
            dsimp only
            rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
              PowerSeries.coeff_mk, ite_eq_right (by omega), missBit_w4Bit]
          · unfold upFaceSeries
            dsimp only
            rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
              PowerSeries.coeff_mk]
            rcases n with _ | n
            · simp
            · simp only [Nat.succ_ne_zero, ite_false, lowerPoly, hmin (n + 1) hn, eval₂_zero]
        rw [← hval, h1]
      · intro v hv _
        have hq := Classical.choose_spec (Finset.mem_filter.mp hv).2
        set q := Classical.choose (Finset.mem_filter.mp hv).2
        rw [hq]
        dsimp only [ord]
        rw [ite_eq_left ⟨q, rfl⟩]
        rw [coeff_pow_eq_of_lt (by omega) (fun n hn ↦ ?_)]
        · unfold upFaceSeries
          dsimp only
          rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
            PowerSeries.coeff_mk, ite_eq_right (by omega), missBit_w4Bit]
        · unfold upFaceSeries
          dsimp only
          rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
            PowerSeries.coeff_mk]
          rcases n with _ | n
          · simp
          · simp only [Nat.succ_ne_zero, ite_false, lowerPoly, hmin (n + 1) hn, eval₂_zero]
  · intro v hv
    dsimp only [ord]
    by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
    · rw [ite_eq_left hw3]
      obtain ⟨q, rfl⟩ := hw3
      refine coeff_pow_eq_zero_of_lt (a := d) ?_ (s (lagW3 q))
      intro n hn
      unfold upFaceSeries
      dsimp only
      rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
        PowerSeries.coeff_mk]
      rcases n with _ | n
      · simp
      · simp only [Nat.succ_ne_zero, ite_false, lowerPoly, hmin (n + 1) hn, eval₂_zero]
    · rw [ite_eq_right hw3]
      have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ hstop)
      have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
      have hvnot : ∀ q : Fin 4, vtxBit v ≠ lagIdx q := fun q h ↦
        hw3 ⟨q, by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit]⟩
      rcases Option.isSome_iff_exists.mp (initIdxOpt_insertBit_true_isSome hv15 hvnot i) with ⟨idx, hidx⟩
      intro n hn
      unfold upFaceSeries
      dsimp only
      rw [hidx, mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- Variable-isolation lemma: if `c ≠ i` and `s (lagW3 q) = 0` where `i.succAbove q = c`,
then `PowerSeries.coeff N (eval₂ ... (upFaceSeries P i) (monomial s a))` has degree `0` in `wStarIdx c i`! -/
theorem degreeOf_coeff_monomial_wStarIdx_zero {P : MvPolynomial (Vertex 4) K}
    (i : Fin 5) (q : Fin 4) {s : Vertex 4 →₀ ℕ} (hstop : s top4V = 0)
    (hsq : s (lagW3 q) = 0) (a : K) (N : ℕ) :
    (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (monomial s a))).degreeOf
      (wStarIdx (i.succAbove q) i) = 0 := by
  classical
  let x := wStarIdx (i.succAbove q) i
  have hne_ci : i.succAbove q ≠ i := Fin.succAbove_ne i q
  have hfactor : ∀ v ∈ s.support, ∀ n : ℕ,
      (PowerSeries.coeff n (upFaceSeries P i v)).degreeOf x = 0 := by
    intro v hv n
    have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ hstop)
    unfold upFaceSeries
    dsimp only
    cases ho : initIdxOpt (insertBit (vtxBit v) i true) with
    | some idx =>
      have hidx_ne : idx ≠ x := by
        intro heq; subst heq
        exact initIdxOpt_insertBit_true_ne_wStarIdx (vtxBit v) i (i.succAbove q) i hne_ci
          (Or.inr rfl) ho
      rw [← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow]
      split_ifs
      · rw [degreeOf_X, ite_eq_right (Ne.symm hidx_ne)]
      · simp
    | none =>
      have hw31 : insertBit (vtxBit v) i true ≠ 31 := by
        have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
        have hne : ∀ (b : Fin 16) (j : Fin 5), b ≠ 15 → insertBit b j true ≠ 31 := by decide
        exact hne (vtxBit v) i hv15
      rw [ite_eq_right hw31, PowerSeries.coeff_mk]
      split_ifs
      · simp
      · -- Here `v = lagW3 q'` for some `q' ≠ q`!
        have hq' : ∃ q' : Fin 4, v = lagW3 q' := by
          by_contra hnot
          have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
          have hvnot : ∀ q' : Fin 4, vtxBit v ≠ lagIdx q' := fun q' h ↦
            hnot ⟨q', by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit]⟩
          have his := initIdxOpt_insertBit_true_isSome hv15 hvnot i
          rw [ho] at his; simp at his
        obtain ⟨q', rfl⟩ := hq'
        have hqq' : q' ≠ q := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ hsq)
        rw [vtxBit_lagW3, insertBit_lagIdx_true, missBit_w4Bit]
        have hc_ne1 : i.succAbove q' ≠ i.succAbove q := fun h ↦ hqq' (Fin.succAbove_right_injective h)
        have hc_ne2 : i.succAbove q' ≠ i := Fin.succAbove_ne i q'
        exact degreeOf_eval₂_lowPolyMap_wStarIdx_of_ne _ _ _ _ hne_ci hc_ne1 hc_ne2
  -- Lifting `∀ n, (coeff n f).degreeOf x = 0` across powers and products of power series:
  have hmul : ∀ (F G : PowerSeries (MvPolynomial (Fin 26) K)),
      (∀ n, (PowerSeries.coeff n F).degreeOf x = 0) →
      (∀ n, (PowerSeries.coeff n G).degreeOf x = 0) →
      ∀ n, (PowerSeries.coeff n (F * G)).degreeOf x = 0 := by
    intro F G hF hG n
    rw [PowerSeries.coeff_mul]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sum_le x _ _).trans (Finset.sup_le fun pq _ ↦ ?_)
    exact (degreeOf_mul_le x _ _).trans (by rw [hF pq.1, hG pq.2])
  have hpow : ∀ (F : PowerSeries (MvPolynomial (Fin 26) K)),
      (∀ n, (PowerSeries.coeff n F).degreeOf x = 0) →
      ∀ e n, (PowerSeries.coeff n (F ^ e)).degreeOf x = 0 := by
    intro F hF e
    induction e with
    | zero =>
      intro n
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs <;> simp
    | succ e ih =>
      intro n
      rw [pow_succ]
      exact hmul (F ^ e) F ih hF n
  have hprod : ∀ (t : Finset (Vertex 4)),
      (∀ v ∈ t, ∀ n, (PowerSeries.coeff n (upFaceSeries P i v)).degreeOf x = 0) →
      ∀ n, (PowerSeries.coeff n (∏ v ∈ t, upFaceSeries P i v ^ s v)).degreeOf x = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ n
      rw [Finset.prod_empty, PowerSeries.coeff_one]
      split_ifs <;> simp
    | @insert v t hvt ih =>
      intro ht n
      rw [Finset.prod_insert hvt]
      exact hmul _ _ (hpow _ (ht v (Finset.mem_insert_self v t)) (s v))
        (ih fun u hu ↦ ht u (Finset.mem_insert_of_mem hu)) n
  rw [eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul, Finsupp.prod]
  exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le x _ _).trans
    (by rw [degreeOf_C, zero_add, hprod s.support hfactor N]))

/-- Kill all four `W_3` variables `lagW3 0, lagW3 1, lagW3 2, lagW3 3` in a polynomial. -/
noncomputable def killW3 (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  killVar (lagW3 0) (killVar (lagW3 1) (killVar (lagW3 2) (killVar (lagW3 3) Q)))

theorem coeff_killW3 (Q : MvPolynomial (Vertex 4) K) (s : Vertex 4 →₀ ℕ) :
    (killW3 Q).coeff s = if w3Deg s = 0 then Q.coeff s else 0 := by
  unfold killW3 w3Deg
  rw [coeff_killVar, coeff_killVar, coeff_killVar, coeff_killVar]
  have hsum : (∑ q : Fin 4, s (lagW3 q)) =
      s (lagW3 0) + s (lagW3 1) + s (lagW3 2) + s (lagW3 3) := by
    simp [Fin.sum_univ_four]
  rw [hsum]
  by_cases h0 : s (lagW3 0) = 0 <;> by_cases h1 : s (lagW3 1) = 0 <;>
    by_cases h2 : s (lagW3 2) = 0 <;> by_cases h3 : s (lagW3 3) = 0 <;> simp [h0, h1, h2, h3]

theorem degreeOf_killW3_lagW3 (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    (killW3 Q).degreeOf (lagW3 q) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne : (killW3 Q).coeff s ≠ 0 := mem_support_iff.mp hs
  rw [coeff_killW3] at hne
  split_ifs at hne with hw0
  · have hle : s (lagW3 q) ≤ ∑ r : Fin 4, s (lagW3 r) :=
      Finset.single_le_sum (f := fun r : Fin 4 ↦ s (lagW3 r)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
    change ∑ r : Fin 4, s (lagW3 r) = 0 at hw0
    omega
  · exact absurd rfl hne

theorem degreeOf_killW3_le (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (killW3 Q).degreeOf v ≤ Q.degreeOf v := by
  unfold killW3
  exact (((degreeOf_killVar_le _ _ _).trans (degreeOf_killVar_le _ _ _)).trans
    (degreeOf_killVar_le _ _ _)).trans (degreeOf_killVar_le _ _ _)

/-- For any `I : Finset (Fin 4)` and multiaffine `Q`, `sliceW3 I Q` is the exact `W_{≤2}`-polynomial
multiplying `∏_{q ∈ I} X (lagW3 q)` in `Q`! -/
noncomputable def sliceW3 (I : Finset (Fin 4)) (Q : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Vertex 4) K :=
  ∑ s ∈ Q.support.filter (fun s ↦ ∀ q : Fin 4, s (lagW3 q) = if q ∈ I then 1 else 0),
    monomial (s - ∑ q ∈ I, Finsupp.single (lagW3 q) 1) (Q.coeff s)

theorem coeff_sliceW3 (I : Finset (Fin 4)) (Q : MvPolynomial (Vertex 4) K) (t : Vertex 4 →₀ ℕ) :
    (sliceW3 I Q).coeff t =
      if w3Deg t = 0 then Q.coeff (t + ∑ q ∈ I, Finsupp.single (lagW3 q) 1) else 0 := by
  classical
  unfold sliceW3
  rw [coeff_sum]
  simp only [coeff_monomial]
  set eI : Vertex 4 →₀ ℕ := ∑ q ∈ I, Finsupp.single (lagW3 q) 1
  have heI_lag : ∀ q : Fin 4, eI (lagW3 q) = if q ∈ I then 1 else 0 := by
    intro q
    simp only [eI, Finsupp.finsetSum_apply, Finsupp.single_apply, lagW3_injective.eq_iff]
    by_cases hq : q ∈ I
    · rw [ite_eq_left hq, Finset.sum_eq_single q]
      · simp
      · intro q' _ hne; simp [hne]
      · intro hnot; exact absurd hq hnot
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun q' hq' ↦ ?_
      have hne : q' ≠ q := fun h ↦ hq (h ▸ hq')
      simp [hne]
  have heI_not : ∀ v : Vertex 4, (∀ q : Fin 4, v ≠ lagW3 q) → eI v = 0 := by
    intro v hv
    simp only [eI, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm (hv q))]
  by_cases ht0 : w3Deg t = 0
  · rw [ite_eq_left ht0]
    have ht_lag : ∀ q : Fin 4, t (lagW3 q) = 0 := fun q ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq ht0)
    set s0 := t + eI
    have hs0_lag : ∀ q : Fin 4, s0 (lagW3 q) = if q ∈ I then 1 else 0 := fun q ↦ by
      simp [s0, ht_lag q, heI_lag q]
    have hs0_sub : s0 - eI = t := by
      ext v
      by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
      · obtain ⟨q, rfl⟩ := hw3; simp [s0, ht_lag q]
      · push Not at hw3; simp [s0]
    by_cases hs0 : s0 ∈ Q.support
    · rw [Finset.sum_eq_single s0]
      · simp [hs0_sub]
      · intro s hs hne
        rw [ite_eq_right]
        intro hsub
        apply hne
        have hslag := (Finset.mem_filter.mp hs).2
        ext v
        by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
        · obtain ⟨q, rfl⟩ := hw3; rw [hslag q, hs0_lag q]
        · push Not at hw3
          have hv := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g v) hsub
          simp [heI_not v hw3] at hv
          simp [s0, heI_not v hw3, hv]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs0, hs0_lag⟩) hnot
    · rw [notMem_support_iff.mp hs0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [ite_eq_right]
      intro hsub
      have hslag := (Finset.mem_filter.mp hs).2
      have hseq : s = s0 := by
        ext v
        by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
        · obtain ⟨q, rfl⟩ := hw3; rw [hslag q, hs0_lag q]
        · push Not at hw3
          have hv := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g v) hsub
          simp [heI_not v hw3] at hv
          simp [s0, heI_not v hw3, hv]
      exact hs0 (hseq ▸ (Finset.mem_filter.mp hs).1)
  · rw [ite_eq_right ht0]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [ite_eq_right]
    intro hsub
    apply ht0
    unfold w3Deg
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hv := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g (lagW3 q)) hsub
    rw [← hv]
    have hslag := (Finset.mem_filter.mp hs).2 q
    simp [hslag, heI_lag q]

theorem degreeOf_sliceW3_lagW3 (I : Finset (Fin 4)) (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    (sliceW3 I Q).degreeOf (lagW3 q) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun t ht ↦ ?_
  have hne : (sliceW3 I Q).coeff t ≠ 0 := mem_support_iff.mp ht
  rw [coeff_sliceW3] at hne
  split_ifs at hne with hw0
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq hw0
  · exact absurd rfl hne

theorem degreeOf_sliceW3_top4V (I : Finset (Fin 4)) {Q : MvPolynomial (Vertex 4) K}
    (hQ : Q.degreeOf top4V = 0) : (sliceW3 I Q).degreeOf top4V = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun t ht ↦ ?_
  have hne : (sliceW3 I Q).coeff t ≠ 0 := mem_support_iff.mp ht
  rw [coeff_sliceW3] at hne
  split_ifs at hne with hw0
  · have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne)).trans_eq hQ
    have : t top4V ≤ (t + ∑ q ∈ I, Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) top4V := by simp
    omega
  · exact absurd rfl hne

/-- For multiaffine `Q`, `sliceW3 I Q` is homogeneous of degree `d - I.card` if `Q` is homogeneous of degree `d`. -/
theorem isHomogeneous_sliceW3 (I : Finset (Fin 4)) {Q : MvPolynomial (Vertex 4) K} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (hcard : I.card ≤ d) :
    (sliceW3 I Q).IsHomogeneous (d - I.card) := by
  classical
  intro t ht
  rw [coeff_sliceW3] at ht
  split_ifs at ht with hw0
  · have hdeg := hQ ht
    have hdeg' : (t + ∑ q ∈ I, Finsupp.single (lagW3 q) 1).degree = d := by
      change ∑ x ∈ _, _ = d
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    rw [map_add, map_sum] at hdeg'
    have hsum1 : (∑ q ∈ I, (Finsupp.single (lagW3 q) 1).degree) = I.card := by
      simp [Finsupp.degree_single]
    rw [hsum1] at hdeg'
    have htdeg : ∑ x ∈ t.support, t x = d - I.card := by
      change t.degree = d - I.card; omega
    simpa [Finsupp.weight_apply, Finsupp.sum] using htdeg
  · exact absurd rfl ht

/-- Iterated `pderiv` over a list of `Fin 26` variables. -/
noncomputable def pderivList : List (Fin 26) → MvPolynomial (Fin 26) K → MvPolynomial (Fin 26) K
  | [], f => f
  | x :: xs, f => pderiv x (pderivList xs f)

theorem degreeOf_pderivList_le (xs : List (Fin 26)) (x : Fin 26) (f : MvPolynomial (Fin 26) K) :
    (pderivList xs f).degreeOf x ≤ f.degreeOf x := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => exact (degreeOf_pderiv_le y x _).trans ih

theorem pderivList_add (xs : List (Fin 26)) (f g : MvPolynomial (Fin 26) K) :
    pderivList xs (f + g) = pderivList xs f + pderivList xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pderivList, ih, map_add]

theorem pderivList_sum {ι : Type*} (xs : List (Fin 26)) (s : Finset ι) (F : ι → MvPolynomial (Fin 26) K) :
    pderivList xs (∑ i ∈ s, F i) = ∑ i ∈ s, pderivList xs (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [pderivList, ih]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, pderivList_add, ih]

theorem pderivList_eq_zero_of_mem_deg_zero (xs : List (Fin 26)) {f : MvPolynomial (Fin 26) K}
    {x : Fin 26} (hx : x ∈ xs) (h0 : f.degreeOf x = 0) : pderivList xs f = 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [pderivList]
      have hdeg0 : (pderivList ys f).degreeOf x = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_pderivList_le ys x f).trans_eq h0)
      exact pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
    · simp [pderivList, ih hmem]

/-- Exact `pderivList` of a product `A * ∏_{j ∈ l} B j` when `A` is independent of all `xOf j`
and each `B j` depends only on `xOf j`! -/
theorem pderivList_mul_prod_diag {ι : Type*} [DecidableEq ι]
    (l : List ι) (hnd : l.Nodup) (xOf : ι → Fin 26)
    (A : MvPolynomial (Fin 26) K) (hA : ∀ j ∈ l, A.degreeOf (xOf j) = 0)
    (B : ι → MvPolynomial (Fin 26) K)
    (hB : ∀ j1 ∈ l, ∀ j2 ∈ l, j1 ≠ j2 → (B j2).degreeOf (xOf j1) = 0) :
    pderivList (l.map xOf) (A * (l.map B).prod) =
      A * (l.map (fun j ↦ pderiv (xOf j) (B j))).prod := by
  induction l generalizing A with
  | nil => simp [pderivList]
  | cons a l ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have ha_not := (List.nodup_cons.mp hnd).1
    simp only [List.map_cons, List.prod_cons, pderivList]
    have hA_a : A.degreeOf (xOf a) = 0 := hA a List.mem_cons_self
    have hA_l : ∀ j ∈ l, A.degreeOf (xOf j) = 0 := fun j hj ↦ hA j (List.mem_cons_of_mem a hj)
    have hBa_l : ∀ j ∈ l, (B a).degreeOf (xOf j) = 0 := fun j hj ↦
      hB j (List.mem_cons_of_mem a hj) a List.mem_cons_self (fun h ↦ ha_not (h ▸ hj))
    have hAB_l : ∀ j ∈ l, (A * B a).degreeOf (xOf j) = 0 := fun j hj ↦
      Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hA_l j hj, hBa_l j hj]))
    have hB_l : ∀ j1 ∈ l, ∀ j2 ∈ l, j1 ≠ j2 → (B j2).degreeOf (xOf j1) = 0 := fun j1 h1 j2 h2 ↦
      hB j1 (List.mem_cons_of_mem a h1) j2 (List.mem_cons_of_mem a h2)
    rw [show A * (B a * (l.map B).prod) = (A * B a) * (l.map B).prod by ring]
    rw [ih hnd' (A * B a) hAB_l hB_l]
    have hprod_a : ((l.map (fun j ↦ pderiv (xOf j) (B j))).prod).degreeOf (xOf a) = 0 := by
      have hdeg_each : ∀ j ∈ l, (pderiv (xOf j) (B j)).degreeOf (xOf a) = 0 := fun j hj ↦
        Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq
          (hB a List.mem_cons_self j (List.mem_cons_of_mem a hj) (fun h ↦ ha_not (h ▸ hj))))
      clear ih hAB_l hB_l hBa_l hA_l hA_a hnd' ha_not hnd hA hB
      induction l with
      | nil => simp
      | cons b l' ihl =>
        simp only [List.map_cons, List.prod_cons]
        have hb := hdeg_each b List.mem_cons_self
        have hl' := ihl (fun j hj ↦ hdeg_each j (List.mem_cons_of_mem b hj))
        exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hb, hl']))
    rw [Derivation.leibniz, Derivation.leibniz]
    have hpdA : pderiv (xOf a) A = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hA_a)
    have hpdP : pderiv (xOf a) ((l.map (fun j ↦ pderiv (xOf j) (B j))).prod) = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hprod_a)
    simp only [hpdA, hpdP, smul_eq_mul, mul_zero, add_zero, zero_add]
    ring

theorem mem_support_of_mem_support_pderivList (xs : List (Fin 26)) {f : MvPolynomial (Fin 26) K}
    {m : Fin 26 →₀ ℕ} (hm : m ∈ (pderivList xs f).support) :
    m + (xs.map (fun x ↦ Finsupp.single x 1)).sum ∈ f.support := by
  induction xs generalizing m with
  | nil => simpa [pderivList] using hm
  | cons x xs ih =>
    simp only [pderivList] at hm
    have hne : (pderiv x (pderivList xs f)).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hne' : (pderivList xs f).coeff (m + Finsupp.single x 1) ≠ 0 :=
      fun h ↦ hne (by simp [h])
    have hres := ih (mem_support_iff.mpr hne')
    simp only [List.map_cons, List.sum_cons]
    rwa [← add_assoc]

/-! ### Case `k = 0`, Case `k = 1`, Case `k ∈ {2, 3, 4}` -/

/-- Case `k ∈ {2, 3, 4}` of the all-zero corner theorem (split out for modularity). -/
private theorem all_zero_corner_case_kge2 [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hgtop : eval 0 (pderiv top4V P) = 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hd_min : ∀ m < d, phiPart P m = 0)
    (hPhi_ne : phiPart P d ≠ 0)
    {s0 : Vertex 4 →₀ ℕ}
    (hs0_mem : s0 ∈ (phiPart P d).support)
    (hs0_min : ∀ s ∈ (phiPart P d).support, w3Deg s0 ≤ w3Deg s)
    {I : Finset (Fin 4)}
    (hI_card : I.card = w3Deg s0)
    (hFI_ne : sliceW3 I (phiPart P d) ≠ 0)
    (hk2 : 1 < w3Deg s0) : False := by
  have _ := hPhi_ne; have _ := hs0_mem; have _ := hs0_min
  classical
  set Phi := phiPart P d
  have hPhi_hom : Phi.IsHomogeneous d := isHomogeneous_phiPart P d
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) d
  have hPhi_ma : ∀ v : Vertex 4, Phi.degreeOf v ≤ 1 := fun v ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by rw [hd_min m hm, degreeOf_zero])
  set k := w3Deg s0
  have hk2' : 2 ≤ k := hk2
  have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  let q₀ : Fin 4 := I.min' hI_nonempty
  let q₁ : Fin 4 := I.max' hI_nonempty
  have hq₀_mem : q₀ ∈ I := Finset.min'_mem I hI_nonempty
  have hq₁_mem : q₁ ∈ I := Finset.max'_mem I hI_nonempty
  have hq₀_lt_q₁ : q₀ < q₁ := by
    by_contra hge
    have heq : q₀ = q₁ := le_antisymm (Finset.min'_le I q₁ hq₁_mem) (not_lt.mp hge)
    have hsub : I ⊆ {q₀} := fun q hq ↦ by
      rw [Finset.mem_singleton]
      exact le_antisymm (heq ▸ Finset.le_max' I q hq) (Finset.min'_le I q hq)
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton q₀)
    omega
  let b : Fin 5 := q₀.castSucc
  let a : Fin 5 := q₁.succ
  have hba : b ≠ a := by
    intro h; have := congrArg Fin.val h; simp [b, a] at this; omega
  have hb_succ : ∀ q ∈ I, b.succAbove q = q.succ := by
    intro q hq
    have hle : q₀ ≤ q := Finset.min'_le I q hq
    ext
    simp only [Fin.succAbove, Fin.val_succ, b]
    split_ifs with hlt
    · exfalso
      have : q.val < q₀.val := hlt
      exact not_lt.mpr hle this
    · rfl
  have ha_succ : ∀ q ∈ I, a.succAbove q = q.castSucc := by
    intro q hq
    have hle : q ≤ q₁ := Finset.le_max' I q hq
    ext
    simp only [Fin.succAbove, Fin.val_castSucc, a]
    split_ifs with hlt
    · rfl
    · exfalso
      apply hlt
      show q.val < q₁.val + 1
      have : q.val ≤ q₁.val := hle
      omega
  have hsucc_b : ∀ q ∈ I, q.succ.succAbove q₀ = b := by
    intro q hq
    have hle : q₀ ≤ q := Finset.min'_le I q hq
    ext
    simp only [Fin.succAbove, Fin.val_castSucc, b]
    split_ifs with hlt
    · rfl
    · exfalso
      apply hlt
      show q₀.val < q.val + 1
      have : q₀.val ≤ q.val := hle
      omega
  -- List `I_list` of elements of `I` (nodup!) and `xOf q = wStarIdx q.succ b`!
  let I_list : List (Fin 4) := I.toList
  have hI_nd : I_list.Nodup := Finset.nodup_toList I
  have hI_mem : ∀ q, q ∈ I_list ↔ q ∈ I := fun q ↦ Finset.mem_toList
  let xOf : Fin 4 → Fin 26 := fun q ↦ wStarIdx q.succ b
  have hq_succ_ne_b : ∀ q ∈ I, q.succ ≠ b := by
    intro q hq heq
    have hle : q₀ ≤ q := Finset.min'_le I q hq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_succ, Fin.val_castSucc, b] at hval
    have : q₀.val ≤ q.val := hle
    omega
  let N := d + k * (d - 1)
  set FI := sliceW3 I Phi
  set G₀ := pderiv (lagW3 q₀) Phi
  have hFI_top : FI.degreeOf top4V = 0 := degreeOf_sliceW3_top4V I hPhi_top
  have hFI_w3 : ∀ q : Fin 4, FI.degreeOf (lagW3 q) = 0 := fun q ↦ degreeOf_sliceW3_lagW3 I Phi q
  have hG₀_top : G₀.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq hPhi_top)
  have hG₀_ma : ∀ v : Vertex 4, G₀.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_pderiv_le _ _ _).trans (hPhi_ma v)
  -- Helper: for ANY subset `S ⊆ I \ {q₀}`, applying `iterPderivW3` to `G₀` keeps `deg_{lagW3 q} = 1` for `q ∈ I \ ({q₀} ∪ S)`!
  let pderivW3List : List (Fin 4) → MvPolynomial (Vertex 4) K → MvPolynomial (Vertex 4) K :=
    fun qs Q ↦ qs.foldr (fun q acc ↦ pderiv (lagW3 q) acc) Q
  have hpderivW3_coeff : ∀ (qs : List (Fin 4)), qs.Nodup → (∀ q ∈ qs, q ∈ I ∧ q ≠ q₀) →
      ∀ (t : Vertex 4 →₀ ℕ), w3Deg t = 0 →
      (pderivW3List qs G₀).coeff (t + ∑ q ∈ I \ (insert q₀ qs.toFinset), Finsupp.single (lagW3 q) 1) =
        FI.coeff t := by
    intro qs hqs_nd hqs_sub t htw0
    -- Prove by induction on `qs`!
    have hgen : ∀ (l : List (Fin 4)), l.Nodup → (∀ q ∈ l, q ∈ I ∧ q ≠ q₀) →
        ∀ (r : Vertex 4 →₀ ℕ), (∀ q ∈ l, r (lagW3 q) = 0) →
        (pderivW3List l G₀).coeff r = G₀.coeff (r + ∑ q ∈ l.toFinset, Finsupp.single (lagW3 q) 1) := by
      intro l
      induction l with
      | nil => intro _ _ r _; simp [pderivW3List]
      | cons q l ih =>
        intro hnd hsub r hr0
        have hql : q ∉ l := (List.nodup_cons.mp hnd).1
        have hnd' : l.Nodup := (List.nodup_cons.mp hnd).2
        have hsub' : ∀ q' ∈ l, q' ∈ I ∧ q' ≠ q₀ := fun q' hq' ↦ hsub q' (List.mem_cons_of_mem q hq')
        simp only [pderivW3List, List.foldr_cons, coeff_pderiv]
        have hrq : r (lagW3 q) = 0 := hr0 q List.mem_cons_self
        simp only [hrq, Nat.cast_zero, zero_add, mul_one]
        have hr0' : ∀ q' ∈ l, (r + Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) (lagW3 q') = 0 := by
          intro q' hq'
          have hne : q' ≠ q := fun h ↦ hql (h ▸ hq')
          rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (lagW3_injective.ne hne.symm),
            hr0 q' (List.mem_cons_of_mem q hq'), add_zero]
        rw [ih hnd' hsub' (r + Finsupp.single (lagW3 q) 1) hr0']
        congr 1
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using hql)]
        abel
    have hdisj : ∀ q ∈ qs, (t + ∑ q' ∈ I \ insert q₀ qs.toFinset, Finsupp.single (lagW3 q') 1 : Vertex 4 →₀ ℕ) (lagW3 q) = 0 := by
      intro q hq
      have htq : t (lagW3 q) = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq htw0)
      simp only [Finsupp.add_apply, htq, zero_add, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun q' hq' ↦ ?_
      have hne : q' ≠ q := by
        intro h; subst h
        have := (Finset.mem_sdiff.mp hq').2
        exact this (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hq))
      rw [Finsupp.single_apply, ite_eq_right (lagW3_injective.ne hne)]
    rw [hgen qs hqs_nd hqs_sub _ hdisj]
    rw [coeff_sliceW3, ite_eq_left htw0, coeff_pderiv]
    have hq₀_not : (t + ∑ q ∈ I \ insert q₀ qs.toFinset, Finsupp.single (lagW3 q) 1 +
        ∑ q ∈ qs.toFinset, Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) (lagW3 q₀) = 0 := by
      have htq₀ : t (lagW3 q₀) = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₀)).trans_eq htw0)
      simp only [Finsupp.add_apply, htq₀, zero_add, Finsupp.finsetSum_apply]
      have hs1 : ∑ q ∈ I \ insert q₀ qs.toFinset, Finsupp.single (lagW3 q) 1 (lagW3 q₀) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          have hne : q ≠ q₀ := fun h ↦ (Finset.mem_sdiff.mp hq).2 (h ▸ Finset.mem_insert_self _ _)
          rw [Finsupp.single_apply, ite_eq_right (lagW3_injective.ne hne)]
      have hs2 : ∑ q ∈ qs.toFinset, Finsupp.single (lagW3 q) 1 (lagW3 q₀) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          have hne : q ≠ q₀ := (hqs_sub q (List.mem_toFinset.mp hq)).2
          rw [Finsupp.single_apply, ite_eq_right (lagW3_injective.ne hne)]
      rw [hs1, hs2]
    simp only [hq₀_not, Nat.cast_zero, zero_add, mul_one]
    congr 1
    -- Combine the three disjoint sums into `∑ q ∈ I, Finsupp.single (lagW3 q) 1`!
    have hsub_ins : insert q₀ qs.toFinset ⊆ I := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hmem
      · exact hq₀_mem
      · exact (hqs_sub q (List.mem_toFinset.mp hmem)).1
    have hq₀_not_qs : q₀ ∉ qs.toFinset := fun h ↦ (hqs_sub q₀ (List.mem_toFinset.mp h)).2 rfl
    have hpart : (∑ q ∈ I \ insert q₀ qs.toFinset, Finsupp.single (lagW3 q) 1) +
        (∑ q ∈ qs.toFinset, Finsupp.single (lagW3 q) 1) + Finsupp.single (lagW3 q₀) 1 =
        ∑ q ∈ I, Finsupp.single (lagW3 q) 1 := by
      have h1 := Finset.sum_sdiff hsub_ins (f := fun q ↦ Finsupp.single (lagW3 q) 1)
      rw [Finset.sum_insert hq₀_not_qs] at h1
      rw [← h1]
      abel
    rw [add_assoc, add_assoc, ← add_assoc (∑ q ∈ I \ insert q₀ qs.toFinset, _), hpart]
  have hG₀_ne : G₀ ≠ 0 := by
    intro h0'
    obtain ⟨t, ht⟩ := support_nonempty.mpr hFI_ne
    have htw0 : w3Deg t = 0 := by
      have hne := mem_support_iff.mp ht
      rw [coeff_sliceW3] at hne
      split_ifs at hne with h
      · exact h
      · exact absurd rfl hne
    have hc := hpderivW3_coeff [] List.nodup_nil (fun _ h ↦ by simp at h) t htw0
    simp only [pderivW3List, List.foldr_nil, h0', AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp ht hc.symm
  have hpderivW3_deg : ∀ (qs : List (Fin 4)), qs.Nodup → (∀ q ∈ qs, q ∈ I ∧ q ≠ q₀) →
      ∀ q ∈ I, q ≠ q₀ → q ∉ qs → (pderivW3List qs G₀).degreeOf (lagW3 q) = 1 := by
    intro qs hnd hsub q hq hqq₀ hqnot
    apply le_antisymm
    · have hle : ∀ (l : List (Fin 4)), (pderivW3List l G₀).degreeOf (lagW3 q) ≤ G₀.degreeOf (lagW3 q) := by
        intro l; induction l with
        | nil => exact le_rfl
        | cons r l ihl => exact (degreeOf_pderiv_le _ _ _).trans ihl
      exact (hle qs).trans (hG₀_ma (lagW3 q))
    · obtain ⟨t, ht⟩ := support_nonempty.mpr hFI_ne
      have htw0 : w3Deg t = 0 := by
        have hne := mem_support_iff.mp ht
        rw [coeff_sliceW3] at hne
        split_ifs at hne with h
        · exact h
        · exact absurd rfl hne
      have hmem_sdiff : q ∈ I \ insert q₀ qs.toFinset := by
        rw [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨hq, by push Not; exact ⟨hqq₀, by simpa using hqnot⟩⟩
      have hcoeff_ne : (pderivW3List qs G₀).coeff
          (t + ∑ r ∈ I \ insert q₀ qs.toFinset, Finsupp.single (lagW3 r) 1) ≠ 0 := by
        rw [hpderivW3_coeff qs hnd hsub t htw0]
        exact mem_support_iff.mp ht
      have hle := monomial_le_degreeOf (lagW3 q) (mem_support_iff.mpr hcoeff_ne)
      have hval : (t + ∑ r ∈ I \ insert q₀ qs.toFinset, Finsupp.single (lagW3 r) 1 : Vertex 4 →₀ ℕ) (lagW3 q) ≥ 1 := by
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
        have h1 : 1 ≤ ∑ r ∈ I \ insert q₀ qs.toFinset, Finsupp.single (lagW3 r) 1 (lagW3 q) := by
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hrq; rw [Finsupp.single_apply, ite_eq_right (lagW3_injective.ne hrq)]
          · intro hnot; exact absurd hmem_sdiff hnot
        omega
      omega
  -- Step 1: Compute `L := pderivList (I_list.map xOf) (upperCoeffPoly P b N)`!
  let L : MvPolynomial (Fin 26) K := pderivList (I_list.map xOf) (upperCoeffPoly P b N)
  have hL_eq : L = eval₂ C (upInitPoly b) FI *
      (I_list.map (fun q ↦ eval₂ C (lowPolyMap q.succ) G₀)).prod := by
    unfold L upperCoeffPoly
    rw [map_sum, pderivList_sum, Finset.sum_eq_single d]
    · change pderivList (I_list.map xOf)
          (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P b) Phi)) = _
      rw [Phi.as_sum, eval₂_sum, map_sum, pderivList_sum]
      have hterm : ∀ s ∈ Phi.support,
          pderivList (I_list.map xOf)
            (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P b) (monomial s (Phi.coeff s)))) =
          if (∀ q : Fin 4, s (lagW3 q) = if q ∈ I then 1 else 0) then
            (C (Phi.coeff s) * ∏ v ∈ s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q), upInitPoly b v ^ s v) *
              (I_list.map (fun q ↦ eval₂ C (lowPolyMap q.succ) G₀)).prod
          else 0 := by
        intro s hs
        have hstop : s top4V = 0 :=
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hPhi_top)
        have hsdeg : s.degree = d := by
          change ∑ x ∈ _, _ = d
          simpa [Finsupp.weight_apply, Finsupp.sum] using hPhi_hom (mem_support_iff.mp hs)
        by_cases hex0 : ∃ q ∈ I, s (lagW3 q) = 0
        · obtain ⟨q, hq, hsq⟩ := hex0
          have hnot : ¬(∀ q' : Fin 4, s (lagW3 q') = if q' ∈ I then 1 else 0) := by
            intro hall; have := hall q; simp [hq, hsq] at this
          rw [ite_eq_right hnot]
          have hdeg0 := degreeOf_coeff_monomial_wStarIdx_zero (P := P) b q hstop hsq (Phi.coeff s) N
          rw [hb_succ q hq] at hdeg0
          exact pderivList_eq_zero_of_mem_deg_zero _ (List.mem_map.mpr ⟨q, (hI_mem q).mpr hq, rfl⟩) hdeg0
        · push Not at hex0
          have hs_ge1 : ∀ q ∈ I, s (lagW3 q) = 1 := fun q hq ↦
            le_antisymm ((monomial_le_degreeOf (lagW3 q) hs).trans (hPhi_ma (lagW3 q)))
              (Nat.pos_of_ne_zero (hex0 q hq))
          by_cases hw3k : w3Deg s = k
          · have hall : ∀ q : Fin 4, s (lagW3 q) = if q ∈ I then 1 else 0 := by
              intro q
              by_cases hq : q ∈ I
              · rw [ite_eq_left hq]; exact hs_ge1 q hq
              · rw [ite_eq_right hq]
                have hsumI : ∑ r ∈ I, s (lagW3 r) = k := by
                  calc ∑ r ∈ I, s (lagW3 r) = ∑ _r ∈ I, 1 := Finset.sum_congr rfl fun r hr ↦ hs_ge1 r hr
                    _ = I.card := by simp
                    _ = k := hI_card
                have hsub : insert q I ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := fun r : Fin 4 ↦ s (lagW3 r)) hsub
                rw [Finset.sum_insert hq, hsumI] at hle
                have : w3Deg s = ∑ r ∈ Finset.univ, s (lagW3 r) := rfl
                omega
            rw [ite_eq_left hall]
            have hN_eq : N = s.degree + (d - 1) * w3Deg s := by rw [hsdeg, hw3k]; dsimp only [N]; ring
            rw [hN_eq, coeff_eval₂_upFaceSeries_monomial_eq hd2 hd_min b hstop (Phi.coeff s)]
            have hprod_I : (∏ q : Fin 4, lowerPoly P (b.succAbove q) d ^ s (lagW3 q)) =
                (I_list.map (fun q ↦ lowerPoly P q.succ d)).prod := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin 4 ↦ q ∈ I)]
              have hnot1 : (∏ q ∈ Finset.univ.filter (fun q : Fin 4 ↦ q ∉ I),
                  lowerPoly P (b.succAbove q) d ^ s (lagW3 q)) = 1 :=
                Finset.prod_eq_one fun q hq ↦ by
                  rw [hall q, ite_eq_right (Finset.mem_filter.mp hq).2, pow_zero]
              rw [hnot1, mul_one]
              have hfiltI : Finset.univ.filter (fun q : Fin 4 ↦ q ∈ I) = I := by ext q; simp
              rw [hfiltI]
              have hcongr : ∏ q ∈ I, lowerPoly P (b.succAbove q) d ^ s (lagW3 q) =
                  ∏ q ∈ I, lowerPoly P q.succ d :=
                Finset.prod_congr rfl fun q hq ↦ by rw [hb_succ q hq, hs_ge1 q hq, pow_one]
              rw [hcongr]
              change _ = (I.toList.map (fun q ↦ lowerPoly P q.succ d)).prod
              rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
              rfl
            rw [hprod_I]
            rw [pderivList_mul_prod_diag I_list hI_nd xOf _ ?_ (fun q ↦ lowerPoly P q.succ d) ?_]
            · congr 1
              refine congrArg List.prod (List.map_congr_left fun q hq ↦ ?_)
              have hqI : q ∈ I := (hI_mem q).mp hq
              unfold lowerPoly xOf
              rw [← hsucc_b q hqI, pderiv_eval₂_lowPolyMap hPhi_top q.succ q₀]
            · intro q hq
              have hqI : q ∈ I := (hI_mem q).mp hq
              apply Nat.eq_zero_of_le_zero
              refine (degreeOf_mul_le _ _ _).trans ?_
              rw [degreeOf_C, zero_add, degreeOf_prod_upInitPoly_wStarIdx b q.succ b (hq_succ_ne_b q hqI) (Or.inr rfl)]
            · intro q1 h1 q2 h2 hne
              have h1I : q1 ∈ I := (hI_mem q1).mp h1
              have h2I : q2 ∈ I := (hI_mem q2).mp h2
              have hne_succ : q2.succ ≠ q1.succ := fun h ↦ hne (Fin.succ_injective _ h).symm
              exact degreeOf_eval₂_lowPolyMap_wStarIdx_of_ne _ q2.succ q1.succ b
                (hq_succ_ne_b q1 h1I) hne_succ (hq_succ_ne_b q2 h2I)
          · have hge_k1 : k + 1 ≤ w3Deg s := by
              have hsumI : ∑ r ∈ I, s (lagW3 r) = k := by
                calc ∑ r ∈ I, s (lagW3 r) = ∑ _r ∈ I, 1 := Finset.sum_congr rfl fun r hr ↦ hs_ge1 r hr
                  _ = I.card := by simp
                  _ = k := hI_card
              have hle := Finset.sum_le_sum_of_subset (f := fun r : Fin 4 ↦ s (lagW3 r)) (Finset.subset_univ I)
              have : w3Deg s ≥ k := hsumI ▸ hle
              omega
            have hnot : ¬(∀ q : Fin 4, s (lagW3 q) = if q ∈ I then 1 else 0) := by
              intro hall
              apply hw3k
              unfold w3Deg
              calc ∑ q : Fin 4, s (lagW3 q) = ∑ q : Fin 4, if q ∈ I then 1 else 0 :=
                    Finset.sum_congr rfl fun q _ ↦ hall q
                _ = I.card := by simp
                _ = k := hI_card
            rw [ite_eq_right hnot]
            have hlt : N < s.degree + (d - 1) * w3Deg s := by
              rw [hsdeg]
              have hmul : (k + 1) * (d - 1) ≤ (d - 1) * w3Deg s := by
                rw [mul_comm]; exact Nat.mul_le_mul_left (d - 1) hge_k1
              dsimp only [N]
              rw [Nat.add_mul, one_mul] at hmul
              omega
            rw [coeff_eval₂_upFaceSeries_monomial_lt hd2 hd_min b hstop (Phi.coeff s) hlt]
            exact pderivList_eq_zero_of_mem_deg_zero _
              (List.mem_map.mpr ⟨q₀, (hI_mem q₀).mpr hq₀_mem, rfl⟩) (degreeOf_zero _)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      -- Match filtered sum with `eval₂ C (upInitPoly b) FI`!
      set eI : Vertex 4 →₀ ℕ := ∑ q ∈ I, Finsupp.single (lagW3 q) 1
      have heI_lag : ∀ q : Fin 4, eI (lagW3 q) = if q ∈ I then 1 else 0 := by
        intro q
        simp only [eI, Finsupp.finsetSum_apply, Finsupp.single_apply, lagW3_injective.eq_iff]
        by_cases hq : q ∈ I
        · rw [ite_eq_left hq, Finset.sum_eq_single q]
          · simp
          · intro q' _ hne; simp [hne]
          · intro hnot; exact absurd hq hnot
        · rw [ite_eq_right hq]
          refine Finset.sum_eq_zero fun q' hq' ↦ ?_
          have hne : q' ≠ q := fun h ↦ hq (h ▸ hq')
          simp [hne]
      have heI_not : ∀ v : Vertex 4, (∀ q : Fin 4, v ≠ lagW3 q) → eI v = 0 := by
        intro v hv
        simp only [eI, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right (Ne.symm (hv q))]
      rw [FI.as_sum, eval₂_sum]
      refine Finset.sum_bij (fun s _ ↦ s - eI) ?_ ?_ ?_ ?_
      · intro s hs
        have hsmem := (Finset.mem_filter.mp hs).1
        have hslag := (Finset.mem_filter.mp hs).2
        rw [mem_support_iff, coeff_sliceW3]
        have htw0 : w3Deg (s - eI) = 0 := by
          unfold w3Deg
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          simp [hslag q, heI_lag q]
        have hrec : s - eI + eI = s := by
          ext v
          by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
          · obtain ⟨q, rfl⟩ := hw3; simp [hslag q, heI_lag q]
          · push Not at hw3; simp [heI_not v hw3]
        rw [ite_eq_left htw0, hrec]
        exact mem_support_iff.mp hsmem
      · intro s1 hs1 s2 hs2 hsub
        have h1 := (Finset.mem_filter.mp hs1).2
        have h2 := (Finset.mem_filter.mp hs2).2
        ext v
        by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
        · obtain ⟨q, rfl⟩ := hw3; rw [h1 q, h2 q]
        · push Not at hw3
          have hv := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g v) hsub
          simpa [heI_not v hw3] using hv
      · intro t ht
        have hne := mem_support_iff.mp ht
        rw [coeff_sliceW3] at hne
        split_ifs at hne with htw0
        · have htq : ∀ q : Fin 4, t (lagW3 q) = 0 := fun q ↦
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq htw0)
          refine ⟨t + eI, Finset.mem_filter.mpr ⟨mem_support_iff.mpr hne, fun q ↦ by simp [htq q, heI_lag q]⟩, ?_⟩
          ext v
          by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
          · obtain ⟨q, rfl⟩ := hw3; simp [htq q]
          · push Not at hw3; simp
        · exact absurd rfl hne
      · intro s hs
        have hslag := (Finset.mem_filter.mp hs).2
        rw [eval₂_monomial, coeff_sliceW3]
        have htw0 : w3Deg (s - eI) = 0 := by
          unfold w3Deg; refine Finset.sum_eq_zero fun q _ ↦ by simp [hslag q, heI_lag q]
        have hrec : s - eI + eI = s := by
          ext v
          by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
          · obtain ⟨q, rfl⟩ := hw3; simp [hslag q, heI_lag q]
          · push Not at hw3; simp [heI_not v hw3]
        rw [ite_eq_left htw0, hrec]
        congr 1
        rw [Finsupp.prod]
        have hsupp_sub : (s - eI).support = s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q) := by
          ext v
          simp only [Finsupp.mem_support_iff, Finset.mem_filter]
          by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
          · obtain ⟨q, rfl⟩ := hw3; simp [hslag q, heI_lag q]
          · push Not at hw3; simp [hw3, heI_not v hw3]
        rw [hsupp_sub]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hnot : ∀ q : Fin 4, v ≠ lagW3 q := fun q h ↦ (Finset.mem_filter.mp hv).2 ⟨q, h⟩
        simp [heI_not v hnot]
    · intro m hm hmd
      by_cases hlt : m < d
      · rw [hd_min m hlt, eval₂_zero, map_zero]
        exact pderivList_eq_zero_of_mem_deg_zero _
          (List.mem_map.mpr ⟨q₀, (hI_mem q₀).mpr hq₀_mem, rfl⟩) (degreeOf_zero _)
      · rw [(phiPart P m).as_sum, eval₂_sum, map_sum, pderivList_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hstop : s top4V = 0 :=
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq (degreeOf_top4V_phiPart (hP top4V) m))
        by_cases hex0 : ∃ q ∈ I, s (lagW3 q) = 0
        · obtain ⟨q, hq, hsq⟩ := hex0
          have hdeg0 := degreeOf_coeff_monomial_wStarIdx_zero (P := P) b q hstop hsq ((phiPart P m).coeff s) N
          rw [hb_succ q hq] at hdeg0
          exact pderivList_eq_zero_of_mem_deg_zero _ (List.mem_map.mpr ⟨q, (hI_mem q).mpr hq, rfl⟩) hdeg0
        · push Not at hex0
          have hw3_ge : k ≤ w3Deg s := by
            have hsumI : k ≤ ∑ r ∈ I, s (lagW3 r) := by
              calc k = I.card := hI_card.symm
                _ = ∑ _r ∈ I, 1 := by simp
                _ ≤ ∑ r ∈ I, s (lagW3 r) := Finset.sum_le_sum fun r hr ↦ Nat.pos_of_ne_zero (hex0 r hr)
            exact hsumI.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ I))
          have hsdeg : s.degree = m := by
            change ∑ x ∈ _, _ = m
            simpa [Finsupp.weight_apply, Finsupp.sum] using (isHomogeneous_phiPart P m) (mem_support_iff.mp hs)
          have hN_lt : N < s.degree + (d - 1) * w3Deg s := by
            rw [hsdeg]
            have hmul : k * (d - 1) ≤ (d - 1) * w3Deg s := by
              rw [mul_comm]; exact Nat.mul_le_mul_left (d - 1) hw3_ge
            dsimp only [N]; omega
          rw [coeff_eval₂_upFaceSeries_monomial_lt hd2 hd_min b hstop ((phiPart P m).coeff s) hN_lt]
          exact pderivList_eq_zero_of_mem_deg_zero _
            (List.mem_map.mpr ⟨q₀, (hI_mem q₀).mpr hq₀_mem, rfl⟩) (degreeOf_zero _)
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by dsimp only [N]; omega⟩) hnot
  -- Check `L ≠ 0` and rewrite `L` using `Finset.prod`!
  have hL_finset : L = eval₂ C (upInitPoly b) FI * ∏ q ∈ I, eval₂ C (lowPolyMap q.succ) G₀ := by
    rw [hL_eq]
    congr 1
    change (I.toList.map (fun q ↦ eval₂ C (lowPolyMap q.succ) G₀)).prod = _
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hFI_eval_ne : eval₂ C (upInitPoly b) FI ≠ 0 := eval₂_upInitPoly_ne_zero hFI_top hFI_w3 hFI_ne b
  have hG_eval_ne : ∀ q ∈ I, eval₂ C (lowPolyMap q.succ) G₀ ≠ 0 := fun q _ ↦
    eval₂_lowPolyMap_ne_zero hG₀_top hG₀_ne q.succ
  have hL_ne : L ≠ 0 := by
    rw [hL_finset]
    exact mul_ne_zero hFI_eval_ne (Finset.prod_ne_zero_iff.mpr hG_eval_ne)
  -- Helper: `iterTopCoeff` distributes over `F * ∏ q ∈ I, G q`!
  have hiter_mul_prod : ∀ (xs : List (Fin 26)) (A : MvPolynomial (Fin 26) K)
      (B : Fin 4 → MvPolynomial (Fin 26) K),
      A ≠ 0 → (∀ q ∈ I, B q ≠ 0) →
      iterTopCoeff xs (A * ∏ q ∈ I, B q) =
        iterTopCoeff xs A * ∏ q ∈ I, iterTopCoeff xs (B q) := by
    intro xs
    induction xs with
    | nil => intro A B _ _; rfl
    | cons x xs ih =>
      intro A B hA hB
      simp only [iterTopCoeff]
      have hPne : ∏ q ∈ I, B q ≠ 0 := Finset.prod_ne_zero_iff.mpr hB
      rw [topCoeff_mul hA hPne, topCoeff_prod x I B hB]
      exact ih (topCoeff x A) (fun q ↦ topCoeff x (B q)) (topCoeff_ne_zero hA)
        (fun q hq ↦ topCoeff_ne_zero (hB q hq))
  -- Helper: iterating `topCoeff` along `qs.map (fun j ↦ wStarIdx j.castSucc a)` on `eval₂ C (lowPolyMap a) G₀`
  -- yields `eval₂ C (lowPolyMap a) (pderivW3List qs G₀)`!
  have hiter_a : ∀ (qs : List (Fin 4)), qs.Nodup → (∀ q ∈ qs, q ∈ I ∧ q ≠ q₀) →
      iterTopCoeff (qs.map (fun j ↦ wStarIdx j.castSucc a)) (eval₂ C (lowPolyMap a) G₀) =
        eval₂ C (lowPolyMap a) (pderivW3List qs G₀) := by
    intro qs
    induction qs using List.reverseRecOn with
    | nil => intro _ _; simp [iterTopCoeff, pderivW3List]
    | append_singleton qs j ih =>
      intro hnd hsub
      have hnd' : qs.Nodup := (List.nodup_append.mp hnd).1
      have hsub' : ∀ q ∈ qs, q ∈ I ∧ q ≠ q₀ := fun q hq ↦ hsub q (List.mem_append_left [j] hq)
      have hjI : j ∈ I ∧ j ≠ q₀ := hsub j (List.mem_append_right qs (List.mem_singleton_self j))
      have hjnot : j ∉ qs := by
        intro hmem
        have hdisj := (List.nodup_append.mp hnd).2.2
        exact hdisj j hmem j (List.mem_singleton_self j) rfl
      have hiter_append : ∀ (l1 l2 : List (Fin 26)) (f : MvPolynomial (Fin 26) K),
          iterTopCoeff (l1 ++ l2) f = iterTopCoeff l2 (iterTopCoeff l1 f) := by
        intro l1 l2; induction l1 with
        | nil => intro f; rfl
        | cons x l1 ih1 => intro f; exact ih1 (topCoeff x f)
      rw [List.map_append, List.map_singleton, hiter_append, ih hnd' hsub']
      simp only [iterTopCoeff]
      have hdeg_eq : (eval₂ C (lowPolyMap a) (pderivW3List qs G₀)).degreeOf (wStarIdx j.castSucc a) = 1 := by
        rw [wStarIdx_symm j.castSucc a, ← ha_succ j hjI.1]
        have htop_p : (pderivW3List qs G₀).degreeOf top4V = 0 := by
          clear ih hnd hsub hjnot hnd' hsub'
          induction qs with
          | nil => exact hG₀_top
          | cons r l ihl => exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq ihl)
        rw [degreeOf_eval₂_lowPolyMap_eq htop_p a j]
        exact hpderivW3_deg qs hnd' hsub' j hjI.1 hjI.2 hjnot
      rw [topCoeff_eq_pderiv_of_degreeOf_eq_one hdeg_eq, wStarIdx_symm j.castSucc a, ← ha_succ j hjI.1]
      have htop_p : (pderivW3List qs G₀).degreeOf top4V = 0 := by
        clear ih hnd hsub hjnot hnd' hsub' hdeg_eq
        induction qs with
        | nil => exact hG₀_top
        | cons r l ihl => exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq ihl)
      rw [pderiv_eval₂_lowPolyMap htop_p a j]
      -- Commute `pderiv (lagW3 j)` into `pderivW3List (qs ++ [j]) G₀`!
      congr 1
      have hpd_comm : ∀ (u v : Vertex 4) (Q : MvPolynomial (Vertex 4) K),
          pderiv u (pderiv v Q) = pderiv v (pderiv u Q) := by
        intro u v Q
        ext m
        rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
        by_cases huv : u = v
        · subst huv; rfl
        · have h1 : (m + Finsupp.single u 1 : Vertex 4 →₀ ℕ) v = m v := by
            rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right huv, add_zero]
          have h2 : (m + Finsupp.single v 1 : Vertex 4 →₀ ℕ) u = m u := by
            rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm huv), add_zero]
          rw [h1, h2, add_right_comm]; ring
      have hcomm : ∀ (l : List (Fin 4)) (Q : MvPolynomial (Vertex 4) K),
          pderiv (lagW3 j) (pderivW3List l Q) = pderivW3List (l ++ [j]) Q := by
        intro l; induction l with
        | nil => intro Q; rfl
        | cons r l ihl =>
          intro Q
          change pderiv (lagW3 j) (pderiv (lagW3 r) (pderivW3List l Q)) =
            pderiv (lagW3 r) (pderivW3List (l ++ [j]) Q)
          rw [← ihl Q, hpd_comm]
      exact hcomm qs G₀
  -- Helper: `iterTopCoeff` leaves `eval₂ C (lowPolyMap c) G₀` untouched when `c ≠ a` and `∀ j ∈ qs, c ≠ j.castSucc`!
  have hiter_untouched : ∀ (qs : List (Fin 4)) (c : Fin 5), c ≠ a →
      (∀ j ∈ qs, j ∈ I ∧ c ≠ j.castSucc) →
      iterTopCoeff (qs.map (fun j ↦ wStarIdx j.castSucc a)) (eval₂ C (lowPolyMap c) G₀) =
        eval₂ C (lowPolyMap c) G₀ := by
    intro qs c hca
    induction qs with
    | nil => intro _; rfl
    | cons j qs ih =>
      intro hsub
      simp only [List.map_cons, iterTopCoeff]
      have hj := hsub j (List.mem_cons_self)
      have hj_ne_a : j.castSucc ≠ a := by
        rw [← ha_succ j hj.1]; exact Fin.succAbove_ne a j
      have hdeg0 : (eval₂ C (lowPolyMap c) G₀).degreeOf (wStarIdx j.castSucc a) = 0 :=
        degreeOf_eval₂_lowPolyMap_wStarIdx_of_ne G₀ c j.castSucc a hj_ne_a hj.2 hca
      rw [topCoeff_eq_self_of_degreeOf_zero hdeg0]
      exact ih fun r hr ↦ hsub r (List.mem_cons_of_mem j hr)
  -- Split into Subcase 1 (non-contiguous `I`) vs Subcase 2 (contiguous `I`)!
  by_cases hnoncontig : ∃ q ∈ I, q ≠ q₁ ∧ ∀ j ∈ I, q.succ ≠ j.castSucc
  · -- ==================== SUBCASE 1: Non-contiguous `I` ====================
    obtain ⟨q_star, hq_star_I, hq_star_ne_q₁, hq_star_not⟩ := hnoncontig
    let c_star : Fin 5 := q_star.succ
    have hc_star_ne_a : c_star ≠ a := fun h ↦ hq_star_ne_q₁ (Fin.succ_injective _ h)
    have hq_star_lt_q₁ : q_star < q₁ := lt_of_le_of_ne (Finset.le_max' I q_star hq_star_I) hq_star_ne_q₁
    have hc_star_succ_q₁ : c_star.succAbove q₁ = a := by
      ext
      simp only [Fin.succAbove, Fin.val_succ, c_star, a]
      split_ifs with hlt
      · exfalso
        have : q₁.val < q_star.val + 1 := by simpa [Fin.lt_def] using hlt
        have : q_star.val < q₁.val := hq_star_lt_q₁
        omega
      · rfl
    let rest_list : List (Fin 4) := (I.erase q₀).toList
    have hrest_nd : rest_list.Nodup := Finset.nodup_toList _
    have hrest_sub : ∀ j ∈ rest_list, j ∈ I ∧ j ≠ q₀ := fun j hj ↦ by
      have := Finset.mem_erase.mp (Finset.mem_toList.mp hj)
      exact ⟨this.2, this.1⟩
    let xs : List (Fin 26) := rest_list.map (fun j ↦ wStarIdx j.castSucc a) ++ [wStarIdx c_star a]
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · refine List.Nodup.map_on ?_ hrest_nd
        intro j1 h1 j2 h2 heq
        have h1a : j1.castSucc ≠ a := by rw [← ha_succ j1 (hrest_sub j1 h1).1]; exact Fin.succAbove_ne a j1
        have h2a : j2.castSucc ≠ a := by rw [← ha_succ j2 (hrest_sub j2 h2).1]; exact Fin.succAbove_ne a j2
        exact Fin.castSucc_injective _ (wStarIdx_inj a h1a h2a heq)
      · intro x hx y hy heq
        rw [List.mem_singleton] at hy; subst hy; subst heq
        obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hx
        have hja : j.castSucc ≠ a := by rw [← ha_succ j (hrest_sub j hj).1]; exact Fin.succAbove_ne a j
        exact hq_star_not j (hrest_sub j hj).1 (wStarIdx_inj a hja hc_star_ne_a hjeq).symm
    obtain ⟨m, hm_L, hm_ge⟩ := exists_support_ge_of_iterTopCoeff xs hxs_nd hL_ne
    -- Every `j ∈ rest_list` has `1 ≤ m (wStarIdx j.castSucc a)`, AND `1 ≤ m (wStarIdx c_star a)`!
    have hm_rest : ∀ j ∈ rest_list, 1 ≤ m (wStarIdx j.castSucc a) := by
      intro j hj
      obtain ⟨idx_j, hidx_j⟩ := List.mem_iff_get.mp hj
      let idx_xs : Fin xs.length := ⟨idx_j.1, by simp [xs]⟩
      have hget : xs.get idx_xs = wStarIdx j.castSucc a := by
        simp only [xs, idx_xs, List.get_eq_getElem]
        rw [List.getElem_append_left (by simp), List.getElem_map]
        simpa [List.get_eq_getElem] using congrArg (fun r : Fin 4 ↦ wStarIdx r.castSucc a) hidx_j
      have htake : xs.take idx_xs.1 = (rest_list.take idx_j.1).map (fun r ↦ wStarIdx r.castSucc a) := by
        simp only [xs, idx_xs]
        rw [List.take_append_of_le_length (by simp), List.map_take]
      have hstep := hm_ge idx_xs
      rw [hget, htake, hL_finset, hiter_mul_prod _ _ _ hFI_eval_ne hG_eval_ne] at hstep
      let pfx := (rest_list.take idx_j.1).map (fun r ↦ wStarIdx r.castSucc a)
      have hdeg_sum : (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI) *
          ∏ q ∈ I, iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx j.castSucc a) =
          (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI)).degreeOf (wStarIdx j.castSucc a) +
          ∑ q ∈ I, (iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx j.castSucc a) := by
        rw [degreeOf_mul_eq (iterTopCoeff_ne_zero _ hFI_eval_ne)
              (Finset.prod_ne_zero_iff.mpr fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq)),
            degreeOf_prod_eq _ I _ (fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq))]
      rw [hdeg_sum] at hstep
      let g : Fin 4 → ℕ := fun q ↦
        (iterTopCoeff pfx (eval₂ (C (σ := Fin 26)) (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx j.castSucc a)
      have hq₁_le : g q₁ ≤ ∑ q ∈ I, g q := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₁_mem
      have hq₁_le : (iterTopCoeff ((rest_list.take idx_j.1).map (fun r ↦ wStarIdx r.castSucc a))
            (eval₂ C (lowPolyMap a) G₀)).degreeOf (wStarIdx j.castSucc a) ≤ m (wStarIdx j.castSucc a) :=
        le_trans hq₁_le (le_trans (Nat.le_add_left _ _) hstep)
      have hnd_take : (rest_list.take idx_j.1).Nodup := hrest_nd.take
      have hsub_take : ∀ r ∈ rest_list.take idx_j.1, r ∈ I ∧ r ≠ q₀ := fun r hr ↦
        hrest_sub r (List.mem_of_mem_take hr)
      have hj_not_take : j ∉ rest_list.take idx_j.1 := by
        intro hmem
        obtain ⟨⟨t, ht⟩, hget_t⟩ := List.mem_iff_get.mp hmem
        have ht_lt : t < idx_j.1 := by
          have := ht; simp [List.length_take] at this; omega
        have hget_eq : rest_list[t]'(by omega) = rest_list[idx_j.1]'idx_j.2 := by
          simpa [List.get_eq_getElem] using hget_t.trans hidx_j.symm
        have hti : (⟨t, by omega⟩ : Fin rest_list.length) = idx_j :=
          (List.nodup_iff_injective_getElem.mp hrest_nd) hget_eq
        have hteq : t = idx_j.1 := congrArg Fin.val hti
        omega
      rw [hiter_a (rest_list.take idx_j.1) hnd_take hsub_take] at hq₁_le
      have htop_p : (pderivW3List (rest_list.take idx_j.1) G₀).degreeOf top4V = 0 := by
        clear hstep hq₁_le hj_not_take hnd_take hsub_take hdeg_sum
        induction (rest_list.take idx_j.1) with
        | nil => exact hG₀_top
        | cons r l ihl => exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq ihl)
      have hdeg_lhs : (eval₂ C (lowPolyMap a) (pderivW3List (rest_list.take idx_j.1) G₀)).degreeOf
          (wStarIdx j.castSucc a) = 1 := by
        rw [wStarIdx_symm j.castSucc a, ← ha_succ j (hrest_sub j hj).1,
            degreeOf_eval₂_lowPolyMap_eq htop_p a j,
            hpderivW3_deg _ hnd_take hsub_take j (hrest_sub j hj).1 (hrest_sub j hj).2 hj_not_take]
      rw [hdeg_lhs] at hq₁_le
      exact hq₁_le
    have hm_cstar : 1 ≤ m (wStarIdx c_star a) := by
      let idx_last : Fin xs.length := ⟨rest_list.length, by simp [xs]⟩
      have hget : xs.get idx_last = wStarIdx c_star a := by
        simp only [xs, idx_last, List.get_eq_getElem]
        rw [List.getElem_append_right (by simp)]
        simp
      have htake : xs.take idx_last.1 = rest_list.map (fun r ↦ wStarIdx r.castSucc a) := by
        simp only [xs, idx_last]
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hstep := hm_ge idx_last
      rw [hget, htake, hL_finset, hiter_mul_prod _ _ _ hFI_eval_ne hG_eval_ne] at hstep
      let pfx := rest_list.map (fun r ↦ wStarIdx r.castSucc a)
      have hdeg_sum : (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI) *
          ∏ q ∈ I, iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx c_star a) =
          (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI)).degreeOf (wStarIdx c_star a) +
          ∑ q ∈ I, (iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx c_star a) := by
        rw [degreeOf_mul_eq (iterTopCoeff_ne_zero _ hFI_eval_ne)
              (Finset.prod_ne_zero_iff.mpr fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq)),
            degreeOf_prod_eq _ I _ (fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq))]
      rw [hdeg_sum] at hstep
      let g : Fin 4 → ℕ := fun q ↦
        (iterTopCoeff pfx (eval₂ (C (σ := Fin 26)) (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx c_star a)
      have hcs_le : g q_star ≤ ∑ q ∈ I, g q := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq_star_I
      have hcs_le : (iterTopCoeff (rest_list.map (fun r ↦ wStarIdx r.castSucc a))
            (eval₂ C (lowPolyMap c_star) G₀)).degreeOf (wStarIdx c_star a) ≤ m (wStarIdx c_star a) :=
        le_trans hcs_le (le_trans (Nat.le_add_left _ _) hstep)
      have hdeg_lhs : (iterTopCoeff (rest_list.map (fun r ↦ wStarIdx r.castSucc a))
            (eval₂ C (lowPolyMap c_star) G₀)).degreeOf (wStarIdx c_star a) = 1 := by
        rw [hiter_untouched rest_list c_star hc_star_ne_a
              (fun j hj ↦ ⟨(hrest_sub j hj).1, hq_star_not j (hrest_sub j hj).1⟩),
            ← hc_star_succ_q₁, degreeOf_eval₂_lowPolyMap_eq hG₀_top c_star q₁]
        exact hpderivW3_deg [] List.nodup_nil (fun _ h ↦ by simp at h) q₁ hq₁_mem (ne_of_gt hq₀_lt_q₁) (by simp)
      rw [hdeg_lhs] at hcs_le
      exact hcs_le
    -- Pull back `m ∈ L.support` to `M ∈ (upperCoeffPoly P b N).support`!
    set M : Fin 26 →₀ ℕ := m + ((I_list.map xOf).map (fun x ↦ Finsupp.single x 1)).sum
    have hM_supp_b : M ∈ (upperCoeffPoly P b N).support :=
      mem_support_of_mem_support_pderivList (I_list.map xOf) hm_L
    have hM_supp_a : M ∈ (upperCoeffPoly P a N).support := by
      rwa [upperCoeffPoly_eq hP hc h0 hgtop b a N] at hM_supp_b
    -- Show `M (wStarIdx j.castSucc a) ≥ 1` for ALL `j ∈ I`, AND `M (wStarIdx c_star a) ≥ 1`!
    have hM_I : ∀ j ∈ I, 1 ≤ M (wStarIdx j.castSucc a) := by
      intro j hj
      by_cases hj0 : j = q₀
      · subst hj0
        have hmem_x : wStarIdx q₀.castSucc a ∈ I_list.map xOf := by
          refine List.mem_map.mpr ⟨q₁, (hI_mem q₁).mpr hq₁_mem, ?_⟩
          dsimp only [xOf, a, b]; exact wStarIdx_symm q₁.succ q₀.castSucc
        have hlist_ge : ∀ (l : List (Fin 26)) (x : Fin 26), x ∈ l →
            1 ≤ (l.map (fun y ↦ Finsupp.single y 1)).sum x := by
          intro l x hx
          induction l with
          | nil => simp at hx
          | cons y l ihl =>
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
            rcases List.mem_cons.mp hx with rfl | hmem
            · simp
            · have := ihl hmem; omega
        have := hlist_ge (I_list.map xOf) (wStarIdx q₀.castSucc a) hmem_x
        simp only [M, Finsupp.add_apply]; omega
      · have hj_rest : j ∈ rest_list := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hj0, hj⟩)
        have := hm_rest j hj_rest
        simp only [M, Finsupp.add_apply]; omega
    have hM_cstar : 1 ≤ M (wStarIdx c_star a) := by
      simp only [M, Finsupp.add_apply]; omega
    -- On `U_a`, find the unique `q_extra : Fin 4` with `a.succAbove q_extra = c_star` (`q_extra ∉ I`)!
    have hex_extra : ∃ q_extra : Fin 4, a.succAbove q_extra = c_star :=
      Fin.exists_succAbove_eq hc_star_ne_a
    obtain ⟨q_extra, hq_extra⟩ := hex_extra
    have hq_extra_not : q_extra ∉ I := fun hmem ↦
      hq_star_not q_extra hmem (hq_extra.symm.trans (ha_succ q_extra hmem))
    -- Show `(upperCoeffPoly P a N).coeff M = 0`!
    have hM_zero : (upperCoeffPoly P a N).coeff M = 0 := by
      unfold upperCoeffPoly
      rw [map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun m' hm' ↦ ?_
      by_cases hlt : m' < d
      · rw [hd_min m' hlt, eval₂_zero, map_zero, AddMonoidAlgebra.coeff_zero]; rfl
      · rw [(phiPart P m').as_sum, eval₂_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hstop : s top4V = 0 :=
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq (degreeOf_top4V_phiPart (hP top4V) m'))
        by_cases hex0 : ∃ j ∈ insert q_extra I, s (lagW3 j) = 0
        · obtain ⟨j, hj, hsj⟩ := hex0
          have hdeg0 := degreeOf_coeff_monomial_wStarIdx_zero (P := P) a j hstop hsj ((phiPart P m').coeff s) N
          by_contra hne
          have hle := (monomial_le_degreeOf (wStarIdx (a.succAbove j) a) (mem_support_iff.mpr hne)).trans_eq hdeg0
          rcases Finset.mem_insert.mp hj with rfl | hjI
          · rw [hq_extra] at hle; omega
          · rw [ha_succ j hjI] at hle; have := hM_I j hjI; omega
        · push Not at hex0
          have hw3_ge : k + 1 ≤ w3Deg s := by
            have hcard_ins : (insert q_extra I).card = k + 1 := by
              rw [Finset.card_insert_of_notMem hq_extra_not, hI_card]
            have hsum_ins : k + 1 ≤ ∑ r ∈ insert q_extra I, s (lagW3 r) := by
              calc k + 1 = (insert q_extra I).card := hcard_ins.symm
                _ = ∑ _r ∈ insert q_extra I, 1 := by simp
                _ ≤ ∑ r ∈ insert q_extra I, s (lagW3 r) :=
                    Finset.sum_le_sum fun r hr ↦ Nat.pos_of_ne_zero (hex0 r hr)
            exact hsum_ins.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          have hsdeg : s.degree = m' := by
            change ∑ x ∈ _, _ = m'
            simpa [Finsupp.weight_apply, Finsupp.sum] using (isHomogeneous_phiPart P m') (mem_support_iff.mp hs)
          have hN_lt : N < s.degree + (d - 1) * w3Deg s := by
            rw [hsdeg]
            have hmul : (k + 1) * (d - 1) ≤ (d - 1) * w3Deg s := by
              rw [mul_comm]; exact Nat.mul_le_mul_left (d - 1) hw3_ge
            dsimp only [N]; rw [Nat.add_mul, one_mul] at hmul; omega
          rw [coeff_eval₂_upFaceSeries_monomial_lt hd2 hd_min a hstop ((phiPart P m').coeff s) hN_lt,
              AddMonoidAlgebra.coeff_zero]; rfl
    exact mem_support_iff.mp hM_supp_a hM_zero
  · -- ==================== SUBCASE 2: Contiguous `I` ====================
    push Not at hnoncontig
    obtain ⟨q_next, hq_next_I, hq_next_eq⟩ := hnoncontig q₀ hq₀_mem (ne_of_lt hq₀_lt_q₁)
    have hq_next_ne_q₀ : q_next ≠ q₀ := by
      intro h; subst h
      have := congrArg Fin.val hq_next_eq
      simp at this
    let c₀ : Fin 5 := q₀.succ
    have hc₀_eq : c₀ = q_next.castSucc := hq_next_eq
    have hc₀_ne_a : c₀ ≠ a := fun h ↦ (ne_of_lt hq₀_lt_q₁) (Fin.succ_injective _ h)
    have hc₀_succ_q₁ : c₀.succAbove q₁ = a := by
      ext
      simp only [Fin.succAbove, Fin.val_succ, c₀, a]
      split_ifs with hlt
      · exfalso
        have : q₁.val < q₀.val + 1 := by simpa [Fin.lt_def] using hlt
        have : q₀.val < q₁.val := hq₀_lt_q₁
        omega
      · rfl
    -- Put `q_next` LAST in `rest_list`!
    let init_list : List (Fin 4) := ((I.erase q₀).erase q_next).toList
    have hinit_nd : init_list.Nodup := Finset.nodup_toList _
    have hinit_sub : ∀ j ∈ init_list, j ∈ I ∧ j ≠ q₀ ∧ j ≠ q_next := fun j hj ↦ by
      have h1 := Finset.mem_erase.mp (Finset.mem_toList.mp hj)
      have h2 := Finset.mem_erase.mp h1.2
      exact ⟨h2.2, h2.1, h1.1⟩
    let rest_list : List (Fin 4) := init_list ++ [q_next]
    have hrest_nd : rest_list.Nodup := by
      rw [List.nodup_append]
      refine ⟨hinit_nd, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst heq
      exact (hinit_sub x hx).2.2 rfl
    have hrest_sub : ∀ j ∈ rest_list, j ∈ I ∧ j ≠ q₀ := by
      intro j hj
      rcases List.mem_append.mp hj with h1 | h2
      · exact ⟨(hinit_sub j h1).1, (hinit_sub j h1).2.1⟩
      · rw [List.mem_singleton.mp h2]; exact ⟨hq_next_I, hq_next_ne_q₀⟩
    have hrest_mem : ∀ j, j ∈ rest_list ↔ j ∈ I ∧ j ≠ q₀ := by
      intro j; constructor
      · exact hrest_sub j
      · rintro ⟨hjI, hj0⟩
        by_cases hjn : j = q_next
        · subst hjn; exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (Finset.mem_toList.mpr
            (Finset.mem_erase.mpr ⟨hjn, Finset.mem_erase.mpr ⟨hj0, hjI⟩⟩))
    let xs : List (Fin 26) := rest_list.map (fun j ↦ wStarIdx j.castSucc a)
    have hxs_nd : xs.Nodup := by
      refine List.Nodup.map_on ?_ hrest_nd
      intro j1 h1 j2 h2 heq
      have h1a : j1.castSucc ≠ a := by rw [← ha_succ j1 (hrest_sub j1 h1).1]; exact Fin.succAbove_ne a j1
      have h2a : j2.castSucc ≠ a := by rw [← ha_succ j2 (hrest_sub j2 h2).1]; exact Fin.succAbove_ne a j2
      exact Fin.castSucc_injective _ (wStarIdx_inj a h1a h2a heq)
    obtain ⟨m, hm_L, hm_ge⟩ := exists_support_ge_of_iterTopCoeff xs hxs_nd hL_ne
    -- Every `j ∈ rest_list` has `1 ≤ m (wStarIdx j.castSucc a)`, AND `q_next` (the last step!) has `2 ≤ m (wStarIdx q_next.castSucc a)`!
    have hm_rest : ∀ j ∈ rest_list, 1 ≤ m (wStarIdx j.castSucc a) := by
      intro j hj
      obtain ⟨idx_j, hidx_j⟩ := List.mem_iff_get.mp hj
      let idx_xs : Fin xs.length := ⟨idx_j.1, by simp [xs]⟩
      have hget : xs.get idx_xs = wStarIdx j.castSucc a := by
        simp only [xs, idx_xs, List.get_eq_getElem, List.getElem_map]
        simpa [List.get_eq_getElem] using congrArg (fun r : Fin 4 ↦ wStarIdx r.castSucc a) hidx_j
      have htake : xs.take idx_xs.1 = (rest_list.take idx_j.1).map (fun r ↦ wStarIdx r.castSucc a) := by
        simp only [xs, idx_xs, List.map_take]
      have hstep := hm_ge idx_xs
      rw [hget, htake, hL_finset, hiter_mul_prod _ _ _ hFI_eval_ne hG_eval_ne] at hstep
      let pfx := (rest_list.take idx_j.1).map (fun r ↦ wStarIdx r.castSucc a)
      have hdeg_sum : (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI) *
          ∏ q ∈ I, iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx j.castSucc a) =
          (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI)).degreeOf (wStarIdx j.castSucc a) +
          ∑ q ∈ I, (iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx j.castSucc a) := by
        rw [degreeOf_mul_eq (iterTopCoeff_ne_zero _ hFI_eval_ne)
              (Finset.prod_ne_zero_iff.mpr fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq)),
            degreeOf_prod_eq _ I _ (fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq))]
      rw [hdeg_sum] at hstep
      let g : Fin 4 → ℕ := fun q ↦
        (iterTopCoeff pfx (eval₂ (C (σ := Fin 26)) (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx j.castSucc a)
      have hq₁_le : g q₁ ≤ ∑ q ∈ I, g q := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₁_mem
      have hq₁_le : (iterTopCoeff ((rest_list.take idx_j.1).map (fun r ↦ wStarIdx r.castSucc a))
            (eval₂ C (lowPolyMap a) G₀)).degreeOf (wStarIdx j.castSucc a) ≤ m (wStarIdx j.castSucc a) :=
        le_trans hq₁_le (le_trans (Nat.le_add_left _ _) hstep)
      have hnd_take : (rest_list.take idx_j.1).Nodup := hrest_nd.take
      have hsub_take : ∀ r ∈ rest_list.take idx_j.1, r ∈ I ∧ r ≠ q₀ := fun r hr ↦
        hrest_sub r (List.mem_of_mem_take hr)
      have hj_not_take : j ∉ rest_list.take idx_j.1 := by
        intro hmem
        obtain ⟨⟨t, ht⟩, hget_t⟩ := List.mem_iff_get.mp hmem
        have ht_lt : t < idx_j.1 := by
          have := ht; simp [List.length_take] at this; omega
        have hget_eq : rest_list[t]'(by omega) = rest_list[idx_j.1]'idx_j.2 := by
          simpa [List.get_eq_getElem] using hget_t.trans hidx_j.symm
        have hti : (⟨t, by omega⟩ : Fin rest_list.length) = idx_j :=
          (List.nodup_iff_injective_getElem.mp hrest_nd) hget_eq
        have hteq : t = idx_j.1 := congrArg Fin.val hti
        omega
      rw [hiter_a (rest_list.take idx_j.1) hnd_take hsub_take] at hq₁_le
      have htop_p : (pderivW3List (rest_list.take idx_j.1) G₀).degreeOf top4V = 0 := by
        clear hstep hq₁_le hj_not_take hnd_take hsub_take hdeg_sum
        induction (rest_list.take idx_j.1) with
        | nil => exact hG₀_top
        | cons r l ihl => exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq ihl)
      have hdeg_lhs : (eval₂ C (lowPolyMap a) (pderivW3List (rest_list.take idx_j.1) G₀)).degreeOf
          (wStarIdx j.castSucc a) = 1 := by
        rw [wStarIdx_symm j.castSucc a, ← ha_succ j (hrest_sub j hj).1,
            degreeOf_eval₂_lowPolyMap_eq htop_p a j,
            hpderivW3_deg _ hnd_take hsub_take j (hrest_sub j hj).1 (hrest_sub j hj).2 hj_not_take]
      rw [hdeg_lhs] at hq₁_le
      exact hq₁_le
    have hm_qnext2 : 2 ≤ m (wStarIdx q_next.castSucc a) := by
      let idx_last : Fin xs.length := ⟨init_list.length, by simp [xs, rest_list]⟩
      have hget : xs.get idx_last = wStarIdx q_next.castSucc a := by
        simp only [xs, rest_list, idx_last, List.get_eq_getElem, List.getElem_map]
        rw [List.getElem_append_right (by omega)]
        simp
      have htake : xs.take idx_last.1 = init_list.map (fun r ↦ wStarIdx r.castSucc a) := by
        simp only [xs, rest_list, idx_last, List.map_append, List.map_singleton]
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hstep := hm_ge idx_last
      rw [hget, htake, hL_finset, hiter_mul_prod _ _ _ hFI_eval_ne hG_eval_ne] at hstep
      let pfx := init_list.map (fun r ↦ wStarIdx r.castSucc a)
      have hdeg_sum : (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI) *
          ∏ q ∈ I, iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx q_next.castSucc a) =
          (iterTopCoeff pfx (eval₂ C (upInitPoly b) FI)).degreeOf (wStarIdx q_next.castSucc a) +
          ∑ q ∈ I, (iterTopCoeff pfx (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx q_next.castSucc a) := by
        rw [degreeOf_mul_eq (iterTopCoeff_ne_zero _ hFI_eval_ne)
              (Finset.prod_ne_zero_iff.mpr fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq)),
            degreeOf_prod_eq _ I _ (fun q hq ↦ iterTopCoeff_ne_zero _ (hG_eval_ne q hq))]
      rw [hdeg_sum] at hstep
      dsimp only [pfx] at hstep
      -- Both `q₁ ∈ I` (giving `lowPolyMap a`) and `q₀ ∈ I` (giving `lowPolyMap c₀`) contribute `1`!
      have hpair_sub : ({q₀, q₁} : Finset (Fin 4)) ⊆ I := by
        intro r hr; rcases Finset.mem_insert.mp hr with rfl | h1
        · exact hq₀_mem
        · rw [Finset.mem_singleton.mp h1]; exact hq₁_mem
      have hpair_le := Finset.sum_le_sum_of_subset
        (f := fun q ↦ (iterTopCoeff (init_list.map (fun r ↦ wStarIdx r.castSucc a))
          (eval₂ C (lowPolyMap q.succ) G₀)).degreeOf (wStarIdx q_next.castSucc a)) hpair_sub
      rw [Finset.sum_pair (ne_of_lt hq₀_lt_q₁)] at hpair_le
      -- Contribution from `q₁` (`lowPolyMap a`):
      have hinit_sub' : ∀ r ∈ init_list, r ∈ I ∧ r ≠ q₀ := fun r hr ↦ ⟨(hinit_sub r hr).1, (hinit_sub r hr).2.1⟩
      have hqnext_not_init : q_next ∉ init_list := fun h ↦ (hinit_sub q_next h).2.2 rfl
      have htop_p : (pderivW3List init_list G₀).degreeOf top4V = 0 := by
        clear hstep hpair_le hqnext_not_init hinit_sub' hdeg_sum
        induction init_list with
        | nil => exact hG₀_top
        | cons r l ihl => exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq ihl)
      have hdeg1 : (iterTopCoeff (init_list.map (fun r ↦ wStarIdx r.castSucc a))
          (eval₂ C (lowPolyMap a) G₀)).degreeOf (wStarIdx q_next.castSucc a) = 1 := by
        rw [hiter_a init_list hinit_nd hinit_sub', wStarIdx_symm q_next.castSucc a,
            ← ha_succ q_next hq_next_I, degreeOf_eval₂_lowPolyMap_eq htop_p a q_next,
            hpderivW3_deg init_list hinit_nd hinit_sub' q_next hq_next_I hq_next_ne_q₀ hqnext_not_init]
      -- Contribution from `q₀` (`lowPolyMap c₀`):
      have hdeg2 : (iterTopCoeff (init_list.map (fun r ↦ wStarIdx r.castSucc a))
          (eval₂ C (lowPolyMap c₀) G₀)).degreeOf (wStarIdx q_next.castSucc a) = 1 := by
        rw [hiter_untouched init_list c₀ hc₀_ne_a
              (fun r hr ↦ ⟨(hinit_sub r hr).1, fun heq ↦ (hinit_sub r hr).2.2
                (Fin.castSucc_injective _ (hc₀_eq.symm.trans heq)).symm⟩),
            ← hc₀_eq, ← hc₀_succ_q₁, degreeOf_eval₂_lowPolyMap_eq hG₀_top c₀ q₁]
        exact hpderivW3_deg [] List.nodup_nil (fun _ h ↦ by simp at h) q₁ hq₁_mem (ne_of_gt hq₀_lt_q₁) (by simp)
      change _ + _ ≤ _ at hpair_le
      rw [show q₀.succ = c₀ from rfl, show q₁.succ = a from rfl, hdeg1, hdeg2] at hpair_le
      omega
    -- Pull back `m ∈ L.support` to `M ∈ (upperCoeffPoly P b N).support = (upperCoeffPoly P a N).support`!
    set M : Fin 26 →₀ ℕ := m + ((I_list.map xOf).map (fun x ↦ Finsupp.single x 1)).sum
    have hM_supp_b : M ∈ (upperCoeffPoly P b N).support :=
      mem_support_of_mem_support_pderivList (I_list.map xOf) hm_L
    have hM_supp_a : M ∈ (upperCoeffPoly P a N).support := by
      rwa [upperCoeffPoly_eq hP hc h0 hgtop b a N] at hM_supp_b
    have hM_I : ∀ j ∈ I, 1 ≤ M (wStarIdx j.castSucc a) := by
      intro j hj
      by_cases hj0 : j = q₀
      · subst hj0
        have hmem_x : wStarIdx q₀.castSucc a ∈ I_list.map xOf := by
          refine List.mem_map.mpr ⟨q₁, (hI_mem q₁).mpr hq₁_mem, ?_⟩
          dsimp only [xOf, a, b]; exact wStarIdx_symm q₁.succ q₀.castSucc
        have hlist_ge : ∀ (l : List (Fin 26)) (x : Fin 26), x ∈ l →
            1 ≤ (l.map (fun y ↦ Finsupp.single y 1)).sum x := by
          intro l x hx
          induction l with
          | nil => simp at hx
          | cons y l ihl =>
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
            rcases List.mem_cons.mp hx with rfl | hmem
            · simp
            · have := ihl hmem; omega
        have := hlist_ge (I_list.map xOf) (wStarIdx q₀.castSucc a) hmem_x
        simp only [M, Finsupp.add_apply]; omega
      · have hj_rest : j ∈ rest_list := (hrest_mem j).mpr ⟨hj, hj0⟩
        have := hm_rest j hj_rest
        simp only [M, Finsupp.add_apply]; omega
    have hM_qnext2 : 2 ≤ M (wStarIdx q_next.castSucc a) := by
      simp only [M, Finsupp.add_apply]; omega
    -- Show `(upperCoeffPoly P a N).coeff M = 0`!
    have hM_zero : (upperCoeffPoly P a N).coeff M = 0 := by
      unfold upperCoeffPoly
      rw [map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun m' hm' ↦ ?_
      by_cases hlt : m' < d
      · rw [hd_min m' hlt, eval₂_zero, map_zero, AddMonoidAlgebra.coeff_zero]; rfl
      · rw [(phiPart P m').as_sum, eval₂_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hstop : s top4V = 0 :=
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq (degreeOf_top4V_phiPart (hP top4V) m'))
        by_cases hex0 : ∃ j ∈ I, s (lagW3 j) = 0
        · obtain ⟨j, hjI, hsj⟩ := hex0
          have hdeg0 := degreeOf_coeff_monomial_wStarIdx_zero (P := P) a j hstop hsj ((phiPart P m').coeff s) N
          by_contra hne
          have hle := (monomial_le_degreeOf (wStarIdx (a.succAbove j) a) (mem_support_iff.mpr hne)).trans_eq hdeg0
          rw [ha_succ j hjI] at hle; have := hM_I j hjI; omega
        · push Not at hex0
          have hw3_ge : k ≤ w3Deg s := by
            have hsumI : k ≤ ∑ r ∈ I, s (lagW3 r) := by
              calc k = I.card := hI_card.symm
                _ = ∑ _r ∈ I, 1 := by simp
                _ ≤ ∑ r ∈ I, s (lagW3 r) := Finset.sum_le_sum fun r hr ↦ Nat.pos_of_ne_zero (hex0 r hr)
            exact hsumI.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          have hsdeg : s.degree = m' := by
            change ∑ x ∈ _, _ = m'
            simpa [Finsupp.weight_apply, Finsupp.sum] using (isHomogeneous_phiPart P m') (mem_support_iff.mp hs)
          by_cases hm'd : m' = d ∧ w3Deg s = k
          · obtain ⟨hm'eq, hw3k⟩ := hm'd
            rw [hm'eq] at hs hsdeg ⊢
            have hN_eq : N = s.degree + (d - 1) * w3Deg s := by rw [hsdeg, hw3k]; dsimp only [N]; ring
            rw [hN_eq, coeff_eval₂_upFaceSeries_monomial_eq hd2 hd_min a hstop ((phiPart P d).coeff s)]
            -- Show this term has `degreeOf (wStarIdx q_next.castSucc a) ≤ 1`, contradicting `2 ≤ M (wStarIdx q_next.castSucc a)`!
            have hs_qn1 : s (lagW3 q_next) = 1 :=
              le_antisymm ((monomial_le_degreeOf (lagW3 q_next) hs).trans (hPhi_ma (lagW3 q_next)))
                (Nat.pos_of_ne_zero (hex0 q_next hq_next_I))
            have hdeg_le1 : (C (Phi.coeff s) *
                (∏ v ∈ s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q), upInitPoly a v ^ s v) *
                ∏ q : Fin 4, lowerPoly P (a.succAbove q) d ^ s (lagW3 q)).degreeOf
                (wStarIdx q_next.castSucc a) ≤ 1 := by
              have hqna : q_next.castSucc ≠ a := by
                rw [← ha_succ q_next hq_next_I]; exact Fin.succAbove_ne a q_next
              have hup0 : (C (Phi.coeff s) *
                  ∏ v ∈ s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q), upInitPoly a v ^ s v).degreeOf
                  (wStarIdx q_next.castSucc a) = 0 := by
                apply Nat.eq_zero_of_le_zero
                refine (degreeOf_mul_le _ _ _).trans ?_
                rw [degreeOf_C, zero_add, degreeOf_prod_upInitPoly_wStarIdx a q_next.castSucc a hqna (Or.inr rfl)]
              refine (degreeOf_mul_le _ _ _).trans ?_
              rw [hup0, zero_add]
              -- Bound `(∏ q : Fin 4, lowerPoly P (a.succAbove q) d ^ s (lagW3 q)).degreeOf (wStarIdx q_next.castSucc a)`!
              have hprod_le : ∀ (t : Finset (Fin 4)),
                  (∏ q ∈ t, lowerPoly P (a.succAbove q) d ^ s (lagW3 q)).degreeOf
                    (wStarIdx q_next.castSucc a) ≤
                  ∑ q ∈ t, (lowerPoly P (a.succAbove q) d ^ s (lagW3 q)).degreeOf
                    (wStarIdx q_next.castSucc a) := by
                intro t; induction t using Finset.induction_on with
                | empty => simp
                | @insert q t hqt iht =>
                  rw [Finset.prod_insert hqt, Finset.sum_insert hqt]
                  exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left iht _)
              refine (hprod_le Finset.univ).trans ?_
              rw [Finset.sum_eq_single q_next]
              · rw [hs_qn1, pow_one, ha_succ q_next hq_next_I]
                -- `lowerPoly P q_next.castSucc d = eval₂ C (lowPolyMap c₀) Phi`, degree in `wStarIdx c₀ a` is `Phi.degreeOf (lagW3 q₁) ≤ 1`!
                unfold lowerPoly
                rw [← hc₀_eq, ← hc₀_succ_q₁, degreeOf_eval₂_lowPolyMap_eq hPhi_top c₀ q₁]
                exact hPhi_ma (lagW3 q₁)
              · intro q _ hqne
                refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
                have hca1 : a.succAbove q ≠ q_next.castSucc := by
                  rw [← ha_succ q_next hq_next_I]
                  exact fun h ↦ hqne (Fin.succAbove_right_injective h)
                have hca2 : a.succAbove q ≠ a := Fin.succAbove_ne a q
                unfold lowerPoly
                rw [degreeOf_eval₂_lowPolyMap_wStarIdx_of_ne (phiPart P d) (a.succAbove q) q_next.castSucc a
                      hqna hca1 hca2, mul_zero]
              · intro hnot; exact absurd (Finset.mem_univ q_next) hnot
            by_contra hne
            have hle := (monomial_le_degreeOf (wStarIdx q_next.castSucc a) (mem_support_iff.mpr hne)).trans hdeg_le1
            omega
          · have hN_lt : N < s.degree + (d - 1) * w3Deg s := by
              rw [hsdeg]
              by_cases hmd' : m' = d
              · have hgk : k + 1 ≤ w3Deg s := by omega
                have hmul : (k + 1) * (d - 1) ≤ (d - 1) * w3Deg s := by
                  rw [mul_comm]; exact Nat.mul_le_mul_left (d - 1) hgk
                dsimp only [N]; rw [Nat.add_mul, one_mul] at hmul; omega
              · have hmul : k * (d - 1) ≤ (d - 1) * w3Deg s := by
                  rw [mul_comm]; exact Nat.mul_le_mul_left (d - 1) hw3_ge
                dsimp only [N]; omega
            rw [coeff_eval₂_upFaceSeries_monomial_lt hd2 hd_min a hstop ((phiPart P m').coeff s) hN_lt,
                AddMonoidAlgebra.coeff_zero]; rfl
    exact mem_support_iff.mp hM_supp_a hM_zero


/-- **Main All-Zero Corner Theorem (ALL degrees `d ≤ 16`):**
Over any infinite field `K`, no multiaffine, `Consistent5`, `Irreducible`, full-support polynomial
`P` satisfies `eval 0 P = 0` and `∀ v, eval 0 (pderiv v P) = segreGrad 0 (vtxBit v)`. -/
theorem all_zero_corner_allDeg_false [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad (fun _ ↦ (0 : K)) (vtxBit v))
    (hirr : Irreducible P)
    (hsupp : ∀ v : Vertex 4, v ∈ P.vars) :
    False := by
  classical
  have hgtop : eval 0 (pderiv top4V P) = 1 := by
    rw [hg top4V, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
  have hphi1 : phiPart P 1 = 0 := by
    rw [phiPart_one_eq_neg_segreGrad (fun _ ↦ (0 : K)) hg, neg_eq_zero]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have hseg0 : segreGrad (fun _ ↦ (0 : K)) (vtxBit v) = 0 := by
      have hex : ∃ i : Fin 4, v i = false := by
        by_contra hall
        push Not at hall
        apply hvt
        funext i
        have hi := hall i
        cases hvi : v i
        · exact absurd hvi hi
        · rfl
      obtain ⟨i, hi⟩ := hex
      unfold segreGrad
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [vtx_vtxBit, hi]; rfl
    rw [hseg0, map_zero, zero_mul]
  -- If `∀ n ≥ 1, phiPart P n = 0`, we immediately contradict `hirr` + `hsupp`!
  suffices hall0 : ∀ n : ℕ, 1 ≤ n → phiPart P n = 0 by
    exact false_of_phiPart_indep_var hP h0 hgtop hirr hsupp (v₀ := fun _ : Fin 4 ↦ false)
      (by decide) (fun n hn ↦ by rw [hall0 n hn, degreeOf_zero])
  by_contra hne_all
  push Not at hne_all
  -- Choose minimal `d ≥ 1` with `phiPart P d ≠ 0`!
  let d := Nat.find hne_all
  have hd_spec : 1 ≤ d ∧ phiPart P d ≠ 0 := Nat.find_spec hne_all
  have hd_min : ∀ m < d, phiPart P m = 0 := by
    intro m hm
    rcases m with _ | m
    · exact phiPart_zero P
    · by_contra hne
      exact Nat.find_min hne_all hm ⟨Nat.succ_pos m, hne⟩
  have hd2 : 2 ≤ d := by
    have hd1 : d ≠ 1 := fun h ↦ hd_spec.2 (h ▸ hphi1)
    omega
  set Phi := phiPart P d
  have hPhi_ne : Phi ≠ 0 := hd_spec.2
  have hPhi_hom : Phi.IsHomogeneous d := isHomogeneous_phiPart P d
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) d
  have hPhi_ma : ∀ v : Vertex 4, Phi.degreeOf v ≤ 1 := fun v ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by rw [hd_min m hm, degreeOf_zero])
  -- Choose minimal `w3Deg s` among `s ∈ Phi.support`!
  obtain ⟨s0, hs0_mem, hs0_min⟩ := Finset.exists_min_image Phi.support w3Deg (support_nonempty.mpr hPhi_ne)
  set k := w3Deg s0
  -- Note `s0 (lagW3 q) ≤ 1` for every `q : Fin 4` (multiaffine!), so `k ≤ 4` and `I := {q | s0 (lagW3 q) = 1}` has `I.card = k`!
  have hs0_le1 : ∀ q : Fin 4, s0 (lagW3 q) ≤ 1 := fun q ↦
    (monomial_le_degreeOf (lagW3 q) hs0_mem).trans (hPhi_ma (lagW3 q))
  let I : Finset (Fin 4) := Finset.univ.filter (fun q ↦ s0 (lagW3 q) = 1)
  have hI_card : I.card = k := by
    dsimp only [I, k, w3Deg]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hle := hs0_le1 q
    by_cases h1 : s0 (lagW3 q) = 1
    · simp [h1]
    · have h0' : s0 (lagW3 q) = 0 := by omega
      simp [h0']
  have hFI_ne : sliceW3 I Phi ≠ 0 := by
    intro h0'
    let t0 := s0 - ∑ q ∈ I, Finsupp.single (lagW3 q) 1
    have ht0_w3 : w3Deg t0 = 0 := by
      unfold w3Deg
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hq_val : (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) (lagW3 q) = s0 (lagW3 q) := by
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, lagW3_injective.eq_iff]
        by_cases hq : q ∈ I
        · rw [Finset.sum_eq_single q]
          · simp [(Finset.mem_filter.mp hq).2]
          · intro q' _ hne; simp [hne]
          · intro hnot; exact absurd hq hnot
        · have hne1 : s0 (lagW3 q) ≠ 1 := fun h ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
          have h0q : s0 (lagW3 q) = 0 := by have := hs0_le1 q; omega
          rw [h0q]
          refine Finset.sum_eq_zero fun q' hq' ↦ ?_
          have hne : q' ≠ q := fun h ↦ hq (h ▸ hq')
          simp [hne]
      change s0 (lagW3 q) - (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) (lagW3 q) = 0
      rw [hq_val, Nat.sub_self]
    have ht0_add : t0 + ∑ q ∈ I, Finsupp.single (lagW3 q) 1 = s0 := by
      ext v
      by_cases hw3 : ∃ q : Fin 4, v = lagW3 q
      · obtain ⟨q, rfl⟩ := hw3
        have hq_val : (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) (lagW3 q) = s0 (lagW3 q) := by
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, lagW3_injective.eq_iff]
          by_cases hq : q ∈ I
          · rw [Finset.sum_eq_single q]
            · simp [(Finset.mem_filter.mp hq).2]
            · intro q' _ hne; simp [hne]
            · intro hnot; exact absurd hq hnot
          · have hne1 : s0 (lagW3 q) ≠ 1 := fun h ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
            have h0q : s0 (lagW3 q) = 0 := by have := hs0_le1 q; omega
            rw [h0q]
            refine Finset.sum_eq_zero fun q' hq' ↦ ?_
            have hne : q' ≠ q := fun h ↦ hq (h ▸ hq')
            simp [hne]
        change s0 (lagW3 q) - (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) (lagW3 q) +
          (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) (lagW3 q) = s0 (lagW3 q)
        rw [hq_val, Nat.sub_self, zero_add]
      · push Not at hw3
        have hv0 : (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) v = 0 := by
          simp only [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun q' _ ↦ ?_
          rw [Finsupp.single_apply, ite_eq_right (Ne.symm (hw3 q'))]
        change s0 v - (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) v +
          (∑ q' ∈ I, Finsupp.single (lagW3 q') 1) v = s0 v
        rw [hv0, Nat.sub_zero, add_zero]
    have hc0 := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff t0) h0'
    rw [coeff_sliceW3, ite_eq_left ht0_w3, ht0_add, AddMonoidAlgebra.coeff_zero] at hc0
    exact mem_support_iff.mp hs0_mem hc0
  -- Split into `k = 0`, `k = 1`, and `k ≥ 2`!
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · -- ==================== CASE k = 0 (order d) ====================
    have hk_eq : k = 0 := by omega
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp (hI_card.trans hk_eq)
    have hkill_ne : killW3 Phi ≠ 0 := by
      have hEq : killW3 Phi = sliceW3 I Phi := by
        ext t
        rw [coeff_killW3, coeff_sliceW3, hI_empty, Finset.sum_empty, add_zero]
      rw [hEq]; exact hFI_ne
    -- For every `i : Fin 5`, `upperCoeffPoly P i d = eval₂ C (upInitPoly i) (killW3 Phi)`!
    have hup_d : ∀ i : Fin 5, upperCoeffPoly P i d = eval₂ C (upInitPoly i) (killW3 Phi) := by
      intro i
      unfold upperCoeffPoly
      rw [map_sum, Finset.sum_eq_single d]
      · change PowerSeries.coeff d (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) Phi) = _
        conv_lhs => rw [Phi.as_sum]
        rw [eval₂_sum, map_sum]
        rw [(killW3 Phi).as_sum, eval₂_sum]
        have hsum1 : ∑ s ∈ Phi.support,
            PowerSeries.coeff d (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (monomial s (Phi.coeff s))) =
            ∑ s ∈ Phi.support.filter (fun s ↦ w3Deg s = 0),
              C (Phi.coeff s) * (∏ v ∈ s.support, upInitPoly i v ^ s v) := by
          rw [← Finset.sum_filter_add_sum_filter_not Phi.support (fun s ↦ w3Deg s = 0)]
          have hrest : ∑ s ∈ Phi.support.filter (fun s ↦ ¬w3Deg s = 0),
              PowerSeries.coeff d (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (monomial s (Phi.coeff s))) = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hsmem := (Finset.mem_filter.mp hs).1
            have hsw3 : 1 ≤ w3Deg s := Nat.pos_of_ne_zero (Finset.mem_filter.mp hs).2
            have hsdeg : s.degree = d := by
              change ∑ x ∈ _, _ = d
              simpa [Finsupp.weight_apply, Finsupp.sum] using hPhi_hom (mem_support_iff.mp hsmem)
            have hstop : s top4V = 0 :=
              Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hsmem).trans_eq hPhi_top)
            refine coeff_eval₂_upFaceSeries_monomial_lt hd2 hd_min i hstop (Phi.coeff s) ?_
            rw [hsdeg]
            have : 1 ≤ (d - 1) * w3Deg s := Nat.mul_pos (by omega) hsw3
            omega
          rw [hrest, add_zero]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsmem := (Finset.mem_filter.mp hs).1
          have hsw0 : w3Deg s = 0 := (Finset.mem_filter.mp hs).2
          have hsdeg : s.degree = d := by
            change ∑ x ∈ _, _ = d
            simpa [Finsupp.weight_apply, Finsupp.sum] using hPhi_hom (mem_support_iff.mp hsmem)
          have hstop : s top4V = 0 :=
            Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hsmem).trans_eq hPhi_top)
          have heq_d : d = s.degree + (d - 1) * w3Deg s := by rw [hsdeg, hsw0]; simp
          conv_lhs => rw [heq_d]
          rw [coeff_eval₂_upFaceSeries_monomial_eq hd2 hd_min i hstop (Phi.coeff s)]
          have hpow1 : (∏ q : Fin 4, lowerPoly P (i.succAbove q) d ^ s (lagW3 q)) = 1 := by
            refine Finset.prod_eq_one fun q _ ↦ ?_
            have hq0 : s (lagW3 q) = 0 :=
              Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq hsw0)
            rw [hq0, pow_zero]
          have hfilt : s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q) = s.support := by
            refine Finset.filter_true_of_mem fun v hv ↦ ?_
            rintro ⟨q, rfl⟩
            have hq0 : s (lagW3 q) = 0 :=
              Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq hsw0)
            exact Finsupp.mem_support_iff.mp hv hq0
          rw [hpow1, mul_one, hfilt]
        rw [hsum1]
        have hsupp_eq : (killW3 Phi).support = Phi.support.filter (fun s ↦ w3Deg s = 0) := by
          ext s
          simp only [mem_support_iff, Finset.mem_filter, coeff_killW3]
          by_cases hw0 : w3Deg s = 0 <;> simp [hw0]
        rw [hsupp_eq]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsw0 : w3Deg s = 0 := (Finset.mem_filter.mp hs).2
        rw [eval₂_monomial, coeff_killW3, ite_eq_left hsw0, Finsupp.prod]
      · intro m hm hmd
        have hlt : m < d := by have := (Finset.mem_Icc.mp hm).2; omega
        rw [hd_min m hlt, eval₂_zero, map_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
    -- Pick any monomial `s ∈ (killW3 Phi).support` (`s.degree = d ≥ 2`), pick any `v ∈ s.support`,
    -- and find `j : Fin 4` with `v j = false`! Then `upInitPoly 0 v` has bit `j.succ = false`,
    -- so its index NEVER appears in `eval₂ C (upInitPoly j.succ) (killW3 Phi)`!
    obtain ⟨s, hs⟩ := support_nonempty.mpr hkill_ne
    have hsmem : s ∈ Phi.support ∧ w3Deg s = 0 := by
      have hne := mem_support_iff.mp hs
      rw [coeff_killW3] at hne
      split_ifs at hne with hw0
      · exact ⟨mem_support_iff.mpr hne, hw0⟩
      · exact absurd rfl hne
    have hsdeg : s.degree = d := by
      change ∑ x ∈ _, _ = d
      simpa [Finsupp.weight_apply, Finsupp.sum] using hPhi_hom (mem_support_iff.mp hsmem.1)
    have hsne : s.support.Nonempty := by
      by_contra hempty
      have h0' : ∑ v ∈ s.support, s v = d := hsdeg
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at h0'
      omega
    obtain ⟨v, hv⟩ := hsne
    have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv
      (h ▸ Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hsmem.1).trans_eq hPhi_top))
    have hex_false : ∃ j : Fin 4, v j = false := by
      by_contra hall; push Not at hall; apply hvt; funext j
      cases hvj : v j
      · exact absurd hvj (hall j)
      · rfl
    obtain ⟨j, hj⟩ := hex_false
    -- On face `0`, `insertBit (vtxBit v) 0 true` has bit `j.succ = false`, hence does NOT occur in `upInitPoly j.succ`!
    have hvnotW3 : ∀ q : Fin 4, v ≠ lagW3 q := by
      rintro q rfl
      have hq0 : s (lagW3 q) = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq hsmem.2)
      exact Finsupp.mem_support_iff.mp hv hq0
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have hvnot : ∀ q : Fin 4, vtxBit v ≠ lagIdx q := fun q h ↦
      hvnotW3 q (by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit])
    rcases Option.isSome_iff_exists.mp (initIdxOpt_insertBit_true_isSome hv15 hvnot 0) with ⟨idx, hidx⟩
    -- Show `(eval₂ C (upInitPoly 0) (killW3 Phi)).degreeOf idx ≥ 1` while `(eval₂ C (upInitPoly j.succ) (killW3 Phi)).degreeOf idx = 0`!
    have hdeg_pos : 0 < (eval₂ C (upInitPoly 0) (killW3 Phi)).degreeOf idx := by
      have hpd_ne : pderiv v (killW3 Phi) ≠ 0 := by
        intro h0'
        have hc0 := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (s - Finsupp.single v 1)) h0'
        rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc0
        have hsv_pos : 1 ≤ s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hsub : s - Finsupp.single v 1 + Finsupp.single v 1 = s := by
          ext u; by_cases huv : u = v <;> simp [huv]; omega
        have hsv1 : s v = 1 := le_antisymm ((monomial_le_degreeOf v hsmem.1).trans (hPhi_ma v)) hsv_pos
        rw [hsub] at hc0
        have hsubv : (s - Finsupp.single v 1 : Vertex 4 →₀ ℕ) v = 0 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hsv1, Nat.sub_self]
        rw [hsubv] at hc0
        simp only [Nat.cast_zero, zero_add, mul_one] at hc0
        exact mem_support_iff.mp hs hc0
      have hpd_eq : pderiv idx (eval₂ C (upInitPoly 0) (killW3 Phi)) =
          eval₂ C (upInitPoly 0) (pderiv v (killW3 Phi)) := by
        rw [pderiv_eval₂_eq_sum, Finset.sum_eq_single v]
        · unfold upInitPoly; rw [hidx]; dsimp only; rw [pderiv_X_self, mul_one]
        · intro u _ huv
          have hpd0 : pderiv idx (upInitPoly 0 u : MvPolynomial (Fin 26) K) = 0 := by
            unfold upInitPoly
            cases ho : initIdxOpt (insertBit (vtxBit u) 0 true) with
            | none => simp
            | some idx' =>
              have hne : idx' ≠ idx := by
                intro heq; subst heq
                have hw := initIdxOpt_inj ho hidx
                exact huv (by rw [← vtx_vtxBit u, ← vtx_vtxBit v, insertBit_true_injective 0 hw])
              dsimp only; rw [pderiv_X_of_ne hne]
          rw [hpd0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ v) hnot
      have hpd_eval_ne : pderiv idx (eval₂ C (upInitPoly 0) (killW3 Phi)) ≠ 0 := by
        rw [hpd_eq]
        exact eval₂_upInitPoly_ne_zero
          (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le v top4V _).trans
            ((degreeOf_killW3_le Phi top4V).trans_eq hPhi_top)))
          (fun q ↦ Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le v (lagW3 q) _).trans_eq
            (degreeOf_killW3_lagW3 Phi q)))
          hpd_ne 0
      by_contra hle0
      have hdeg0 : (eval₂ C (upInitPoly 0) (killW3 Phi)).degreeOf idx = 0 := by omega
      exact hpd_eval_ne (pderiv_eq_zero_of_notMem_vars (fun hv' ↦
        (mem_vars_iff_degreeOf_ne_zero.mp hv') hdeg0))
    have hdeg_zero : (eval₂ C (upInitPoly j.succ) (killW3 Phi)).degreeOf idx = 0 := by
      have hup0 : ∀ u : Vertex 4, (upInitPoly j.succ u : MvPolynomial (Fin 26) K).degreeOf idx = 0 := by
        intro u
        unfold upInitPoly
        cases ho : initIdxOpt (insertBit (vtxBit u) j.succ true) with
        | none => simp
        | some idx' =>
          have hne : idx' ≠ idx := by
            intro heq; subst heq
            have hw := initIdxOpt_inj ho hidx
            have hb1 : vtx5 (insertBit (vtxBit u) j.succ true) j.succ = true := by
              rw [vtx5_insertBit]; simp
            have hb2 : vtx5 (insertBit (vtxBit v) 0 true) j.succ = false := by
              rw [vtx5_insertBit]
              have h0 : (0 : Fin 5).succAbove j = j.succ := rfl
              rw [← h0, Fin.insertNth_apply_succAbove, vtx_vtxBit, hj]
            rw [hw] at hb1
            exact Bool.noConfusion (hb1.symm.trans hb2)
          rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
      induction (killW3 Phi) using MvPolynomial.induction_on with
      | C a => simp
      | add p1 p2 h1 h2 =>
        rw [eval₂_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by rw [h1, h2]; simp))
      | mul_X p u hp =>
        rw [eval₂_mul, eval₂_X]
        exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hp, hup0 u]))
    have heq := upperCoeffPoly_eq hP hc h0 hgtop 0 j.succ d
    rw [hup_d 0, hup_d j.succ] at heq
    rw [heq, hdeg_zero] at hdeg_pos
    omega
  · -- ==================== CASE k = 1 (order N = 2d - 1) ====================
    have hI_card1 : I.card = 1 := hI_card.trans hk1
    obtain ⟨q, hI_eq⟩ := Finset.card_eq_one.mp hI_card1
    set Fq := sliceW3 {q} Phi
    have hFq_ne : Fq ≠ 0 := by dsimp only [Fq]; rwa [← hI_eq]
    have hFq_top : Fq.degreeOf top4V = 0 := degreeOf_sliceW3_top4V {q} hPhi_top
    have hFq_w3 : ∀ q' : Fin 4, Fq.degreeOf (lagW3 q') = 0 := fun q' ↦ degreeOf_sliceW3_lagW3 {q} Phi q'
    have hFq_hom : Fq.IsHomogeneous (d - 1) := by
      have := isHomogeneous_sliceW3 {q} hPhi_hom (by simp; omega)
      simpa using this
    set Gq := pderiv (lagW3 q) Phi
    have hGq_top : Gq.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans_eq hPhi_top)
    have hGq_ne : Gq ≠ 0 := by
      intro h0'
      obtain ⟨t, ht⟩ := support_nonempty.mpr hFq_ne
      have hne := mem_support_iff.mp ht
      rw [coeff_sliceW3] at hne
      split_ifs at hne with htw0
      · simp only [Finset.sum_singleton] at hne
        have htq : t (lagW3 q) = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq htw0)
        have hc := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff t) h0'
        dsimp only [Gq] at hc
        simp only [coeff_pderiv, htq, Nat.cast_zero, zero_add, mul_one, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply] at hc
        exact hne hc
      · exact absurd rfl hne
    -- Set `a = q.castSucc`, `b = q.succ`, `N = 2 * d - 1`!
    let a : Fin 5 := q.castSucc
    let b : Fin 5 := q.succ
    have hab : a ≠ b := by
      intro h; have := congrArg Fin.val h; simp [a, b] at this
    have ha_succ : a.succAbove q = b := by
      have h : ∀ r : Fin 4, r.castSucc.succAbove r = r.succ := by decide
      exact h q
    have hb_succ : b.succAbove q = a := by
      have h : ∀ r : Fin 4, r.succ.succAbove r = r.castSucc := by decide
      exact h q
    let N := d + (d - 1)
    -- Compute `pderiv (wStarIdx a b) (upperCoeffPoly P i N)` for `i = b` and `i = a`!
    have hpd_up : ∀ (i c : Fin 5), i ≠ c → i.succAbove q = c → c.succAbove q = i →
        pderiv (wStarIdx c i) (upperCoeffPoly P i N) =
          eval₂ C (upInitPoly i) Fq * eval₂ C (lowPolyMap c) Gq := by
      intro i c hic hiq hcq
      unfold upperCoeffPoly
      rw [map_sum, map_sum, Finset.sum_eq_single d]
      · change pderiv (wStarIdx c i) (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) Phi)) = _
        rw [Phi.as_sum, eval₂_sum, map_sum, map_sum]
        -- Only monomials `s ∈ Phi.support` with `w3Deg s = 1` and `s (lagW3 q) = 1` survive!
        have hfilt : ∀ s ∈ Phi.support,
            pderiv (wStarIdx c i)
              (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (monomial s (Phi.coeff s)))) =
            if (∀ q' : Fin 4, s (lagW3 q') = if q' = q then 1 else 0) then
              (C (Phi.coeff s) * ∏ v ∈ s.support.filter (fun v ↦ ¬∃ q' : Fin 4, v = lagW3 q'), upInitPoly i v ^ s v) *
                eval₂ C (lowPolyMap c) Gq
            else 0 := by
          intro s hs
          have hstop : s top4V = 0 :=
            Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hPhi_top)
          have hsdeg : s.degree = d := by
            change ∑ x ∈ _, _ = d
            simpa [Finsupp.weight_apply, Finsupp.sum] using hPhi_hom (mem_support_iff.mp hs)
          have hsw3_ge : 1 ≤ w3Deg s := hk1 ▸ hs0_min s hs
          by_cases hsq : s (lagW3 q) = 0
          · have hnot : ¬(∀ q' : Fin 4, s (lagW3 q') = if q' = q then 1 else 0) := by
              intro hall; have := hall q; simp [hsq] at this
            rw [ite_eq_right hnot]
            have hdeg0 := degreeOf_coeff_monomial_wStarIdx_zero (P := P) i q hstop hsq (Phi.coeff s) N
            rw [hiq] at hdeg0
            exact pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
          · have hsq1 : s (lagW3 q) = 1 :=
              le_antisymm ((monomial_le_degreeOf (lagW3 q) hs).trans (hPhi_ma (lagW3 q))) (Nat.pos_of_ne_zero hsq)
            by_cases hw31 : w3Deg s = 1
            · have hallq : ∀ q' : Fin 4, s (lagW3 q') = if q' = q then 1 else 0 := by
                intro q'
                by_cases hqq : q' = q
                · subst hqq; simp [hsq1]
                · rw [ite_eq_right hqq]
                  have hle : s (lagW3 q) + s (lagW3 q') ≤ w3Deg s := by
                    unfold w3Deg
                    have hsub : ({q, q'} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
                    have hle' := Finset.sum_le_sum_of_subset (f := fun r : Fin 4 ↦ s (lagW3 r)) hsub
                    rwa [Finset.sum_pair (Ne.symm hqq)] at hle'
                  omega
              rw [ite_eq_left hallq]
              have hN_eq : N = s.degree + (d - 1) * w3Deg s := by rw [hsdeg, hw31]; simp [N]
              rw [hN_eq, coeff_eval₂_upFaceSeries_monomial_eq hd2 hd_min i hstop (Phi.coeff s)]
              have hprod_q : (∏ q' : Fin 4, lowerPoly P (i.succAbove q') d ^ s (lagW3 q')) =
                  lowerPoly P c d := by
                rw [Finset.prod_eq_single q]
                · rw [hsq1, pow_one, hiq]
                · intro q' _ hne; rw [hallq q', ite_eq_right hne, pow_zero]
                · intro hnot; exact absurd (Finset.mem_univ q) hnot
              rw [hprod_q, Derivation.leibniz]
              have hup0 : (C (Phi.coeff s) *
                  ∏ v ∈ s.support.filter (fun v ↦ ¬∃ q' : Fin 4, v = lagW3 q'), upInitPoly i v ^ s v).degreeOf
                  (wStarIdx c i) = 0 := by
                apply Nat.eq_zero_of_le_zero
                refine (degreeOf_mul_le _ _ _).trans ?_
                rw [degreeOf_C, zero_add, degreeOf_prod_upInitPoly_wStarIdx i c i hic.symm (Or.inr rfl)]
              have hpd_up0 : pderiv (wStarIdx c i) (C (Phi.coeff s) *
                  ∏ v ∈ s.support.filter (fun v ↦ ¬∃ q' : Fin 4, v = lagW3 q'), upInitPoly i v ^ s v) = 0 :=
                pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hup0)
              rw [hpd_up0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
              have hpd_low : pderiv (wStarIdx c i) (lowerPoly P c d) = eval₂ C (lowPolyMap c) Gq := by
                unfold lowerPoly
                have hci : wStarIdx c i = wStarIdx c (c.succAbove q) := by rw [hcq]
                rw [hci, pderiv_eval₂_lowPolyMap hPhi_top c q]
              rw [hpd_low]
            · have hge2 : 2 ≤ w3Deg s := by omega
              have hnot : ¬(∀ q' : Fin 4, s (lagW3 q') = if q' = q then 1 else 0) := by
                intro hall
                apply hw31
                unfold w3Deg
                rw [Finset.sum_eq_single q]
                · simp [hall q]
                · intro q' _ hne; simp [hall q', hne]
                · intro hnot'; exact absurd (Finset.mem_univ q) hnot'
              rw [ite_eq_right hnot]
              have hlt : N < s.degree + (d - 1) * w3Deg s := by
                rw [hsdeg]
                have : 2 * (d - 1) ≤ (d - 1) * w3Deg s := by
                  rw [mul_comm]; exact Nat.mul_le_mul_left (d - 1) hge2
                dsimp only [N]; omega
              rw [coeff_eval₂_upFaceSeries_monomial_lt hd2 hd_min i hstop (Phi.coeff s) hlt, map_zero]
        rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter, ← Finset.sum_mul]
        congr 1
        -- Match the filtered sum with `eval₂ C (upInitPoly i) Fq`!
        rw [Fq.as_sum, eval₂_sum]
        refine Finset.sum_bij (fun s _ ↦ s - Finsupp.single (lagW3 q) 1) ?_ ?_ ?_ ?_
        · intro s hs
          have hsmem := (Finset.mem_filter.mp hs).1
          have hslag := (Finset.mem_filter.mp hs).2
          rw [mem_support_iff, coeff_sliceW3]
          have htw0 : w3Deg (s - Finsupp.single (lagW3 q) 1) = 0 := by
            unfold w3Deg
            refine Finset.sum_eq_zero fun q' _ ↦ ?_
            by_cases hqq : q' = q
            · rw [hqq]; simp [hslag q]
            · simp [hslag q', hqq, lagW3_injective.ne hqq]
          rw [ite_eq_left htw0, Finset.sum_singleton]
          have hrec : s - Finsupp.single (lagW3 q) 1 + Finsupp.single (lagW3 q) 1 = s := by
            ext v
            by_cases hvq : v = lagW3 q
            · subst hvq; simp [hslag q]
            · simp [hvq]
          rw [hrec]
          exact mem_support_iff.mp hsmem
        · intro s1 hs1 s2 hs2 hsub
          have h1 := (Finset.mem_filter.mp hs1).2
          have h2 := (Finset.mem_filter.mp hs2).2
          ext v
          by_cases hvq : v = lagW3 q
          · subst hvq; rw [h1 q, h2 q]
          · have hv := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g v) hsub
            simpa [hvq] using hv
        · intro t ht
          have hne := mem_support_iff.mp ht
          rw [coeff_sliceW3] at hne
          split_ifs at hne with htw0
          · simp only [Finset.sum_singleton] at hne
            have htq : ∀ q' : Fin 4, t (lagW3 q') = 0 := fun q' ↦
              Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q')).trans_eq htw0)
            refine ⟨t + Finsupp.single (lagW3 q) 1, Finset.mem_filter.mpr ⟨mem_support_iff.mpr hne, fun q' ↦ ?_⟩, ?_⟩
            · by_cases hqq : q' = q
              · rw [hqq]; simp [htq q]
              · simp [htq q', hqq, lagW3_injective.ne hqq]
            · ext v
              by_cases hvq : v = lagW3 q
              · subst hvq; simp [htq q]
              · simp
          · exact absurd rfl hne
        · intro s hs
          have hslag := (Finset.mem_filter.mp hs).2
          rw [eval₂_monomial, coeff_sliceW3]
          have htw0 : w3Deg (s - Finsupp.single (lagW3 q) 1) = 0 := by
            unfold w3Deg
            refine Finset.sum_eq_zero fun q' _ ↦ ?_
            by_cases hqq : q' = q
            · rw [hqq]; simp [hslag q]
            · simp [hslag q', hqq, lagW3_injective.ne hqq]
          have hrec : s - Finsupp.single (lagW3 q) 1 + Finsupp.single (lagW3 q) 1 = s := by
            ext v; by_cases hvq : v = lagW3 q
            · subst hvq; simp [hslag q]
            · simp [hvq]
          rw [ite_eq_left htw0, Finset.sum_singleton, hrec]
          congr 1
          rw [Finsupp.prod]
          have hsupp_sub : (s - Finsupp.single (lagW3 q) 1).support =
              s.support.filter (fun v ↦ ¬∃ q' : Fin 4, v = lagW3 q') := by
            ext v
            simp only [Finsupp.mem_support_iff, Finset.mem_filter]
            by_cases hw3 : ∃ q' : Fin 4, v = lagW3 q'
            · obtain ⟨q', rfl⟩ := hw3
              by_cases hqq : q' = q
              · rw [hqq]; simp [hslag q]
              · simp [hslag q', hqq, lagW3_injective.ne hqq]
            · push Not at hw3
              simp [hw3]
          rw [hsupp_sub]
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hnot : v ≠ lagW3 q := fun h ↦ (Finset.mem_filter.mp hv).2 ⟨q, h⟩
          simp [hnot]
      · intro m hm hmd
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hmN := (Finset.mem_Icc.mp hm).2
        by_cases hlt : m < d
        · rw [hd_min m hlt, eval₂_zero, map_zero, map_zero]
        · rw [(phiPart P m).as_sum, eval₂_sum, map_sum, map_sum]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hstop : s top4V = 0 :=
            Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq (degreeOf_top4V_phiPart (hP top4V) m))
          by_cases hsq : s (lagW3 q) = 0
          · have hdeg0 := degreeOf_coeff_monomial_wStarIdx_zero (P := P) i q hstop hsq ((phiPart P m).coeff s) N
            rw [hiq] at hdeg0
            exact pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
          · have hsw3 : 1 ≤ w3Deg s :=
              (Nat.pos_of_ne_zero hsq).trans_le
                (Finset.single_le_sum (f := fun r : Fin 4 ↦ s (lagW3 r)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q))
            have hsdeg : s.degree = m := by
              change ∑ x ∈ _, _ = m
              simpa [Finsupp.weight_apply, Finsupp.sum] using (isHomogeneous_phiPart P m) (mem_support_iff.mp hs)
            have hN_lt : N < s.degree + (d - 1) * w3Deg s := by
              rw [hsdeg]
              have : d - 1 ≤ (d - 1) * w3Deg s := Nat.le_mul_of_pos_right (d - 1) hsw3
              dsimp only [N]; omega
            rw [coeff_eval₂_upFaceSeries_monomial_lt hd2 hd_min i hstop ((phiPart P m).coeff s) hN_lt, map_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by dsimp only [N]; omega⟩) hnot
    -- Equate `b` and `a`: `eval₂ C (upInitPoly b) Fq * eval₂ C (lowPolyMap a) Gq = eval₂ C (upInitPoly a) Fq * eval₂ C (lowPolyMap b) Gq`!
    have hfac_eq : eval₂ C (upInitPoly b) Fq * eval₂ C (lowPolyMap a) Gq =
        eval₂ C (upInitPoly a) Fq * eval₂ C (lowPolyMap b) Gq := by
      have heq := congrArg (pderiv (wStarIdx a b)) (upperCoeffPoly_eq hP hc h0 hgtop b a N)
      have h1 := hpd_up b a hab.symm hb_succ ha_succ
      have h2 := hpd_up a b hab ha_succ hb_succ
      rw [wStarIdx_symm b a] at h2
      rw [h1, h2] at heq
      exact heq
    have hLHS1_ne : eval₂ C (upInitPoly b) Fq ≠ 0 := eval₂_upInitPoly_ne_zero hFq_top hFq_w3 hFq_ne b
    have hLHS2_ne : eval₂ C (lowPolyMap a) Gq ≠ 0 := eval₂_lowPolyMap_ne_zero hGq_top hGq_ne a
    -- Every initial vertex `idx` with `vtx5 (initBit idx) a = false` AND `vtx5 (initBit idx) b = true`
    -- is ABSENT from the RHS (since `upInitPoly a` has bit `a = true` and `lowPolyMap b` has bit `b = false`)!
    have hQ01_kill : ∀ idx : Fin 26,
        vtx5 (initBit idx) a = false → vtx5 (initBit idx) b = true →
        (eval₂ C (upInitPoly b) Fq).degreeOf idx = 0 ∧ (eval₂ C (lowPolyMap a) Gq).degreeOf idx = 0 := by
      intro idx hfa htb
      have hrhs1 : (eval₂ C (upInitPoly a) Fq).degreeOf idx = 0 := by
        have hup0 : ∀ u : Vertex 4, (upInitPoly a u : MvPolynomial (Fin 26) K).degreeOf idx = 0 := by
          intro u; unfold upInitPoly
          cases ho : initIdxOpt (insertBit (vtxBit u) a true) with
          | none => simp
          | some idx' =>
            have hne : idx' ≠ idx := by
              intro heq; rw [heq] at ho
              have hw := (initIdxOpt_some_iff _ _).mp ho
              have hta : vtx5 (initBit idx) a = true := by rw [hw, vtx5_insertBit]; simp
              exact Bool.noConfusion (hfa.symm.trans hta)
            rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
        induction Fq using MvPolynomial.induction_on with
        | C k => simp
        | add p1 p2 h1 h2 => rw [eval₂_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by rw [h1, h2]; simp))
        | mul_X p u hp => rw [eval₂_mul, eval₂_X]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hp, hup0 u]))
      have hrhs2 : (eval₂ C (lowPolyMap b) Gq).degreeOf idx = 0 := by
        have hlow0 : ∀ u : Vertex 4, (lowPolyMap b u : MvPolynomial (Fin 26) K).degreeOf idx = 0 := by
          intro u; unfold lowPolyMap
          cases ho : initIdxOpt (insertBit (vtxBit u) b false) with
          | none => simp
          | some idx' =>
            have hne : idx' ≠ idx := by
              intro heq; rw [heq] at ho
              have hw := (initIdxOpt_some_iff _ _).mp ho
              have hfb : vtx5 (initBit idx) b = false := by rw [hw, vtx5_insertBit]; simp
              exact Bool.noConfusion (htb.symm.trans hfb)
            rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
        induction Gq using MvPolynomial.induction_on with
        | C k => simp
        | add p1 p2 h1 h2 => rw [eval₂_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by rw [h1, h2]; simp))
        | mul_X p u hp => rw [eval₂_mul, eval₂_X]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hp, hlow0 u]))
      have hrhs0 : (eval₂ C (upInitPoly a) Fq * eval₂ C (lowPolyMap b) Gq).degreeOf idx = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hrhs1, hrhs2]))
      have hlhs0 := degreeOf_mul_eq hLHS1_ne hLHS2_ne (n := idx)
      rw [hfac_eq, hrhs0] at hlhs0
      exact ⟨by omega, by omega⟩
    -- Pick any monomial `t ∈ Fq.support` (`t.degree = d - 1 ≥ 1`) and any `v ∈ t.support`!
    obtain ⟨t, ht⟩ := support_nonempty.mpr hFq_ne
    have htdeg : t.degree = d - 1 := by
      change ∑ x ∈ _, _ = d - 1
      simpa [Finsupp.weight_apply, Finsupp.sum] using hFq_hom (mem_support_iff.mp ht)
    have htne : t.support.Nonempty := by
      by_contra hempty
      have h0' : ∑ x ∈ t.support, t x = d - 1 := htdeg
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at h0'
      omega
    obtain ⟨v, hv⟩ := htne
    have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv
      (h ▸ Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V ht).trans_eq hFq_top))
    have hvnotW3 : ∀ q' : Fin 4, v ≠ lagW3 q' := fun q' h ↦ Finsupp.mem_support_iff.mp hv
      (h ▸ Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (lagW3 q') ht).trans_eq (hFq_w3 q')))
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have hvnot : ∀ q' : Fin 4, vtxBit v ≠ lagIdx q' := fun q' h ↦
      hvnotW3 q' (by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit])
    -- Case split on `v q : Bool`!
    cases hvq : v q with
    | false =>
      rcases Option.isSome_iff_exists.mp (initIdxOpt_insertBit_true_isSome hv15 hvnot b) with ⟨idx, hidx⟩
      have hw : initBit idx = insertBit (vtxBit v) b true := (initIdxOpt_some_iff _ _).mp hidx
      have hfa : vtx5 (initBit idx) a = false := by
        rw [hw, vtx5_insertBit, ← hb_succ, Fin.insertNth_apply_succAbove, vtx_vtxBit, hvq]
      have htb : vtx5 (initBit idx) b = true := by
        rw [hw, vtx5_insertBit]; simp
      have hdeg0 := (hQ01_kill idx hfa htb).1
      have hpd_ne : pderiv v Fq ≠ 0 := by
        intro h0'
        have htv1 : t v = 1 := by
          have hpos : 1 ≤ t v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hle : t v ≤ 1 := by
            have hne := mem_support_iff.mp ht
            rw [coeff_sliceW3] at hne
            split_ifs at hne with htw0
            · have hm := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hPhi_ma v)
              have : t v ≤ (t + ∑ q' ∈ ({q} : Finset (Fin 4)), Finsupp.single (lagW3 q') 1 : Vertex 4 →₀ ℕ) v := by simp
              omega
            · exact absurd rfl hne
          omega
        have hc := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (t - Finsupp.single v 1)) h0'
        rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
        have hrec : t - Finsupp.single v 1 + Finsupp.single v 1 = t := by
          ext u; by_cases huv : u = v <;> simp [huv, htv1]
        have hsubv : (t - Finsupp.single v 1 : Vertex 4 →₀ ℕ) v = 0 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same, htv1, Nat.sub_self]
        rw [hrec, hsubv] at hc
        simp only [Nat.cast_zero, zero_add, mul_one, Finsupp.zero_apply] at hc
        exact mem_support_iff.mp ht hc
      have hpd_eq : pderiv idx (eval₂ C (upInitPoly b) Fq) = eval₂ C (upInitPoly b) (pderiv v Fq) := by
        rw [pderiv_eval₂_eq_sum, Finset.sum_eq_single v]
        · unfold upInitPoly; rw [hidx]; dsimp only; rw [pderiv_X_self, mul_one]
        · intro u _ huv
          have hpd0 : pderiv idx (upInitPoly b u : MvPolynomial (Fin 26) K) = 0 := by
            unfold upInitPoly
            cases ho : initIdxOpt (insertBit (vtxBit u) b true) with
            | none => simp
            | some idx' =>
              have hne : idx' ≠ idx := by
                intro heq; subst heq
                exact huv (by rw [← vtx_vtxBit u, ← vtx_vtxBit v, insertBit_true_injective b (initIdxOpt_inj ho hidx)])
              dsimp only; rw [pderiv_X_of_ne hne]
          rw [hpd0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ v) hnot
      have hpd_zero : pderiv idx (eval₂ C (upInitPoly b) Fq) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun hv' ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv') hdeg0)
      rw [hpd_eq] at hpd_zero
      exact eval₂_upInitPoly_ne_zero
        (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le v top4V _).trans_eq hFq_top))
        (fun q' ↦ Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le v (lagW3 q') _).trans_eq (hFq_w3 q')))
        hpd_ne b hpd_zero
    | true =>
      have his : (initIdxOpt (insertBit (vtxBit v) a false)).isSome = true := by
        have hall : ∀ (x : Fin 16) (j : Fin 5), x ≠ 15 → (initIdxOpt (insertBit x j false)).isSome = true := by decide
        exact hall (vtxBit v) a hv15
      rcases Option.isSome_iff_exists.mp his with ⟨idx, hidx⟩
      have hw : initBit idx = insertBit (vtxBit v) a false := (initIdxOpt_some_iff _ _).mp hidx
      have hfa : vtx5 (initBit idx) a = false := by rw [hw, vtx5_insertBit]; simp
      have htb : vtx5 (initBit idx) b = true := by
        rw [hw, vtx5_insertBit, ← ha_succ, Fin.insertNth_apply_succAbove, vtx_vtxBit, hvq]
      have hdeg0 := (hQ01_kill idx hfa htb).2
      have hpd_ne : pderiv v Gq ≠ 0 := by
        intro h0'
        have hne := mem_support_iff.mp ht
        rw [coeff_sliceW3] at hne
        split_ifs at hne with htw0
        · simp only [Finset.sum_singleton] at hne
          have htq : t (lagW3 q) = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans_eq htw0)
          have htv1 : t v = 1 := by
            have hpos : 1 ≤ t v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hm := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hPhi_ma v)
            have : t v ≤ (t + Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) v := by simp
            omega
          have hc := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (t - Finsupp.single v 1)) h0'
          dsimp only [Gq] at hc
          rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
          have hrec : t - Finsupp.single v 1 + Finsupp.single v 1 = t := by
            ext u; by_cases huv : u = v <;> simp [huv, htv1]
          have hsubv : (t - Finsupp.single v 1 : Vertex 4 →₀ ℕ) v = 0 := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same, htv1, Nat.sub_self]
          rw [hrec, hsubv, htq] at hc
          simp only [Nat.cast_zero, zero_add, mul_one, Finsupp.zero_apply] at hc
          exact hne hc
        · exact absurd rfl hne
      have hpd_eq : pderiv idx (eval₂ C (lowPolyMap a) Gq) = eval₂ C (lowPolyMap a) (pderiv v Gq) := by
        rw [pderiv_eval₂_eq_sum, Finset.sum_eq_single v]
        · unfold lowPolyMap; rw [hidx]; dsimp only; rw [pderiv_X_self, mul_one]
        · intro u _ huv
          have hpd0 : pderiv idx (lowPolyMap a u : MvPolynomial (Fin 26) K) = 0 := by
            unfold lowPolyMap
            cases ho : initIdxOpt (insertBit (vtxBit u) a false) with
            | none => simp
            | some idx' =>
              have hne : idx' ≠ idx := by
                intro heq; subst heq
                exact huv (by rw [← vtx_vtxBit u, ← vtx_vtxBit v, insertBit_false_injective a (initIdxOpt_inj ho hidx)])
              dsimp only; rw [pderiv_X_of_ne hne]
          rw [hpd0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ v) hnot
      have hpd_zero : pderiv idx (eval₂ C (lowPolyMap a) Gq) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun hv' ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv') hdeg0)
      rw [hpd_eq] at hpd_zero
      exact eval₂_lowPolyMap_ne_zero
        (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le v top4V _).trans_eq hGq_top))
        hpd_ne a hpd_zero
  · exact all_zero_corner_case_kge2 hP hc h0 hgtop hd2 hd_min hPhi_ne hs0_mem hs0_min hI_card hFI_ne hk2

end AllZeroAnalysis

end IntegrableSystems.BHCC.ZeroGradAllDeg