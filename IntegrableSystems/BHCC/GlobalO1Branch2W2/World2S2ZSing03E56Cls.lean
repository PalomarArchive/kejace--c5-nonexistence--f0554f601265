/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResCore

/-!
# Sing cell `{0,3}`: the structure step for a closure of codimension `d` (`World2S2ZSing03E56Cls`)

`cls_of_dualSpan` (`World2S2ZSing03RTotBase`) classifies the ratio of two leading forms when the
closure `E` of the faces `{0, 4}` is a hyperplane `λ⊥`. Here `E ⊇ ker μ` for `d` covectors
`μ 0, …, μ (d-1)` (normalized at pivot slots `kk`, `μ j (kk i) = δ_ij`) with the pencil
`μ ∘ J₄ = M (μ ∘ J₀)`:

* `s03_codimN_of_dualSpan`: a dual certificate `U = ∑ⱼ U (kk j) • μ j` for every invariant set
  gives `ker μ ⊆ E`;
* `cls_of_dualSpanN`: for the coprime parts `H'`, `L'` of two leading forms, `P(w) = f(μ w)` with
  `f(y) = P(∑ⱼ yⱼ e_{kk j})`; the cross identity of the faces `0`, `4` and unique factorization give
  a common `κ` with `f ∘ M = κ f` for both (`aeval φ H' = C κ * H'`); `f` is affine along each column
  `(μ j r)ⱼ` (multiaffinity), so with a case lemma `hzero` (no such `f` of degree `≥ 2`) and the
  eigenvector lemmas `heig1`, `heigS` (eigenvalue one gives `lam`, eigenvectors of one eigenvalue
  are proportional) the ratio `H / L` is `c`, `c λ` or `1 / (c λ)`, `λ = linFormV (embedV4 lam)`;
* `sing04_rtot_of_cls`: the relation (R-tot) on the faces `{0, 4}` from such a classification
  (`sing_ratio_of_cls`, `dr_pair_of_sing`, `dr_sum_eq_of_mul_linFormV`).

The private helpers of `World2S2ZSing03RTotBase` are repeated with the suffix `_E56`.
-/

@[expose] public section

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T (upLimB offPath offQA offQB offLim offInd
  coeff_zero_offUpSer off_series_cross topAt)

variable {K : Type*} [Field K]

private theorem v4Low_ne_top_E56 : ∀ r : Fin 15, v4Low r ≠ top4V := by decide

private theorem eval_aeval_E56 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (y : τ → K) (P : MvPolynomial σ K) :
    eval y (aeval f P) = eval (fun i ↦ eval y (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem isHomog_sum_eq_E56 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa [Finsupp.weight_apply] using hP hs

private theorem wt_v4Low_ne4_E56 (r : Fin 15) : Cube.weight (v4Low r) ≠ 4 := by
  revert r; decide

private theorem v4Low_6_eq_E56 : v4Low 6 = w2V 1 := by decide
private theorem v4Low_8_eq_E56 : v4Low 8 = w2V 3 := by decide
private theorem v4Low_11_eq_E56 : v4Low 11 = lagW3 0 := by decide
private theorem v4Low_12_eq_E56 : v4Low 12 = lagW3 1 := by decide
private theorem v4Low_13_eq_E56 : v4Low 13 = lagW3 2 := by decide
private theorem v4Low_14_eq_E56 : v4Low 14 = lagW3 3 := by decide

private theorem weightFin5_eq_E56 (v : Vertex 4) :
    weightFin5 v = ⟨Cube.weight v, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)⟩ := by
  revert v; decide

private theorem eq_bot4V_of_weight_zero_E56 (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_weight_four_E56 (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem insertNth_bool_inj_E56 (m : Fin 5) (b : Bool) :
    Function.Injective (Fin.insertNth (α := fun _ ↦ Bool) m b) := fun x y h ↦ by
  have := congrArg (Fin.removeNth m) h
  simpa [Fin.removeNth_insertNth] using this

private theorem eval_smul_of_isHomogeneous_E56 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) (t : K) (w : σ → K) :
    eval (t • w) P = t ^ d * eval w P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_E56 hP (mem_support_iff.mp hs)
  have hprod : ∏ v ∈ s.support, (t • w) v ^ s v = t ^ d * ∏ v ∈ s.support, w v ^ s v := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ v ∈ s.support, s v = d := hsd
    rw [hsum]
  rw [hprod]; ring

private theorem aeval_aeval_poly_E56 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → Polynomial K) (P : MvPolynomial σ K) :
    aeval g (aeval f P) = aeval (fun i ↦ aeval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, ih]

private theorem eval_poly_aeval_E56 {σ : Type*} (f : σ → Polynomial K) (s : K)
    (P : MvPolynomial σ K) :
    Polynomial.eval s (aeval f P) = eval (fun v ↦ Polynomial.eval s (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]

private theorem coeff_aeval_C_mul_X_E56 (w : Vertex 4 → K) (a : ℕ) (F : MvPolynomial (Vertex 4) K) :
    (aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X) F).coeff a =
      eval w (homogPartBT a F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [aeval_monomial, Finsupp.prod]
    have hprod : ∏ u ∈ s.support, (Polynomial.C (w u) * Polynomial.X) ^ s u =
        Polynomial.C (∏ u ∈ s.support, w u ^ s u) * Polynomial.X ^ (∑ u ∈ s.support, s u) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [Polynomial.algebraMap_eq, hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    have hhom : homogPartBT a (monomial s c) =
        if s.sum (fun _ e ↦ e) = a then monomial s c else 0 := by
      ext s'; rw [coeff_homogPartBT, coeff_monomial]
      by_cases hss : s = s'
      · subst hss; split_ifs <;> simp_all
      · split_ifs <;> simp [hss]
    rw [hhom, show (∑ u ∈ s.support, s u) = s.sum (fun _ e ↦ e) from rfl]
    by_cases h : s.sum (fun _ e ↦ e) = a
    · rw [if_pos h.symm, if_pos h, eval_monomial, Finsupp.prod]
    · rw [if_neg (Ne.symm h), if_neg h, map_zero]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq]
    have hadd : homogPartBT a (p + q) = homogPartBT a p + homogPartBT a q := by
      ext s; simp only [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; split_ifs <;> simp
    rw [hadd, map_add]

private theorem eval_zero_eq_coeff_zero_E56 {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ K) : eval (0 : σ → K) P = P.coeff 0 := by
  rw [MvPolynomial.eval_eq]
  by_cases h0 : (0 : σ →₀ ℕ) ∈ P.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs0
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hp : (∏ i ∈ s.support, (0 : σ → K) i ^ s i) = 0 :=
        Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv))
      rw [hp, mul_zero]
    · intro hnot; exact absurd h0 hnot
  · rw [notMem_support_iff.mp h0]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs0 : s ≠ 0 := fun h ↦ h0 (h ▸ hs)
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs0
    have hp : (∏ i ∈ s.support, (0 : σ → K) i ^ s i) = 0 :=
      Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv))
    rw [hp, mul_zero]

private theorem shiftPolyBT_eq_aeval_E56 {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) :
    shiftPolyBT base P = aeval (fun v ↦ X v + C (base v)) P := by
  unfold shiftPolyBT
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]

private theorem degreeOf_shiftPolyBT_le_E56 {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) (v : σ) :
    (shiftPolyBT base P).degreeOf v ≤ P.degreeOf v := by
  rw [shiftPolyBT_eq_aeval_E56]
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm (u : σ) : ((X u + C (base u) : MvPolynomial σ K) ^ s u).degreeOf v ≤
      if u = v then s u else 0 := by
    refine (degreeOf_pow_le v _ _).trans ?_
    have hlin : (X u + C (base u) : MvPolynomial σ K).degreeOf v ≤ if u = v then 1 else 0 := by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
      rw [degreeOf_X]; by_cases huv : u = v
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    by_cases huv : u = v
    · subst huv; simp only [ite_true] at hlin ⊢; nlinarith
    · simp only [huv, ite_false] at hlin ⊢
      have h0 : (X u + C (base u) : MvPolynomial σ K).degreeOf v = 0 := Nat.eq_zero_of_le_zero hlin
      rw [h0, mul_zero]
  refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans ?_
  by_cases hm : v ∈ s.support
  · rw [Finset.sum_ite_eq' s.support v, ite_eq_left hm]; exact monomial_le_degreeOf v hs
  · rw [Finset.sum_ite_eq' s.support v, ite_eq_right hm]; exact Nat.zero_le _

private theorem homogPart_zero_shift_eq_zero_E56 {σ : Type*} [DecidableEq σ]
    (F : MvPolynomial σ K) (U : σ → K) (hU : eval U F = 0) :
    homogPartBT 0 (shiftPolyBT U F) = 0 := by
  ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hs : s.sum (fun _ e ↦ e) = 0
  · have hs0 : s = 0 := Finsupp.ext fun v ↦ by
      rw [Finsupp.zero_apply]; by_contra hne
      have hle := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      have hpos : 0 < s v := Nat.pos_of_ne_zero hne
      have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
    subst hs0; simp only [Finsupp.sum_zero_index, ↓reduceIte]
    rw [← eval_zero_eq_coeff_zero_E56, shiftPolyBT_eq_aeval_E56, eval_aeval_E56]
    have hfun : (fun v ↦ eval (0 : σ → K) (X v + C (U v))) = U := funext fun v ↦ by simp
    rw [hfun, hU]
  · rw [ite_eq_right hs]

private theorem exists_coeff_ne_zero_totalDegree_E56 {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ s : σ →₀ ℕ, P.coeff s ≠ 0 ∧ s.sum (fun _ e ↦ e) = P.totalDegree := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP)
    (fun s ↦ s.sum (fun _ e ↦ e))
  exact ⟨s, mem_support_iff.mp hs, hmax.symm⟩

private theorem homogPartBT_top_mul_E56 {σ : Type*} [DecidableEq σ]
    (P W : MvPolynomial σ K) :
    homogPartBT (P.totalDegree + W.totalDegree) (P * W) =
      homogPartBT P.totalDegree P * homogPartBT W.totalDegree W := by
  ext s; rw [coeff_homogPartBT, MvPolynomial.coeff_mul]
  split_ifs with hsm
  · rw [MvPolynomial.coeff_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hsum : x.1.sum (fun _ n ↦ n) + x.2.sum (fun _ n ↦ n) = P.totalDegree + W.totalDegree := by
      rw [← hsm, ← hx1]; simp [Finsupp.sum_add_index']
    rw [coeff_homogPartBT, coeff_homogPartBT]
    by_cases h1' : x.1.sum (fun _ n ↦ n) = P.totalDegree
    · have h2' : x.2.sum (fun _ n ↦ n) = W.totalDegree := by omega
      rw [if_pos h1', if_pos h2']
    · rw [if_neg h1', zero_mul]
      by_cases hc1 : P.coeff x.1 = 0
      · rw [hc1, zero_mul]
      · have := le_totalDegree (mem_support_iff.mpr hc1)
        have hc2 : W.coeff x.2 = 0 := by by_contra hne; have := le_totalDegree (mem_support_iff.mpr hne); omega
        rw [hc2, mul_zero]
  · symm; rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [coeff_homogPartBT, coeff_homogPartBT]
    by_cases h1' : x.1.sum (fun _ n ↦ n) = P.totalDegree
    · by_cases h2' : x.2.sum (fun _ n ↦ n) = W.totalDegree
      · exfalso; apply hsm; rw [← hx1]; simp [Finsupp.sum_add_index', h1', h2']
      · rw [if_neg h2', mul_zero]
    · rw [if_neg h1', zero_mul]

private theorem isHomogeneous_of_mul_isHomogeneous_E56 {σ : Type*} [DecidableEq σ]
    {P Q : MvPolynomial σ K} {d : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : (P * Q).IsHomogeneous d) :
    ∃ dP dQ : ℕ, dP + dQ = d ∧ P.IsHomogeneous dP ∧ Q.IsHomogeneous dQ := by
  have hP_top_ne : homogPartBT P.totalDegree P ≠ 0 := by
    obtain ⟨s, hs, htd⟩ := exists_coeff_ne_zero_totalDegree_E56 hP
    intro h0; exact hs (by
      have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s) h0
      rwa [coeff_homogPartBT, if_pos htd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have hQ_top_ne : homogPartBT Q.totalDegree Q ≠ 0 := by
    obtain ⟨s, hs, htd⟩ := exists_coeff_ne_zero_totalDegree_E56 hQ
    intro h0; exact hs (by
      have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s) h0
      rwa [coeff_homogPartBT, if_pos htd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have htop_ne : homogPartBT (P.totalDegree + Q.totalDegree) (P * Q) ≠ 0 := by
    rw [homogPartBT_top_mul_E56]; exact mul_ne_zero hP_top_ne hQ_top_ne
  have hsum_top : P.totalDegree + Q.totalDegree = d := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr htop_ne
    have hsc := mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm.symm.trans (isHomog_sum_eq_E56 hPQ hsc)
    · exact absurd rfl hsc
  have hex_min (F : MvPolynomial σ K) (hF : F ≠ 0) : ∃ m : ℕ, homogPartBT m F ≠ 0 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hF
    refine ⟨s.sum (fun _ e ↦ e), fun h0 ↦ mem_support_iff.mp hs ?_⟩
    have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff s) h0
    rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  classical
  set mP := Nat.find (hex_min P hP)
  set mQ := Nat.find (hex_min Q hQ)
  have hmP_ne : homogPartBT mP P ≠ 0 := Nat.find_spec (hex_min P hP)
  have hmQ_ne : homogPartBT mQ Q ≠ 0 := Nat.find_spec (hex_min Q hQ)
  have hmP_lt : ∀ k < mP, homogPartBT k P = 0 := fun k hk ↦ by by_contra h0; exact Nat.find_min (hex_min P hP) hk h0
  have hmQ_lt : ∀ k < mQ, homogPartBT k Q = 0 := fun k hk ↦ by by_contra h0; exact Nat.find_min (hex_min Q hQ) hk h0
  have hbot_mul : homogPartBT (mP + mQ) (P * Q) = homogPartBT mP P * homogPartBT mQ Q := by
    ext s; rw [coeff_homogPartBT, MvPolynomial.coeff_mul]
    split_ifs with hsm
    · rw [MvPolynomial.coeff_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hsum : x.1.sum (fun _ n ↦ n) + x.2.sum (fun _ n ↦ n) = mP + mQ := by
        rw [← hsm, ← hx1]; simp [Finsupp.sum_add_index']
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases h1' : x.1.sum (fun _ n ↦ n) = mP
      · have h2' : x.2.sum (fun _ n ↦ n) = mQ := by omega
        rw [if_pos h1', if_pos h2']
      · rw [if_neg h1', zero_mul]
        by_cases hlt : x.1.sum (fun _ n ↦ n) < mP
        · have hc0 : P.coeff x.1 = 0 := by
            have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff x.1) (hmP_lt _ hlt)
            rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
          rw [hc0, zero_mul]
        · have hlt2 : x.2.sum (fun _ n ↦ n) < mQ := by omega
          have hc0 : Q.coeff x.2 = 0 := by
            have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff x.2) (hmQ_lt _ hlt2)
            rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
          rw [hc0, mul_zero]
    · symm; rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases h1' : x.1.sum (fun _ n ↦ n) = mP
      · by_cases h2' : x.2.sum (fun _ n ↦ n) = mQ
        · exfalso; apply hsm; rw [← hx1]; simp [Finsupp.sum_add_index', h1', h2']
        · rw [if_neg h2', mul_zero]
      · rw [if_neg h1', zero_mul]
  have hsum_bot : mP + mQ = d := by
    have hbot_ne : homogPartBT (mP + mQ) (P * Q) ≠ 0 := by rw [hbot_mul]; exact mul_ne_zero hmP_ne hmQ_ne
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hbot_ne
    have hsc := mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm.symm.trans (isHomog_sum_eq_E56 hPQ hsc)
    · exact absurd rfl hsc
  have hmP_le : mP ≤ P.totalDegree := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hmP_ne
    have hsc := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm ▸ le_totalDegree (mem_support_iff.mpr hsc)
    · exact absurd rfl hsc
  have hmQ_le : mQ ≤ Q.totalDegree := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hmQ_ne
    have hsc := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm ▸ le_totalDegree (mem_support_iff.mpr hsc)
    · exact absurd rfl hsc
  have hP_eq : mP = P.totalDegree := by omega
  have hQ_eq : mQ = Q.totalDegree := by omega
  refine ⟨P.totalDegree, Q.totalDegree, hsum_top, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hle := le_totalDegree (mem_support_iff.mpr hs)
    have hge : mP ≤ s.sum (fun _ e ↦ e) := by
      by_contra hlt; push Not at hlt
      have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff s) (hmP_lt _ hlt)
      rw [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact hs this
    simpa [Finsupp.weight_apply] using (show s.sum (fun _ e ↦ e) = P.totalDegree by omega)
  · have hle := le_totalDegree (mem_support_iff.mpr hs)
    have hge : mQ ≤ s.sum (fun _ e ↦ e) := by
      by_contra hlt; push Not at hlt
      have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff s) (hmQ_lt _ hlt)
      rw [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact hs this
    simpa [Finsupp.weight_apply] using (show s.sum (fun _ e ↦ e) = Q.totalDegree by omega)

private theorem isUnit_iff_eq_C_E56 {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (hu : IsUnit P) :
    ∃ α : K, α ≠ 0 ∧ P = C α := by
  obtain ⟨W, hW⟩ := hu.exists_right_inv
  have hPne : P ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hW; exact zero_ne_one hW
  have hWne : W ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hW; exact zero_ne_one hW
  obtain ⟨s₁, hs₁, htd₁⟩ := exists_coeff_ne_zero_totalDegree_E56 hPne
  obtain ⟨s₂, hs₂, htd₂⟩ := exists_coeff_ne_zero_totalDegree_E56 hWne
  have htop := homogPartBT_top_mul_E56 P W
  have hne1 : homogPartBT P.totalDegree P ≠ 0 := fun h0 ↦ hs₁ (by
    have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s₁) h0
    rwa [coeff_homogPartBT, if_pos htd₁, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have hne2 : homogPartBT W.totalDegree W ≠ 0 := fun h0 ↦ hs₂ (by
    have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s₂) h0
    rwa [coeff_homogPartBT, if_pos htd₂, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have htd0 : P.totalDegree = 0 := by
    by_contra hpos
    have h0 : homogPartBT (P.totalDegree + W.totalDegree) (1 : MvPolynomial σ K) = 0 := by
      ext s; rw [coeff_homogPartBT, coeff_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs h0'
      · subst h0'; simp at hs; omega
      · rfl
      · rfl
    rw [hW] at htop; exact mul_ne_zero hne1 hne2 (htop.symm.trans h0)
  have hPC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htd0
  exact ⟨P.coeff 0, fun h0 ↦ hPne (by rw [hPC, h0, map_zero]), hPC⟩

private theorem isHomogeneous_aeval_tauUpPoly_E56 {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {P : MvPolynomial (Vertex 4) K} {d : ℕ}
    (i : Fin 5) (hP : P.IsHomogeneous d) :
    (aeval (tauUpPoly Q b i) P).IsHomogeneous d := by
  have h1 : (aeval (tauUpPoly Q b i) P).IsHomogeneous (1 * d) :=
    MvPolynomial.IsHomogeneous.aeval (n := 1) hP (tauUpPoly Q b i) fun v ↦ by
      unfold tauUpPoly
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦ ?_
      simpa using (MvPolynomial.isHomogeneous_C (Vertex 5) _).mul (MvPolynomial.isHomogeneous_X K u)
  simpa only [one_mul] using h1

set_option maxHeartbeats 600000 in
private theorem shift_prod_top_coeff_E56 (e : Vertex 4 → K) (t : Vertex 4 →₀ ℕ) :
    (∏ v ∈ t.support, (X v + C (e v) : MvPolynomial (Vertex 4) K) ^ t v).coeff t = 1 ∧
    ∀ u, t.sum (fun _ n ↦ n) ≤ u.sum (fun _ n ↦ n) → u ≠ t →
      (∏ v ∈ t.support, (X v + C (e v) : MvPolynomial (Vertex 4) K) ^ t v).coeff u = 0 := by
  classical
  induction t using Finsupp.induction with
  | zero =>
    refine ⟨by simp, fun u _ hne ↦ ?_⟩
    simp only [Finsupp.support_zero, Finset.prod_empty, coeff_one]
    exact if_neg hne.symm
  | single_add v n t' hv hn ih =>
    have htv0 : t' v = 0 := Finsupp.notMem_support_iff.mp hv
    have hsupp : (Finsupp.single v n + t').support = insert v t'.support := by
      ext w; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      by_cases hw : w = v
      · subst hw; simp [Finsupp.single_eq_same, htv0, hn]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hw), hw]
    have hprod_split :
        ∏ w ∈ (Finsupp.single v n + t').support,
          (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ (Finsupp.single v n + t') w =
        (X v + C (e v)) ^ n * ∏ w ∈ t'.support, (X w + C (e w)) ^ t' w := by
      rw [hsupp, Finset.prod_insert hv]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, htv0, add_zero]
      congr 1; refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      rw [Finsupp.single_eq_of_ne hwv, zero_add]
    have hpow_td : ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).totalDegree ≤ n := by
      refine (totalDegree_pow _ _).trans ?_
      have h1' : (X v + C (e v) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
      nlinarith
    have hpow_top (u : Vertex 4 →₀ ℕ) (hu : n ≤ u.sum (fun _ k ↦ k)) :
        ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).coeff u =
          if u = Finsupp.single v n then 1 else 0 := by
      rw [add_pow, coeff_sum]
      have hterm (k : ℕ) :
          ((X v : MvPolynomial (Vertex 4) K) ^ k * C (e v) ^ (n - k) * (n.choose k : MvPolynomial (Vertex 4) K)).coeff u =
            (e v ^ (n - k) * (n.choose k : K)) * ((X v : MvPolynomial (Vertex 4) K) ^ k).coeff u := by
        rw [← map_pow, show (n.choose k : MvPolynomial (Vertex 4) K) = C (n.choose k : K) by simp,
          mul_assoc, ← map_mul, mul_comm, coeff_C_mul]
      simp_rw [hterm]
      by_cases hu_s : u = Finsupp.single v n
      · subst hu_s; rw [if_pos rfl, Finset.sum_eq_single n]
        · simp [coeff_X_pow]
        · intro k hk hkn
          have hlt : k < n := by have := Finset.mem_range.mp hk; omega
          have h0 : ((X v : MvPolynomial (Vertex 4) K) ^ k).coeff (Finsupp.single v n) = 0 := by
            rw [coeff_X_pow]; refine if_neg fun heq ↦ ?_
            have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) heq; simp at this; omega
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
      · rw [if_neg hu_s]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hle : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have h0 : ((X v : MvPolynomial (Vertex 4) K) ^ k).coeff u = 0 := by
          rw [coeff_X_pow]; refine if_neg fun heq ↦ ?_
          have hsum : u.sum (fun _ m ↦ m) = k := by rw [← heq]; simp
          have hkn : k = n := by omega
          exact hu_s (hkn ▸ heq.symm)
        rw [h0, mul_zero]
    have hrem_td : (∏ w ∈ t'.support, (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ t' w).totalDegree ≤
        t'.sum (fun _ k ↦ k) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine Finset.sum_le_sum fun w _ ↦ (totalDegree_pow _ _).trans ?_
      have h1' : (X w + C (e w) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
      nlinarith
    rw [hprod_split]
    have hsum_add : (Finsupp.single v n + t').sum (fun _ k ↦ k) = n + t'.sum (fun _ k ↦ k) := by
      simp [Finsupp.sum_add_index']
    constructor
    · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (Finsupp.single v n, t')]
      · rw [hpow_top _ (by simp), if_pos rfl, ih.1, mul_one]
      · intro x hx hne
        have hx1 : x.1 + x.2 = Finsupp.single v n + t' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hxs : x.1.sum (fun _ k ↦ k) + x.2.sum (fun _ k ↦ k) = n + t'.sum (fun _ k ↦ k) := by
          rw [← hsum_add, ← hx1]; simp [Finsupp.sum_add_index']
        by_cases h1' : n < x.1.sum (fun _ k ↦ k)
        · have : ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).coeff x.1 = 0 := by
            by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hpow_td; omega
          rw [this, zero_mul]
        · by_cases h2' : t'.sum (fun _ k ↦ k) < x.2.sum (fun _ k ↦ k)
          · have : (∏ w ∈ t'.support, (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ t' w).coeff x.2 = 0 := by
              by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hrem_td; omega
            rw [this, mul_zero]
          · have h1eq : x.1.sum (fun _ k ↦ k) = n := by omega
            have h2eq : x.2.sum (fun _ k ↦ k) = t'.sum (fun _ k ↦ k) := by omega
            by_cases hx1s : x.1 = Finsupp.single v n
            · have hx2s : x.2 = t' := by
                have := hx1; rw [hx1s] at this; exact add_left_cancel this
              exact absurd (Prod.ext hx1s hx2s) hne
            · rw [hpow_top x.1 (le_of_eq h1eq.symm), if_neg hx1s, zero_mul]
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : Finsupp.single v n + t' = Finsupp.single v n + t')) h
    · intro u hu hne
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x.1 + x.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hxs : n + t'.sum (fun _ k ↦ k) ≤ x.1.sum (fun _ k ↦ k) + x.2.sum (fun _ k ↦ k) := by
        rw [← hsum_add]; convert hu using 1; rw [← hx1]; simp [Finsupp.sum_add_index']
      by_cases h1' : n < x.1.sum (fun _ k ↦ k)
      · have : ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).coeff x.1 = 0 := by
          by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hpow_td; omega
        rw [this, zero_mul]
      · by_cases h2' : t'.sum (fun _ k ↦ k) < x.2.sum (fun _ k ↦ k)
        · have : (∏ w ∈ t'.support, (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ t' w).coeff x.2 = 0 := by
            by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hrem_td; omega
          rw [this, mul_zero]
        · have h1eq : x.1.sum (fun _ k ↦ k) = n := by omega
          have h2eq : x.2.sum (fun _ k ↦ k) = t'.sum (fun _ k ↦ k) := by omega
          by_cases hx1s : x.1 = Finsupp.single v n
          · have hx2s : x.2 ≠ t' := fun h2 ↦ hne (by rw [← hx1, hx1s, h2])
            rw [ih.2 x.2 (le_of_eq h2eq.symm) hx2s, mul_zero]
          · rw [hpow_top x.1 (le_of_eq h1eq.symm), if_neg hx1s, zero_mul]

set_option maxHeartbeats 600000 in
private theorem transInv_of_ratio_inv_E56 [Infinite K]
    {H' L' : MvPolynomial (Vertex 4) K} {dH' : ℕ}
    (hH'_ne : H' ≠ 0) (hH'hom : H'.IsHomogeneous dH') (hrel : IsRelPrime H' L')
    {e : Vertex 4 → K}
    (hrat : ∀ w : Vertex 4 → K, eval (w + e) H' * eval w L' = eval w H' * eval (w + e) L') :
    ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' := by
  have hsh : shiftPolyBT e H' * L' = H' * shiftPolyBT e L' := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [map_mul, shiftPolyBT_eq_aeval_E56, eval_aeval_E56, eval_add, eval_X, eval_C]
    have hfun : (fun v ↦ w v + e v) = w + e := rfl
    rw [hfun]; exact hrat w
  have hdvd : H' ∣ shiftPolyBT e H' := hrel.dvd_of_dvd_mul_right ⟨shiftPolyBT e L', hsh⟩
  obtain ⟨M, hM⟩ := hdvd
  have hM_deg0 : M.totalDegree = 0 := by
    have hle_sh : (shiftPolyBT e H').totalDegree ≤ dH' := by
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun s hs ↦ ?_
      have hsc : (shiftPolyBT e H').coeff s ≠ 0 := mem_support_iff.mp hs
      rw [shiftPolyBT_eq_aeval_E56, H'.as_sum, map_sum, coeff_sum] at hsc
      have hex : ∃ t ∈ H'.support, (aeval (fun v ↦ X v + C (e v)) (monomial t (H'.coeff t))).coeff s ≠ 0 := by
        by_contra hall; push Not at hall; exact hsc (Finset.sum_eq_zero hall)
      obtain ⟨t, ht, hts⟩ := hex
      have htd : (aeval (fun v ↦ X v + C (e v)) (monomial t (H'.coeff t))).totalDegree ≤ t.sum (fun _ n ↦ n) := by
        rw [aeval_monomial, Finsupp.prod]
        refine (totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
        refine (totalDegree_finsetProd _ _).trans ?_
        have hle_sum : ∑ v ∈ t.support, ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ t v).totalDegree ≤
            ∑ v ∈ t.support, t v := by
          refine Finset.sum_le_sum fun v _ ↦ (totalDegree_pow _ _).trans ?_
          have h1 : (X v + C (e v) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
            (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
          nlinarith
        exact hle_sum
      have ht_eq : t.sum (fun _ n ↦ n) = dH' := isHomog_sum_eq_E56 hH'hom (mem_support_iff.mp ht)
      exact (le_totalDegree (mem_support_iff.mpr hts)).trans (htd.trans_eq ht_eq)
    have hH'_td : H'.totalDegree = dH' := hH'hom.totalDegree hH'_ne
    have hM_ne : M ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hM; exact shiftPolyBT_ne_zero e hH'_ne hM
    have hmul_td : (H' * M).totalDegree = H'.totalDegree + M.totalDegree := by
      have h1 : (H' * M).totalDegree ≤ H'.totalDegree + M.totalDegree := totalDegree_mul _ _
      obtain ⟨t₁, ht₁, htd₁⟩ := exists_coeff_ne_zero_totalDegree_E56 hH'_ne
      obtain ⟨t₂, ht₂, htd₂⟩ := exists_coeff_ne_zero_totalDegree_E56 hM_ne
      have htopH_ne : homogPartBT H'.totalDegree H' ≠ 0 := fun h0 ↦ ht₁ (by
        have := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff t₁) h0
        rw [coeff_homogPartBT, if_pos htd₁, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this; exact this)
      have htopM_ne : homogPartBT M.totalDegree M ≠ 0 := fun h0 ↦ ht₂ (by
        have := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff t₂) h0
        rw [coeff_homogPartBT, if_pos htd₂, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this; exact this)
      have hne_top : homogPartBT (H'.totalDegree + M.totalDegree) (H' * M) ≠ 0 := by
        rw [homogPartBT_top_mul_E56]; exact mul_ne_zero htopH_ne htopM_ne
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne_top
      have hsc := mem_support_iff.mp hs
      rw [coeff_homogPartBT] at hsc
      split_ifs at hsc with hsm
      · have h2 := le_totalDegree (mem_support_iff.mpr hsc); omega
      · exact absurd rfl hsc
    rw [← hM] at hmul_td; omega
  have hM_C : M = C (M.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hM_deg0
  -- Compare top-degree homogeneous parts: `homogPartBT dH' (shiftPolyBT e H') = H'`!
  have htop_sh : homogPartBT dH' (shiftPolyBT e H') = H' := by
    have hlin (F : MvPolynomial (Vertex 4) K) {d : ℕ} (hFd : F.IsHomogeneous d) :
        homogPartBT d (shiftPolyBT e F) = F := by
      have hgen := shift_prod_top_coeff_E56 e
      ext s; rw [coeff_homogPartBT]
      by_cases hsd : s.sum (fun _ n ↦ n) = d
      · rw [if_pos hsd, shiftPolyBT_eq_aeval_E56]
        conv_lhs => rw [F.as_sum]
        rw [map_sum, coeff_sum]
        rw [Finset.sum_eq_single s]
        · rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq, coeff_C_mul, (hgen s).1, mul_one]
        · intro t ht hts
          rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq, coeff_C_mul]
          have htd : t.sum (fun _ n ↦ n) = d := isHomog_sum_eq_E56 hFd (mem_support_iff.mp ht)
          rw [(hgen t).2 s (by omega) (Ne.symm hts), mul_zero]
        · intro hnot
          have h0 : F.coeff s = 0 := notMem_support_iff.mp hnot
          rw [h0, map_zero, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [if_neg hsd]; symm; by_contra hne; exact hsd (isHomog_sum_eq_E56 hFd hne)
    exact hlin H' hH'hom
  have hM1 : M.coeff 0 = 1 := by
    have h1 := congrArg (homogPartBT dH') hM
    rw [htop_sh, hM_C, mul_comm] at h1
    have hhom_C : homogPartBT dH' (C (M.coeff 0) * H') = C (M.coeff 0) * H' := by
      ext s; rw [coeff_homogPartBT, coeff_C_mul]
      by_cases hsd : s.sum (fun _ n ↦ n) = dH'
      · rw [if_pos hsd]
      · rw [if_neg hsd]; symm
        have h0 : H'.coeff s = 0 := by by_contra hne; exact hsd (isHomog_sum_eq_E56 hH'hom hne)
        rw [h0, mul_zero]
    rw [hhom_C] at h1
    have h2 : C (M.coeff 0 - 1) * H' = 0 := by rw [map_sub, map_one]; linear_combination -h1
    exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hH'_ne))
  have hshH : shiftPolyBT e H' = H' := by rw [hM, hM_C, hM1, map_one, mul_one]
  have hshL : shiftPolyBT e L' = L' := by
    rw [hshH] at hsh; exact mul_left_cancel₀ hH'_ne hsh.symm
  intro w
  have hevH := congrArg (MvPolynomial.eval w) hshH
  have hevL := congrArg (MvPolynomial.eval w) hshL
  simp only [shiftPolyBT_eq_aeval_E56, eval_aeval_E56, eval_add, eval_X, eval_C] at hevH hevL
  exact ⟨hevH, hevL⟩

private theorem exists_coprime_homog_factorization_E56
    {H L : MvPolynomial (Vertex 4) K} {dH dL : ℕ}
    (hH : H.IsHomogeneous dH) (hL : L.IsHomogeneous dL) (hH_ne : H ≠ 0) (hL_ne : L ≠ 0) :
    ∃ (G H' L' : MvPolynomial (Vertex 4) K),
      G ≠ 0 ∧ H' ≠ 0 ∧ L' ≠ 0 ∧
      H = G * H' ∧ L = G * L' ∧ IsRelPrime H' L' ∧
      ∃ dG dH' dL' : ℕ,
        G.IsHomogeneous dG ∧ H'.IsHomogeneous dH' ∧ L'.IsHomogeneous dL' ∧
        dG + dH' = dH ∧ dG + dL' = dL := by
  classical
  letI : GCDMonoid (MvPolynomial (Vertex 4) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Vertex 4) K)
  set G := gcd H L
  obtain ⟨H', hH'⟩ := gcd_dvd_left H L
  obtain ⟨L', hL'⟩ := gcd_dvd_right H L
  have hG_ne : G ≠ 0 := fun h0 ↦ hH_ne (by dsimp only [G] at h0; rw [hH', h0, zero_mul])
  have hH'_ne : H' ≠ 0 := fun h0 ↦ hH_ne (by rw [hH', h0, mul_zero])
  have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL', h0, mul_zero])
  have hrel : IsRelPrime H' L' := by
    intro D hDH hDL
    have hGD : G * D ∣ G := dvd_gcd (by rw [hH']; exact mul_dvd_mul_left G hDH)
      (by rw [hL']; exact mul_dvd_mul_left G hDL)
    obtain ⟨U, hU⟩ := hGD
    exact isUnit_iff_exists_inv.mpr ⟨U, mul_left_cancel₀ hG_ne (by linear_combination hU.symm)⟩
  obtain ⟨dG, dH', hsumH, hG_hom, hH'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous_E56 hG_ne hH'_ne (hH' ▸ hH)
  obtain ⟨dG2, dL', hsumL, hG_hom2, hL'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous_E56 hG_ne hL'_ne (hL' ▸ hL)
  have hdG : dG = dG2 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG_ne
    have h1 : s.sum (fun _ n ↦ n) = dG := isHomog_sum_eq_E56 hG_hom (mem_support_iff.mp hs)
    have h2 : s.sum (fun _ n ↦ n) = dG2 := isHomog_sum_eq_E56 hG_hom2 (mem_support_iff.mp hs)
    omega
  exact ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH', hL', hrel, dG, dH', dL',
    hG_hom, hH'_hom, hL'_hom, hsumH, hdG ▸ hsumL⟩


/-! ### Coordinates of the closure -/

/-- The `μ`-coordinates `(∑ r, μ j r * w (v4Low r))ⱼ` of `w`. -/
def muV {d : ℕ} (μ : Fin d → Fin 15 → K) (w : Vertex 4 → K) : Fin d → K :=
  fun j ↦ ∑ r : Fin 15, μ j r * w (v4Low r)

/-- The point `∑ᵢ yᵢ e_{v4Low (kk i)}`. -/
def secPt {d : ℕ} (kk : Fin d → Fin 15) (y : Fin d → K) : Vertex 4 → K :=
  fun v ↦ ∑ i : Fin d, y i * (if v = v4Low (kk i) then 1 else 0)

/-- `y ↦ M y`. -/
def mulM {d : ℕ} (M : Fin d → Fin d → K) (y : Fin d → K) : Fin d → K :=
  fun i ↦ ∑ j : Fin d, M i j * y j

theorem secPt_v4Low {d : ℕ} (kk : Fin d → Fin 15) (y : Fin d → K) (r : Fin 15) :
    secPt kk y (v4Low r) = ∑ i : Fin d, y i * (if r = kk i then 1 else 0) := by
  simp only [secPt, v4Low_injective.eq_iff]

theorem secPt_top {d : ℕ} (kk : Fin d → Fin 15) (y : Fin d → K) : secPt kk y top4V = 0 := by
  simp only [secPt]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [if_neg (Ne.symm (v4Low_ne_top_E56 (kk i))), mul_zero]

theorem secPt_add {d : ℕ} (kk : Fin d → Fin 15) (y z : Fin d → K) :
    secPt kk (y + z) = secPt kk y + secPt kk z := by
  funext v; simp only [secPt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem secPt_smul {d : ℕ} (kk : Fin d → Fin 15) (t : K) (y : Fin d → K) :
    secPt kk (t • y) = t • secPt kk y := by
  funext v; simp only [secPt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem secPt_zero {d : ℕ} (kk : Fin d → Fin 15) : secPt kk (0 : Fin d → K) = 0 := by
  funext v; simp [secPt]

theorem secPt_eq_sum {d : ℕ} (kk : Fin d → Fin 15) (y : Fin d → K) :
    secPt kk y = ∑ i : Fin d, y i • secPt kk (Pi.single i 1) := by
  classical
  funext v
  simp only [secPt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]

theorem muV_secPt {d : ℕ} {μ : Fin d → Fin 15 → K} {kk : Fin d → Fin 15}
    (hpiv : ∀ i j, μ j (kk i) = if i = j then 1 else 0) (y : Fin d → K) :
    muV μ (secPt kk y) = y := by
  classical
  funext j
  simp only [muV, secPt_v4Low, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi (i : Fin d) : ∑ r : Fin 15, μ j r * (y i * if r = kk i then 1 else 0) =
      y i * (if i = j then 1 else 0) := by
    rw [Finset.sum_eq_single (kk i) (fun r _ hr ↦ by rw [if_neg hr, mul_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl, hpiv]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [if_neg hij, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h), if_pos rfl,
    mul_one]

theorem muV_add {d : ℕ} (μ : Fin d → Fin 15 → K) (u w : Vertex 4 → K) :
    muV μ (u + w) = muV μ u + muV μ w := by
  funext j; simp only [muV, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem muV_sub {d : ℕ} (μ : Fin d → Fin 15 → K) (u w : Vertex 4 → K) :
    muV μ (u - w) = muV μ u - muV μ w := by
  funext j; simp only [muV, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem muV_smul {d : ℕ} (μ : Fin d → Fin 15 → K) (t : K) (w : Vertex 4 → K) :
    muV μ (t • w) = t • muV μ w := by
  funext j; simp only [muV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem muV_single {d : ℕ} (μ : Fin d → Fin 15 → K) (r : Fin 15) :
    muV μ (Pi.single (v4Low r) 1) = fun j ↦ μ j r := by
  classical
  funext j
  simp only [muV]
  rw [Finset.sum_eq_single r (fun s _ hs ↦ by
    rw [Pi.single_eq_of_ne (v4Low_injective.ne hs), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ r) h), Pi.single_eq_same, mul_one]

theorem muV_update_top {d : ℕ} (μ : Fin d → Fin 15 → K) (w : Vertex 4 → K) (c : K) :
    muV μ (update w top4V c) = muV μ w := by
  funext j; simp only [muV]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [update_of_ne (v4Low_ne_top_E56 r)]

theorem muV_congr {d : ℕ} (μ : Fin d → Fin 15 → K) {u w : Vertex 4 → K}
    (h : ∀ v, v ≠ top4V → u v = w v) : muV μ u = muV μ w := by
  funext j; simp only [muV]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [h _ (v4Low_ne_top_E56 r)]

/-- The `μ`-coordinates of a first-order face through `hG`. -/
theorem muV_tauUp {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (lam : Fin 15 → K) (η : Vertex 5 → K) (m : Fin 5) :
    ∑ r : Fin 15, lam r * tauUp Q b η m (v4Low r) =
      ∑ col : Fin 26, s03Col lam ν m col * restrictV5 η col := by
  have h (r : Fin 15) : tauUp Q b η m (v4Low r) = (tauMat (fun _ ↦ ν) m *ᵥ restrictV5 η) r :=
    congrFun (hG η m) r
  simp_rw [h]
  rw [← s03Pair_eq_dot]
  rfl

/-- **Closure of codimension `d` from a dual certificate.** -/
theorem s03_codimN_of_dualSpan {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {d : ℕ} {μ : Fin d → Fin 15 → K} {kk : Fin d → Fin 15}
    (h : ∀ W : Set (Fin 15 → K), S03DualInv S ν W → ∀ U ∈ W, ∀ r, U r = ∑ j, U (kk j) * μ j r) :
    ∀ w : Vertex 4 → K, w top4V = 0 → (∀ j, muV μ w j = 0) →
      w ∈ kerImgClosure S Q b := by
  classical
  set E := kerImgClosure S Q b
  let E15 : Submodule K (Fin 15 → K) :=
    { carrier := {w | embedV4 w ∈ E}
      zero_mem' := by change embedV4 0 ∈ E; rw [embedV4_zero]; exact E.zero_mem
      add_mem' := fun {u w} hu hw ↦ by
        change embedV4 (u + w) ∈ E; rw [embedV4_add]; exact E.add_mem hu hw
      smul_mem' := fun α {w} hw ↦ by
        change embedV4 (α • w) ∈ E; rw [embedV4_smul]; exact E.smul_mem α hw }
  have hE15 (w : Fin 15 → K) : w ∈ E15 ↔ embedV4 w ∈ E := Iff.rfl
  let W : Set (Fin 15 → K) := {U | ∀ w ∈ E15, ∑ r : Fin 15, U r * w r = 0}
  have hmemE (y : Fin 15 → K) (hy : ∀ U ∈ W, ∑ r : Fin 15, U r * y r = 0) : y ∈ E15 := by
    by_contra hne
    obtain ⟨U, hU, hUy⟩ := s03_exists_covector hne
    exact hUy (hy U hU)
  have hinv : S03DualInv S ν W := by
    intro i hi j hj x hx U hU
    have hj15 : tauMat (fun _ ↦ ν) j *ᵥ x ∈ E15 :=
      hmemE _ fun U' hU' ↦ by rw [← s03Pair_eq_dot]; exact hx U' hU'
    have hjE : tauUp Q b (embedV5 x) j ∈ E := by
      rw [s03_tauUp_embedV5 hG]; exact (hE15 _).mp hj15
    have hiE : tauUp Q b (embedV5 x) i ∈ E := by
      obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hjE
      refine mem_kerImgClosure_iff.mpr ⟨n + 1, ?_⟩
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨embedV5 x, hn, rfl⟩))))
    rw [s03_tauUp_embedV5 hG] at hiE
    rw [s03Pair_eq_dot]
    exact hU _ ((hE15 _).mpr hiE)
  intro w hw hmu
  have h15 : restrictV4 w ∈ E15 := hmemE _ fun U hU ↦ by
    have hsum : ∑ r : Fin 15, U r * restrictV4 w r = ∑ j, U (kk j) * muV μ w j := by
      simp only [restrictV4, muV, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [h W hinv U hU r, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hmu j, mul_zero]
  have := (hE15 _).mp h15
  rwa [embedV4_restrictV4 hw] at this

/-! ### Polynomial facts -/

/-- A polynomial of degree at most one in `v` is affine along `e_v`. -/
theorem eval_add_smul_single_E56 {P : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (hP : P.degreeOf v ≤ 1) (w : Vertex 4 → K) (t : K) :
    eval (w + t • Pi.single v 1) P = (1 - t) * eval w P + t * eval (w + Pi.single v 1) P := by
  classical
  have key (u : Vertex 4 → K) :
      eval u P = eval (update u v 0) P + u v * eval (update u v 0) (pderiv v P) := by
    conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv hP]
    rw [eval_add, eval_mul, eval_X, eval_killVarBT,
      eval_update_of_degreeOf_eq_zero_RT (degreeOf_pderiv_self_eq_zero_bt hP)]
  have hu (s : K) : update (w + s • Pi.single v 1) v 0 = update w v 0 := by
    funext u
    by_cases hu : u = v
    · subst hu; simp
    · simp [hu]
  have hu1 : update (w + Pi.single v 1) v 0 = update w v 0 := by simpa using hu 1
  rw [key, key w, key (w + Pi.single v 1), hu t, hu1]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

/-- A homogeneous polynomial of degree one is additive. -/
theorem eval_add_of_isHomogeneous_one_E56 {σ : Type*} {P : MvPolynomial σ K}
    (hP : P.IsHomogeneous 1) (u w : σ → K) : eval (u + w) P = eval u P + eval w P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = 1 := isHomog_sum_eq_E56 hP (mem_support_iff.mp hs)
  have hne : s ≠ 0 := by rintro rfl; simp at hsd
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hsum : s.sum (fun _ e ↦ e) = s a + ∑ x ∈ s.support.erase a, s x := by
    rw [Finsupp.sum, ← Finset.add_sum_erase _ _ ha]
  have hpos : 0 < s a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  have hs : s = Finsupp.single a 1 := by
    refine Finsupp.ext fun x ↦ ?_
    by_cases hx : x = a
    · subst hx; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_apply, if_neg (Ne.symm hx)]
      by_contra hsx
      have hmem : x ∈ s.support.erase a :=
        Finset.mem_erase.mpr ⟨hx, Finsupp.mem_support_iff.mpr hsx⟩
      have := Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
  subst hs
  simp only [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.prod_singleton,
    Finsupp.single_eq_same, pow_one, Pi.add_apply]
  ring

theorem eval_sum_of_isHomogeneous_one_E56 {σ ι : Type*} {P : MvPolynomial σ K}
    (hP : P.IsHomogeneous 1) (s : Finset ι) (g : ι → σ → K) :
    eval (∑ i ∈ s, g i) P = ∑ i ∈ s, eval (g i) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := eval_smul_of_isHomogeneous_E56 hP 0 (0 : σ → K)
    rwa [zero_smul, pow_one, zero_mul] at this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add_of_isHomogeneous_one_E56 hP, ih]

/-- `P ∣ aeval φ P` with `φ` linear forces `aeval φ P = C κ * P`. -/
theorem aeval_eq_C_mul_of_dvd_E56 {P : MvPolynomial (Vertex 4) K} {n : ℕ} (hP : P ≠ 0)
    (hPh : P.IsHomogeneous n) {φ : Vertex 4 → MvPolynomial (Vertex 4) K}
    (hφ : ∀ v, (φ v).IsHomogeneous 1) (hdvd : P ∣ aeval φ P) :
    ∃ κ : K, aeval φ P = C κ * P := by
  classical
  obtain ⟨R, hR⟩ := hdvd
  by_cases hR0 : R = 0
  · exact ⟨0, by rw [hR, hR0, mul_zero, C_0, zero_mul]⟩
  have hA : (aeval φ P).IsHomogeneous n := by simpa using hPh.aeval φ hφ
  have hAne : aeval φ P ≠ 0 := by rw [hR]; exact mul_ne_zero hP hR0
  have h1 := hA.totalDegree hAne
  rw [hR, totalDegree_mul_of_isDomain hP hR0, hPh.totalDegree hP] at h1
  have hR' : R = C (R.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  exact ⟨R.coeff 0, by rw [hR, mul_comm]; exact congrArg (· * P) hR'⟩

theorem linFormV_embedV4_smul [Infinite K] (t : K) (lam : Fin 15 → K) :
    linFormV (embedV4 (t • lam)) = C t * linFormV (embedV4 lam) := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_mul, eval_C, eval_linFormV_embedV4, eval_linFormV_embedV4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### The classification -/

set_option maxHeartbeats 2400000 in
/-- **The classification step from a closure of codimension `d`.** If the faces `0`, `4` are onto,
`ker μ ⊆ E` (`hspan`, pivots `hpiv`), `μ ∘ J₄ = M (μ ∘ J₀)` (`hpencil`), no function of degree
`≥ 2` with the multiaffine and semi-invariance properties exists (`hzero`), every eigenvalue-one
eigenvector gives a multiple of `lam` (`heig1`), and the eigenvectors of one eigenvalue are
proportional (`heigS`), then two leading forms with the cross identities have ratio `c`, `c λ` or
`1 / (c λ)`. -/
theorem cls_of_dualSpanN [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h0 : S03Onto ν 0) (h4 : S03Onto ν 4)
    {d : ℕ} (μ : Fin d → Fin 15 → K) (kk : Fin d → Fin 15) (M : Fin d → Fin d → K)
    (hpiv : ∀ i j, μ j (kk i) = if i = j then 1 else 0)
    (hspan : ∀ W : Set (Fin 15 → K), S03DualInv ({0, 4} : Finset (Fin 5)) ν W →
      ∀ U ∈ W, ∀ r, U r = ∑ j, U (kk j) * μ j r)
    (hpencil : ∀ i col, s03Col (μ i) ν 4 col = ∑ j, M i j * s03Col (μ j) ν 0 col)
    (lam : Fin 15 → K)
    (hzero : ∀ (f : (Fin d → K) → K) (κ : K), f 0 = 0 → (∀ r, f (fun j ↦ μ j r) = 0) →
      (∀ r y (t : K), f (y + t • fun j ↦ μ j r) = (1 - t) * f y + t * f (y + fun j ↦ μ j r)) →
      (∀ y, f (mulM M y) = κ * f y) → ∀ y, f y = 0)
    (heig1 : ∀ β : Fin d → K, (∀ j, ∑ i, β i * M i j = β j) →
      ∃ t : K, ∀ r, ∑ j, β j * μ j r = t * lam r)
    (heigS : ∀ (β γ : Fin d → K) (κ : K), (∀ j, ∑ i, β i * M i j = κ * β j) →
      (∀ j, ∑ i, γ i * M i j = κ * γ j) → β ≠ 0 → ∃ t : K, γ = t • β) :
    ∀ (H L : MvPolynomial (Vertex 4) K) (n a : ℕ), H.IsHomogeneous n → L.IsHomogeneous a →
      H ≠ 0 → L ≠ 0 → (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
      H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
      (∀ (i j : Fin 5) (η : Vertex 5 → K),
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) L =
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) L) →
      (∃ c : K, H = C c * L) ∨ (∃ c : K, c ≠ 0 ∧ H = C c * linFormV (embedV4 lam) * L) ∨
        (∃ c : K, c ≠ 0 ∧ C c * L = linFormV (embedV4 lam) * H) := by
  classical
  intro H L n a_ord hH_hom hL_hom hH0 hLa_ne hH_MA hL_MA hH_top hL_top hpairHL
  set b := layB (x 0) (x 1) (x 2) (x 3)
  have hSURJ : ∀ i ∈ ({0, 4} : Finset (Fin 5)), ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 4 := by revert i hi; decide
    rcases hi_cases with rfl | rfl
    · exact s03_surj_of_onto hG h0
    · exact s03_surj_of_onto hG h4
  have hcl := s03_codimN_of_dualSpan hG hspan
  obtain ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hrel, dG, dH', dL',
      hG_hom, hH'_hom, hL'_hom, hsumH, hsumL⟩ :=
    exists_coprime_homog_factorization_E56 hH_hom hL_hom hH0 hLa_ne
  have hG_top : G.degreeOf top4V = 0 := by
    have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
  have hH'_top : H'.degreeOf top4V = 0 := by
    have := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
  have hL'_top : L'.degreeOf top4V = 0 := by
    have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
  have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
    have := hH_MA v; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
  have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
    have := hL_MA v; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
  have hpoly_ne (i : Fin 5) (hi : i ∈ ({0, 4} : Finset (Fin 5))) {P : MvPolynomial (Vertex 4) K}
      (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0) : aeval (tauUpPoly Q b i) P ≠ 0 := by
    intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
    obtain ⟨η, hη⟩ := hSURJ i hi w
    have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_E56] at hev
    have hτ : (fun v ↦ eval η (tauUpPoly Q b i v)) = tauUp Q b η i := funext fun v ↦ eval_tauUpPoly Q b η i v
    rw [hτ] at hev
    have hag : eval (tauUp Q b η i) P = eval w P := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hP_top), pow_zero, pow_zero]
      · rw [hη v hvt]
    rw [hag] at hev; exact hw hev
  have hpair_ev (i : Fin 5) (hi : i ∈ ({0, 4} : Finset (Fin 5))) (j : Fin 5) (hj : j ∈ ({0, 4} : Finset (Fin 5))) (η : Vertex 5 → K) :
      eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
        eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L' := by
    have hcr_full : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
        (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' -
         aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L') = 0 := by
      refine MvPolynomial.funext fun η' ↦ ?_
      simp only [map_mul, map_sub, map_zero, eval_aeval_E56]
      have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
        funext fun v ↦ eval_tauUpPoly Q b η' m' v
      simp only [hτ]
      have h1 := hpairHL i j η'
      rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
    have hpoly_eq := sub_eq_zero.mp ((mul_eq_zero.mp hcr_full).resolve_left
      (mul_ne_zero (hpoly_ne i hi hG_ne hG_top) (hpoly_ne j hj hG_ne hG_top)))
    have hev := congrArg (MvPolynomial.eval η) hpoly_eq
    simp only [map_mul, eval_aeval_E56] at hev
    have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
      funext fun v ↦ eval_tauUpPoly Q b η m' v
    simpa only [hτ] using hev
  have htop_ev (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (w : Vertex 4 → K) :
      eval w P = eval (update w top4V 0) P := by
    have hk : killVarBT top4V P = P := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
      by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hPt; omega
    rw [← eval_killVarBT, hk]
  have htrans {e : Vertex 4 → K} (he : e ∈ kerImgClosure ({0, 4} : Finset (Fin 5)) Q b) :
      ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' :=
    transInv_of_ratio_inv_E56 hH'_ne hH'_hom hrel
      (invariant_of_mem_kerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top)
        hSURJ hpair_ev he)
  -- the projection `P(w) = P(secPt (μ w))`
  have hproj (P : MvPolynomial (Vertex 4) K) (hP_top : P.degreeOf top4V = 0)
      (hP_tr : ∀ {e}, e ∈ kerImgClosure ({0, 4} : Finset (Fin 5)) Q b → ∀ w, eval (w + e) P = eval w P)
      (w : Vertex 4 → K) : eval w P = eval (secPt kk (muV μ w)) P := by
    have he : update w top4V 0 - secPt kk (muV μ w) ∈
        kerImgClosure ({0, 4} : Finset (Fin 5)) Q b :=
      hcl _ (by rw [Pi.sub_apply, update_self, secPt_top, sub_zero]) fun j ↦ by
        rw [muV_sub, muV_update_top, muV_secPt hpiv, sub_self, Pi.zero_apply]
    have := hP_tr he (secPt kk (muV μ w))
    rw [add_sub_cancel] at this
    rw [htop_ev P hP_top w, this]
  have hprojH := hproj H' hH'_top (fun he w ↦ (htrans he w).1)
  have hprojL := hproj L' hL'_top (fun he w ↦ (htrans he w).2)
  -- the faces `0`, `4` in coordinates
  have hface (w : Vertex 4 → K) : ∃ η : Vertex 5 → K,
      (∀ P : MvPolynomial (Vertex 4) K, P.degreeOf top4V = 0 → eval (tauUp Q b η 0) P = eval w P) ∧
      muV μ (tauUp Q b η 4) = mulM M (muV μ w) := by
    obtain ⟨η, hη⟩ := hSURJ 0 (by decide) w
    refine ⟨η, fun P hPt ↦ ?_, ?_⟩
    · rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hPt), pow_zero, pow_zero]
      · rw [hη v hvt]
    · have h0w : muV μ (tauUp Q b η 0) = muV μ w := muV_congr μ hη
      funext j
      rw [← h0w]
      simp only [mulM, muV]
      rw [muV_tauUp hG (μ j) η 4]
      simp_rw [hpencil j, muV_tauUp hG _ η 0, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun col _ ↦ by ring
  have hsemi (w : Vertex 4 → K) :
      eval w H' * eval (secPt kk (mulM M (muV μ w))) L' =
        eval (secPt kk (mulM M (muV μ w))) H' * eval w L' := by
    obtain ⟨η, h0e, h4e⟩ := hface w
    have h := hpair_ev 0 (by decide) 4 (by decide) η
    rw [h0e H' hH'_top, h0e L' hL'_top, hprojH (tauUp Q b η 4), hprojL (tauUp Q b η 4), h4e] at h
    exact h
  -- unique factorization: a common `κ`
  let φ : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦
    ∑ i : Fin d, C (if v = v4Low (kk i) then (1 : K) else 0) *
      ∑ j : Fin d, C (M i j) * ∑ r : Fin 15, C (μ j r) * X (v4Low r)
  have hφev (w : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
      eval w (aeval φ P) = eval (secPt kk (mulM M (muV μ w))) P := by
    have hfun : (fun v ↦ eval w (φ v)) = secPt kk (mulM M (muV μ w)) := by
      funext v
      simp only [φ, secPt, mulM, muV, map_sum, map_mul, eval_C, eval_X]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [eval_aeval_E56, hfun]
  have hφhom (v : Vertex 4) : (φ v).IsHomogeneous 1 := by
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_) _
    refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun r _ ↦ ?_) _
    exact IsHomogeneous.C_mul (isHomogeneous_X _ _) _
  have hid : aeval φ H' * L' = H' * aeval φ L' := MvPolynomial.funext fun w ↦ by
    rw [eval_mul, eval_mul, hφev, hφev]; exact (hsemi w).symm
  obtain ⟨κH, hκH⟩ := aeval_eq_C_mul_of_dvd_E56 hH'_ne hH'_hom hφhom
    (hrel.dvd_of_dvd_mul_right ⟨aeval φ L', hid⟩)
  obtain ⟨κL, hκL⟩ := aeval_eq_C_mul_of_dvd_E56 hL'_ne hL'_hom hφhom
    (hrel.symm.dvd_of_dvd_mul_left ⟨aeval φ H', by rw [← hid, mul_comm]⟩)
  have hκ : κH = κL := by
    rw [hκH, hκL] at hid
    have h2 : C (κH - κL) * (H' * L') = 0 := by rw [map_sub]; linear_combination hid
    have h3 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hH'_ne hL'_ne)
    rw [C_eq_zero, sub_eq_zero] at h3
    exact h3
  set κ := κH
  have hTsemi (P : MvPolynomial (Vertex 4) K) (hP : aeval φ P = C κ * P) (w : Vertex 4 → K) :
      eval (secPt kk (mulM M (muV μ w))) P = κ * eval w P := by
    rw [← hφev, hP, eval_mul, eval_C]
  -- the classification of one form
  have hcls1 (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hP_hom : P.IsHomogeneous dP)
      (hP_MA : ∀ v, P.degreeOf v ≤ 1)
      (hPproj : ∀ w, eval w P = eval (secPt kk (muV μ w)) P) (hPκ : aeval φ P = C κ * P) :
      (dP = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
        (dP = 1 ∧ ∃ β : Fin d → K, (∀ j, ∑ i, β i * M i j = κ * β j) ∧
          P = linFormV (embedV4 (fun r ↦ ∑ j, β j * μ j r))) := by
    set f : (Fin d → K) → K := fun y ↦ eval (secPt kk y) P with hf
    rcases (show dP = 0 ∨ dP = 1 ∨ 2 ≤ dP by omega) with rfl | rfl | hge2
    · have hPC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hP_hom.totalDegree hP_ne)
      exact Or.inl ⟨rfl, P.coeff 0, fun h0 ↦ hP_ne (by rw [hPC, h0, C_0]), hPC⟩
    · set β : Fin d → K := fun j ↦ f (Pi.single j 1)
      have hlin (y : Fin d → K) : f y = ∑ j, y j * β j := by
        simp only [hf, β]
        rw [secPt_eq_sum, eval_sum_of_isHomogeneous_one_E56 hP_hom]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := eval_smul_of_isHomogeneous_E56 hP_hom (y j) (secPt kk (Pi.single j 1))
        rwa [pow_one] at this
      refine Or.inr ⟨rfl, β, fun j ↦ ?_, MvPolynomial.funext fun w ↦ ?_⟩
      · have h1 : f (mulM M (Pi.single j 1)) = κ * f (Pi.single j 1) := by
          have := hTsemi P hPκ (secPt kk (Pi.single j 1))
          rwa [muV_secPt hpiv] at this
        rw [hlin, hlin] at h1
        have e1 : ∑ i, mulM M (Pi.single j 1) i * β i = ∑ i, β i * M i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [mulM]
          rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one, mul_comm]
        have e2 : ∑ i, (Pi.single j (1 : K) : Fin d → K) i * β i = β j := by
          rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_mul]
        rw [e1, e2] at h1
        exact h1
      · rw [hPproj w, eval_linFormV_embedV4]
        change f (muV μ w) = _
        rw [hlin]
        simp only [muV, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · exfalso
      have hev0 : eval (0 : Vertex 4 → K) P = 0 := by
        have := eval_smul_of_isHomogeneous_E56 hP_hom 0 (0 : Vertex 4 → K)
        rwa [zero_smul, zero_pow (by omega), zero_mul] at this
      have hf0 : f 0 = 0 := by simp only [hf, secPt_zero]; exact hev0
      have hsec (y : Fin d → K) (u : Vertex 4 → K) (hu : muV μ u = y) : eval u P = f y := by
        rw [hPproj u, hu]
      have hB (r : Fin 15) (y : Fin d → K) (t : K) :
          f (y + t • fun j ↦ μ j r) = (1 - t) * f y + t * f (y + fun j ↦ μ j r) := by
        have h1 := eval_add_smul_single_E56 (hP_MA (v4Low r)) (secPt kk y) t
        have e1 : eval (secPt kk y + t • Pi.single (v4Low r) 1) P = f (y + t • fun j ↦ μ j r) :=
          hsec _ _ (by rw [muV_add, muV_smul, muV_secPt hpiv, muV_single])
        have e2 : eval (secPt kk y + Pi.single (v4Low r) 1) P = f (y + fun j ↦ μ j r) :=
          hsec _ _ (by rw [muV_add, muV_secPt hpiv, muV_single])
        rw [e1, e2] at h1
        exact h1
      have hcol (r : Fin 15) : f (fun j ↦ μ j r) = 0 := by
        have h1 := hB r 0 2
        have h2 : f ((2 : K) • fun j ↦ μ j r) = 2 ^ dP * f (fun j ↦ μ j r) := by
          simp only [hf, secPt_smul]; exact eval_smul_of_isHomogeneous_E56 hP_hom _ _
        rw [zero_add, zero_add, h2, hf0, mul_zero, zero_add] at h1
        have h4 : (2 : K) ^ dP ≠ 2 := by
          intro h
          have h' : ((2 ^ dP : ℕ) : K) = ((2 : ℕ) : K) := by push_cast; exact h
          have := Nat.cast_injective h'
          have : 2 ^ 2 ≤ 2 ^ dP := Nat.pow_le_pow_right (by norm_num) hge2
          omega
        have h5 : ((2 : K) ^ dP - 2) * f (fun j ↦ μ j r) = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr h4)
      have hC (y : Fin d → K) : f (mulM M y) = κ * f y := by
        have := hTsemi P hPκ (secPt kk y)
        rwa [muV_secPt hpiv] at this
      have hz := hzero f κ hf0 hcol hB hC
      exact hP_ne (MvPolynomial.funext fun w ↦ by rw [hPproj w, map_zero]; exact hz _)
  have hκL' : aeval φ L' = C κ * L' := by rw [hκL, hκ]
  have hlin0 : linFormV (embedV4 (fun _ : Fin 15 ↦ (0 : K))) = 0 := by
    have := linFormV_embedV4_smul (0 : K) (fun _ : Fin 15 ↦ (0 : K))
    rwa [zero_smul, C_0, zero_mul] at this
  have hκ1 (α : K) (hα : α ≠ 0) (hLC : L' = C α ∨ H' = C α) : κ = 1 := by
    rcases hLC with hLC | hHC
    · have := hTsemi L' hκL' 0
      rw [hLC, eval_C, eval_C] at this
      exact (mul_eq_right₀ hα).mp this.symm
    · have := hTsemi H' hκH 0
      rw [hHC, eval_C, eval_C] at this
      exact (mul_eq_right₀ hα).mp this.symm
  have hβne (β : Fin d → K) (P : MvPolynomial (Vertex 4) K) (hP : P ≠ 0)
      (hPβ : P = linFormV (embedV4 (fun r ↦ ∑ j, β j * μ j r))) : β ≠ 0 := by
    rintro rfl
    apply hP; rw [hPβ]
    simpa using hlin0
  have hlam (β : Fin d → K) (hβ : ∀ j, ∑ i, β i * M i j = κ * β j) (hκ1 : κ = 1)
      (P : MvPolynomial (Vertex 4) K) (hP : P ≠ 0)
      (hPβ : P = linFormV (embedV4 (fun r ↦ ∑ j, β j * μ j r))) :
      ∃ t : K, t ≠ 0 ∧ P = C t * linFormV (embedV4 lam) := by
    obtain ⟨t, ht⟩ := heig1 β fun j ↦ by rw [hβ j, hκ1, one_mul]
    have he : (fun r ↦ ∑ j, β j * μ j r) = t • lam := funext fun r ↦ by rw [ht r]; rfl
    rw [he, linFormV_embedV4_smul] at hPβ
    exact ⟨t, fun h0 ↦ hP (by rw [hPβ, h0, C_0, zero_mul]), hPβ⟩
  rcases hcls1 H' dH' hH'_ne hH'_hom hH'_MA hprojH hκH with
    ⟨hdH0, αH, hαH, hH'C⟩ | ⟨hdH1, βH, hβH, hH'lin⟩
  · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hprojL hκL' with
      ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, βL, hβL, hL'lin⟩
    · refine Or.inl ⟨αH / αL, ?_⟩
      rw [hH_eq, hL_eq, hH'C, hL'C]
      have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
        rw [← map_mul, div_mul_cancel₀ _ hαL]
      rw [this]; ring
    · obtain ⟨t, ht, hLt⟩ := hlam βL hβL (hκ1 αH hαH (Or.inr hH'C)) L' hL'_ne hL'lin
      refine Or.inr (Or.inr ⟨αH / t, div_ne_zero hαH ht, ?_⟩)
      rw [hH_eq, hL_eq, hH'C, hLt]
      have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / t) * C t := by
        rw [← map_mul, div_mul_cancel₀ _ ht]
      rw [this]; ring
  · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hprojL hκL' with
      ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, βL, hβL, hL'lin⟩
    · obtain ⟨t, ht, hHt⟩ := hlam βH hβH (hκ1 αL hαL (Or.inl hL'C)) H' hH'_ne hH'lin
      refine Or.inr (Or.inl ⟨t / αL, div_ne_zero ht hαL, ?_⟩)
      rw [hH_eq, hL_eq, hHt, hL'C]
      have : (C t : MvPolynomial (Vertex 4) K) = C (t / αL) * C αL := by
        rw [← map_mul, div_mul_cancel₀ _ hαL]
      rw [this]; ring
    · exfalso
      obtain ⟨t, ht⟩ := heigS βH βL κ hβH hβL (hβne βH H' hH'_ne hH'lin)
      have hLH : L' = C t * H' := by
        rw [hL'lin, hH'lin, ← linFormV_embedV4_smul]
        congr 2
        funext r
        simp only [ht, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hu : IsUnit H' := hrel dvd_rfl ⟨C t, by rw [hLH, mul_comm]⟩
      obtain ⟨α, -, hα⟩ := isUnit_iff_eq_C_E56 hu
      have h1 := hH'_hom.totalDegree hH'_ne
      rw [hα, totalDegree_C, hdH1] at h1
      exact zero_ne_one h1


set_option maxHeartbeats 1200000 in
/-- **(R-tot) on the faces `{0, 4}` from a classification.** If the ratio of any two leading forms
with the cross identities is `c`, `c λ` or `1 / (c λ)` (`hcls`, `λ = linFormV lv`) and `lv` is a
common eigenvalue-one form of the faces `0`, `4` (`hvinv`), then
`∑ q, lv (l q) * Dr (z (4.succAbove q)) = ∑ q, lv (l q) * Dr (z (0.succAbove q))` for every `η`. -/
theorem sing04_rtot_of_cls [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h0 : S03Onto ν 0) (h4 : S03Onto ν 4)
    (lv : Vertex 4 → K)
    (hvinv : ∀ η : Vertex 5 → K,
      ∑ w : Vertex 4, lv w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η 4 w =
        ∑ w : Vertex 4, lv w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η 0 w)
    (hcls : ∀ (H L : MvPolynomial (Vertex 4) K) (n a : ℕ), H.IsHomogeneous n → L.IsHomogeneous a →
      H ≠ 0 → L ≠ 0 → (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
      H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
      (∀ (i j : Fin 5) (η : Vertex 5 → K),
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) L =
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) L) →
      (∃ c : K, H = C c * L) ∨ (∃ c : K, c ≠ 0 ∧ H = C c * linFormV lv * L) ∨
        (∃ c : K, c ≠ 0 ∧ C c * L = linFormV lv * H)) :
    let Dr := homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    ∀ η : Vertex 5 → K,
      ∑ q : Fin 4, lv (lagW3 q) * eval (lowEta η ((4 : Fin 5).succAbove q)) Dr =
        ∑ q : Fin 4, lv (lagW3 q) * eval (lowEta η ((0 : Fin 5).succAbove q)) Dr := by
  classical
  intro Dr
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨c₀, k, a, ρ, ha1, hk1, hρ, ha_lt, hk_lt, hHL⟩ := sing_ratio_of_cls h hαx hAx lv hcls
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q))
  set H := homogPartBT k (shiftPolyBT U (topAt c₀ Q))
  have hSURJ (i : Fin 5) (hi : i = 0 ∨ i = 4) : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
    rcases hi with rfl | rfl
    · exact s03_surj_of_onto hG h0
    · exact s03_surj_of_onto hG h4
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a top4V _).trans
      ((degreeOf_shiftPolyBT_le_E56 U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  have hH_top : H.degreeOf top4V = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans
      ((degreeOf_shiftPolyBT_le_E56 U _ top4V).trans ?_))
    unfold topAt
    refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
    exact (degreeOf_mul_le top4V _ _).trans (by
      rw [degreeOf_C, zero_add]; exact le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
  have hnz (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (hP : P ≠ 0) (i : Fin 5)
      (hi : i = 0 ∨ i = 4) : ∃ η : Vertex 5 → K, eval (tauUp Q b η i) P ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP
    obtain ⟨η, hη⟩ := hSURJ i hi w
    refine ⟨η, ?_⟩
    have hag : eval (tauUp Q b η i) P = eval w P := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt
        rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hPt), pow_zero, pow_zero]
      · rw [hη v hvt]
    rwa [hag]
  have hDr_pair (η : Vertex 5 → K) := dr_pair_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
    hαx hAx ha1 hk1 ha_lt c₀ hk_lt 4 0 η
  intro η
  rcases hHL with ⟨hHeq, hL_ne⟩ | ⟨hLeq, hH_ne⟩
  · exact dr_sum_eq_of_mul_linFormV hρ hHeq hvinv (hnz L hL_top hL_ne 4 (Or.inr rfl))
      (hnz L hL_top hL_ne 0 (Or.inl rfl)) hDr_pair η
  · have hDr_swap (η' : Vertex 5 → K) :
        ∑ q : Fin 4, (eval (tauUp Q b η' 0) H * eval (tauUp Q b η' 4) (pderiv (lagW3 q) L) -
            eval (tauUp Q b η' 0) L * eval (tauUp Q b η' 4) (pderiv (lagW3 q) H)) *
          eval (lowEta η' ((4 : Fin 5).succAbove q)) Dr =
        ∑ q : Fin 4, (eval (tauUp Q b η' 4) H * eval (tauUp Q b η' 0) (pderiv (lagW3 q) L) -
            eval (tauUp Q b η' 4) L * eval (tauUp Q b η' 0) (pderiv (lagW3 q) H)) *
          eval (lowEta η' ((0 : Fin 5).succAbove q)) Dr := by
      have h1 := hDr_pair η'
      have hneg (f₁ f₂ : Fin 4 → K) (heq : ∑ q, f₁ q = ∑ q, f₂ q) : ∑ q, -f₁ q = ∑ q, -f₂ q := by
        rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, heq]
      have h2 := hneg _ _ h1
      exact (Finset.sum_congr rfl fun q _ ↦ by ring).trans
        (h2.trans (Finset.sum_congr rfl fun q _ ↦ by ring))
    exact dr_sum_eq_of_mul_linFormV hρ hLeq hvinv (hnz H hH_top hH_ne 4 (Or.inr rfl))
      (hnz H hH_top hH_ne 0 (Or.inl rfl)) hDr_swap η

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
