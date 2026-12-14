/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingTwo03Close
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Dual

/-!
# Sing cell `{0,3}`: the total relation (R-tot) from a codimension-one closure (`World2S2ZSing03RTotBase`)

This module generalizes the part of `two03_branch1_r2_pin_and_poleC` (`World2S2ZSingTwo03Close`) that
derives the relation of `dr_kill_03_of_diff_eq` from the closure of the faces `{0, 4}`. The
gradient `ν : Fin 15 → K` is any face-independent gradient, and the closure is given in the dual form
of `World2S2ZSing03Dual`.

* `s03_codim1_of_dualSpan`: if every invariant set of covectors for the faces `S` lies in the line
  of `lam`, then every `w` with `w top = 0` and `∑ r, lam r * w (v4Low r) = 0` lies in
  `kerImgClosure S Q b`.
* `sing04_rtot_of_dualSpan` (**the Sing (R-tot)**): for `SingData Q` at a nondegenerate layered point
  whose first-order maps are `tauMat (fun _ ↦ ν)`, if the faces `0` and `4` are onto, `lam` is a
  common eigenvalue-one form (`lam ∘ J₄ = lam ∘ J₀`, `hpencil`), and the closure of `{0, 4}` is
  `lam⊥` (`hspan`), then the leading form `Dr` of the discriminant satisfies
  `∑ q, lam (l q) * Dr (z (4.succAbove q)) = ∑ q, lam (l q) * Dr (z (0.succAbove q))` for every
  `η`, where `z m = lowEta η m` is the lower face `m`. With `c_m = lam (l (m - 1)) - lam (l m)` this
  is `∑ m, c_m Dr (z m) = 0`, the relation (R-tot) of `docs/conjectures/o1-sing03-close.md`,
  section 6. The proof is the one of `two03_branch1_r2_pin_and_poleC` (order induction on
  `topAt c₀ Q`, classification of invariant multiaffine forms, `dr_pair_of_sing`,
  `dr_sum_eq_of_mul_linFormV`); the private helpers of that module are repeated here with the suffix
  `_RT`.
-/

@[expose] public section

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

private theorem v4Low_ne_top_RT : ∀ r : Fin 15, v4Low r ≠ top4V := by decide

private theorem eval_aeval_RT {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (y : τ → K) (P : MvPolynomial σ K) :
    eval y (aeval f P) = eval (fun i ↦ eval y (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem isHomog_sum_eq_RT {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa [Finsupp.weight_apply] using hP hs

private theorem wt_v4Low_ne4_RT (r : Fin 15) : Cube.weight (v4Low r) ≠ 4 := by
  revert r; decide

private theorem v4Low_6_eq_RT : v4Low 6 = w2V 1 := by decide
private theorem v4Low_8_eq_RT : v4Low 8 = w2V 3 := by decide
private theorem v4Low_11_eq_RT : v4Low 11 = lagW3 0 := by decide
private theorem v4Low_12_eq_RT : v4Low 12 = lagW3 1 := by decide
private theorem v4Low_13_eq_RT : v4Low 13 = lagW3 2 := by decide
private theorem v4Low_14_eq_RT : v4Low 14 = lagW3 3 := by decide

private theorem weightFin5_eq_RT (v : Vertex 4) :
    weightFin5 v = ⟨Cube.weight v, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)⟩ := by
  revert v; decide

private theorem eq_bot4V_of_weight_zero_RT (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_weight_four_RT (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem insertNth_bool_inj_RT (m : Fin 5) (b : Bool) :
    Function.Injective (Fin.insertNth (α := fun _ ↦ Bool) m b) := fun x y h ↦ by
  have := congrArg (Fin.removeNth m) h
  simpa [Fin.removeNth_insertNth] using this

theorem eval_smul_of_isHomogeneous_RT {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) (t : K) (w : σ → K) :
    eval (t • w) P = t ^ d * eval w P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_RT hP (mem_support_iff.mp hs)
  have hprod : ∏ v ∈ s.support, (t • w) v ^ s v = t ^ d * ∏ v ∈ s.support, w v ^ s v := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ v ∈ s.support, s v = d := hsd
    rw [hsum]
  rw [hprod]; ring

private theorem aeval_aeval_poly_RT {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → Polynomial K) (P : MvPolynomial σ K) :
    aeval g (aeval f P) = aeval (fun i ↦ aeval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, ih]

private theorem eval_poly_aeval_RT {σ : Type*} (f : σ → Polynomial K) (s : K)
    (P : MvPolynomial σ K) :
    Polynomial.eval s (aeval f P) = eval (fun v ↦ Polynomial.eval s (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]

private theorem coeff_aeval_C_mul_X_RT (w : Vertex 4 → K) (a : ℕ) (F : MvPolynomial (Vertex 4) K) :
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

private theorem eval_zero_eq_coeff_zero_RT {σ : Type*} [DecidableEq σ]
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

private theorem shiftPolyBT_eq_aeval_RT {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) :
    shiftPolyBT base P = aeval (fun v ↦ X v + C (base v)) P := by
  unfold shiftPolyBT
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]

private theorem degreeOf_shiftPolyBT_le_RT {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) (v : σ) :
    (shiftPolyBT base P).degreeOf v ≤ P.degreeOf v := by
  rw [shiftPolyBT_eq_aeval_RT]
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

private theorem homogPart_zero_shift_eq_zero_RT {σ : Type*} [DecidableEq σ]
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
    rw [← eval_zero_eq_coeff_zero_RT, shiftPolyBT_eq_aeval_RT, eval_aeval_RT]
    have hfun : (fun v ↦ eval (0 : σ → K) (X v + C (U v))) = U := funext fun v ↦ by simp
    rw [hfun, hU]
  · rw [ite_eq_right hs]

private theorem exists_coeff_ne_zero_totalDegree_RT {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ s : σ →₀ ℕ, P.coeff s ≠ 0 ∧ s.sum (fun _ e ↦ e) = P.totalDegree := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP)
    (fun s ↦ s.sum (fun _ e ↦ e))
  exact ⟨s, mem_support_iff.mp hs, hmax.symm⟩

private theorem homogPartBT_top_mul_RT {σ : Type*} [DecidableEq σ]
    (P W : MvPolynomial σ K) :
    homogPartBT (P.totalDegree + W.totalDegree) (P * W) =
      homogPartBT P.totalDegree P * homogPartBT W.totalDegree W := by
  ext s; rw [coeff_homogPartBT, MvPolynomial.coeff_mul]
  split_ifs with hsm
  · rw [MvPolynomial.coeff_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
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
    have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
    rw [coeff_homogPartBT, coeff_homogPartBT]
    by_cases h1' : x.1.sum (fun _ n ↦ n) = P.totalDegree
    · by_cases h2' : x.2.sum (fun _ n ↦ n) = W.totalDegree
      · exfalso; apply hsm; rw [← hx1]; simp [Finsupp.sum_add_index', h1', h2']
      · rw [if_neg h2', mul_zero]
    · rw [if_neg h1', zero_mul]

private theorem isHomogeneous_of_mul_isHomogeneous_RT {σ : Type*} [DecidableEq σ]
    {P Q : MvPolynomial σ K} {d : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : (P * Q).IsHomogeneous d) :
    ∃ dP dQ : ℕ, dP + dQ = d ∧ P.IsHomogeneous dP ∧ Q.IsHomogeneous dQ := by
  have hP_top_ne : homogPartBT P.totalDegree P ≠ 0 := by
    obtain ⟨s, hs, htd⟩ := exists_coeff_ne_zero_totalDegree_RT hP
    intro h0; exact hs (by
      have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s) h0
      rwa [coeff_homogPartBT, if_pos htd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have hQ_top_ne : homogPartBT Q.totalDegree Q ≠ 0 := by
    obtain ⟨s, hs, htd⟩ := exists_coeff_ne_zero_totalDegree_RT hQ
    intro h0; exact hs (by
      have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s) h0
      rwa [coeff_homogPartBT, if_pos htd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have htop_ne : homogPartBT (P.totalDegree + Q.totalDegree) (P * Q) ≠ 0 := by
    rw [homogPartBT_top_mul_RT]; exact mul_ne_zero hP_top_ne hQ_top_ne
  have hsum_top : P.totalDegree + Q.totalDegree = d := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr htop_ne
    have hsc := mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm.symm.trans (isHomog_sum_eq_RT hPQ hsc)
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
      have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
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
      have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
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
    · exact hsm.symm.trans (isHomog_sum_eq_RT hPQ hsc)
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

private theorem isUnit_iff_eq_C_RT {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (hu : IsUnit P) :
    ∃ α : K, α ≠ 0 ∧ P = C α := by
  obtain ⟨W, hW⟩ := hu.exists_right_inv
  have hPne : P ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hW; exact zero_ne_one hW
  have hWne : W ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hW; exact zero_ne_one hW
  obtain ⟨s₁, hs₁, htd₁⟩ := exists_coeff_ne_zero_totalDegree_RT hPne
  obtain ⟨s₂, hs₂, htd₂⟩ := exists_coeff_ne_zero_totalDegree_RT hWne
  have htop := homogPartBT_top_mul_RT P W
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

private theorem isHomogeneous_aeval_tauUpPoly_RT {Q : MvPolynomial (Vertex 4) K}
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
private theorem shift_prod_top_coeff_RT (e : Vertex 4 → K) (t : Vertex 4 →₀ ℕ) :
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
        have hx1 : x.1 + x.2 = Finsupp.single v n + t' := Finset.mem_antidiagonal.mp hx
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
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : Finsupp.single v n + t' = Finsupp.single v n + t')) h
    · intro u hu hne
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x.1 + x.2 = u := Finset.mem_antidiagonal.mp hx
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
private theorem transInv_of_ratio_inv_RT [Infinite K]
    {H' L' : MvPolynomial (Vertex 4) K} {dH' : ℕ}
    (hH'_ne : H' ≠ 0) (hH'hom : H'.IsHomogeneous dH') (hrel : IsRelPrime H' L')
    {e : Vertex 4 → K}
    (hrat : ∀ w : Vertex 4 → K, eval (w + e) H' * eval w L' = eval w H' * eval (w + e) L') :
    ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' := by
  have hsh : shiftPolyBT e H' * L' = H' * shiftPolyBT e L' := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [map_mul, shiftPolyBT_eq_aeval_RT, eval_aeval_RT, eval_add, eval_X, eval_C]
    have hfun : (fun v ↦ w v + e v) = w + e := rfl
    rw [hfun]; exact hrat w
  have hdvd : H' ∣ shiftPolyBT e H' := hrel.dvd_of_dvd_mul_right ⟨shiftPolyBT e L', hsh⟩
  obtain ⟨M, hM⟩ := hdvd
  have hM_deg0 : M.totalDegree = 0 := by
    have hle_sh : (shiftPolyBT e H').totalDegree ≤ dH' := by
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun s hs ↦ ?_
      have hsc : (shiftPolyBT e H').coeff s ≠ 0 := mem_support_iff.mp hs
      rw [shiftPolyBT_eq_aeval_RT, H'.as_sum, map_sum, coeff_sum] at hsc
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
      have ht_eq : t.sum (fun _ n ↦ n) = dH' := isHomog_sum_eq_RT hH'hom (mem_support_iff.mp ht)
      exact (le_totalDegree (mem_support_iff.mpr hts)).trans (htd.trans_eq ht_eq)
    have hH'_td : H'.totalDegree = dH' := hH'hom.totalDegree hH'_ne
    have hM_ne : M ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hM; exact shiftPolyBT_ne_zero e hH'_ne hM
    have hmul_td : (H' * M).totalDegree = H'.totalDegree + M.totalDegree := by
      have h1 : (H' * M).totalDegree ≤ H'.totalDegree + M.totalDegree := totalDegree_mul _ _
      obtain ⟨t₁, ht₁, htd₁⟩ := exists_coeff_ne_zero_totalDegree_RT hH'_ne
      obtain ⟨t₂, ht₂, htd₂⟩ := exists_coeff_ne_zero_totalDegree_RT hM_ne
      have htopH_ne : homogPartBT H'.totalDegree H' ≠ 0 := fun h0 ↦ ht₁ (by
        have := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff t₁) h0
        rw [coeff_homogPartBT, if_pos htd₁, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this; exact this)
      have htopM_ne : homogPartBT M.totalDegree M ≠ 0 := fun h0 ↦ ht₂ (by
        have := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff t₂) h0
        rw [coeff_homogPartBT, if_pos htd₂, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this; exact this)
      have hne_top : homogPartBT (H'.totalDegree + M.totalDegree) (H' * M) ≠ 0 := by
        rw [homogPartBT_top_mul_RT]; exact mul_ne_zero htopH_ne htopM_ne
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
      have hgen := shift_prod_top_coeff_RT e
      ext s; rw [coeff_homogPartBT]
      by_cases hsd : s.sum (fun _ n ↦ n) = d
      · rw [if_pos hsd, shiftPolyBT_eq_aeval_RT]
        conv_lhs => rw [F.as_sum]
        rw [map_sum, coeff_sum]
        rw [Finset.sum_eq_single s]
        · rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq, coeff_C_mul, (hgen s).1, mul_one]
        · intro t ht hts
          rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq, coeff_C_mul]
          have htd : t.sum (fun _ n ↦ n) = d := isHomog_sum_eq_RT hFd (mem_support_iff.mp ht)
          rw [(hgen t).2 s (by omega) (Ne.symm hts), mul_zero]
        · intro hnot
          have h0 : F.coeff s = 0 := notMem_support_iff.mp hnot
          rw [h0, map_zero, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [if_neg hsd]; symm; by_contra hne; exact hsd (isHomog_sum_eq_RT hFd hne)
    exact hlin H' hH'hom
  have hM1 : M.coeff 0 = 1 := by
    have h1 := congrArg (homogPartBT dH') hM
    rw [htop_sh, hM_C, mul_comm] at h1
    have hhom_C : homogPartBT dH' (C (M.coeff 0) * H') = C (M.coeff 0) * H' := by
      ext s; rw [coeff_homogPartBT, coeff_C_mul]
      by_cases hsd : s.sum (fun _ n ↦ n) = dH'
      · rw [if_pos hsd]
      · rw [if_neg hsd]; symm
        have h0 : H'.coeff s = 0 := by by_contra hne; exact hsd (isHomog_sum_eq_RT hH'hom hne)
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
  simp only [shiftPolyBT_eq_aeval_RT, eval_aeval_RT, eval_add, eval_X, eval_C] at hevH hevL
  exact ⟨hevH, hevL⟩

private theorem exists_coprime_homog_factorization_RT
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
    isHomogeneous_of_mul_isHomogeneous_RT hG_ne hH'_ne (hH' ▸ hH)
  obtain ⟨dG2, dL', hsumL, hG_hom2, hL'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous_RT hG_ne hL'_ne (hL' ▸ hL)
  have hdG : dG = dG2 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG_ne
    have h1 : s.sum (fun _ n ↦ n) = dG := isHomog_sum_eq_RT hG_hom (mem_support_iff.mp hs)
    have h2 : s.sum (fun _ n ↦ n) = dG2 := isHomog_sum_eq_RT hG_hom2 (mem_support_iff.mp hs)
    omega
  exact ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH', hL', hrel, dG, dH', dL',
    hG_hom, hH'_hom, hL'_hom, hsumH, hdG ▸ hsumL⟩

/-- **Codimension-one closure from a dual certificate.** If every invariant set of covectors of the
faces `S` lies in the line of `lam`, the closure of `S` contains `lam⊥`. -/
theorem s03_codim1_of_dualSpan {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {lam : Fin 15 → K}
    (h : ∀ W : Set (Fin 15 → K), S03DualInv S ν W → ∀ U ∈ W, ∃ t : K, U = t • lam) :
    ∀ w : Vertex 4 → K, w top4V = 0 → ∑ r : Fin 15, lam r * w (v4Low r) = 0 →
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
  intro w hw hlam
  have h15 : restrictV4 w ∈ E15 := hmemE _ fun U hU ↦ by
    obtain ⟨t, rfl⟩ := h W hinv U hU
    simp only [Pi.smul_apply, smul_eq_mul, restrictV4, mul_assoc, ← Finset.mul_sum, hlam,
      mul_zero]
  have := (hE15 _).mp h15
  rwa [embedV4_restrictV4 hw] at this

set_option maxHeartbeats 2400000 in
/-- **The Sing (R-tot) on the faces `{0, 4}`** (generalizing the derivation of the hypothesis of
`dr_kill_03_of_diff_eq` in `two03_branch1_r2_pin_and_poleC`). -/
theorem sing04_rtot_of_dualSpan [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h0 : S03Onto ν 0) (h4 : S03Onto ν 4)
    (lam : Fin 15 → K) (k₀ : Fin 15) (hk₀ : lam k₀ ≠ 0)
    (hpencil : ∀ col : Fin 26, s03Col lam ν 4 col = s03Col lam ν 0 col)
    (hspan : ∀ W : Set (Fin 15 → K), S03DualInv ({0, 4} : Finset (Fin 5)) ν W → ∀ U ∈ W, ∃ t : K, U = t • lam) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    ∀ η : Vertex 5 → K,
      ∑ q : Fin 4, embedV4 lam (lagW3 q) * eval (lowEta η ((4 : Fin 5).succAbove q)) Dr =
        ∑ q : Fin 4, embedV4 lam (lagW3 q) * eval (lowEta η ((0 : Fin 5).succAbove q)) Dr := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hSURJ : ∀ i ∈ ({0, 4} : Finset (Fin 5)), ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 4 := by revert i hi; decide
    rcases hi_cases with rfl | rfl
    · exact s03_surj_of_onto hG h0
    · exact s03_surj_of_onto hG h4
  have h14D := s03_codim1_of_dualSpan hG hspan
  let uB1f : Vertex 4 → K := embedV4 (lam)
  have huB1_tau (η : Vertex 5 → K) :
      ∑ v : Vertex 4, uB1f v * tauUp Q b η 4 v = ∑ v : Vertex 4, uB1f v * tauUp Q b η 0 v := by
    have hsum_v4 (m : Fin 5) :
        ∑ v : Vertex 4, uB1f v * tauUp Q b η m v =
          ∑ col : Fin 26, (∑ s : Fin 15, lam s *
            tauMat (fun _ ↦ ν) m s col) * restrictV5 η col := by
      have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
        by_cases hvt : v = top4V; · rw [hvt, show uB1f top4V = 0 from embedV4_top _, zero_mul]
        · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
          exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
      have hr (s : Fin 15) :
          uB1f (v4Low s) * tauUp Q b η m (v4Low s) =
            ∑ col : Fin 26, lam s * tauMat (fun _ ↦ ν) m s col * restrictV5 η col := by
        have := congrFun (hG η m) s; dsimp only [restrictV4, uB1f] at this ⊢
        rw [embedV4_v4Low, this, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ ↦ by ring
      simp_rw [hr]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]
    rw [hsum_v4 4, hsum_v4 0]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    have hpc := hpencil col
    simp only [s03Col] at hpc
    rw [hpc]
  -- Extract `H = C ρ * linFormV uB1f * L` (or `L = C ρ * linFormV uB1f * H`) via `topAt c₀ Q` order induction!
  have hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := by
    intro m
    have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
          topProfile, show Cube.weight top4V = 4 by decide]
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        have hlt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) < 4 := by
          rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
        have hwt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) = Cube.weight (v4Low s) := by
          revert m s; decide
        simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
        have hle := Cube.CountingCompletion.weight_le (v4Low s)
        have hne4 : Cube.weight (v4Low s) ≠ 4 := wt_v4Low_ne4_RT s
        rcases (show Cube.weight (v4Low s) = 0 ∨ Cube.weight (v4Low s) = 1 ∨
            Cube.weight (v4Low s) = 2 ∨ Cube.weight (v4Low s) = 3 by omega) with hw | hw | hw | hw <;>
          simp [topProfile, hw]
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx']
    exact hAx
  have hU_all : ∀ i : Fin 5, upLimB b (lowVal Q b) i = U := by
    have hlow_eq : lowVal Q b = fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3] := by
      funext m; unfold lowVal
      have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
            topProfile, show Cube.weight top4V = 4 by decide]
        · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
          have hlt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) < 4 := by
            rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
          have hwt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) = Cube.weight (v4Low s) := by
            revert m s; decide
          simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
          have hle := Cube.CountingCompletion.weight_le (v4Low s)
          have hne4 : Cube.weight (v4Low s) ≠ 4 := wt_v4Low_ne4_RT s
          rcases (show Cube.weight (v4Low s) = 0 ∨ Cube.weight (v4Low s) = 1 ∨
              Cube.weight (v4Low s) = 2 ∨ Cube.weight (v4Low s) = 3 by omega) with hw | hw | hw | hw <;>
            simp [topProfile, hw]
      rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1]
      have hupd : update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) top4V 0 =
          topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V; · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
        · simp [hv]
      rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).2]
      have hA_ev : eval ![x 0, x 1, x 2, x 3] (allDegA Q) =
          eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hB_ev : eval ![x 0, x 1, x 2, x 3] (allDegB Q) =
          eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hd : eval (midTriple x) (allDegDisc Q) = 0 := by rw [h.hΔ, map_zero]
      simp only [allDegDisc, map_sub, map_mul] at hd
      have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
      have hmid : ![x 1, x 2, x 3] = midTriple x := by funext i; fin_cases i <;> rfl
      have hAx' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by rw [hx']; exact hAx
      rw [hA_ev, hB_ev]; rw [hA_ev] at hAx'
      show _ = -eval ![x 1, x 2, x 3] (allDegBeta Q) / eval ![x 1, x 2, x 3] (allDegAlpha Q)
      rw [hmid, div_eq_div_iff hAx' hαx]; linear_combination (-1 : K) * hd
    intro i; rw [hlow_eq]; funext v
    unfold upLimB U layU
    have hw := Cube.CountingCompletion.weight_le v
    have hwi : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
        Cube.weight v = 4 by omega) with h0 | h0 | h0 | h0 | h0
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h0, topProfile]
  have hAU : eval U (pderiv top4V Q) = 0 := by
    have h1 := eval_clearedA1 Q x hαx; rw [h.hA1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegA Q) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0; unfold U layU; rw [← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).1]; exact h0
  have hBU : eval U (killVarBT top4V Q) = 0 := by
    have h1 := eval_clearedB1 Q x hαx; rw [h.hB1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegB Q) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0; unfold U layU
    have hupd : update (topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0) top4V 0 =
        topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0 := by
      funext v; by_cases hv : v = top4V; · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
      · simp [hv]
    rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).2]; exact h0
  have hA_ne : shiftPolyBT U (pderiv top4V Q) ≠ 0 := by
    refine shiftPolyBT_ne_zero U ?_
    intro h0; have hmem : top4V ∈ Q.vars := hCQ.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem; obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hMA top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V; · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0' : (m - Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0', Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := exists_homogPartBT_ne_zero hA_ne
  set a_ord : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a_ord, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 :=
    fun m hm ↦ by by_contra hne; exact Nat.find_min hexA hm hne
  have ha1 : 1 ≤ a_ord := by
    by_contra hlt; have ha0' : a_ord = 0 := by omega
    apply hLa_ne; rw [ha0']; exact homogPart_zero_shift_eq_zero_RT _ U hAU
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v _).trans ((degreeOf_shiftPolyBT_le_RT U _ v).trans
      ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans
      ((degreeOf_shiftPolyBT_le_RT U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  -- Find a step `(c₀, k)` where `H c₀ k = C ρ * linFormV uB1f * L` or `L = C ρ * linFormV uB1f * H c₀ k`!
  -- (If every step gave `H c₀ k = C α * L`, then `topAt c₀ Q = 0`, contradicting `Irreducible Q`!)
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) : PowerSeries.coeff 0 (f η i w) = U w := by
    have h1 := congrFun (coeff_zero_offUpSer Q b η i) w; dsimp only [f]; rw [h1, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) : (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i :=
    funext fun w ↦ coeff_one_upSer Q b hreg η i w
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η (fun m hm ↦ absurd hm (hreg m)) i j
  have hex_P1 : ∃ (c₀ : K) (k : ℕ) (ρ : K), 1 ≤ k ∧ ρ ≠ 0 ∧
      (∀ m < k, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0) ∧
      (homogPartBT k (shiftPolyBT U (topAt c₀ Q)) = C ρ * linFormV uB1f * L ∨
       L = C ρ * linFormV uB1f * homogPartBT k (shiftPolyBT U (topAt c₀ Q))) := by
    by_contra hno
    push Not at hno
    have hind : ∀ n : ℕ, ∃ c₀ : K, ∀ m < n, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0 := by
      intro n
      induction n with
      | zero => exact ⟨0, fun m hm ↦ by omega⟩
      | succ n ih =>
        obtain ⟨c₀, hc₀⟩ := ih
        set H := homogPartBT n (shiftPolyBT U (topAt c₀ Q))
        by_cases hH0 : H = 0
        · refine ⟨c₀, fun m hm ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
          · exact hc₀ m hlt
          · exact hH0
        · have hn1 : 1 ≤ n := by
            by_contra hlt; have hn0 : n = 0 := by omega
            apply hH0; dsimp only [H]; rw [hn0]; apply homogPart_zero_shift_eq_zero_RT
            simp [topAt, hAU, hBU]
          have hH_hom : H.IsHomogeneous n := homogPartBT_isHomogeneous n _
          have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
            refine (degreeOf_homogPartBT_le n v _).trans ((degreeOf_shiftPolyBT_le_RT U _ v).trans ?_)
            unfold topAt
            refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
            exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
          have hH_top : H.degreeOf top4V = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le n top4V _).trans
              ((degreeOf_shiftPolyBT_le_RT U _ top4V).trans ?_))
            unfold topAt
            refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
            exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add]; exact le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
          obtain ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hrel, dG, dH', dL',
              hG_hom, hH'_hom, hL'_hom, hsumH, hsumL⟩ :=
            exists_coprime_homog_factorization_RT hH_hom hL_hom hH0 hLa_ne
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
            have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_RT] at hev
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
              simp only [map_mul, map_sub, map_zero, eval_aeval_RT]
              have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
                funext fun v ↦ eval_tauUpPoly Q b η' m' v
              simp only [hτ]
              have h1 := lowestPart_degSlope_order Q c₀ U n a_ord hc₀ hAmin (f η' i) (f η' j)
                (hf0 η' i) (hf0 η' j) (hser η' i j)
              rw [hf1 η' i, hf1 η' j] at h1
              change eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) L =
                eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) L at h1
              rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
            have hpoly_eq := sub_eq_zero.mp ((mul_eq_zero.mp hcr_full).resolve_left
              (mul_ne_zero (hpoly_ne i hi hG_ne hG_top) (hpoly_ne j hj hG_ne hG_top)))
            have hev := congrArg (MvPolynomial.eval η) hpoly_eq
            simp only [map_mul, eval_aeval_RT] at hev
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
            transInv_of_ratio_inv_RT hH'_ne hH'_hom hrel
              (invariant_of_mem_kerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top)
                hSURJ hpair_ev he)
          -- Every `E`-invariant multiaffine homogeneous `P` is `C α` (`d = 0`) or `C α * linFormV uB1f` (`d = 1`)!
          have hcls1 (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hP_hom : P.IsHomogeneous dP)
              (hP_MA : ∀ v, P.degreeOf v ≤ 1) (hP_top : P.degreeOf top4V = 0)
              (hP_tr : ∀ {e}, e ∈ kerImgClosure ({0, 4} : Finset (Fin 5)) Q b → ∀ w, eval (w + e) P = eval w P) :
              (dP = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (dP = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * linFormV uB1f) := by
            have hproj (w : Vertex 4 → K) :
                eval w P = eval ((eval w (linFormV uB1f) / lam k₀) • Pi.single (v4Low k₀) 1) P := by
              let w0 := update w top4V 0
              let φw : Vertex 4 → K := (eval w0 (linFormV uB1f) / lam k₀) • Pi.single (v4Low k₀) 1
              have hlin_top : eval w0 (linFormV uB1f) = eval w (linFormV uB1f) := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                by_cases hv : v = top4V; · rw [hv, show uB1f top4V = 0 from embedV4_top _, zero_mul, zero_mul]
                · simp [w0, hv]
              have he_mem : (w0 - φw) ∈ kerImgClosure ({0, 4} : Finset (Fin 5)) Q b := by
                refine h14D (w0 - φw) (by simp [w0, φw, Pi.single_eq_of_ne (Ne.symm (v4Low_ne_top_RT k₀))]) ?_
                have h1 : ∑ r' : Fin 15, lam r' * w0 (v4Low r') = eval w0 (linFormV uB1f) := by
                  unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                  have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
                  rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
                    by_cases hvt : v = top4V; · rw [hvt, show uB1f top4V = 0 from embedV4_top _, zero_mul]
                    · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
                      exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
                  rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
                  refine Finset.sum_congr rfl fun s _ ↦ by simp [uB1f, embedV4_v4Low]
                have h2 : ∑ r' : Fin 15, lam r' * φw (v4Low r') = eval w0 (linFormV uB1f) := by
                  rw [Finset.sum_eq_single k₀ (fun r' _ hr' ↦ by
                    simp [φw, Pi.single_eq_of_ne (v4Low_injective.ne hr')])
                    (fun h' ↦ absurd (Finset.mem_univ k₀) h')]
                  simp only [φw, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
                  field_simp [hk₀]
                simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
              have htr := hP_tr he_mem φw
              have hadd : φw + (w0 - φw) = w0 := by ext v; simp
              rw [hadd, ← htop_ev P hP_top w] at htr
              simpa [φw, hlin_top] using htr
            have hP_smul (w : Vertex 4 → K) :
                eval w P = (eval w (linFormV uB1f) / lam k₀) ^ dP * eval (Pi.single (v4Low k₀) 1) P :=
              (hproj w).trans (eval_smul_of_isHomogeneous_RT hP_hom _ _)
            rcases (show dP = 0 ∨ dP = 1 ∨ 2 ≤ dP by omega) with rfl | rfl | hge2
            · set α := eval (Pi.single (v4Low k₀) 1) P
              have hPC : P = C α := MvPolynomial.funext fun w ↦ by rw [hP_smul w]; simp [α]
              exact Or.inl ⟨rfl, α, fun h0 ↦ hP_ne (by rw [hPC, h0, map_zero]), hPC⟩
            · set α := eval (Pi.single (v4Low k₀) 1) P / lam k₀
              have hPlin : P = C α * linFormV uB1f := MvPolynomial.funext fun w ↦ by
                rw [hP_smul w]; simp [α]; ring
              exact Or.inr ⟨rfl, α, fun h0 ↦ hP_ne (by rw [hPlin, h0, map_zero, zero_mul]), hPlin⟩
            · exfalso
              have hev0 : eval (Pi.single (v4Low k₀) (1 : K)) P = 0 := by
                rw [MvPolynomial.eval_eq]
                refine Finset.sum_eq_zero fun s hs ↦ ?_
                have hsd : s.sum (fun _ m ↦ m) = dP := isHomog_sum_eq_RT hP_hom (mem_support_iff.mp hs)
                have hle1 : s (v4Low k₀) ≤ 1 := (monomial_le_degreeOf (v4Low k₀) hs).trans (hP_MA (v4Low k₀))
                have hex : ∃ v ∈ s.support, v ≠ v4Low k₀ := by
                  by_contra hall; push Not at hall
                  have hsum : s.sum (fun _ m ↦ m) = s (v4Low k₀) := by
                    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert (v4Low k₀) s.support) (fun v hv hnot ↦ by
                      have hv' : v = v4Low k₀ := (Finset.mem_insert.mp hv).resolve_right hnot
                      subst hv'; exact Finsupp.notMem_support_iff.mp hnot)]
                    rw [Finset.sum_eq_single (v4Low k₀)]
                    · intro v hv hne; exact absurd (hall v (by rcases Finset.mem_insert.mp hv with rfl | h'; exact absurd rfl hne; exact h')) hne
                    · intro h'; exact absurd (Finset.mem_insert_self _ _) h'
                  omega
                obtain ⟨v, hv, hne⟩ := hex
                have hpr0 : ∏ u ∈ s.support, (Pi.single (v4Low k₀) (1 : K) : Vertex 4 → K) u ^ s u = 0 :=
                  Finset.prod_eq_zero hv (by simp [Pi.single_eq_of_ne hne, zero_pow (Finsupp.mem_support_iff.mp hv)])
                rw [hpr0, mul_zero]
              exact hP_ne (MvPolynomial.funext fun w ↦ by rw [hP_smul w, hev0, mul_zero, map_zero])
          rcases hcls1 H' dH' hH'_ne hH'_hom hH'_MA hH'_top (fun he w ↦ (htrans he w).1) with
            ⟨hdH0, αH, hαH, hH'C⟩ | ⟨hdH1, αH, hαH, hH'lin⟩
          · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) with
              ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, αL, hαL, hL'lin⟩
            · have hna : n = a_ord := by omega
              have hHL_eq : H = C (αH / αL) * L := by
                rw [hH_eq, hL_eq, hH'C, hL'C]
                have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
                  rw [← map_mul, div_mul_cancel₀ _ hαL]
                rw [this]; ring
              refine ⟨c₀ - αH / αL, fun m hm ↦ ?_⟩
              have htop_eq : topAt (c₀ - αH / αL) Q = topAt c₀ Q - C (αH / αL) * pderiv top4V Q := by
                unfold topAt; rw [map_sub]; ring
              have hsh_eq : shiftPolyBT U (topAt (c₀ - αH / αL) Q) =
                  shiftPolyBT U (topAt c₀ Q) - C (αH / αL) * shiftPolyBT U (pderiv top4V Q) := by
                rw [htop_eq]; simp [shiftPolyBT]
              have hhom_sub (F₁ F₂ : MvPolynomial (Vertex 4) K) (m' : ℕ) :
                  homogPartBT m' (F₁ - C (αH / αL) * F₂) = homogPartBT m' F₁ - C (αH / αL) * homogPartBT m' F₂ := by
                ext s; simp only [coeff_homogPartBT, coeff_sub, coeff_C_mul]; split_ifs <;> simp
              rw [hsh_eq, hhom_sub]
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
              · rw [hc₀ m hlt, hAmin m (hna ▸ hlt), mul_zero, sub_zero]
              · change H - C (αH / αL) * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0
                rw [hna, hHL_eq]; change C (αH / αL) * L - C (αH / αL) * L = 0; rw [sub_self]
            · exfalso
              have hLeq : L = C (αL / αH) * linFormV uB1f * H := by
                rw [hH_eq, hL_eq, hH'C, hL'lin]
                have : (C αL : MvPolynomial (Vertex 4) K) = C (αL / αH) * C αH := by
                  rw [← map_mul, div_mul_cancel₀ _ hαH]
                rw [this]; ring
              exact (hno c₀ n (αL / αH) hn1 (div_ne_zero hαL hαH) hc₀).2 hLeq
          · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) with
              ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, αL, hαL, hL'lin⟩
            · exfalso
              have hHeq : H = C (αH / αL) * linFormV uB1f * L := by
                rw [hH_eq, hL_eq, hH'lin, hL'C]
                have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
                  rw [← map_mul, div_mul_cancel₀ _ hαL]
                rw [this]; ring
              exact (hno c₀ n (αH / αL) hn1 (div_ne_zero hαH hαL) hc₀).1 hHeq
            · exfalso
              have hu : IsUnit (linFormV uB1f) :=
                hrel ⟨C αH, by rw [hH'lin, mul_comm]⟩ ⟨C αL, by rw [hL'lin, mul_comm]⟩
              obtain ⟨W, hW⟩ := hu.exists_right_inv
              have hev0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
              simp [linFormV] at hev0
    obtain ⟨c₀, hc₀⟩ := hind 17
    have hsh0 : shiftPolyBT U (topAt c₀ Q) = 0 := by
      ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have htd : (shiftPolyBT U (topAt c₀ Q)).totalDegree ≤ 16 := by
        unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun t ht ↦ ?_
        have hdeg_le (v : Vertex 4) : t v ≤ 1 := by
          have hma_t : (shiftPolyBT U (topAt c₀ Q)).degreeOf v ≤ 1 := by
            refine (degreeOf_shiftPolyBT_le_RT U _ v).trans ?_
            unfold topAt
            refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
            exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
          exact (monomial_le_degreeOf v ht).trans hma_t
        have hsum : t.sum (fun _ k ↦ k) ≤ ∑ _v : Vertex 4, (1 : ℕ) := by
          rw [Finsupp.sum]
          exact (Finset.sum_le_sum fun v _ ↦ hdeg_le v).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
        have hcard : (∑ _v : Vertex 4, (1 : ℕ)) = 16 := by decide
        omega
      by_cases hlt : s.sum (fun _ k ↦ k) < 17
      · have h1 := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff s) (hc₀ _ hlt)
        rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      · by_contra hne; have := le_totalDegree (mem_support_iff.mpr hne); omega
    have htop0 : topAt c₀ Q = 0 := by by_contra hne; exact shiftPolyBT_ne_zero U hne hsh0
    have hQ_fac : Q = (X top4V - C c₀) * pderiv top4V Q := by
      have h1 := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
      have h2 : killVarBT top4V Q = -(C c₀ * pderiv top4V Q) := eq_neg_of_add_eq_zero_left htop0
      rw [h2] at h1; linear_combination h1
    rcases hCQ.irreducible.isUnit_or_isUnit hQ_fac with hu | hu
    · obtain ⟨W, hW⟩ := hu.exists_right_inv
      have hev := congrArg (MvPolynomial.eval (fun _ : Vertex 4 ↦ c₀)) hW; simp at hev
    · obtain ⟨α, _, heq⟩ := isUnit_iff_eq_C_RT hu
      have hQ_bot : Q.degreeOf bot4V = 0 := by
        rw [hQ_fac, heq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le bot4V _ _).trans ?_)
        rw [degreeOf_C, add_zero]
        exact (degreeOf_sub_le bot4V _ _).trans (max_le (by rw [degreeOf_X, if_neg (by decide)]) (by simp))
      have hmem : bot4V ∈ Q.vars := hCQ.fullSupport bot4V
      rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
      obtain ⟨s, hs, hpos⟩ := hmem
      exact Finsupp.mem_support_iff.mp hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hQ_bot))
  -- Apply `dr_pair_of_sing` + `dr_sum_eq_of_mul_linFormV` on `(0, 4)`!
  obtain ⟨c₀, k, ρ, hk1, hρ, hk_lt, hHL⟩ := hex_P1
  set H := homogPartBT k (shiftPolyBT U (topAt c₀ Q))
  have hDr_pair (η : Vertex 5 → K) := dr_pair_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
    hαx hAx ha1 hk1 hAmin c₀ hk_lt 4 0 η
  have hL_nz (i : Fin 5) (hi : i ∈ ({0, 4} : Finset (Fin 5))) : ∃ η : Vertex 5 → K, eval (tauUp Q b η i) L ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hLa_ne
    obtain ⟨η, hη⟩ := hSURJ i hi w
    refine ⟨η, ?_⟩
    have hag : eval (tauUp Q b η i) L = eval w L := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hL_top), pow_zero, pow_zero]
      · rw [hη v hvt]
    rwa [hag]
  have hH_nz (i : Fin 5) (hi : i ∈ ({0, 4} : Finset (Fin 5))) (hHe : H ≠ 0) : ∃ η : Vertex 5 → K, eval (tauUp Q b η i) H ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hHe
    obtain ⟨η, hη⟩ := hSURJ i hi w
    refine ⟨η, ?_⟩
    have hH_top : H.degreeOf top4V = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans
        ((degreeOf_shiftPolyBT_le_RT U _ top4V).trans ?_))
      unfold topAt
      refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
      exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add]; exact le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
    have hag : eval (tauUp Q b η i) H = eval w H := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hH_top), pow_zero, pow_zero]
      · rw [hη v hvt]
    rwa [hag]
  have hDr_sum (η : Vertex 5 → K) :
      ∑ q : Fin 4, uB1f (lagW3 q) * eval (lowEta η ((4 : Fin 5).succAbove q)) Dr =
        ∑ q : Fin 4, uB1f (lagW3 q) * eval (lowEta η ((0 : Fin 5).succAbove q)) Dr := by
    rcases hHL with hHeq | hLeq
    · exact dr_sum_eq_of_mul_linFormV hρ hHeq huB1_tau (hL_nz 4 (by decide)) (hL_nz 0 (by decide)) hDr_pair η
    · have hH_ne : H ≠ 0 := fun h0 ↦ hLa_ne (by rw [hLeq, h0, mul_zero])
      have hDr_swap (η' : Vertex 5 → K) :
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
        exact (Finset.sum_congr rfl fun q _ ↦ by ring).trans (h2.trans (Finset.sum_congr rfl fun q _ ↦ by ring))
      exact dr_sum_eq_of_mul_linFormV hρ hLeq huB1_tau (hH_nz 4 (by decide) hH_ne) (hH_nz 0 (by decide) hH_ne) hDr_swap η
  exact hDr_sum

set_option maxHeartbeats 1200000 in
/-- **The classification step from a codimension-one closure** (the part of
`sing04_rtot_of_dualSpan` between the coprime factorization and the ratio): if the faces `0`, `4`
are onto and the closure of `{0, 4}` is `lam⊥`, two leading forms with the cross identities have
ratio `c`, `c λ` or `1 / (c λ)`, `λ = linFormV (embedV4 lam)`. -/
theorem cls_of_dualSpan [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h0 : S03Onto ν 0) (h4 : S03Onto ν 4)
    (lam : Fin 15 → K) (k₀ : Fin 15) (hk₀ : lam k₀ ≠ 0)
    (hspan : ∀ W : Set (Fin 15 → K), S03DualInv ({0, 4} : Finset (Fin 5)) ν W → ∀ U ∈ W, ∃ t : K, U = t • lam) :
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
  have h14D := s03_codim1_of_dualSpan hG hspan
  set uB1f : Vertex 4 → K := embedV4 (lam) with huB1f
  obtain ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hrel, dG, dH', dL',
      hG_hom, hH'_hom, hL'_hom, hsumH, hsumL⟩ :=
    exists_coprime_homog_factorization_RT hH_hom hL_hom hH0 hLa_ne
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
    have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_RT] at hev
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
      simp only [map_mul, map_sub, map_zero, eval_aeval_RT]
      have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
        funext fun v ↦ eval_tauUpPoly Q b η' m' v
      simp only [hτ]
      have h1 := hpairHL i j η'
      rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
    have hpoly_eq := sub_eq_zero.mp ((mul_eq_zero.mp hcr_full).resolve_left
      (mul_ne_zero (hpoly_ne i hi hG_ne hG_top) (hpoly_ne j hj hG_ne hG_top)))
    have hev := congrArg (MvPolynomial.eval η) hpoly_eq
    simp only [map_mul, eval_aeval_RT] at hev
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
    transInv_of_ratio_inv_RT hH'_ne hH'_hom hrel
      (invariant_of_mem_kerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top)
        hSURJ hpair_ev he)
  -- Every `E`-invariant multiaffine homogeneous `P` is `C α` (`d = 0`) or `C α * linFormV uB1f` (`d = 1`)!
  have hcls1 (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hP_hom : P.IsHomogeneous dP)
      (hP_MA : ∀ v, P.degreeOf v ≤ 1) (hP_top : P.degreeOf top4V = 0)
      (hP_tr : ∀ {e}, e ∈ kerImgClosure ({0, 4} : Finset (Fin 5)) Q b → ∀ w, eval (w + e) P = eval w P) :
      (dP = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (dP = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * linFormV uB1f) := by
    have hproj (w : Vertex 4 → K) :
        eval w P = eval ((eval w (linFormV uB1f) / lam k₀) • Pi.single (v4Low k₀) 1) P := by
      let w0 := update w top4V 0
      let φw : Vertex 4 → K := (eval w0 (linFormV uB1f) / lam k₀) • Pi.single (v4Low k₀) 1
      have hlin_top : eval w0 (linFormV uB1f) = eval w (linFormV uB1f) := by
        unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v = top4V; · rw [hv, show uB1f top4V = 0 from embedV4_top _, zero_mul, zero_mul]
        · simp [w0, hv]
      have he_mem : (w0 - φw) ∈ kerImgClosure ({0, 4} : Finset (Fin 5)) Q b := by
        refine h14D (w0 - φw) (by simp [w0, φw, Pi.single_eq_of_ne (Ne.symm (v4Low_ne_top_RT k₀))]) ?_
        have h1 : ∑ r' : Fin 15, lam r' * w0 (v4Low r') = eval w0 (linFormV uB1f) := by
          unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
          have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
            by_cases hvt : v = top4V; · rw [hvt, show uB1f top4V = 0 from embedV4_top _, zero_mul]
            · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
              exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
          rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
          refine Finset.sum_congr rfl fun s _ ↦ by simp [uB1f, embedV4_v4Low]
        have h2 : ∑ r' : Fin 15, lam r' * φw (v4Low r') = eval w0 (linFormV uB1f) := by
          rw [Finset.sum_eq_single k₀ (fun r' _ hr' ↦ by
            simp [φw, Pi.single_eq_of_ne (v4Low_injective.ne hr')])
            (fun h' ↦ absurd (Finset.mem_univ k₀) h')]
          simp only [φw, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          field_simp [hk₀]
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
      have htr := hP_tr he_mem φw
      have hadd : φw + (w0 - φw) = w0 := by ext v; simp
      rw [hadd, ← htop_ev P hP_top w] at htr
      simpa [φw, hlin_top] using htr
    have hP_smul (w : Vertex 4 → K) :
        eval w P = (eval w (linFormV uB1f) / lam k₀) ^ dP * eval (Pi.single (v4Low k₀) 1) P :=
      (hproj w).trans (eval_smul_of_isHomogeneous_RT hP_hom _ _)
    rcases (show dP = 0 ∨ dP = 1 ∨ 2 ≤ dP by omega) with rfl | rfl | hge2
    · set α := eval (Pi.single (v4Low k₀) 1) P
      have hPC : P = C α := MvPolynomial.funext fun w ↦ by rw [hP_smul w]; simp [α]
      exact Or.inl ⟨rfl, α, fun h0 ↦ hP_ne (by rw [hPC, h0, map_zero]), hPC⟩
    · set α := eval (Pi.single (v4Low k₀) 1) P / lam k₀
      have hPlin : P = C α * linFormV uB1f := MvPolynomial.funext fun w ↦ by
        rw [hP_smul w]; simp [α]; ring
      exact Or.inr ⟨rfl, α, fun h0 ↦ hP_ne (by rw [hPlin, h0, map_zero, zero_mul]), hPlin⟩
    · exfalso
      have hev0 : eval (Pi.single (v4Low k₀) (1 : K)) P = 0 := by
        rw [MvPolynomial.eval_eq]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsd : s.sum (fun _ m ↦ m) = dP := isHomog_sum_eq_RT hP_hom (mem_support_iff.mp hs)
        have hle1 : s (v4Low k₀) ≤ 1 := (monomial_le_degreeOf (v4Low k₀) hs).trans (hP_MA (v4Low k₀))
        have hex : ∃ v ∈ s.support, v ≠ v4Low k₀ := by
          by_contra hall; push Not at hall
          have hsum : s.sum (fun _ m ↦ m) = s (v4Low k₀) := by
            rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert (v4Low k₀) s.support) (fun v hv hnot ↦ by
              have hv' : v = v4Low k₀ := (Finset.mem_insert.mp hv).resolve_right hnot
              subst hv'; exact Finsupp.notMem_support_iff.mp hnot)]
            rw [Finset.sum_eq_single (v4Low k₀)]
            · intro v hv hne; exact absurd (hall v (by rcases Finset.mem_insert.mp hv with rfl | h'; exact absurd rfl hne; exact h')) hne
            · intro h'; exact absurd (Finset.mem_insert_self _ _) h'
          omega
        obtain ⟨v, hv, hne⟩ := hex
        have hpr0 : ∏ u ∈ s.support, (Pi.single (v4Low k₀) (1 : K) : Vertex 4 → K) u ^ s u = 0 :=
          Finset.prod_eq_zero hv (by simp [Pi.single_eq_of_ne hne, zero_pow (Finsupp.mem_support_iff.mp hv)])
        rw [hpr0, mul_zero]
      exact hP_ne (MvPolynomial.funext fun w ↦ by rw [hP_smul w, hev0, mul_zero, map_zero])
  rcases hcls1 H' dH' hH'_ne hH'_hom hH'_MA hH'_top (fun he w ↦ (htrans he w).1) with
    ⟨hdH0, αH, hαH, hH'C⟩ | ⟨hdH1, αH, hαH, hH'lin⟩
  · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) with
      ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, αL, hαL, hL'lin⟩
    · refine Or.inl ⟨αH / αL, ?_⟩
      rw [hH_eq, hL_eq, hH'C, hL'C]
      have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
        rw [← map_mul, div_mul_cancel₀ _ hαL]
      rw [this]; ring
    · refine Or.inr (Or.inr ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩)
      rw [hH_eq, hL_eq, hH'C, hL'lin]
      have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
        rw [← map_mul, div_mul_cancel₀ _ hαL]
      rw [this]; ring
  · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) with
      ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, αL, hαL, hL'lin⟩
    · refine Or.inr (Or.inl ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩)
      rw [hH_eq, hL_eq, hH'lin, hL'C]
      have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
        rw [← map_mul, div_mul_cancel₀ _ hαL]
      rw [this]; ring
    · exfalso
      have hu : IsUnit (linFormV uB1f) :=
        hrel ⟨C αH, by rw [hH'lin, mul_comm]⟩ ⟨C αL, by rw [hL'lin, mul_comm]⟩
      obtain ⟨W, hW⟩ := hu.exists_right_inv
      have hev0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
      simp [linFormV] at hev0

set_option maxHeartbeats 2400000 in
/-- The `H`/`L` relation of the order induction on `topAt c₀ Q`, with the classification step as
a hypothesis `hcls`: whenever two leading forms `H`, `L` (nonzero, homogeneous, multiaffine, free of
the top slot) satisfy the cross identities `H(J_i η) L(J_j η) = H(J_j η) L(J_i η)` for all faces,
their ratio is a constant, `c λ` or `1 / (c λ)` with `λ = linFormV lv`. Then some step `(c₀, k)` of
the induction has `H = ρ λ L` or `L = ρ λ H` (the constant ratios are absorbed into `c₀`; if every
step were constant, `topAt c₀ Q = 0` would contradict the irreducibility of `Q`). This is the part of
`sing04_rtot_of_dualSpan` before `dr_pair_of_sing`, with `hcls` in place of the codimension-one
closure (`cls_of_dualSpan` gives `hcls` from a dual certificate). -/
theorem sing_ratio_of_cls [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (lv : Vertex 4 → K)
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
    ∃ (c₀ : K) (k a : ℕ) (ρ : K), 1 ≤ a ∧ 1 ≤ k ∧ ρ ≠ 0 ∧
      (∀ m < a, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0) ∧
      (∀ m < k, homogPartBT m (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c₀ Q)) = 0) ∧
      ((homogPartBT k (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c₀ Q)) =
            C ρ * linFormV lv *
              homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) ∧
          homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) ≠ 0) ∨
        (homogPartBT a (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) =
            C ρ * linFormV lv *
              homogPartBT k (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c₀ Q)) ∧
          homogPartBT k (shiftPolyBT (layU Q (x 0) (x 1) (x 2) (x 3)) (topAt c₀ Q)) ≠ 0)) := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := by
    intro m
    have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
          topProfile, show Cube.weight top4V = 4 by decide]
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        have hlt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) < 4 := by
          rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
        have hwt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) = Cube.weight (v4Low s) := by
          revert m s; decide
        simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
        have hle := Cube.CountingCompletion.weight_le (v4Low s)
        have hne4 : Cube.weight (v4Low s) ≠ 4 := wt_v4Low_ne4_RT s
        rcases (show Cube.weight (v4Low s) = 0 ∨ Cube.weight (v4Low s) = 1 ∨
            Cube.weight (v4Low s) = 2 ∨ Cube.weight (v4Low s) = 3 by omega) with hw | hw | hw | hw <;>
          simp [topProfile, hw]
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx']
    exact hAx
  have hU_all : ∀ i : Fin 5, upLimB b (lowVal Q b) i = U := by
    have hlow_eq : lowVal Q b = fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3] := by
      funext m; unfold lowVal
      have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
            topProfile, show Cube.weight top4V = 4 by decide]
        · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
          have hlt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) < 4 := by
            rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
          have hwt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) = Cube.weight (v4Low s) := by
            revert m s; decide
          simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
          have hle := Cube.CountingCompletion.weight_le (v4Low s)
          have hne4 : Cube.weight (v4Low s) ≠ 4 := wt_v4Low_ne4_RT s
          rcases (show Cube.weight (v4Low s) = 0 ∨ Cube.weight (v4Low s) = 1 ∨
              Cube.weight (v4Low s) = 2 ∨ Cube.weight (v4Low s) = 3 by omega) with hw | hw | hw | hw <;>
            simp [topProfile, hw]
      rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1]
      have hupd : update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) top4V 0 =
          topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V; · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
        · simp [hv]
      rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).2]
      have hA_ev : eval ![x 0, x 1, x 2, x 3] (allDegA Q) =
          eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hB_ev : eval ![x 0, x 1, x 2, x 3] (allDegB Q) =
          eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hd : eval (midTriple x) (allDegDisc Q) = 0 := by rw [h.hΔ, map_zero]
      simp only [allDegDisc, map_sub, map_mul] at hd
      have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
      have hmid : ![x 1, x 2, x 3] = midTriple x := by funext i; fin_cases i <;> rfl
      have hAx' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by rw [hx']; exact hAx
      rw [hA_ev, hB_ev]; rw [hA_ev] at hAx'
      show _ = -eval ![x 1, x 2, x 3] (allDegBeta Q) / eval ![x 1, x 2, x 3] (allDegAlpha Q)
      rw [hmid, div_eq_div_iff hAx' hαx]; linear_combination (-1 : K) * hd
    intro i; rw [hlow_eq]; funext v
    unfold upLimB U layU
    have hw := Cube.CountingCompletion.weight_le v
    have hwi : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
        Cube.weight v = 4 by omega) with h0 | h0 | h0 | h0 | h0
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h0, topProfile]
  have hAU : eval U (pderiv top4V Q) = 0 := by
    have h1 := eval_clearedA1 Q x hαx; rw [h.hA1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegA Q) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0; unfold U layU; rw [← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).1]; exact h0
  have hBU : eval U (killVarBT top4V Q) = 0 := by
    have h1 := eval_clearedB1 Q x hαx; rw [h.hB1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegB Q) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0; unfold U layU
    have hupd : update (topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0) top4V 0 =
        topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0 := by
      funext v; by_cases hv : v = top4V; · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
      · simp [hv]
    rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).2]; exact h0
  have hA_ne : shiftPolyBT U (pderiv top4V Q) ≠ 0 := by
    refine shiftPolyBT_ne_zero U ?_
    intro h0; have hmem : top4V ∈ Q.vars := hCQ.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem; obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hMA top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V; · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0' : (m - Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0', Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := exists_homogPartBT_ne_zero hA_ne
  set a_ord : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a_ord, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 :=
    fun m hm ↦ by by_contra hne; exact Nat.find_min hexA hm hne
  have ha1 : 1 ≤ a_ord := by
    by_contra hlt; have ha0' : a_ord = 0 := by omega
    apply hLa_ne; rw [ha0']; exact homogPart_zero_shift_eq_zero_RT _ U hAU
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v _).trans ((degreeOf_shiftPolyBT_le_RT U _ v).trans
      ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans
      ((degreeOf_shiftPolyBT_le_RT U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  -- Find a step `(c₀, k)` where `H c₀ k = C ρ * linFormV lv * L` or `L = C ρ * linFormV lv * H c₀ k`!
  -- (If every step gave `H c₀ k = C α * L`, then `topAt c₀ Q = 0`, contradicting `Irreducible Q`!)
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) : PowerSeries.coeff 0 (f η i w) = U w := by
    have h1 := congrFun (coeff_zero_offUpSer Q b η i) w; dsimp only [f]; rw [h1, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) : (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i :=
    funext fun w ↦ coeff_one_upSer Q b hreg η i w
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η (fun m hm ↦ absurd hm (hreg m)) i j
  have hex_P1 : ∃ (c₀ : K) (k : ℕ) (ρ : K), 1 ≤ k ∧ ρ ≠ 0 ∧
      (∀ m < k, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0) ∧
      (homogPartBT k (shiftPolyBT U (topAt c₀ Q)) = C ρ * linFormV lv * L ∨
       L = C ρ * linFormV lv * homogPartBT k (shiftPolyBT U (topAt c₀ Q))) := by
    by_contra hno
    push Not at hno
    have hind : ∀ n : ℕ, ∃ c₀ : K, ∀ m < n, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0 := by
      intro n
      induction n with
      | zero => exact ⟨0, fun m hm ↦ by omega⟩
      | succ n ih =>
        obtain ⟨c₀, hc₀⟩ := ih
        set H := homogPartBT n (shiftPolyBT U (topAt c₀ Q))
        by_cases hH0 : H = 0
        · refine ⟨c₀, fun m hm ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
          · exact hc₀ m hlt
          · exact hH0
        · have hn1 : 1 ≤ n := by
            by_contra hlt; have hn0 : n = 0 := by omega
            apply hH0; dsimp only [H]; rw [hn0]; apply homogPart_zero_shift_eq_zero_RT
            simp [topAt, hAU, hBU]
          have hH_hom : H.IsHomogeneous n := homogPartBT_isHomogeneous n _
          have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
            refine (degreeOf_homogPartBT_le n v _).trans ((degreeOf_shiftPolyBT_le_RT U _ v).trans ?_)
            unfold topAt
            refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
            exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
          have hH_top : H.degreeOf top4V = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le n top4V _).trans
              ((degreeOf_shiftPolyBT_le_RT U _ top4V).trans ?_))
            unfold topAt
            refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
            exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add]; exact le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
          have hpairHL (i j : Fin 5) (η' : Vertex 5 → K) :
              eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) L =
                eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) L := by
            have h1 := lowestPart_degSlope_order Q c₀ U n a_ord hc₀ hAmin (f η' i) (f η' j)
              (hf0 η' i) (hf0 η' j) (hser η' i j)
            rw [hf1 η' i, hf1 η' j] at h1
            exact h1
          rcases hcls H L n a_ord hH_hom hL_hom hH0 hLa_ne hH_MA hL_MA hH_top hL_top hpairHL with
            ⟨cc, hHL_eq⟩ | ⟨cc, hcc0, hHeq⟩ | ⟨cc, hcc0, hLeq'⟩
          · have hcc0 : cc ≠ 0 := by
              rintro rfl; apply hH0; rw [hHL_eq, C_0, zero_mul]
            have hna : n = a_ord := by
              have h2 : (C cc * L).IsHomogeneous a_ord := hL_hom.C_mul cc
              rw [← hHL_eq] at h2
              exact hH_hom.inj_right h2 hH0
            refine ⟨c₀ - cc, fun m hm ↦ ?_⟩
            have htop_eq : topAt (c₀ - cc) Q = topAt c₀ Q - C cc * pderiv top4V Q := by
              unfold topAt; rw [map_sub]; ring
            have hsh_eq : shiftPolyBT U (topAt (c₀ - cc) Q) =
                shiftPolyBT U (topAt c₀ Q) - C cc * shiftPolyBT U (pderiv top4V Q) := by
              rw [htop_eq]; simp [shiftPolyBT]
            have hhom_sub (F₁ F₂ : MvPolynomial (Vertex 4) K) (m' : ℕ) :
                homogPartBT m' (F₁ - C cc * F₂) = homogPartBT m' F₁ - C cc * homogPartBT m' F₂ := by
              ext s; simp only [coeff_homogPartBT, coeff_sub, coeff_C_mul]; split_ifs <;> simp
            rw [hsh_eq, hhom_sub]
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
            · rw [hc₀ m hlt, hAmin m (hna ▸ hlt), mul_zero, sub_zero]
            · change H - C cc * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0
              rw [hna, hHL_eq]; change C cc * L - C cc * L = 0; rw [sub_self]
          · exfalso
            exact (hno c₀ n cc hn1 hcc0 hc₀).1 hHeq
          · exfalso
            have hLeq : L = C cc⁻¹ * linFormV lv * H := by
              rw [mul_assoc, ← hLeq', ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcc0, C_1, one_mul]
            exact (hno c₀ n cc⁻¹ hn1 (inv_ne_zero hcc0) hc₀).2 hLeq
    obtain ⟨c₀, hc₀⟩ := hind 17
    have hsh0 : shiftPolyBT U (topAt c₀ Q) = 0 := by
      ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have htd : (shiftPolyBT U (topAt c₀ Q)).totalDegree ≤ 16 := by
        unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun t ht ↦ ?_
        have hdeg_le (v : Vertex 4) : t v ≤ 1 := by
          have hma_t : (shiftPolyBT U (topAt c₀ Q)).degreeOf v ≤ 1 := by
            refine (degreeOf_shiftPolyBT_le_RT U _ v).trans ?_
            unfold topAt
            refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
            exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
          exact (monomial_le_degreeOf v ht).trans hma_t
        have hsum : t.sum (fun _ k ↦ k) ≤ ∑ _v : Vertex 4, (1 : ℕ) := by
          rw [Finsupp.sum]
          exact (Finset.sum_le_sum fun v _ ↦ hdeg_le v).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
        have hcard : (∑ _v : Vertex 4, (1 : ℕ)) = 16 := by decide
        omega
      by_cases hlt : s.sum (fun _ k ↦ k) < 17
      · have h1 := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff s) (hc₀ _ hlt)
        rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      · by_contra hne; have := le_totalDegree (mem_support_iff.mpr hne); omega
    have htop0 : topAt c₀ Q = 0 := by by_contra hne; exact shiftPolyBT_ne_zero U hne hsh0
    have hQ_fac : Q = (X top4V - C c₀) * pderiv top4V Q := by
      have h1 := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
      have h2 : killVarBT top4V Q = -(C c₀ * pderiv top4V Q) := eq_neg_of_add_eq_zero_left htop0
      rw [h2] at h1; linear_combination h1
    rcases hCQ.irreducible.isUnit_or_isUnit hQ_fac with hu | hu
    · obtain ⟨W, hW⟩ := hu.exists_right_inv
      have hev := congrArg (MvPolynomial.eval (fun _ : Vertex 4 ↦ c₀)) hW; simp at hev
    · obtain ⟨α, _, heq⟩ := isUnit_iff_eq_C_RT hu
      have hQ_bot : Q.degreeOf bot4V = 0 := by
        rw [hQ_fac, heq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le bot4V _ _).trans ?_)
        rw [degreeOf_C, add_zero]
        exact (degreeOf_sub_le bot4V _ _).trans (max_le (by rw [degreeOf_X, if_neg (by decide)]) (by simp))
      have hmem : bot4V ∈ Q.vars := hCQ.fullSupport bot4V
      rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
      obtain ⟨s, hs, hpos⟩ := hmem
      exact Finsupp.mem_support_iff.mp hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hQ_bot))
  obtain ⟨c₀, k, ρ, hk1, hρ, hk_lt, hHL⟩ := hex_P1
  refine ⟨c₀, k, a_ord, ρ, ha1, hk1, hρ, hAmin, hk_lt, ?_⟩
  rcases hHL with h1 | h1
  · exact Or.inl ⟨h1, hLa_ne⟩
  · refine Or.inr ⟨h1, fun h0 ↦ hLa_ne ?_⟩
    change L = 0
    rw [h1, h0, mul_zero]

/-- **`midProf` translation invariance of the lowest part `Dr`** (copied from the proof of
`dr_eq_sub_pow_of_kill_03` in `World2S2ZSingTwo03Close`). -/
theorem dr_trans_RT [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (x : Fin 4 → K) (δ : Fin 3 → K) (w : Vertex 4 → K) :
    eval (w + midProf δ) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval w (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  set r := globalMinOrderBT hCQ
  set m := midTriple x
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))
  -- `shiftPolyBT (midProf m + midProf δ) (botTopDisc Q)` has vanishing parts `< r`, so its `r`-th part equals `Dr`!
  -- Even simpler: `t ↦ eval (t • w + midProf δ) (shiftPolyBT (midProf m) ...)`!
  -- For ANY `t : K`, `eval (t • (w + midProf δ)) (shiftPolyBT (midProf m) D)` vs `eval (t • w) (shiftPolyBT (midProf (m + t • δ)) D)`:
  have h1 : ∀ (m' : Fin 3 → K) (w' : Vertex 4 → K),
      eval w' (homogPartBT r (shiftPolyBT (midProf m') (botTopDisc Q))) =
        eval w' (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))) → True := fun _ _ _ ↦ trivial
  -- Direct polynomial identity: `shiftPolyBT (midProf δ) Dr = Dr`!
  -- Prove via `eval (w + midProf (t • δ)) (homogPartBT r ...)`?
  -- Wait: for fixed `w, δ`, consider `f(s, t) := eval (s • w + t • midProf δ) (shiftPolyBT (midProf m) (botTopDisc Q))`.
  -- Since `midProf m + t • midProf δ = midProf (m + t • δ)` and `homogPartBT k (shiftPolyBT (midProf (m + t • δ)) D) = 0`
  -- for all `k < r`, `s ↦ f(s, t)` vanishes to order `r` at `s = 0` for EVERY `t : K`!
  -- Therefore in the 2-variable polynomial `F(S, T) = f(S, T)`, EVERY term `S^a T^b` with `a < r` vanishes!
  -- Taking the total-degree-`r` homogeneous part `eval (S • w + T • midProf δ) Dr`:
  -- its terms `S^a T^{r-a}` with `a < r` MUST ALL VANISH — leaving ONLY `S^r * eval w Dr`!
  -- Setting `S = 1, T = 1` gives `eval (w + midProf δ) Dr = eval w Dr`!
  set P := shiftPolyBT (midProf m) (botTopDisc Q)
  let Q2 : MvPolynomial (Fin 2) K :=
    aeval (fun v : Vertex 4 ↦ C (w v) * X 0 + C (midProf δ v) * X 1) P
  have hQ2_eval (s t : K) : eval ![s, t] Q2 = eval (s • w + t • midProf δ) P := by
    dsimp only [Q2]
    rw [eval_aeval_RT]
    refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
    simp; ring
  have hvan_s (t : K) : ∀ a < r,
      (aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v)) P).coeff a = 0 := by
    intro a ha
    set m' : Fin 3 → K := m + t • δ
    have hm_eq : midProf m + t • midProf δ = midProf m' := by
      funext v
      have hle := Cube.CountingCompletion.weight_le v
      have hwf := weightFin5_eq_RT v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with hw | hw | hw | hw | hw <;>
        simp [midProf, m', hwf, hw]
    have hsh_eq : aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v)) P =
        aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X) (shiftPolyBT (midProf m') (botTopDisc Q)) := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun s _ ↦ ?_)
      change Polynomial.eval s _ = Polynomial.eval s _
      rw [eval_poly_aeval_RT, eval_poly_aeval_RT]
      have hL_f : (fun v : Vertex 4 ↦ Polynomial.eval s (Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v))) =
          s • w + t • midProf δ := funext fun v ↦ by simp; ring
      have hR_f : (fun v : Vertex 4 ↦ Polynomial.eval s (Polynomial.C (w v) * Polynomial.X)) =
          s • w := funext fun v ↦ by simp; ring
      rw [hL_f, hR_f]
      simp only [P, shiftPolyBT_eq_aeval_RT, eval_aeval_RT]
      have hf1 : (fun v ↦ eval (s • w + t • midProf δ) (X v + C (midProf m v))) = s • w + midProf m' := by
        funext v; simp [← hm_eq]; ring
      have hf2 : (fun v ↦ eval (s • w) (X v + C (midProf m' v))) = s • w + midProf m' := by
        funext v; simp
      rw [hf1, hf2]
    rw [hsh_eq, coeff_aeval_C_mul_X_RT, homogPartBT_lt_globalMinOrderBT_eq_zero hCQ ha m', map_zero]
  -- Therefore EVERY monomial `X 0 ^ a * X 1 ^ b` in `Q2` with `a < r` has coefficient `0`!
  have hQ2_coeff_zero (a b : ℕ) (ha : a < r) : Q2.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
    -- Specialize `X 1 ↦ C t` in `Q2`: its `X 0 ^ a` coeff is `∑_b Q2.coeff(a,b) * t^b = 0` for all `t`!
    let polyT : Polynomial K :=
      ∑ s ∈ Q2.support.filter (fun s ↦ s 0 = a), Polynomial.C (Q2.coeff s) * Polynomial.X ^ s 1
    have hpolyT_ev (t : K) : Polynomial.eval t polyT = 0 := by
      have h1 : (aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v)) P) =
          aeval ![Polynomial.X, Polynomial.C t] Q2 := by
        dsimp only [Q2]; rw [aeval_aeval_poly_RT]
        refine congrArg (fun f ↦ aeval f P) (_root_.funext fun v ↦ ?_)
        simp only [map_add, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
      have h2 := hvan_s t a ha
      rw [h1] at h2
      have hcoeff_ev : (aeval ![Polynomial.X, Polynomial.C t] Q2).coeff a = Polynomial.eval t polyT := by
        dsimp only [polyT]; simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        conv_lhs => rw [Q2.as_sum]
        rw [map_sum, Polynomial.finsetSum_coeff, ← Finset.sum_filter_add_sum_filter_not Q2.support (fun s ↦ s 0 = a)]
        have hzero_not : ∑ s ∈ Q2.support.filter (fun s ↦ ¬ s 0 = a),
            (aeval ![Polynomial.X, Polynomial.C t] (monomial s (Q2.coeff s))).coeff a = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hne : s 0 ≠ a := (Finset.mem_filter.mp hs).2
          rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
          have hpr : ∏ i ∈ s.support, (![Polynomial.X, Polynomial.C t] i) ^ s i =
              Polynomial.X ^ s 0 * Polynomial.C (t ^ s 1) := by
            rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
              rw [Finsupp.notMem_support_iff.mp hnot, pow_zero])]
            rw [Fin.prod_univ_two]; simp [map_pow]
          rw [hpr, mul_comm (Polynomial.X ^ s 0), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
          simp [Ne.symm hne]
        rw [hzero_not, add_zero]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have heq : s 0 = a := (Finset.mem_filter.mp hs).2
        rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
        have hpr : ∏ i ∈ s.support, (![Polynomial.X, Polynomial.C t] i) ^ s i =
            Polynomial.X ^ s 0 * Polynomial.C (t ^ s 1) := by
          rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
            rw [Finsupp.notMem_support_iff.mp hnot, pow_zero])]
          rw [Fin.prod_univ_two]; simp [map_pow]
        rw [hpr, mul_comm (Polynomial.X ^ s 0), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, if_pos heq.symm]
      rw [← hcoeff_ev]; exact h2
    have hpolyT_0 : polyT = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun t _ ↦ hpolyT_ev t)
    have hc_b := congrArg (fun f : Polynomial K ↦ f.coeff b) hpolyT_0
    rw [Polynomial.coeff_zero] at hc_b
    dsimp only [polyT] at hc_b
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc_b
    by_cases hmem : Finsupp.single 0 a + Finsupp.single 1 b ∈ Q2.support.filter (fun s ↦ s 0 = a)
    · rw [Finset.sum_eq_single (Finsupp.single 0 a + Finsupp.single 1 b)] at hc_b
      · simp [Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at hc_b; exact hc_b
      · intro s hs hne
        have hs0 : s 0 = a := (Finset.mem_filter.mp hs).2
        have hs1 : s 1 ≠ b := fun h1 ↦ hne (by
          ext i; fin_cases i
          · simp [hs0]
          · simp [h1])
        simp [Ne.symm hs1]
      · intro hnot; exact absurd hmem hnot
    · exact notMem_support_iff.mp fun h ↦ hmem (Finset.mem_filter.mpr ⟨h, by
        simp [Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]⟩)
  -- Now compare the `s^r` coefficient of `Q2(s, s)` (`= eval (w + midProf δ) Dr`) with `Q2.coeff (r, 0)` (`= eval w Dr`)!
  have hdiag_coeff :
      (aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) Q2).coeff r =
        Q2.coeff (Finsupp.single 0 r) := by
    conv_lhs => rw [Q2.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm (s : Fin 2 →₀ ℕ) (hs : s ∈ Q2.support) :
        (aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) (monomial s (Q2.coeff s))).coeff r =
          if s = Finsupp.single 0 r then Q2.coeff (Finsupp.single 0 r) else 0 := by
      rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
      have hpr : ∏ i ∈ s.support, (Polynomial.X : Polynomial K) ^ s i = Polynomial.X ^ (s 0 + s 1) := by
        rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]), Fin.prod_univ_two, ← pow_add]
      rw [hpr, Polynomial.coeff_C_mul_X_pow]
      by_cases hsr : s = Finsupp.single 0 r
      · subst hsr; simp
      · rw [if_neg hsr]
        by_cases hsum : s 0 + s 1 = r
        · rw [if_pos hsum.symm]
          have hlt : s 0 < r := by
            by_contra hge
            have h0 : s 0 = r := by omega
            have h1 : s 1 = 0 := by omega
            exact hsr (by ext i; fin_cases i <;> simp [h0, h1])
          have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
            ext i; fin_cases i <;> simp
          rw [hs_eq]; exact hQ2_coeff_zero (s 0) (s 1) hlt
        · rw [if_neg (Ne.symm hsum)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.single 0 r ∈ Q2.support
    · rw [Finset.sum_eq_single (Finsupp.single 0 r)]
      · simp
      · intro s _ hne; simp [hne]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero (fun s hs ↦ if_neg (fun (h : s = Finsupp.single 0 r) ↦ hmem (h ▸ hs))),
        notMem_support_iff.mp hmem]
  have hdiag_eval (y : Vertex 4 → K) :
      (aeval (fun v : Vertex 4 ↦ Polynomial.C (y v) * Polynomial.X) P).coeff r = eval y Dr :=
    coeff_aeval_C_mul_X_RT y r P
  have hLHS : aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) Q2 =
      aeval (fun v : Vertex 4 ↦ Polynomial.C ((w + midProf δ) v) * Polynomial.X) P := by
    dsimp only [Q2]; rw [aeval_aeval_poly_RT]
    refine congrArg (fun f ↦ aeval f P) (funext fun v ↦ ?_)
    simp [Polynomial.algebraMap_eq, add_mul]
  have hRHS : Q2.coeff (Finsupp.single 0 r) = eval w Dr := by
    rw [← hdiag_eval w]
    have h1 : aeval ![Polynomial.X, (0 : Polynomial K)] Q2 =
        aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X) P := by
      dsimp only [Q2]; rw [aeval_aeval_poly_RT]
      refine congrArg (fun f ↦ aeval f P) (_root_.funext fun v ↦ ?_)
      simp only [map_add, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, add_zero]
    rw [← h1]
    conv_rhs => rw [Q2.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm (s : Fin 2 →₀ ℕ) :
        (aeval ![Polynomial.X, (0 : Polynomial K)] (monomial s (Q2.coeff s))).coeff r =
          if s = Finsupp.single 0 r then Q2.coeff (Finsupp.single 0 r) else 0 := by
      rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
      have hpr : ∏ i ∈ s.support, (![Polynomial.X, (0 : Polynomial K)] i) ^ s i =
          Polynomial.X ^ s 0 * (0 : Polynomial K) ^ s 1 := by
        rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]), Fin.prod_univ_two]; simp
      rw [hpr]
      by_cases h1' : s 1 = 0
      · rw [h1', pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
        by_cases h0' : s 0 = r
        · have hs_eq : s = Finsupp.single 0 r := by ext i; fin_cases i <;> simp [h0', h1']
          subst hs_eq; simp
        · have hs_ne : s ≠ Finsupp.single 0 r := fun h ↦ h0' (by rw [h]; simp)
          simp [Ne.symm h0', hs_ne]
      · rw [zero_pow h1', mul_zero, mul_zero, Polynomial.coeff_zero]
        have hs_ne : s ≠ Finsupp.single 0 r := fun h ↦ h1' (by rw [h]; simp)
        simp [hs_ne]
    simp_rw [hterm]
    by_cases hmem : Finsupp.single 0 r ∈ Q2.support
    · rw [Finset.sum_eq_single (Finsupp.single 0 r)]
      · simp
      · intro s _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero (fun s hs ↦ if_neg (fun (h : s = Finsupp.single 0 r) ↦ hmem (h ▸ hs))),
        notMem_support_iff.mp hmem]
  rw [← hdiag_eval (w + midProf δ), ← hLHS, hdiag_coeff, hRHS]

set_option maxHeartbeats 600000 in
/-- **15-Line Vanishing of `[singV p ^ r] D_r` when `c p = 0` (Self-Contained, Zero `N1Close` Import!):**
along the ray `t • Pi.single (singV p) 1`, subtracting `eval_poleW0_pderiv_eq_zero_of_sing` from
`c p = 0` yields `b₁ + φ a₁ = 0` and `d₁ + φ g₁ = 0`, so `botTopDisc Q` vanishes identically along
that ray! -/
theorem coeff_single_singV_eq_zero_of_singT_RT [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (p : Fin 4) (hcp : eval (splitProfX Q x) (pderiv (singV p) Q) = 0) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1
    (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).coeff
      (Finsupp.single (singV p) r) = 0 := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set r := globalMinOrderBT hCQ
  set m := midTriple x
  set φ := x4Val Q x
  have hpole : eval (poleW0 Q x) (pderiv (singV p) Q) = 0 :=
    eval_poleW0_pderiv_eq_zero_of_sing h.hQ h.hΔ h.hW0 h.hW0R h.hSing hαx (singV p)
  -- Decompose `Q` in `(bot4V, top4V)`: `C11, C10, C01, C00` depend ONLY on middle vertices!
  let C11 := botTopC11 Q; let C10 := botTopC10 Q; let C01 := botTopC01 Q; let C00 := botTopC00 Q
  have hQ_dec : Q = C00 + X bot4V * C10 + X top4V * C01 + X bot4V * X top4V * C11 := by
    have h1 := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
    have h2 := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V))
    have h3 := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
    dsimp only [C00, C01, C10, C11, botTopC00, botTopC01, botTopC10, botTopC11]
    rw [h2, h3] at h1; linear_combination h1
  have hpd_Q : pderiv (singV p) Q =
      pderiv (singV p) C00 + X bot4V * pderiv (singV p) C10 +
        X top4V * pderiv (singV p) C01 + X bot4V * X top4V * pderiv (singV p) C11 := by
    have hnb : bot4V ≠ singV p := (by decide : ∀ q : Fin 4, bot4V ≠ singV q) p
    have hnt : top4V ≠ singV p := (by decide : ∀ q : Fin 4, top4V ≠ singV q) p
    conv_lhs => rw [hQ_dec]
    simp [map_add, pderiv_mul, pderiv_X, hnb, hnb.symm, hnt, hnt.symm]
  -- Evaluate `pderiv (singV p) C_{ij}` at `midProf m` (since `C_{ij}` do not depend on `bot4V, top4V`!):
  have hdeg11 := botTopC11_deg_bot_top hMA
  have hdeg10 := botTopC10_deg_bot_top hMA
  have hdeg01 := botTopC01_deg_bot_top hMA
  have hdeg00 := botTopC00_deg_bot_top Q
  have hev_mid (F : MvPolynomial (Vertex 4) K) (hb : F.degreeOf bot4V = 0) (ht : F.degreeOf top4V = 0)
      (y : Vertex 4 → K) (hmid_y : ∀ v, v ≠ bot4V → v ≠ top4V → y v = midProf m v) :
      eval y F = eval (midProf m) F := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvb : v = bot4V
    · subst hvb; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hb), pow_zero, pow_zero]
    · by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq ht), pow_zero, pow_zero]
      · rw [hmid_y v hvb hvt]
  have hsp_mid (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) : splitProfX Q x v = midProf m v := by
    unfold splitProfX layerProfileLower splitTuple midProf
    have hle := Cube.CountingCompletion.weight_le v
    have hwf := weightFin5_eq_RT v
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_weight_zero_RT v h0)
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_weight_four_RT v h4)
    rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with hw | hw | hw <;>
      simp [hwf, hw, m, midTriple]
  have hpw_mid (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) : poleW0 Q x v = midProf m v := by
    unfold poleW0 splitProfX layerProfileLower splitTuple midProf
    have hle := Cube.CountingCompletion.weight_le v
    have hwf := weightFin5_eq_RT v
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_weight_zero_RT v h0)
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_weight_four_RT v h4)
    rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with hw | hw | hw <;>
      simp [hwf, hw, m, midTriple, xShift0]
  have hsp_bot : splitProfX Q x bot4V = x 0 := by
    simp [splitProfX, layerProfileLower, splitTuple, show Cube.weight bot4V = 0 by decide]
  have hsp_top : splitProfX Q x top4V = φ := by
    simp [splitProfX, layerProfileLower, splitTuple, φ, show Cube.weight top4V = 4 by decide]
  have hpw_bot : poleW0 Q x bot4V = -eval m (allDegGamma Q) / eval m (allDegAlpha Q) := by
    simp [poleW0, splitProfX, layerProfileLower, splitTuple, xShift0, m, show Cube.weight bot4V = 0 by decide]; ring
  have hpw_top : poleW0 Q x top4V = φ := by
    simp [poleW0, splitProfX, layerProfileLower, splitTuple, φ, x4Val, midTriple_xShift0,
      show Cube.weight top4V = 4 by decide]
  set α := eval (midProf m) C11; set β := eval (midProf m) C10
  set γ := eval (midProf m) C01; set δ := eval (midProf m) C00
  set a₁ := eval (midProf m) (pderiv (singV p) C11); set b₁ := eval (midProf m) (pderiv (singV p) C10)
  set g₁ := eval (midProf m) (pderiv (singV p) C01); set d₁ := eval (midProf m) (pderiv (singV p) C00)
  have hpd_deg (F : MvPolynomial (Vertex 4) K) (hb : F.degreeOf bot4V = 0) (ht : F.degreeOf top4V = 0) :
      (pderiv (singV p) F).degreeOf bot4V = 0 ∧ (pderiv (singV p) F).degreeOf top4V = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ bot4V F).trans_eq hb),
     Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V F).trans_eq ht)⟩
  have heq_sp : d₁ + x 0 * b₁ + φ * g₁ + x 0 * φ * a₁ = 0 := by
    have h1 := hcp; rw [hpd_Q] at h1
    simp only [map_add, map_mul, eval_X, hsp_bot, hsp_top] at h1
    rw [hev_mid _ (hpd_deg C00 hdeg00.1 hdeg00.2).1 (hpd_deg C00 hdeg00.1 hdeg00.2).2 _ hsp_mid,
      hev_mid _ (hpd_deg C10 hdeg10.1 hdeg10.2).1 (hpd_deg C10 hdeg10.1 hdeg10.2).2 _ hsp_mid,
      hev_mid _ (hpd_deg C01 hdeg01.1 hdeg01.2).1 (hpd_deg C01 hdeg01.1 hdeg01.2).2 _ hsp_mid,
      hev_mid _ (hpd_deg C11 hdeg11.1 hdeg11.2).1 (hpd_deg C11 hdeg11.1 hdeg11.2).2 _ hsp_mid] at h1
    exact h1
  have heq_pw : d₁ + (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) * b₁ + φ * g₁ +
      (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) * φ * a₁ = 0 := by
    have h1 := hpole; rw [hpd_Q] at h1
    simp only [map_add, map_mul, eval_X, hpw_bot, hpw_top] at h1
    rw [hev_mid _ (hpd_deg C00 hdeg00.1 hdeg00.2).1 (hpd_deg C00 hdeg00.1 hdeg00.2).2 _ hpw_mid,
      hev_mid _ (hpd_deg C10 hdeg10.1 hdeg10.2).1 (hpd_deg C10 hdeg10.1 hdeg10.2).2 _ hpw_mid,
      hev_mid _ (hpd_deg C01 hdeg01.1 hdeg01.2).1 (hpd_deg C01 hdeg01.1 hdeg01.2).2 _ hpw_mid,
      hev_mid _ (hpd_deg C11 hdeg11.1 hdeg11.2).1 (hpd_deg C11 hdeg11.1 hdeg11.2).2 _ hpw_mid] at h1
    exact h1
  have hdx_ne : x 0 - (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) ≠ 0 := by
    have hA_ev : eval x (allDegA Q) = eval m (allDegAlpha Q) * x 0 + eval m (allDegGamma Q) := by
      have hs : (x ∘ Fin.succ) = m := _root_.funext fun i ↦ by fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
    intro h0; apply hAx; rw [hA_ev]
    have h1 : eval m (allDegAlpha Q) * (x 0 - (-eval m (allDegGamma Q) / eval m (allDegAlpha Q))) = 0 := by
      rw [h0, mul_zero]
    field_simp [hαx] at h1; linear_combination h1
  have hb1_eq : b₁ + φ * a₁ = 0 :=
    (mul_eq_zero.mp (show (x 0 - (-eval m (allDegGamma Q) / eval m (allDegAlpha Q))) * (b₁ + φ * a₁) = 0 by
      linear_combination heq_sp - heq_pw)).resolve_left hdx_ne
  have hd1_eq : d₁ + φ * g₁ = 0 := by linear_combination heq_sp - x 0 * hb1_eq
  -- Compute `(α, β, γ, δ) = (allDegAlpha, allDegBeta, allDegGamma, allDegDelta)` at `m` directly!
  have hY_eq (m₀ : K) : topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0 = update (midProf m) bot4V m₀ := by
    funext w
    by_cases hwb : w = bot4V
    · subst hwb; simp [topProfile, show Cube.weight (bot4V : Vertex 4) = 0 by decide]
    · rw [update_of_ne hwb]; unfold topProfile midProf
      have h0 : Cube.weight w ≠ 0 := fun h0 ↦ hwb (eq_bot4V_of_weight_zero_RT w h0)
      have hle := Cube.CountingCompletion.weight_le w
      have hwf := weightFin5_eq_RT w
      rcases (show Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
          Cube.weight w = 4 by omega) with hc | hc | hc | hc <;>
        simp [hwf, hc]
  have hA_m0 (m₀ : K) : eval (update (midProf m) bot4V m₀) (pderiv top4V Q) =
      eval m (allDegAlpha Q) * m₀ + eval m (allDegGamma Q) := by
    rw [← hY_eq, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA m₀ (m 0) (m 1) (m 2)).1]
    have hs' : ((![m₀, m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := _root_.funext fun i ↦ by fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs']; rfl
  have hB_m0 (m₀ : K) : eval (update (midProf m) bot4V m₀) (killVarBT top4V Q) =
      eval m (allDegBeta Q) * m₀ + eval m (allDegDelta Q) := by
    have htop0 : update (topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0) top4V 0 =
        topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
      · rw [update_of_ne hv]
    rw [← hY_eq, eval_killVarBT, htop0, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA m₀ (m 0) (m 1) (m 2)).2]
    have hs' : ((![m₀, m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := _root_.funext fun i ↦ by fin_cases i <;> rfl
    simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs']; rfl
  have hA_dec (m₀ : K) : eval (update (midProf m) bot4V m₀) (pderiv top4V Q) = γ + m₀ * α := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
    conv_lhs => rw [hdec]
    simp only [map_add, map_mul, eval_X, update_self]
    rw [hev_mid (killVarBT bot4V (pderiv top4V Q)) hdeg01.1 hdeg01.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _),
      hev_mid (pderiv bot4V (pderiv top4V Q)) hdeg11.1 hdeg11.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _)]
    dsimp only [γ, α, C01, C11, botTopC01, botTopC11]
  have hB_dec (m₀ : K) : eval (update (midProf m) bot4V m₀) (killVarBT top4V Q) = δ + m₀ * β := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V))
    conv_lhs => rw [hdec]
    simp only [map_add, map_mul, eval_X, update_self]
    rw [hev_mid (killVarBT bot4V (killVarBT top4V Q)) hdeg00.1 hdeg00.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _),
      hev_mid (pderiv bot4V (killVarBT top4V Q)) hdeg10.1 hdeg10.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _)]
    dsimp only [δ, β, C00, C10, botTopC00, botTopC10]
  have hγ_eq : γ = eval m (allDegGamma Q) := by
    have h0 := (hA_dec 0).symm.trans (hA_m0 0); linear_combination h0
  have hα_eq : α = eval m (allDegAlpha Q) := by
    have h1 := (hA_dec 1).symm.trans (hA_m0 1); linear_combination h1 - hγ_eq
  have hδ_eq : δ = eval m (allDegDelta Q) := by
    have h0 := (hB_dec 0).symm.trans (hB_m0 0); linear_combination h0
  have hβ_eq : β = eval m (allDegBeta Q) := by
    have h1 := (hB_dec 1).symm.trans (hB_m0 1); linear_combination h1 - hδ_eq
  have hβ_φ : β + φ * α = 0 := by
    rw [hβ_eq, hα_eq]
    change eval m (allDegBeta Q) + (-(eval m (allDegBeta Q)) / eval m (allDegAlpha Q)) * eval m (allDegAlpha Q) = 0
    field_simp [hαx]; ring
  have hδ_φ : δ + φ * γ = 0 := by
    have hd : eval m (allDegDisc Q) = 0 := by rw [h.hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq] at hd
    have h1 : α * (δ + φ * γ) = 0 := by linear_combination hd + γ * hβ_φ
    exact (mul_eq_zero.mp h1).resolve_left (hα_eq.symm ▸ hαx)
  -- Therefore `eval (midProf m + t • Pi.single (singV p) 1) (botTopDisc Q) = 0` for EVERY `t : K`!
  have hray_zero (t : K) : eval (t • (Pi.single (singV p) (1 : K) : Vertex 4 → K))
      (shiftPolyBT (midProf m) (botTopDisc Q)) = 0 := by
    have hshift (F : MvPolynomial (Vertex 4) K) (hF1 : F.degreeOf (singV p) ≤ 1) :
        eval (t • (Pi.single (singV p) (1 : K) : Vertex 4 → K)) (shiftPolyBT (midProf m) F) =
          eval (midProf m) F + t * eval (midProf m) (pderiv (singV p) F) := by
      rw [shiftPolyBT_eq_aeval_RT, eval_aeval_RT]
      have hupd : (fun v ↦ eval (t • (Pi.single (singV p) (1 : K) : Vertex 4 → K)) (X v + C (midProf m v))) =
          update (midProf m) (singV p) (midProf m (singV p) + t) := by
        funext v; by_cases hv : v = singV p
        · subst hv; simp [Pi.smul_apply, Pi.single_eq_same, update_self]; ring
        · simp [Pi.smul_apply, Pi.single_eq_of_ne hv, update_of_ne hv]
      rw [hupd]
      conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := singV p) hF1]
      conv_rhs => arg 1; rw [eq_killVarBT_add_X_mul_pderiv (v := singV p) hF1]
      have hk_eq (G : MvPolynomial (Vertex 4) K) (hG0 : G.degreeOf (singV p) = 0) :
          eval (update (midProf m) (singV p) (midProf m (singV p) + t)) G = eval (midProf m) G := by
        rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
        refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v = singV p
        · subst hv; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (singV p) hs).trans_eq hG0), pow_zero, pow_zero]
        · simp [hv]
      simp only [map_add, map_mul, eval_X, update_self]
      rw [hk_eq (killVarBT (singV p) F) (degreeOf_killVarBT_self _ _),
        hk_eq (pderiv (singV p) F) (degreeOf_pderiv_self_eq_zero_bt hF1)]
      ring
    have hsh_D : shiftPolyBT (midProf m) (botTopDisc Q) =
        shiftPolyBT (midProf m) C11 * shiftPolyBT (midProf m) C00 -
          shiftPolyBT (midProf m) C10 * shiftPolyBT (midProf m) C01 := by
      unfold botTopDisc shiftPolyBT; simp [C11, C00, C10, C01]
    rw [hsh_D, map_sub, map_mul, map_mul,
      hshift C11 (by exact (pderiv_degreeOf_le_bt _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))),
      hshift C00 (by exact (degreeOf_killVarBT_le _ _ _).trans ((degreeOf_killVarBT_le _ _ _).trans (hMA _))),
      hshift C10 (by exact (pderiv_degreeOf_le_bt _ _ _).trans ((degreeOf_killVarBT_le _ _ _).trans (hMA _))),
      hshift C01 (by exact (degreeOf_killVarBT_le _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _)))]
    change (α + t * a₁) * (δ + t * d₁) - (β + t * b₁) * (γ + t * g₁) = 0
    linear_combination (α + t * a₁) * (hδ_φ + t * hd1_eq) - (γ + t * g₁) * (hβ_φ + t * hb1_eq)
  -- Extract coefficient of `t ^ r`:
  set qP : Polynomial K :=
    aeval (fun v : Vertex 4 ↦ Polynomial.C ((Pi.single (singV p) (1 : K) : Vertex 4 → K) v) * Polynomial.X)
      (shiftPolyBT (midProf m) (botTopDisc Q))
  have hqP_0 : qP = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun t _ ↦ by
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, eval_poly_aeval_RT]
    have hf : (fun v : Vertex 4 ↦ Polynomial.eval t (Polynomial.C ((Pi.single (singV p) (1 : K) : Vertex 4 → K) v) * Polynomial.X)) =
        t • (Pi.single (singV p) (1 : K) : Vertex 4 → K) := _root_.funext fun v ↦ by simp; ring
    rw [hf, hray_zero t])
  have hcoeff_r : qP.coeff r =
      (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))).coeff (Finsupp.single (singV p) r) := by
    have h1 : qP.coeff r = eval (Pi.single (singV p) (1 : K))
        (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))) :=
      coeff_aeval_C_mul_X_RT (Pi.single (singV p) (1 : K)) r (shiftPolyBT (midProf m) (botTopDisc Q))
    rw [h1, MvPolynomial.eval_eq]
    set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))
    have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
    have hterm (s : Vertex 4 →₀ ℕ) (hs : s ∈ Dr.support) :
        Dr.coeff s * (∏ v ∈ s.support, (Pi.single (singV p) (1 : K) : Vertex 4 → K) v ^ s v) =
          if s = Finsupp.single (singV p) r then Dr.coeff (Finsupp.single (singV p) r) else 0 := by
      by_cases hsr : s = Finsupp.single (singV p) r
      · subst hsr; rw [if_pos rfl]
        have hr0 : r ≠ 0 := by have := two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing; omega
        simp [Finsupp.support_single_ne_zero _ hr0]
      · rw [if_neg hsr]
        have hex : ∃ v ∈ s.support, v ≠ singV p := by
          by_contra hall; push Not at hall
          have hdeg : s.sum (fun _ e ↦ e) = r := isHomog_sum_eq_RT hDr_hom (mem_support_iff.mp hs)
          have hsum : s.sum (fun _ e ↦ e) = s (singV p) := by
            rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert (singV p) s.support) (fun v hv hnot ↦ by
              have hv' : v = singV p := (Finset.mem_insert.mp hv).resolve_right hnot
              subst hv'; exact Finsupp.notMem_support_iff.mp hnot)]
            rw [Finset.sum_eq_single (singV p)]
            · intro v hv hne; exact absurd (hall v (by rcases Finset.mem_insert.mp hv with rfl | h'; exact absurd rfl hne; exact h')) hne
            · intro h'; exact absurd (Finset.mem_insert_self _ _) h'
          exact hsr (by
            ext v; by_cases hv : v = singV p
            · subst hv; rw [Finsupp.single_eq_same, ← hsum, hdeg]
            · rw [Finsupp.single_eq_of_ne hv]; by_contra hne
              exact hv (hall v (Finsupp.mem_support_iff.mpr hne)))
        obtain ⟨v, hv, hne⟩ := hex
        have hpr0 : ∏ u ∈ s.support, (Pi.single (singV p) (1 : K) : Vertex 4 → K) u ^ s u = 0 :=
          Finset.prod_eq_zero hv (by simp [Pi.single_eq_of_ne hne, zero_pow (Finsupp.mem_support_iff.mp hv)])
        rw [hpr0, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.single (singV p) r ∈ Dr.support
    · rw [Finset.sum_eq_single (Finsupp.single (singV p) r)]
      · simp
      · intro s _ hne; simp [hne]
      · intro h'; exact absurd hmem h'
    · rw [Finset.sum_eq_zero (fun s hs ↦ if_neg (fun (h' : s = Finsupp.single (singV p) r) ↦ hmem (h' ▸ hs))),
        notMem_support_iff.mp hmem]
  dsimp only
  rw [← hcoeff_r, hqP_0, Polynomial.coeff_zero]

/-- The lowest part `Dr` involves neither the bottom nor the top slot. -/
theorem dr_deg_bot_top_RT [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (x : Fin 4 → K) :
    (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf bot4V = 0 ∧
      (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf top4V = 0 := by
  classical
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  exact ⟨Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ bot4V _).trans
      ((degreeOf_shiftPolyBT_le_RT _ _ bot4V).trans_eq (botTopDisc_deg_bot_top hMA).1)),
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ top4V _).trans
      ((degreeOf_shiftPolyBT_le_RT _ _ top4V).trans_eq (botTopDisc_deg_bot_top hMA).2))⟩

/-- Homogeneity along a ray (public copy of the helper). -/
theorem eval_smul_of_isHomogeneous_pub_RT {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) (t : K) (w : σ → K) : eval (t • w) P = t ^ d * eval w P :=
  eval_smul_of_isHomogeneous_RT hP t w

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
