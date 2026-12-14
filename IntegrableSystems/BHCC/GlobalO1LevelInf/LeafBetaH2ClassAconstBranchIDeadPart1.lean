module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconst

/-!
# Branch `(I-dead)`, Part 1: Multiaffine helpers and the uncollapsed 5-cube propagation engine

Sequential dependency part of `LeafBetaH2ClassAconstBranchIDead`.
Shared implementation helpers live in `LeafBetaH2ClassAconstBranchIDeadInternal`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIDead

variable {K : Type*} [Field K]

namespace LeafBetaH2ClassAconstBranchIDeadInternal

/-! ## 1. Multiaffine, UFD, and rational-substitution helpers -/

local instance : Nonempty NonTop4 := ⟨bSub⟩

def w0Sub : NonTop4 := bSub

theorem v5_insertNth_same (u : Fin 5) (b : Bool) (v : Vertex 4) :
    (Fin.insertNth u b v : Vertex 5) u = b := by
  revert u b v; decide

theorem v5_removeNth_insertNth (u : Fin 5) (b : Bool) (v : Vertex 4) :
    Fin.removeNth u (Fin.insertNth u b v : Vertex 5) = v := by
  revert u b v; decide

theorem w3Sub0_bit_of_ne0 (d : Fin 4) (hd : d ≠ 0) : (w3Sub 0).1 d = true := by
  revert d hd; decide

theorem evalZeroVar_X_of_ne {σ : Type*} [DecidableEq σ] {u v : σ} (h : v ≠ u) :
    evalZeroVar u (X v : MvPolynomial σ K) = X v := by
  simp [evalZeroVar, h]

theorem degreeOf_pderiv_le' {σ : Type*} [DecidableEq σ] (u v : σ)
    (F : MvPolynomial σ K) : (pderiv u F).degreeOf v ≤ F.degreeOf v := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have h1 := mem_support_iff.mp hm
  rw [coeff_pderiv] at h1
  have hmem : m + Finsupp.single u 1 ∈ F.support :=
    mem_support_iff.mpr fun h0 ↦ h1 (by rw [h0, zero_mul])
  have hle : (m + (Finsupp.single u 1 : σ →₀ ℕ)) v ≤ F.degreeOf v := monomial_le_degreeOf v hmem
  have : m v ≤ (m + (Finsupp.single u 1 : σ →₀ ℕ)) v := by
    rw [Finsupp.add_apply]; exact Nat.le_add_right _ _
  exact this.trans hle

theorem pderiv_rename_unique {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {v : σ} (hf : ∀ x, f x = f v ↔ x = v) (F : MvPolynomial σ K) :
    pderiv (f v) (rename f F) = rename f (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, rename_X, hp]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : f u ≠ f v := fun h ↦ huv ((hf u).mp h)
      simp [pderiv_X_of_ne huv, pderiv_X_of_ne hne]

lemma eval_evalZeroVar_of_eq_zero {σ : Type*} [DecidableEq σ] {f : σ → K} {v : σ}
    (hv : f v = 0) {Q : MvPolynomial σ K} :
    eval f (evalZeroVar v Q) = eval f Q := by
  rw [eval_evalZeroVar]
  exact congrArg (fun g ↦ eval g Q) (funext fun w ↦
    if hw : w = v then by subst hw; rw [update_self, hv] else update_of_ne hw _ _)

theorem degreeOf_topASub_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
  degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v

theorem degreeOf_topBSub_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 :=
  degreeOf_restrictNonTop_le hMA v

theorem topASub_ne_zero' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : topASub P ≠ 0 :=
  (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1

theorem topBSub_ne_zero' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : topBSub P ≠ 0 :=
  (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).2.1

theorem evalZeroVar_comm' [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (u v : σ) (F : MvPolynomial σ K) :
    evalZeroVar u (evalZeroVar v F) = evalZeroVar v (evalZeroVar u F) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar]
  by_cases huv : u = v
  · subst huv; simp
  · rw [update_comm huv, sub_self]

theorem degreeOf_evalZeroVar_le' {σ : Type*} [DecidableEq σ]
    (u v : σ) (F : MvPolynomial σ K) :
    (evalZeroVar u F).degreeOf v ≤ F.degreeOf v := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun d hd ↦ ?_
  have hd_supp : d ∈ (evalZeroVar u F).support := hd
  rw [mem_support_iff] at hd_supp
  have hsum : (evalZeroVar u F).coeff d =
      ∑ m ∈ F.support, F.coeff m *
        (∏ w ∈ m.support, ((if w = u then (0 : MvPolynomial σ K) else X w) ^ m w)).coeff d := by
    conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [monomial_eq, map_mul, show evalZeroVar u (C (F.coeff m)) = C (F.coeff m) by simp [evalZeroVar],
      coeff_C_mul]
    congr 1
    refine congrArg (fun p : MvPolynomial σ K ↦ p.coeff d) ?_
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [map_pow, evalZeroVar, aeval_X]
  rw [hsum] at hd_supp
  obtain ⟨m, hm, hmt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_supp
  have hprod_ne : (∏ w ∈ m.support, ((if w = u then (0 : MvPolynomial σ K) else X w) ^ m w)).coeff d ≠ 0 :=
    right_ne_zero_of_mul hmt
  have hu0 : m u = 0 := by
    by_contra hmu
    have hmem : u ∈ m.support := Finsupp.mem_support_iff.mpr hmu
    have h0 : (∏ w ∈ m.support, ((if w = u then (0 : MvPolynomial σ K) else X w) ^ m w)) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      rw [ite_eq_left rfl, zero_pow hmu]
    rw [h0, AddMonoidAlgebra.coeff_zero] at hprod_ne
    exact hprod_ne rfl
  have hmon : (∏ w ∈ m.support, ((if w = u then (0 : MvPolynomial σ K) else X w) ^ m w)) =
      monomial m 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwu : w ≠ u := fun hwu ↦ by subst hwu; exact (Finsupp.mem_support_iff.mp hw) hu0
    rw [ite_eq_right hwu]
  rw [hmon, coeff_monomial] at hprod_ne
  split_ifs at hprod_ne with hdm
  · subst hdm
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) hm
  · exact absurd rfl hprod_ne

theorem vars_evalZeroVar_subset {σ : Type*} [DecidableEq σ] (u : σ)
    (F : MvPolynomial σ K) : (evalZeroVar u F).vars ⊆ F.vars := by
  intro v hv
  have h1 := mem_vars_iff_degreeOf_ne_zero.mp hv
  exact mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ h1 (Nat.eq_zero_of_le_zero ((degreeOf_evalZeroVar_le' u v F).trans h0.le))

theorem evalZeroVar_eq_self_of_notMem_vars [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u : σ} {F : MvPolynomial σ K} (hu : u ∉ F.vars) : evalZeroVar u F = F := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, eval_evalZeroVar]
  have heq : eval (update a u 0) F = eval a F :=
    eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hu hw)
  rw [heq, sub_self]

private theorem evalZeroVar_evalZeroVar_self [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (u : σ) (F : MvPolynomial σ K) : evalZeroVar u (evalZeroVar u F) = evalZeroVar u F :=
  evalZeroVar_eq_self_of_notMem_vars (notMem_vars_evalZeroVar u F)

theorem evalZeroVar_pderiv' [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u v : σ} (huv : u ≠ v) {F : MvPolynomial σ K} (hdeg : F.degreeOf v ≤ 1) :
    evalZeroVar u (pderiv v F) = pderiv v (evalZeroVar u F) := by
  have h1 : evalZeroVar u F = X v * evalZeroVar u (pderiv v F) + evalZeroVar u (evalZeroVar v F) := by
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar hdeg]
    rw [map_add, map_mul, evalZeroVar, aeval_X, ite_eq_right huv.symm]
  have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le' u v F).trans hdeg)
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub]
  have hev0 := congrArg (MvPolynomial.eval (update a v 0)) (h1.symm.trans h2)
  have hev1 := congrArg (MvPolynomial.eval (update a v 1)) (h1.symm.trans h2)
  simp only [map_add, map_mul, eval_X, update_self, zero_mul, one_mul, zero_add] at hev0 hev1
  have hc1 (t : K) : eval (update a v t) (evalZeroVar u (pderiv v F)) =
      eval a (evalZeroVar u (pderiv v F)) := by
    rw [eval_evalZeroVar, eval_evalZeroVar, update_comm huv.symm]
    exact eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one hdeg hw)
  have hc2 (t : K) : eval (update a v t) (pderiv v (evalZeroVar u F)) =
      eval a (pderiv v (evalZeroVar u F)) :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le' u v F).trans hdeg) hw)
  have hc3 (t : K) : eval (update a v t) (evalZeroVar u (evalZeroVar v F)) =
      eval a (evalZeroVar u (evalZeroVar v F)) := by
    rw [eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar,
      update_comm huv.symm, update_idem, update_comm huv]
  have hc4 (t : K) : eval (update a v t) (evalZeroVar v (evalZeroVar u F)) =
      eval a (evalZeroVar v (evalZeroVar u F)) := by
    rw [eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, update_idem]
  rw [hc3 0, hc4 0] at hev0
  rw [hc1 1, hc2 1, hc3 1, hc4 1] at hev1
  linear_combination hev1 - hev0

/-- Any irreducible polynomial over a field has nonempty `vars`. -/
theorem vars_nonempty_of_irreducible {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} (hF : Irreducible F) : F.vars.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨c, hc⟩ := exists_C_of_vars_empty h
  have hc0 : c ≠ 0 := fun h0 ↦ hF.ne_zero (by rw [hc, h0, map_zero])
  exact hF.not_isUnit (by rw [hc]; exact (isUnit_iff_ne_zero.mpr hc0).map C)

/-- If `F ∣ B` and `B` is multiaffine (`B ≠ 0`), then `F` is multiaffine and its cofactor has
disjoint `vars`. -/
theorem multiaffine_factor_disjoint_vars {σ : Type*} [DecidableEq σ]
    {B F Q : MvPolynomial σ K} (hB : B ≠ 0) (hBdeg : ∀ v, B.degreeOf v ≤ 1)
    (hBFQ : B = F * Q) :
    (∀ v, F.degreeOf v ≤ 1) ∧ (∀ v, Q.degreeOf v ≤ 1) ∧
      ∀ v, v ∈ F.vars → v ∉ Q.vars := by
  have hFne : F ≠ 0 := left_ne_zero_of_mul (hBFQ ▸ hB)
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hBFQ ▸ hB)
  refine ⟨fun v ↦ degreeOf_dvd_le hB ⟨Q, hBFQ⟩ v |>.trans (hBdeg v),
    fun v ↦ degreeOf_dvd_le hB ⟨F, by rw [hBFQ, mul_comm]⟩ v |>.trans (hBdeg v),
    fun v hvF hvQ ↦ ?_⟩
  have h1 : 1 ≤ F.degreeOf v := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hvF)
  have h2 : 1 ≤ Q.degreeOf v := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hvQ)
  have hm := degreeOf_mul_eq (n := v) hFne hQne
  have hle := hBdeg v
  rw [hBFQ, hm] at hle
  omega

theorem eq_zero_of_eval_eq_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {p : MvPolynomial σ K} (hp : ∀ a : σ → K, eval a p = 0) : p = 0 :=
  CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial σ K))
    one_ne_zero fun a _ ↦ hp a

theorem removeNth_ne_top4V (u : Fin 5) (x : InitialVertex 4) :
    Fin.removeNth u x.1 ≠ top4V := by
  revert u x; decide

theorem insertNth_removeNth_of_eq (u : Fin 5) (b : Bool) (x : Vertex 5) (hx : x u = b) :
    Fin.insertNth u b (Fin.removeNth u x) = x := by
  revert u b x hx; decide

theorem eval_wronskianSub_two_point_diff' {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (σ : NonTop4) (p : NonTop4 → K) (t₁ t₂ : K) :
    (t₁ - t₂) * eval p (wronskianSub P σ) =
      eval (update p σ t₁) (topASub P) * eval (update p σ t₂) (topBSub P) -
        eval (update p σ t₂) (topASub P) * eval (update p σ t₁) (topBSub P) := by
  have hA : (topASub P).degreeOf σ ≤ 1 := degreeOf_topASub_le_one hMA σ
  have hB : (topBSub P).degreeOf σ ≤ 1 := degreeOf_topBSub_le_one hMA σ
  have hA1 := eval_update_of_degreeOf_le_one hA p t₁
  have hA2 := eval_update_of_degreeOf_le_one hA p t₂
  have hB1 := eval_update_of_degreeOf_le_one hB p t₁
  have hB2 := eval_update_of_degreeOf_le_one hB p t₂
  have hAp := eval_update_of_degreeOf_le_one hA p (p σ)
  have hBp := eval_update_of_degreeOf_le_one hB p (p σ)
  rw [update_eq_self] at hAp hBp
  rw [wronskianSub, map_sub, map_mul, map_mul, hA1, hA2, hB1, hB2, hAp, hBp]
  ring

theorem eval_ne_zero_of_update_zero {σ : Type*} [DecidableEq σ] {f : σ → K} {v : σ}
    {Q : MvPolynomial σ K} (hf : f v = 0) (h : eval (update f v 0) Q ≠ 0) : eval f Q ≠ 0 := by
  have hupd : update f v 0 = f := by rw [← hf, update_eq_self]
  rwa [hupd] at h

theorem eval_update_zero_eq_zero {σ : Type*} [DecidableEq σ] {f : σ → K} {v : σ}
    {Q : MvPolynomial σ K} (hf : f v = 0) (h : eval f Q = 0) : eval (update f v 0) Q = 0 := by
  have hupd : update f v 0 = f := by rw [← hf, update_eq_self]
  rwa [hupd]

theorem eval_update_evalZeroVar {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (F : MvPolynomial σ K) (g : σ → K) (c : K) :
    eval (update g w₀ c) (evalZeroVar w₀ F) = eval g (evalZeroVar w₀ F) := by
  rw [eval_evalZeroVar, eval_evalZeroVar, update_idem]

theorem cross_collapseUpperProf [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (b : InitialData 4 K) (r₁ r₂ : Fin 5)
    (hAb : ∀ m : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) :
    eval (collapseUpperProf P φ b r₁) (topBSub P) *
        eval (collapseUpperProf P φ b r₂) (topASub P) =
      eval (collapseUpperProf P φ b r₂) (topBSub P) *
        eval (collapseUpperProf P φ b r₁) (topASub P) := by
  have hMA := h.multiAffine
  have hc := congrArg (MvPolynomial.eval (b ∘ φ))
    (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent r₁ r₂)
  rw [map_zero, crossPoly4, map_sub, map_mul, map_mul] at hc
  have hEA1 := eval_upperA4_of_lowerA4_ne_zero hMA (b ∘ φ) r₁ (fun m _ ↦ hAb m)
  have hEB1 := eval_upperB4_of_lowerA4_ne_zero hMA (b ∘ φ) r₁ (fun m _ ↦ hAb m)
  have hEA2 := eval_upperA4_of_lowerA4_ne_zero hMA (b ∘ φ) r₂ (fun m _ ↦ hAb m)
  have hEB2 := eval_upperB4_of_lowerA4_ne_zero hMA (b ∘ φ) r₂ (fun m _ ↦ hAb m)
  dsimp only at hEA1 hEB1 hEA2 hEB2
  change eval (b ∘ φ) (upperA4 (polyFn P) r₁) =
    (∏ j ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₁) (topASub P) at hEA1
  change eval (b ∘ φ) (upperB4 (polyFn P) r₁) =
    (∏ j ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₁) (topBSub P) at hEB1
  change eval (b ∘ φ) (upperA4 (polyFn P) r₂) =
    (∏ j ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₂) (topASub P) at hEA2
  change eval (b ∘ φ) (upperB4 (polyFn P) r₂) =
    (∏ j ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₂) (topBSub P) at hEB2
  rw [hEA1, hEB1, hEA2, hEB2] at hc
  have hP1 : (∏ j ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAb j
  have hP2 : (∏ j ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAb j
  have hfac : ((∏ j ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      (∏ j ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) j))) *
      (eval (collapseUpperProf P φ b r₁) (topBSub P) * eval (collapseUpperProf P φ b r₂) (topASub P) -
       eval (collapseUpperProf P φ b r₂) (topBSub P) * eval (collapseUpperProf P φ b r₁) (topASub P)) = 0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hP1 hP2))

theorem vars_aeval {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    (aeval f p).vars ⊆ p.vars.biUnion (fun v ↦ (f v).vars) := by
  classical
  intro w hw
  have h1 : aeval f p = ∑ d ∈ p.support, C (p.coeff d) * ∏ v ∈ d.support, f v ^ d v := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
    congr 1; exact Finset.prod_congr rfl fun v _ ↦ by rw [map_pow, aeval_X]
  rw [h1] at hw
  have h2 := vars_sum_subset _ _ hw
  rw [Finset.mem_biUnion] at h2
  obtain ⟨d, hd, hwd⟩ := h2
  rcases Finset.mem_union.mp (vars_mul _ _ hwd) with hC | hP
  · rw [vars_C] at hC; exact absurd hC (Finset.notMem_empty _)
  · have h3 := vars_prod _ hP
    rw [Finset.mem_biUnion] at h3
    obtain ⟨v, hv, hwv⟩ := h3
    exact Finset.mem_biUnion.mpr ⟨v, by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hv⟩, vars_pow _ _ hwv⟩

theorem aeval_congr_vars {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f g : σ → MvPolynomial τ K} {p : MvPolynomial σ K}
    (hfg : ∀ v ∈ p.vars, f v = g v) : aeval f p = aeval g p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
  congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [map_pow, map_pow, aeval_X, aeval_X, hfg v (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hv⟩)]

theorem evalZeroVar_C {σ : Type*} [DecidableEq σ] (u : σ) (c : K) :
    evalZeroVar u (C c : MvPolynomial σ K) = C c := by
  simp [evalZeroVar]

theorem evalZeroVar_X_self {σ : Type*} [DecidableEq σ] (u : σ) :
    evalZeroVar u (X u : MvPolynomial σ K) = 0 := by
  simp [evalZeroVar]

theorem dvd_of_evalZeroVar_eq_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u : σ} {p : MvPolynomial σ K} (h0 : evalZeroVar u p = 0) : X u ∣ p := by
  classical
  refine ⟨∑ d ∈ p.support, monomial (d - Finsupp.single u 1) (p.coeff d), ?_⟩
  refine sub_eq_zero.mp (eq_zero_of_eval_eq_zero fun a ↦ ?_)
  rw [map_sub, map_mul, eval_X, map_sum]
  have hzero : ∀ d ∈ p.support, d u ≠ 0 := fun d hd hdu ↦ by
    have hcoeff : (evalZeroVar u p).coeff d = p.coeff d := by
      conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
      have hterm (m : σ →₀ ℕ) :
          (evalZeroVar u (monomial m (p.coeff m))).coeff d = if m = d then p.coeff d else 0 := by
        rw [monomial_eq, map_mul, evalZeroVar_C, Finsupp.prod, map_prod]
        have hpow_rw : (∏ w ∈ m.support, evalZeroVar u ((X w : MvPolynomial σ K) ^ m w)) =
            ∏ w ∈ m.support, evalZeroVar u (X w : MvPolynomial σ K) ^ m w :=
          Finset.prod_congr rfl fun w _ ↦ map_pow _ _ _
        rw [hpow_rw]
        by_cases hmu : m u = 0
        · have hprod : (∏ w ∈ m.support, evalZeroVar u (X w : MvPolynomial σ K) ^ m w) = monomial m 1 := by
            rw [monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_congr rfl fun w hw ↦ ?_
            have hwu : w ≠ u := fun he ↦ (Finsupp.mem_support_iff.mp hw) (he ▸ hmu)
            simp [evalZeroVar, hwu]
          rw [hprod, coeff_C_mul, coeff_monomial]
          by_cases hmd : m = d
          · subst hmd; simp
          · simp [hmd]
        · have hprod : (∏ w ∈ m.support, evalZeroVar u (X w : MvPolynomial σ K) ^ m w) = 0 := by
            refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmu) ?_
            rw [evalZeroVar_X_self, zero_pow hmu]
          rw [hprod, mul_zero, AddMonoidAlgebra.coeff_zero, ite_eq_right (fun he ↦ hmu (by subst he; exact hdu))]; rfl
      simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left hd]
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact (mem_support_iff.mp hd) hcoeff.symm
  have hsum_p : eval a p = ∑ d ∈ p.support, p.coeff d * ∏ v ∈ d.support, a v ^ d v := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [eval_monomial, Finsupp.prod]
  rw [hsum_p, Finset.mul_sum]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun d hd ↦ ?_)
  rw [eval_monomial, Finsupp.prod]
  have hdu_pos : 1 ≤ d u := Nat.pos_of_ne_zero (hzero d hd)
  have hadd : (Finsupp.single u 1 : σ →₀ ℕ) + (d - Finsupp.single u 1) = d := by
    ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hv : v = u
    · subst hv; simp; omega
    · simp [Ne.symm hv]
  have hmul : a u * (∏ v ∈ (d - (Finsupp.single u 1 : σ →₀ ℕ)).support, a v ^ (d - (Finsupp.single u 1 : σ →₀ ℕ)) v) =
      ∏ v ∈ d.support, a v ^ d v := by
    have h1 : (∏ v ∈ (d - (Finsupp.single u 1 : σ →₀ ℕ)).support, a v ^ (d - (Finsupp.single u 1 : σ →₀ ℕ)) v) =
        eval a (monomial (d - (Finsupp.single u 1 : σ →₀ ℕ)) (1 : K)) := by
      rw [eval_monomial, one_mul, Finsupp.prod]
    have h2 : (∏ v ∈ d.support, a v ^ d v) = eval a (monomial d (1 : K)) := by
      rw [eval_monomial, one_mul, Finsupp.prod]
    have hu_ev : a u = eval a (X u) := (eval_X u).symm
    rw [h1, h2, hu_ev, ← map_mul, X, monomial_mul, one_mul, hadd]
  linear_combination p.coeff d * hmul.symm

theorem degreeOf_mul_eq_add_of_domain {σ : Type*} [DecidableEq σ]
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) (v : σ) :
    (p * q).degreeOf v = p.degreeOf v + q.degreeOf v :=
  degreeOf_mul_eq hp hq

theorem coprime_dvd_of_dvd_mul_left {σ : Type*} [DecidableEq σ]
    {a b c : MvPolynomial σ K} (hcop : ∀ q, q ∣ a → q ∣ b → IsUnit q) (hdvd : a ∣ b * c) :
    a ∣ c :=
  (show IsRelPrime a b from hcop).dvd_of_dvd_mul_left hdvd

theorem coprime_dvd_of_dvd_mul_right {σ : Type*} [DecidableEq σ]
    {a b c : MvPolynomial σ K} (hcop : ∀ q, q ∣ a → q ∣ b → IsUnit q) (hdvd : a ∣ c * b) :
    a ∣ c :=
  coprime_dvd_of_dvd_mul_left hcop (by rwa [mul_comm])

/-- If `B ≠ 0` and `rename c B = 0`, then `B` has an irreducible factor `F` with `rename c F = 0`. -/
theorem exists_irred_factor_rename_eq_zero {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {B : MvPolynomial σ K} (hB : B ≠ 0) (c : σ → τ) (hc : rename c B = 0) :
    ∃ F : MvPolynomial σ K, Irreducible F ∧ F ∣ B ∧ rename c F = 0 := by
  classical
  obtain ⟨s, hs_prime, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors B hB
  obtain ⟨u, hu⟩ := hs_ass
  have hprod0 : rename c s.prod = 0 := by
    have h1 := congrArg (rename c) hu
    rw [map_mul, hc] at h1
    have hu_unit : IsUnit (rename c (u : MvPolynomial σ K)) := u.isUnit.map (rename c)
    exact (mul_eq_zero.mp h1).resolve_right hu_unit.ne_zero
  have hex : ∃ F ∈ s, rename c F = 0 := by
    clear hu hB hc hs_prime
    induction s using Multiset.induction with
    | empty =>
      rw [Multiset.prod_zero, map_one] at hprod0
      exact absurd hprod0 one_ne_zero
    | cons a t ih =>
      rw [Multiset.prod_cons, map_mul] at hprod0
      rcases mul_eq_zero.mp hprod0 with ha | ht
      · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
      · obtain ⟨F, hFt, hF0⟩ := ih ht
        exact ⟨F, Multiset.mem_cons_of_mem hFt, hF0⟩
  obtain ⟨F, hFs, hF0⟩ := hex
  refine ⟨F, (hs_prime F hFs).irreducible, ?_, hF0⟩
  rw [← hu]
  exact dvd_mul_of_dvd_left (Multiset.dvd_prod hFs) _

/-- If `F` has `F.degreeOf v ≤ 1`, `u ≠ v`, and `rename (pairCollapse4 u v) F = 0`,
then `(X u - X v) ∣ F`. -/
theorem sub_X_dvd_of_multiaffine_pairCollapse [Infinite K] {u v : NonTop4} (huv : u ≠ v)
    {F : MvPolynomial NonTop4 K} (hdeg : F.degreeOf v ≤ 1)
    (h0 : rename (pairCollapse4 u v) F = 0) :
    (X u - X v) ∣ F := by
  have hdec := eq_X_mul_pderiv_add_evalZeroVar hdeg
  have hren_u : pairCollapse4 u v u = u := by simp [pairCollapse4, huv]
  have hren_v : pairCollapse4 u v v = u := by simp [pairCollapse4]
  have hren_other : ∀ w : NonTop4, w ≠ v → pairCollapse4 u v w = w := fun w hw ↦ by
    simp [pairCollapse4, hw]
  have hpd_fix : rename (pairCollapse4 u v) (pderiv v F) = pderiv v F := by
    have h1 := rename_eq_of_eq_on_vars (f := pderiv v F) (g₁ := pairCollapse4 u v) (g₂ := id)
      fun w hw ↦ hren_other w (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one hdeg (by subst h; exact hw))
    rwa [rename_id] at h1
  have hez_fix : rename (pairCollapse4 u v) (evalZeroVar v F) = evalZeroVar v F := by
    have h1 := rename_eq_of_eq_on_vars (f := evalZeroVar v F) (g₁ := pairCollapse4 u v) (g₂ := id)
      fun w hw ↦ hren_other w (fun h ↦ notMem_vars_evalZeroVar v F (by subst h; exact hw))
    rwa [rename_id] at h1
  have hrel := congrArg (rename (pairCollapse4 u v)) hdec
  rw [h0, map_add, map_mul, rename_X, hren_v, hpd_fix, hez_fix] at hrel
  refine ⟨-pderiv v F, ?_⟩
  linear_combination hdec - hrel

/-- Cleared numerator of `Q(update X x* (-F₀ / F₁))` multiplied by `F₁ ^ d`. -/
def ratSubClear {σ : Type*} [DecidableEq σ]
    (F₀ F₁ : MvPolynomial σ K) (x : σ) (d : ℕ) (Q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ Q.support,
    C (Q.coeff m) * (-F₀) ^ (m x) * F₁ ^ (d - m x) *
      ∏ w ∈ m.support.erase x, (X w : MvPolynomial σ K) ^ (m w)

theorem eval_ratSubClear {σ : Type*} [DecidableEq σ]
    (F₀ F₁ : MvPolynomial σ K) (x : σ) {d : ℕ} {Q : MvPolynomial σ K}
    (hd : Q.degreeOf x ≤ d) (a : σ → K) (hF₁ : eval a F₁ ≠ 0) :
    eval a (ratSubClear F₀ F₁ x d Q) =
      (eval a F₁) ^ d * eval (update a x (-eval a F₀ / eval a F₁)) Q := by
  classical
  have hQsum : eval (update a x (-eval a F₀ / eval a F₁)) Q =
      ∑ m ∈ Q.support, Q.coeff m *
        ((-eval a F₀ / eval a F₁) ^ (m x) *
          ∏ w ∈ m.support.erase x, (a w) ^ (m w)) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
    congr 1
    by_cases hmx : x ∈ m.support
    · rw [← Finset.mul_prod_erase m.support _ hmx]
      congr 1
      · rw [map_pow, eval_X, update_self]
      · refine Finset.prod_congr rfl fun w hw ↦ ?_
        rw [map_pow, eval_X, update_of_ne (Finset.ne_of_mem_erase hw)]
    · have h0 : m x = 0 := Finsupp.notMem_support_iff.mp hmx
      rw [h0, pow_zero, one_mul, Finset.erase_eq_of_notMem hmx]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [map_pow, eval_X, update_of_ne (by rintro rfl; exact hmx hw)]
  rw [hQsum, Finset.mul_sum]
  unfold ratSubClear
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m x ≤ d := (monomial_le_degreeOf x hm).trans hd
  simp only [map_mul, eval_C, map_pow, map_neg, map_prod, eval_X]
  have hpow : (eval a F₁) ^ d * (-eval a F₀ / eval a F₁) ^ (m x) =
      (-eval a F₀) ^ (m x) * (eval a F₁) ^ (d - m x) := by
    rw [div_pow]
    have hsplit : (eval a F₁) ^ d = (eval a F₁) ^ (d - m x) * (eval a F₁) ^ (m x) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    have hne : (eval a F₁) ^ (m x) ≠ 0 := pow_ne_zero _ hF₁
    field_simp [hne]
  calc
    Q.coeff m * (-eval a F₀) ^ (m x) * eval a F₁ ^ (d - m x) *
        ∏ w ∈ m.support.erase x, a w ^ m w
      = Q.coeff m * ((-eval a F₀) ^ (m x) * eval a F₁ ^ (d - m x)) *
        ∏ w ∈ m.support.erase x, a w ^ m w := by ring
    _ = Q.coeff m * ((eval a F₁) ^ d * (-eval a F₀ / eval a F₁) ^ (m x)) *
        ∏ w ∈ m.support.erase x, a w ^ m w := by rw [← hpow]
    _ = eval a F₁ ^ d * (Q.coeff m * ((-eval a F₀ / eval a F₁) ^ (m x) *
        ∏ w ∈ m.support.erase x, a w ^ m w)) := by ring

/-- **Master rational-substitution divisibility lemma:**
If `F : MvPolynomial σ K` is irreducible with `F.degreeOf x ≤ 1`, `x ∈ F.vars`,
`F = F₀ + X x * F₁` (`F₀ = evalZeroVar x F`, `F₁ = pderiv x F`), and `Q` vanishes at
`update a x (-eval a F₀ / eval a F₁)` outside a nonzero polynomial locus `G`, then `F ∣ Q`. -/
theorem dvd_of_eval_ratSub_eq_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F Q G : MvPolynomial σ K} {x : σ}
    (hF_irr : Irreducible F) (hF_deg : F.degreeOf x ≤ 1) (hxF : x ∈ F.vars)
    (hG : G ≠ 0)
    (hzero : ∀ a : σ → K, eval a G ≠ 0 → eval a (pderiv x F) ≠ 0 →
      eval (update a x (-eval a (evalZeroVar x F) / eval a (pderiv x F))) Q = 0) :
    F ∣ Q := by
  classical
  set F₀ := evalZeroVar x F
  set F₁ := pderiv x F
  have hF₁_ne : F₁ ≠ 0 := fun h0 ↦
    notMem_vars_of_pderiv_eq_zero_of_deg_le_one hF_deg h0 hxF
  set d := Q.degreeOf x
  have hrc0 : ratSubClear F₀ F₁ x d Q = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G * F₁)
      (mul_ne_zero hG hF₁_ne) fun a ha ↦ ?_
    rw [map_mul] at ha
    rw [eval_ratSubClear F₀ F₁ x le_rfl a (right_ne_zero_of_mul ha),
      hzero a (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha), mul_zero]
  have hFdec : F = F₁ * X x + F₀ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar hF_deg
    linear_combination h1
  have hsub_dvd : F ∣ F₁ ^ d * Q - ratSubClear F₀ F₁ x d Q := by
    have hQsum : F₁ ^ d * Q - ratSubClear F₀ F₁ x d Q =
        ∑ m ∈ Q.support,
          C (Q.coeff m) * (∏ w ∈ m.support.erase x, (X w : MvPolynomial σ K) ^ (m w)) *
            F₁ ^ (d - m x) * ((F₁ * X x) ^ (m x) - (-F₀) ^ (m x)) := by
      have h1 : F₁ ^ d * Q = ∑ m ∈ Q.support, F₁ ^ d * monomial m (Q.coeff m) := by
        conv_lhs => rw [Q.as_sum, Finset.mul_sum]
      rw [h1, ratSubClear, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m x ≤ d := monomial_le_degreeOf x hm
      have hsplit : F₁ ^ d = F₁ ^ (d - m x) * F₁ ^ (m x) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hmon : monomial m (Q.coeff m) =
          C (Q.coeff m) * (X x) ^ (m x) *
            ∏ w ∈ m.support.erase x, (X w : MvPolynomial σ K) ^ (m w) := by
        rw [monomial_eq, Finsupp.prod]
        by_cases hmx : x ∈ m.support
        · rw [← Finset.mul_prod_erase m.support _ hmx]; ring
        · have h0 : m x = 0 := Finsupp.notMem_support_iff.mp hmx
          rw [h0, pow_zero, mul_one, Finset.erase_eq_of_notMem hmx]
      rw [hmon, hsplit, mul_pow]
      ring
    rw [hQsum]
    refine Finset.dvd_sum fun m _ ↦ dvd_mul_of_dvd_right ?_ _
    have hF_eq : F = F₁ * X x - (-F₀) := by linear_combination hFdec
    rw [hF_eq]
    exact sub_dvd_pow_sub_pow (F₁ * X x) (-F₀) (m x)
  rw [hrc0, sub_zero] at hsub_dvd
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
  have hF_not_F₁ : ¬ F ∣ F₁ := fun hdvd ↦
    notMem_vars_of_dvd hF₁_ne hdvd (notMem_vars_pderiv_of_degreeOf_le_one hF_deg) hxF
  exact (hF_prime.dvd_or_dvd hsub_dvd).resolve_left
    (fun hpow ↦ hF_not_F₁ (hF_prime.dvd_of_dvd_pow hpow))

/-- Contrapositive of `dvd_of_eval_ratSub_eq_zero`: if `¬ F ∣ Q`, then the cleared rational
substitution polynomial `ratSubClear (evalZeroVar x F) (pderiv x F) x (Q.degreeOf x) Q` is
nonzero! -/
theorem ratSubClear_ne_zero_of_not_dvd [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F Q : MvPolynomial σ K} {x : σ}
    (hF_irr : Irreducible F) (hF_deg : F.degreeOf x ≤ 1) (hxF : x ∈ F.vars)
    (hndvd : ¬ F ∣ Q) :
    ratSubClear (evalZeroVar x F) (pderiv x F) x (Q.degreeOf x) Q ≠ 0 := by
  intro h0
  apply hndvd
  refine dvd_of_eval_ratSub_eq_zero hF_irr hF_deg hxF (G := 1) one_ne_zero fun a _ hF₁ ↦ ?_
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_ratSubClear _ _ x le_rfl a hF₁] at hev
  exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hF₁)

theorem dvd_of_eval_ratSub_eq_zero_nd [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F R Q : MvPolynomial σ K} {x : σ}
    (hF_irr : Irreducible F) (hF_deg : F.degreeOf x ≤ 1) (hxF : x ∈ F.vars)
    (hQ_nd : ¬ F ∣ Q)
    (hzero : ∀ a : σ → K, eval a (pderiv x F) ≠ 0 →
      eval (update a x (-eval a (evalZeroVar x F) / eval a (pderiv x F))) Q ≠ 0 →
      eval (update a x (-eval a (evalZeroVar x F) / eval a (pderiv x F))) R = 0) :
    F ∣ R := by
  refine dvd_of_eval_ratSub_eq_zero hF_irr hF_deg hxF
    (ratSubClear_ne_zero_of_not_dvd hF_irr hF_deg hxF hQ_nd) fun a haQ hF₁ ↦ ?_
  rw [eval_ratSubClear _ _ x le_rfl a hF₁] at haQ
  exact hzero a hF₁ (right_ne_zero_of_mul haQ)

/-- `eval (update a x (-eval a F₀ / eval a F₁)) F = 0` whenever `eval a F₁ ≠ 0`. -/
theorem eval_ratSub_self [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F : MvPolynomial σ K} {x : σ} (hF_deg : F.degreeOf x ≤ 1)
    (a : σ → K) (hF₁ : eval a (pderiv x F) ≠ 0) :
    eval (update a x (-eval a (evalZeroVar x F) / eval a (pderiv x F))) F = 0 := by
  have hdec := eq_X_mul_pderiv_add_evalZeroVar hF_deg
  have hpd_c : eval (update a x (-eval a (evalZeroVar x F) / eval a (pderiv x F))) (pderiv x F) =
      eval a (pderiv x F) :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one hF_deg hw)
  have hez_c : eval (update a x (-eval a (evalZeroVar x F) / eval a (pderiv x F))) (evalZeroVar x F) =
      eval a (evalZeroVar x F) :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar x F hw)
  have hval := congrArg (MvPolynomial.eval (update a x (-eval a (evalZeroVar x F) / eval a (pderiv x F)))) hdec
  rw [hval, map_add, map_mul, eval_X, update_self, hpd_c, hez_c]
  field_simp [hF₁]
  ring

/-- Local copy of `const_solve_of_all_wronskian_zero_on_y0` (private in `LeafBetaH2ClassAconst`). -/
theorem const_solve_of_all_wronskian_zero_on_y0' [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hWall : ∀ v : NonTop4, v ≠ w3Sub 0 → evalZeroVar (w3Sub 0) (wronskianSub P v) = 0) :
    (evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
      ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
    (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0) := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  set A0 := evalZeroVar (w3Sub 0) (topASub P)
  set B0 := evalZeroVar (w3Sub 0) (topBSub P)
  have hnot_both : ¬ (A0 = 0 ∧ B0 = 0) := by
    rintro ⟨hA0, hB0⟩
    have hX_A : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [show evalZeroVar (w3Sub 0) (topASub P) = 0 from hA0, add_zero] at h1⟩
    have hX_B : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [show evalZeroVar (w3Sub 0) (topBSub P) = 0 from hB0, add_zero] at h1⟩
    have hunit : IsUnit (X (w3Sub 0) : MvPolynomial NonTop4 K) :=
      (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hX_A hX_B
    obtain ⟨u, hu⟩ := hunit.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) hu
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  by_cases hA0_zero : A0 = 0
  · exact Or.inr ⟨hA0_zero, fun hB0 ↦ hnot_both ⟨hA0_zero, hB0⟩⟩
  · left
    refine ⟨hA0_zero, ?_⟩
    obtain ⟨g, α, β, hg_ne, hα_ne, hA0_eq, hB0_eq, hcop⟩ := exists_coprime_factor A0 B0 hA0_zero
    have hα_vars : α.vars = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      by_cases hv0 : v = w3Sub 0
      · subst hv0
        exact notMem_vars_of_dvd hA0_zero ⟨g, by rw [hA0_eq, mul_comm]⟩
          (notMem_vars_evalZeroVar (w3Sub 0) (topASub P)) hv
      · have hW : A0 * pderiv v B0 = B0 * pderiv v A0 := by
          have h1 := hWall v hv0
          unfold wronskianSub at h1
          rw [map_sub, map_mul, map_mul, evalZeroVar_pderiv' (Ne.symm hv0) (hAdeg v),
            evalZeroVar_pderiv' (Ne.symm hv0) (hBdeg v)] at h1
          linear_combination -h1
        have hαβ : α * pderiv v β = β * pderiv v α := by
          have h1 : g * g * (α * pderiv v β - β * pderiv v α) = 0 := by
            have hpdA : pderiv v A0 = pderiv v g * α + g * pderiv v α := by
              rw [hA0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            have hpdB : pderiv v B0 = pderiv v g * β + g * pderiv v β := by
              rw [hB0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            rw [hpdA, hpdB, hA0_eq, hB0_eq] at hW
            linear_combination hW
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hg_ne hg_ne))
        have hαdeg : α.degreeOf v ≤ 1 :=
          (degreeOf_dvd_le hA0_zero ⟨g, by rw [hA0_eq, mul_comm]⟩ v).trans
            ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hAdeg v))
        have hβdeg : β.degreeOf v ≤ 1 := by
          by_cases hB0_zero : B0 = 0
          · have hβ0 : β = 0 := (mul_eq_zero.mp (hB0_eq.symm.trans hB0_zero)).resolve_left hg_ne
            rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
          · exact (degreeOf_dvd_le hB0_zero ⟨g, by rw [hB0_eq, mul_comm]⟩ v).trans
              ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hBdeg v))
        exact (notMem_vars_of_coprime_wron_zero hα_ne hcop hαdeg hβdeg hαβ).1 hv
    have hβ_vars : β.vars = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      by_cases hv0 : v = w3Sub 0
      · subst hv0
        have hB0_ne : B0 ≠ 0 := fun h0 ↦ by
          have hβ0 : β = 0 := (mul_eq_zero.mp (hB0_eq.symm.trans h0)).resolve_left hg_ne
          rw [hβ0, MvPolynomial.vars_0] at hv; exact Finset.notMem_empty _ hv
        exact notMem_vars_of_dvd hB0_ne ⟨g, by rw [hB0_eq, mul_comm]⟩
          (notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)) hv
      · have hW : A0 * pderiv v B0 = B0 * pderiv v A0 := by
          have h1 := hWall v hv0
          unfold wronskianSub at h1
          rw [map_sub, map_mul, map_mul, evalZeroVar_pderiv' (Ne.symm hv0) (hAdeg v),
            evalZeroVar_pderiv' (Ne.symm hv0) (hBdeg v)] at h1
          linear_combination -h1
        have hαβ : α * pderiv v β = β * pderiv v α := by
          have h1 : g * g * (α * pderiv v β - β * pderiv v α) = 0 := by
            have hpdA : pderiv v A0 = pderiv v g * α + g * pderiv v α := by
              rw [hA0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            have hpdB : pderiv v B0 = pderiv v g * β + g * pderiv v β := by
              rw [hB0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            rw [hpdA, hpdB, hA0_eq, hB0_eq] at hW
            linear_combination hW
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hg_ne hg_ne))
        have hαdeg : α.degreeOf v ≤ 1 :=
          (degreeOf_dvd_le hA0_zero ⟨g, by rw [hA0_eq, mul_comm]⟩ v).trans
            ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hAdeg v))
        have hβdeg : β.degreeOf v ≤ 1 := by
          by_cases hB0_zero : B0 = 0
          · have hβ0 : β = 0 := (mul_eq_zero.mp (hB0_eq.symm.trans hB0_zero)).resolve_left hg_ne
            rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
          · exact (degreeOf_dvd_le hB0_zero ⟨g, by rw [hB0_eq, mul_comm]⟩ v).trans
              ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hBdeg v))
        exact (notMem_vars_of_coprime_wron_zero hα_ne hcop hαdeg hβdeg hαβ).2 hv
    obtain ⟨cα, hcα⟩ := exists_C_of_vars_empty hα_vars
    obtain ⟨cβ, hcβ⟩ := exists_C_of_vars_empty hβ_vars
    have hcα_ne : cα ≠ 0 := fun h0 ↦ hα_ne (by rw [hcα, h0, map_zero])
    refine ⟨-cβ / cα, ?_⟩
    rw [hA0_eq, hB0_eq, hcα, hcβ]
    have hC : -(C (-cβ / cα) * (g * C cα)) = g * C cβ := by
      rw [mul_left_comm, ← map_mul]
      have hval : -cβ / cα * cα = -cβ := div_mul_cancel₀ (-cβ) hcα_ne
      rw [hval, map_neg]; ring
    exact hC.symm

/-! ## 2. Uncollapsed 5-cube engine on `H_m = {F(L_m) = 0}` -/

/-- Uncollapsed upper profile on the 5-cube (`φ = id`). -/
def uProf (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) (r : Fin 5) : NonTop4 → K :=
  collapseUpperProf P id a r

/-- Coordinate index of `j ≠ m` in `lowerInitSub m` (`j` if `j < m`, else `j - 1`). -/
def dIdx5 (m j : Fin 5) (_h : j ≠ m) : Fin 4 :=
  if hlt : j.val < m.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by omega⟩

/-- Bit `j` of `lowerInitSub m v` equals `v.1 (dIdx5 m j h)`. -/
theorem lowerInitSub_bit (m j : Fin 5) (h : j ≠ m) (v : NonTop4) :
    (lowerInitSub m v).1 j = v.1 (dIdx5 m j h) := by
  revert m j h v; decide

/-- `upSlot r m = w3Sub (dIdx5 r m h)` for `m ≠ r`. -/
theorem upSlot_eq_w3Sub_dIdx5 (r m : Fin 5) (h : m ≠ r) :
    upSlot r m = w3Sub (dIdx5 r m h) := by
  revert r m h; decide

/-- `lowerInitSub m v` has bit `m = false`. -/
theorem lowerInitSub_bit_self (m : Fin 5) (v : NonTop4) :
    (lowerInitSub m v).1 m = false := by
  revert m v; decide

/-- For `m ≠ u` and `v : NonTop4`, `lowerInitSub m v` is a direct coordinate of upper `u` iff
`v.1 (dIdx5 m u h) = true`. -/
theorem lowerInitSub_ne_upperDirect (m u : Fin 5) (hmu : u ≠ m) (v : NonTop4)
    (hv : v.1 (dIdx5 m u hmu) = false) (w : NonTop4)
    (hw : Cube.weight (Fin.insertNth u true w.1) < 4) :
    lowerInitSub m v ≠ ⟨Fin.insertNth u true w.1, hw⟩ := by
  intro heq
  have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) heq
  simp only [Fin.insertNth_apply_same] at hb
  rw [lowerInitSub_bit m u hmu v, hv] at hb
  exact (fun h ↦ Bool.noConfusion h) hb

/-- `edgeY5 u r` has bit `m = true` when `m ≠ u` and `m ≠ r`. -/
private theorem edgeY5_bit_other (u r m : Fin 5) (hur : u ≠ r) (hmu : m ≠ u) (hmr : m ≠ r) :
    (edgeY5 u r hur).1 m = true := by
  revert u r m hur hmu hmr; decide

/-- `edgeY5 u r` is NOT in `lowerInitSub m` when `m ≠ u, r`. -/
private theorem edgeY5_ne_lowerInitSub (u r m : Fin 5) (hur : u ≠ r) (hmu : m ≠ u) (hmr : m ≠ r)
    (v : NonTop4) :
    edgeY5 u r hur ≠ lowerInitSub m v := by
  intro heq
  have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
  rw [edgeY5_bit_other u r m hur hmu hmr, lowerInitSub_bit_self m v] at hb
  exact (fun h ↦ Bool.noConfusion h) hb

/-- `edgeY5 u r` is `lowerInitSub r (w3Sub (dIdx5 r u hur))`. -/
private theorem edgeY5_eq_lowerInitSub_w3Sub (u r : Fin 5) (hur : u ≠ r) :
    edgeY5 u r hur = lowerInitSub r (w3Sub (dIdx5 r u hur)) := by
  revert u r hur; decide

theorem dIdx5_zero (m : Fin 5) (hm : (0 : Fin 5) ≠ m) : dIdx5 m 0 hm = 0 := by
  revert m hm; decide

private theorem edgeY5_eq_lowerInitSub (a b : Fin 5) (hab : a ≠ b) :
    edgeY5 a b hab = lowerInitSub a (w3Sub (dIdx5 a b hab.symm)) := by
  revert a b hab; decide

/-- `edgeY5 u r` is NOT a direct coordinate of upper `u`. -/
private theorem edgeY5_ne_upperDirect (u r : Fin 5) (hur : u ≠ r) (w : NonTop4)
    (hw : Cube.weight (Fin.insertNth u true w.1) < 4) :
    edgeY5 u r hur ≠ ⟨Fin.insertNth u true w.1, hw⟩ := by
  revert u r hur w hw; decide

/-- `uProf P a r` at a direct coordinate `w`. -/
theorem uProf_of_lt (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) (r : Fin 5)
    (w : NonTop4) (hw : Cube.weight (Fin.insertNth r true w.1) < 4) :
    uProf P a r w = a ⟨Fin.insertNth r true w.1, hw⟩ := by
  simp [uProf, collapseUpperProf, hw]

/-- `uProf P a r` at an upper slot `upSlot r k` (`k ≠ r`). -/
theorem uProf_upSlot (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) {r k : Fin 5}
    (hkr : k ≠ r) :
    uProf P a r (upSlot r k) = lowerZ P id a k := by
  simp [uProf, collapseUpperProf, not_lt_upSlot hkr, missCoord_upSlot hkr, lowerZ]

/-- Cleared polynomial representing `(∏_{k ≠ r, m} lowerA4 k) * (evalZeroVar (upSlot r m) G)(uProf P a r)`
for multiaffine `G : MvPolynomial NonTop4 K` and `m ≠ r` (where `Z_m = 0`). -/
def clearedUpperZero (P : MvPolynomial (Vertex 4) K) (r m : Fin 5)
    (G : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  let G0 := evalZeroVar (upSlot r m) G
  ∑ d ∈ G0.support, C (G0.coeff d) *
    (∏ u : NonTop4,
      if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else
        let k := missCoord (Fin.insertNth r true u.1)
        if k = m then 1
        else if d u = 0 then lowerA4 (polyFn P) k else -lowerB4 (polyFn P) k)

theorem eval_clearedUpperZero {P : MvPolynomial (Vertex 4) K} {r m : Fin 5} (_hmr : m ≠ r)
    {G : MvPolynomial NonTop4 K} (hG : ∀ u : NonTop4, G.degreeOf u ≤ 1)
    (a : InitialData 4 K)
    (haA : ∀ k : Fin 5, k ≠ r → k ≠ m → eval a (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clearedUpperZero P r m G) =
      (∏ k ∈ (Finset.univ.erase r).erase m, eval a (lowerA4 (polyFn P) k)) *
        eval (update (uProf P a r) (upSlot r m) 0) G := by
  classical
  set G0 := evalZeroVar (upSlot r m) G
  have hG0deg : ∀ u : NonTop4, G0.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_evalZeroVar_le' (upSlot r m) u G).trans (hG u)
  have hG0_ev : eval (update (uProf P a r) (upSlot r m) 0) G = eval (uProf P a r) G0 := by
    rw [eval_evalZeroVar]
  rw [hG0_ev]
  have hsum_G0 : eval (uProf P a r) G0 =
      ∑ d ∈ G0.support, G0.coeff d * ∏ u : NonTop4, (uProf P a r u) ^ d u := by
    conv_lhs => rw [G0.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    · exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, eval_X]
    · intro u _ hu
      simp [Finsupp.notMem_support_iff.mp hu]
  rw [hsum_G0, Finset.mul_sum]
  unfold clearedUpperZero
  dsimp only
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, eval_C, map_prod]
  have hden : (∏ u : NonTop4,
      if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
      else if missCoord (Fin.insertNth r true u.1) = m then (1 : K)
      else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) =
      ∏ k ∈ (Finset.univ.erase r).erase m, eval a (lowerA4 (polyFn P) k) := by
    have hsub : ((Finset.univ.erase r).erase m).image (upSlot r) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image (fun k₁ hk₁ k₂ hk₂ heq ↦
        upSlot_injective r (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1 heq)]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [ite_eq_right (not_lt_upSlot hkr), missCoord_upSlot hkr, ite_eq_right hkm]
    · intro u _ hu
      by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
      · exact ite_eq_left hw
      · rw [ite_eq_right hw]
        obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
        by_cases hkm : missCoord (Fin.insertNth r true u.1) = m
        · exact ite_eq_left hkm
        · exfalso; apply hu
          exact Finset.mem_image.mpr ⟨missCoord (Fin.insertNth r true u.1),
            Finset.mem_erase.mpr ⟨hkm, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩, heq.symm⟩
  have hpart : (∏ u : NonTop4,
      eval a (if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else
        let k := missCoord (Fin.insertNth r true u.1)
        if k = m then 1
        else if d u = 0 then lowerA4 (polyFn P) k else -lowerB4 (polyFn P) k)) =
      (∏ u : NonTop4,
        if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
        else if missCoord (Fin.insertNth r true u.1) = m then (1 : K)
        else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) *
      (∏ u : NonTop4, (uProf P a r u) ^ d u) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · rw [dite_eq_left hw, ite_eq_left hw, one_mul, map_pow, eval_X, uProf_of_lt P a r u hw]
    · rw [dite_eq_right hw, ite_eq_right hw]
      obtain ⟨heq, hkr⟩ := eq_upSlot_of_not_lt r u hw
      set k := missCoord (Fin.insertNth r true u.1)
      by_cases hkm : k = m
      · rw [ite_eq_left hkm, ite_eq_left hkm, map_one, one_mul]
        have hu_eq : u = upSlot r m := by rw [heq, hkm]
        have hd0 : d u = 0 := by
          by_contra hne
          have hmem : u ∈ G0.vars := by
            rw [mem_vars_iff_degreeOf_ne_zero]
            intro hdeg0
            have hle := monomial_le_degreeOf u hd
            rw [hdeg0] at hle; exact hne (Nat.le_zero.mp hle)
          rw [hu_eq] at hmem
          exact notMem_vars_evalZeroVar (upSlot r m) G hmem
        rw [hd0, pow_zero]
      · rw [ite_eq_right hkm, ite_eq_right hkm]
        have hdu : d u = 0 ∨ d u = 1 := by
          have hle := (monomial_le_degreeOf u hd).trans (hG0deg u)
          omega
        have huZ : uProf P a r u = -eval a (lowerB4 (polyFn P) k) / eval a (lowerA4 (polyFn P) k) := by
          rw [heq, uProf_upSlot P a hkr]; rfl
        rcases hdu with hd0 | hd1
        · rw [ite_eq_left hd0, hd0, pow_zero, mul_one]
        · rw [ite_eq_right (by omega), hd1, pow_one, map_neg, huZ]
          have hAk : eval a (lowerA4 (polyFn P) k) ≠ 0 := haA k hkr hkm
          field_simp [hAk]
  rw [hpart, hden]
  ring

/-- 5-cube cross-multiplication identity for `uProf` (uncollapsed, `φ = id`). -/
theorem cross_uProf [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
    (i j : Fin 5) :
    eval (uProf P a i) (topASub P) * eval (uProf P a j) (topBSub P) =
      eval (uProf P a j) (topASub P) * eval (uProf P a i) (topBSub P) := by
  have h1 := cross_collapseUpperProf h id a i j (fun m ↦ by simpa using haA m)
  change eval (uProf P a i) (topBSub P) * eval (uProf P a j) (topASub P) =
      eval (uProf P a j) (topBSub P) * eval (uProf P a i) (topASub P) at h1
  linear_combination -h1

/-- Two-point update identity for `uProf P a u` when varying a vertex `p` with `p.1 u = false`
and `p.1 m = true`, while `Z_m = 0` (`B(L_m) = 0, A(L_m) ≠ 0`):
as `p` varies from `s` to `t`, `uProf` moves ONLY in the slots `upSlot u r` (`r ≠ u, m`) with
`p.1 r = false`. -/
theorem uProf_update_of_bit_false [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) (u : Fin 5) (p : InitialVertex 4)
    (hpu : p.1 u = false) (t : K) (w : NonTop4) :
    uProf P (update a p t) u w =
      if _hw : Cube.weight (Fin.insertNth u true w.1) < 4 then
        uProf P a u w
      else
        let k := missCoord (Fin.insertNth u true w.1)
        if p.1 k = false then lowerZ P id (update a p t) k else lowerZ P id a k := by
  by_cases hw : Cube.weight (Fin.insertNth u true w.1) < 4
  · rw [dite_eq_left hw, uProf_of_lt P (update a p t) u w hw, uProf_of_lt P a u w hw]
    have hne : (⟨Fin.insertNth u true w.1, hw⟩ : InitialVertex 4) ≠ p := fun heq ↦ by
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) heq
      simp only [Fin.insertNth_apply_same] at hb
      rw [hpu] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    exact update_of_ne hne t a
  · rw [dite_eq_right hw]
    obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hw
    set k := missCoord (Fin.insertNth u true w.1)
    rw [heq, uProf_upSlot P (update a p t) hku]
    by_cases hpk : p.1 k = false
    · rw [ite_eq_left hpk]
    · rw [ite_eq_right hpk]
      have hnot : ∀ v : NonTop4, lowerInitSub k v ≠ p := fun v hv ↦ by
        have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 k) hv
        rw [lowerInitSub_bit_self k v] at hb
        exact hpk hb.symm
      unfold lowerZ
      simp only [Function.comp_id]
      rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        eval_rename, eval_rename, eval_rename, eval_rename]
      have hfn : update a p t ∘ lowerInitSub k = a ∘ lowerInitSub k :=
        funext fun v ↦ by simp only [comp_apply]; exact update_of_ne (hnot v) t a
      rw [hfn]

/-- Telescoping invariance: if `W_s|_{y_k = 0} = 0` for every slot `s` where `g₁` and `g₂` differ
(and both have `g₁ (w3Sub k) = g₂ (w3Sub k) = 0`), then `A(g₁) * B(g₂) = A(g₂) * B(g₁)`. -/
theorem cross_eq_of_dead_diff_on_zeroSlot [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (k : Fin 4) {g₁ g₂ : NonTop4 → K}
    (hg1k : g₁ (w3Sub k) = 0) (hg2k : g₂ (w3Sub k) = 0)
    (hdead : ∀ s : NonTop4, g₁ s ≠ g₂ s → evalZeroVar (w3Sub k) (wronskianSub P s) = 0) :
    eval g₁ (topASub P) * eval g₂ (topBSub P) = eval g₂ (topASub P) * eval g₁ (topBSub P) := by
  classical
  -- Step-by-step induction on the finite set `S = {s | g₁ s ≠ g₂ s}`!
  -- Wait: if an intermediate point hits `A = B = 0`, we avoid it via the algebraic ratio identity
  -- `A0(g₁) * B0(g₂) = A0(g₂) * B0(g₁)` directly from `exists_coprime_factor` on `(A0, B0)`!
  set A0 := evalZeroVar (w3Sub k) (topASub P)
  set B0 := evalZeroVar (w3Sub k) (topBSub P)
  have hA1 : eval g₁ (topASub P) = eval g₁ A0 := by
    rw [eval_evalZeroVar, show update g₁ (w3Sub k) 0 = g₁ by rw [← hg1k, update_eq_self]]
  have hB1 : eval g₁ (topBSub P) = eval g₁ B0 := by
    rw [eval_evalZeroVar, show update g₁ (w3Sub k) 0 = g₁ by rw [← hg1k, update_eq_self]]
  have hA2 : eval g₂ (topASub P) = eval g₂ A0 := by
    rw [eval_evalZeroVar, show update g₂ (w3Sub k) 0 = g₂ by rw [← hg2k, update_eq_self]]
  have hB2 : eval g₂ (topBSub P) = eval g₂ B0 := by
    rw [eval_evalZeroVar, show update g₂ (w3Sub k) 0 = g₂ by rw [← hg2k, update_eq_self]]
  rw [hA1, hB1, hA2, hB2]
  by_cases hA0 : A0 = 0
  · simp [hA0]
  · obtain ⟨h, α, β, hh_ne, hα_ne, hA0_eq, hB0_eq, hcop⟩ := exists_coprime_factor A0 B0 hA0
    have hAdeg := degreeOf_topASub_le_one hMA
    have hBdeg := degreeOf_topBSub_le_one hMA
    have hα_eq : eval g₁ α = eval g₂ α := by
      refine eval_congr_vars fun v hv ↦ ?_
      by_contra hne
      have hv_ne : v ≠ w3Sub k := fun hv0 ↦ by
        subst hv0; exact hne (hg1k.trans hg2k.symm)
      have hW0 := hdead v hne
      unfold wronskianSub at hW0
      rw [map_sub, map_mul, map_mul, evalZeroVar_pderiv' (Ne.symm hv_ne) (hAdeg v),
        evalZeroVar_pderiv' (Ne.symm hv_ne) (hBdeg v)] at hW0
      have hW : A0 * pderiv v B0 = B0 * pderiv v A0 := by linear_combination -hW0
      have hαβ : α * pderiv v β = β * pderiv v α := by
        have h1 : h * h * (α * pderiv v β - β * pderiv v α) = 0 := by
          have hpdA : pderiv v A0 = pderiv v h * α + h * pderiv v α := by
            rw [hA0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
          have hpdB : pderiv v B0 = pderiv v h * β + h * pderiv v β := by
            rw [hB0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
          rw [hpdA, hpdB, hA0_eq, hB0_eq] at hW
          linear_combination hW
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hh_ne hh_ne))
      have hαdeg : α.degreeOf v ≤ 1 :=
        (degreeOf_dvd_le hA0 ⟨h, by rw [hA0_eq, mul_comm]⟩ v).trans
          ((degreeOf_evalZeroVar_le' (w3Sub k) v _).trans (hAdeg v))
      have hβdeg : β.degreeOf v ≤ 1 := by
        by_cases hB0 : B0 = 0
        · have hβ0 : β = 0 := (mul_eq_zero.mp (hB0_eq.symm.trans hB0)).resolve_left hh_ne
          rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
        · exact (degreeOf_dvd_le hB0 ⟨h, by rw [hB0_eq, mul_comm]⟩ v).trans
            ((degreeOf_evalZeroVar_le' (w3Sub k) v _).trans (hBdeg v))
      exact (notMem_vars_of_coprime_wron_zero hα_ne hcop hαdeg hβdeg hαβ).1 hv
    have hβ_eq : eval g₁ β = eval g₂ β := by
      refine eval_congr_vars fun v hv ↦ ?_
      by_contra hne
      have hv_ne : v ≠ w3Sub k := fun hv0 ↦ by
        subst hv0; exact hne (hg1k.trans hg2k.symm)
      have hW0 := hdead v hne
      unfold wronskianSub at hW0
      rw [map_sub, map_mul, map_mul, evalZeroVar_pderiv' (Ne.symm hv_ne) (hAdeg v),
        evalZeroVar_pderiv' (Ne.symm hv_ne) (hBdeg v)] at hW0
      have hW : A0 * pderiv v B0 = B0 * pderiv v A0 := by linear_combination -hW0
      have hαβ : α * pderiv v β = β * pderiv v α := by
        have h1 : h * h * (α * pderiv v β - β * pderiv v α) = 0 := by
          have hpdA : pderiv v A0 = pderiv v h * α + h * pderiv v α := by
            rw [hA0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
          have hpdB : pderiv v B0 = pderiv v h * β + h * pderiv v β := by
            rw [hB0_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
          rw [hpdA, hpdB, hA0_eq, hB0_eq] at hW
          linear_combination hW
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hh_ne hh_ne))
      have hαdeg : α.degreeOf v ≤ 1 :=
        (degreeOf_dvd_le hA0 ⟨h, by rw [hA0_eq, mul_comm]⟩ v).trans
          ((degreeOf_evalZeroVar_le' (w3Sub k) v _).trans (hAdeg v))
      have hβdeg : β.degreeOf v ≤ 1 := by
        by_cases hB0 : B0 = 0
        · have hβ0 : β = 0 := (mul_eq_zero.mp (hB0_eq.symm.trans hB0)).resolve_left hh_ne
          rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
        · exact (degreeOf_dvd_le hB0 ⟨h, by rw [hB0_eq, mul_comm]⟩ v).trans
            ((degreeOf_evalZeroVar_le' (w3Sub k) v _).trans (hBdeg v))
      exact (notMem_vars_of_coprime_wron_zero hα_ne hcop hαdeg hβdeg hαβ).2 hv
    rw [hA0_eq, hB0_eq]
    simp only [map_mul, hα_eq, hβ_eq]
    ring

set_option maxHeartbeats 800000 in
/-- **Core 3-slot sweep on `H_m = {F(L_m) = 0}`:**
Given irreducible multiaffine `F ∣ topBSub P`, distinct `m ≠ u`, a variable `v* ∈ F.vars` with
`v*.1 (dIdx5 m u h) = false` (so `x* = lowerInitSub m v*` is NOT a direct coordinate of `U_u`),
and assuming `Fm = rename (lowerInitSub m) F` divides neither `lowerA4 r` nor
`rename (lowerInitSub r) (wronskianSub P (w3Sub (dIdx5 r u)))` for any `r ≠ m, u`:
if `Q : MvPolynomial NonTop4 K` vanishes on `update (uProf P (ratSub a) u) (upSlot u m) 0`
for all `a` outside a nonzero polynomial locus `G`, then `evalZeroVar (upSlot u m) Q = 0`! -/
theorem eq_zero_of_eval_upperZero_on_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    {m u : Fin 5} (hum : u ≠ m)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv_bit : vstar.1 (dIdx5 m u hum) = false)
    (hLr : ∀ r : Fin 5, r ≠ m → r ≠ u →
      ¬ (rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r) ∧
      ∀ hru : u ≠ r, ¬ (rename (lowerInitSub m) F ∣
        rename (lowerInitSub r) (wronskianSub P (w3Sub (dIdx5 r u hru)))))
    {Q : MvPolynomial NonTop4 K} {G : MvPolynomial (InitialVertex 4) K} (hG : G ≠ 0)
    (hzero : ∀ a : InitialData 4 K,
      eval a G ≠ 0 →
      eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)) ≠ 0 →
      (∀ r : Fin 5, r ≠ u → r ≠ m →
        eval (update a (lowerInitSub m vstar)
          (-eval a (evalZeroVar (lowerInitSub m vstar) (rename (lowerInitSub m) F)) /
            eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F))))
          (lowerA4 (polyFn P) r) ≠ 0) →
      eval (update (uProf P (update a (lowerInitSub m vstar)
          (-eval a (evalZeroVar (lowerInitSub m vstar) (rename (lowerInitSub m) F)) /
            eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)))) u)
        (upSlot u m) 0) Q = 0) :
    evalZeroVar (upSlot u m) Q = 0 := by
  classical
  have hMA := h.multiAffine
  have hBne := topBSub_ne_zero' h
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hFdeg : ∀ w : NonTop4, F.degreeOf w ≤ 1 := fun w ↦
    (degreeOf_dvd_le hBne hF_dvd w).trans (hBdeg w)
  set Fm := rename (lowerInitSub m) F
  set xstar := lowerInitSub m vstar
  have hFm_irr : Irreducible Fm := irreducible_rename_of_injective (lowerInitSub_injective m) hF_irr
  have hFm_deg : Fm.degreeOf xstar ≤ 1 := by
    have heq := degreeOf_rename_of_injective (p := F) (lowerInitSub_injective m) vstar
    exact heq.le.trans (hFdeg vstar)
  have hxFm : xstar ∈ Fm.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) F vstar).mpr hvF
  set Fm₀ := evalZeroVar xstar Fm
  set Fm₁ := pderiv xstar Fm
  have hFm₁_ne : Fm₁ ≠ 0 := fun h0 ↦
    notMem_vars_of_pderiv_eq_zero_of_deg_le_one hFm_deg h0 hxFm
  -- Enumerate the 3 indices `r 0, r 1, r 2` of `Fin 5 \ {m, u}`.
  have hex_r : ∃ r : Fin 3 → Fin 5, Injective r ∧ (∀ j, r j ≠ m) ∧ (∀ j, r j ≠ u) := by
    have hcard : ((Finset.univ.erase m).erase u).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hum, Finset.mem_univ u⟩),
        Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
    let e := ((Finset.univ.erase m).erase u).equivFinOfCardEq hcard
    refine ⟨fun j ↦ (e.symm j).1, fun j₁ j₂ heq ↦ e.symm.injective (Subtype.ext heq),
      fun j ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (e.symm j).2).2).1,
      fun j ↦ (Finset.mem_erase.mp (e.symm j).2).1⟩
  obtain ⟨r, hr_inj, hrm, hru⟩ := hex_r
  let e : Fin 3 → InitialVertex 4 := fun j ↦ edgeY5 u (r j) (hru j).symm
  -- Helper: a univariate polynomial vanishing on the Möbius image of all but finitely many `t` is `0`.
  have hmob (p : Polynomial K) (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0) (q : Polynomial K)
      (hq : q ≠ 0)
      (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
      p = 0 := by
    by_contra hp_ne
    let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
    let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
    have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
      have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
      simp at hc0 hc1
      exact hdet (by rw [hc0, hc1]; ring)
    have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
      have h1 : t ∉ q.roots.toFinset := fun h ↦ ht (Finset.mem_union_left _ h)
      have h2 : t ∉ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset :=
        fun h ↦ ht (Finset.mem_union_right _ h)
      refine ⟨fun h0 ↦ h1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)),
        fun h0 ↦ h2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr ?_))⟩
      simpa using h0
    have hinj : Set.InjOn f {t : K | t ∉ bad} := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hd₁ := (hgood t₁ ht₁).2
      have hd₂ := (hgood t₂ ht₂).2
      dsimp only [f] at heq
      have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
        rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
      have hfac : (α * δ - β * γ) * (t₁ - t₂) = 0 := by linear_combination hcross
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet)
    have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
      rintro z ⟨t, ht, rfl⟩
      have hg := hgood t ht
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
    have hinf_dom : ({t : K | t ∉ bad}).Infinite :=
      (Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)
    have hinf_img : (f '' {t : K | t ∉ bad}).Infinite := hinf_dom.image hinj
    exact hinf_img ((Finset.finite_toSet p.roots.toFinset).subset hsub)
  -- Build the master nonzero polynomial `H` combining `G`, `Fm₁`, and cleared `lowerA4 r j`, `W(L_{r j})`.
  let Acl (j : Fin 3) : MvPolynomial (InitialVertex 4) K :=
    ratSubClear Fm₀ Fm₁ xstar ((lowerA4 (polyFn P) (r j)).degreeOf xstar) (lowerA4 (polyFn P) (r j))
  let Wpoly (j : Fin 3) : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub (r j)) (wronskianSub P (w3Sub (dIdx5 (r j) u (hru j).symm)))
  let Wcl (j : Fin 3) : MvPolynomial (InitialVertex 4) K :=
    ratSubClear Fm₀ Fm₁ xstar ((Wpoly j).degreeOf xstar) (Wpoly j)
  have hAcl_ne (j : Fin 3) : Acl j ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm (hLr (r j) (hrm j) (hru j)).1
  have hWcl_ne (j : Fin 3) : Wcl j ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm ((hLr (r j) (hrm j) (hru j)).2 (hru j).symm)
  let H : MvPolynomial (InitialVertex 4) K :=
    G * Fm₁ * (∏ j : Fin 3, Acl j) * (∏ j : Fin 3, Wcl j)
  have hH_ne : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hG hFm₁_ne)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAcl_ne j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWcl_ne j)
  -- Helper: evaluating a multivariate polynomial along `update a v t` is a univariate polynomial in `t`.
  let toUni (a : InitialData 4 K) (v : InitialVertex 4) (R : MvPolynomial (InitialVertex 4) K) :
      Polynomial K :=
    aeval (fun w ↦ if w = v then Polynomial.X else Polynomial.C (a w)) R
  have hev_toUni (a : InitialData 4 K) (v : InitialVertex 4) (R : MvPolynomial (InitialVertex 4) K)
      (t : K) : (toUni a v R).eval t = eval (update a v t) R := by
    dsimp only [toUni]
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p w hp =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hp, eval_X]
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw]
  -- Key property: updating `a` at `e j` leaves `Fm₀`, `Fm₁`, `xstar`'s value, all direct coords of `U_u`,
  -- and `lowerZ (r j')` (`j' ≠ j`) completely unchanged!
  have he_ne_Fm (j : Fin 3) (v : NonTop4) : e j ≠ lowerInitSub m v :=
    edgeY5_ne_lowerInitSub u (r j) m (hru j).symm hum.symm (hrm j).symm v
  have he_not_Fm (j : Fin 3) : e j ∉ Fm.vars := fun hmem ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hmem)
    exact he_ne_Fm j v hv.symm
  have he_ne_xstar (j : Fin 3) : e j ≠ xstar := he_ne_Fm j vstar
  have hFm₀_upd (a : InitialData 4 K) (j : Fin 3) (t : K) :
      eval (update a (e j) t) Fm₀ = eval a Fm₀ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact he_not_Fm j (vars_evalZeroVar_subset xstar Fm hw))
  have hFm₁_upd (a : InitialData 4 K) (j : Fin 3) (t : K) :
      eval (update a (e j) t) Fm₁ = eval a Fm₁ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact he_not_Fm j (vars_pderiv_subset xstar Fm hw))
  have he_bit_other_r (j j' : Fin 3) (hjj : j ≠ j') : (e j).1 (r j') = true :=
    edgeY5_bit_other u (r j) (r j') (hru j).symm (hru j') (fun heq ↦ hjj (hr_inj heq.symm))
  have he_ne_lower_other (j j' : Fin 3) (hjj : j ≠ j') (v : NonTop4) :
      e j ≠ lowerInitSub (r j') v :=
    edgeY5_ne_lowerInitSub u (r j) (r j') (hru j).symm (hru j') (fun heq ↦ hjj (hr_inj heq.symm)) v
  -- For any `a` with `eval a H ≠ 0`, sweeping `e 0, e 1, e 2` shows `Q0` vanishes for ALL `(z₀, z₁, z₂) : K³`!
  set Q0 := evalZeroVar (upSlot u m) Q
  have hsweep_at (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ z₁ z₂ : K) :
      eval (update (update (update (update (uProf P
          (update a xstar (-eval a Fm₀ / eval a Fm₁)) u)
          (upSlot u m) 0)
          (upSlot u (r 0)) z₀) (upSlot u (r 1)) z₁) (upSlot u (r 2)) z₂) Q0 = 0 := by
    -- Helper for 1-slot sweep at index `j : Fin 3`, given a property `Φ : InitialData 4 K → Prop`
    -- holding for all `b` with `eval b H ≠ 0`:
    have h1step (j : Fin 3) (b : InitialData 4 K) (hbH : eval b H ≠ 0)
        (R : MvPolynomial NonTop4 K)
        (hR : ∀ t : K, eval (update b (e j) t) H ≠ 0 →
          eval (update (uProf P (update (update b (e j) t) xstar
            (-eval (update b (e j) t) Fm₀ / eval (update b (e j) t) Fm₁)) u)
            (upSlot u m) 0) R = 0)
        (z : K) :
        eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) u)
          (upSlot u m) 0) (upSlot u (r j)) z) R = 0 := by
      set b' := update b xstar (-eval b Fm₀ / eval b Fm₁)
      have hbH' := hbH; dsimp only [H] at hbH'; simp only [map_mul, map_prod] at hbH'
      have hbFm₁ : eval b Fm₁ ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH'))
      have hbWcl : eval b (Wcl j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbH') j (Finset.mem_univ j)
      rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl b hbFm₁] at hbWcl
      have hbW_ne : eval b' (Wpoly j) ≠ 0 := right_ne_zero_of_mul hbWcl
      -- Write `lowerA4 (r j)` and `lowerB4 (r j)` linearly in `e j` around `b'`.
      set sj := w3Sub (dIdx5 (r j) u (hru j).symm)
      have he_eq : e j = lowerInitSub (r j) sj := edgeY5_eq_lowerInitSub_w3Sub u (r j) (hru j).symm
      set α := eval (b' ∘ lowerInitSub (r j)) (pderiv sj (topASub P))
      set β := eval (b' ∘ lowerInitSub (r j)) (evalZeroVar sj (topASub P))
      set γ := eval (b' ∘ lowerInitSub (r j)) (pderiv sj (topBSub P))
      set δ := eval (b' ∘ lowerInitSub (r j)) (evalZeroVar sj (topBSub P))
      have hdet : α * δ - β * γ ≠ 0 := by
        have hW_eq : eval b' (Wpoly j) = α * δ - β * γ := by
          dsimp only [Wpoly, α, β, γ, δ]
          rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
          have hAdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA sj)
          have hBdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA sj)
          have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (r j))) hAdec
          have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (r j))) hBdec
          simp only [map_add, map_mul, eval_X] at hAev hBev
          rw [hAev, hBev]; ring
        rwa [← hW_eq]
      let q : Polynomial K := toUni b (e j) H
      have hq_ne : q ≠ 0 := fun h0 ↦ hbH (by
        have hev := congrArg (Polynomial.eval (b (e j))) h0
        rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
      let p : Polynomial K :=
        aeval (fun w ↦ if w = upSlot u (r j) then Polynomial.X
          else Polynomial.C (update (uProf P b' u) (upSlot u m) 0 w)) R
      have hev_p (zval : K) : p.eval zval =
          eval (update (update (uProf P b' u) (upSlot u m) 0) (upSlot u (r j)) zval) R := by
        dsimp only [p]
        clear hR
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = upSlot u (r j)
          · subst hw; simp
          · simp [hw]
      have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt hden ↦ by
        rw [hev_toUni] at hqt
        have hb't : update (update b (e j) t) xstar
            (-eval (update b (e j) t) Fm₀ / eval (update b (e j) t) Fm₁) =
            update b' (e j) t := by
          rw [hFm₀_upd b j t, hFm₁_upd b j t, update_comm (he_ne_xstar j)]
        have hAt : eval (update b' (e j) t) (lowerA4 (polyFn P) (r j)) = α * t + β := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename]
          have hcomp : update b' (e j) t ∘ lowerInitSub (r j) =
              update (b' ∘ lowerInitSub (r j)) sj t := by
            funext w
            by_cases hw : w = sj
            · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
            · simp only [comp_apply]
              rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective (r j) (he.trans he_eq))),
                update_of_ne hw]; rfl
          rw [hcomp]
          have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA sj)
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (r j)) sj t)) hdec
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub (r j)) sj t) (pderiv sj (topASub P)) = α :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA sj) hw)
          have hez : eval (update (b' ∘ lowerInitSub (r j)) sj t) (evalZeroVar sj (topASub P)) = β :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar sj (topASub P) hw)
          rw [h1, hpd, hez]; ring
        have hBt : eval (update b' (e j) t) (lowerB4 (polyFn P) (r j)) = γ * t + δ := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename]
          have hcomp : update b' (e j) t ∘ lowerInitSub (r j) =
              update (b' ∘ lowerInitSub (r j)) sj t := by
            funext w
            by_cases hw : w = sj
            · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
            · simp only [comp_apply]
              rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective (r j) (he.trans he_eq))),
                update_of_ne hw]; rfl
          rw [hcomp]
          have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA sj)
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (r j)) sj t)) hdec
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub (r j)) sj t) (pderiv sj (topBSub P)) = γ :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA sj) hw)
          have hez : eval (update (b' ∘ lowerInitSub (r j)) sj t) (evalZeroVar sj (topBSub P)) = δ :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar sj (topBSub P) hw)
          rw [h1, hpd, hez]; ring
        have hprof_eq : update (uProf P (update b' (e j) t) u) (upSlot u m) 0 =
            update (update (uProf P b' u) (upSlot u m) 0) (upSlot u (r j))
              (-(γ * t + δ) / (α * t + β)) := by
          funext w
          by_cases hw_m : w = upSlot u m
          · subst hw_m
            have hne : upSlot u m ≠ upSlot u (r j) := fun heq ↦
              hrm j (upSlot_injective u hum.symm (hru j) heq).symm
            rw [update_self, update_of_ne hne, update_self]
          · rw [update_of_ne hw_m]
            have hpu : (e j).1 u = false := by
              change (edgeY5 u (r j) (hru j).symm).1 u = false
              rw [edgeY5_eq_lowerInitSub u (r j) (hru j).symm]
              exact lowerInitSub_bit_self u _
            rw [uProf_update_of_bit_false hMA b' u (e j) hpu t w]
            by_cases hw : Cube.weight (Fin.insertNth u true w.1) < 4
            · rw [dite_eq_left hw]
              have hne : w ≠ upSlot u (r j) := fun h1 ↦ not_lt_upSlot (hru j) (h1 ▸ hw)
              rw [update_of_ne hne, update_of_ne hw_m]
            · rw [dite_eq_right hw]
              obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hw
              set k := missCoord (Fin.insertNth u true w.1)
              by_cases hkrj : k = r j
              · have hpk : (e j).1 k = false := by
                  rw [hkrj, he_eq]; exact lowerInitSub_bit_self (r j) sj
                rw [ite_eq_left hpk, heq, hkrj, update_self]
                unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
              · have hkm : k ≠ m := fun h1 ↦ hw_m (by rw [heq, h1])
                have hpk : (e j).1 k = true :=
                  edgeY5_bit_other u (r j) k (hru j).symm hku hkrj
                rw [ite_eq_right (by rw [hpk]; exact (fun h ↦ Bool.noConfusion h))]
                have hne : w ≠ upSlot u (r j) := fun h1 ↦
                  hkrj (upSlot_injective u hku (hru j) (heq.symm.trans h1))
                rw [update_of_ne hne, update_of_ne hw_m, heq, uProf_upSlot P b' hku]
        rw [hev_p, ← hprof_eq, ← hb't]
        exact hR t hqt
      rw [← hev_p, hp0, Polynomial.eval_zero]
    -- Apply `h1step` successively for `j = 2`, then `j = 1`, then `j = 0`!
    have hstep2 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) u)
          (upSlot u m) 0) (upSlot u (r 2)) z₂) Q0 = 0 := by
      refine h1step 2 b hbH Q0 (fun t htH ↦ ?_) z₂
      have htH' := htH; dsimp only [H] at htH'; simp only [map_mul, map_prod] at htH'
      have htG : eval (update b (e 2) t) G ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul htH'))
      have htFm₁ : eval (update b (e 2) t) Fm₁ ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul htH'))
      have htA : ∀ k : Fin 5, k ≠ u → k ≠ m →
          eval (update (update b (e 2) t) xstar
            (-eval (update b (e 2) t) Fm₀ / eval (update b (e 2) t) Fm₁))
            (lowerA4 (polyFn P) k) ≠ 0 := by
        intro k hku hkm
        have hk_mem : k ∈ (Finset.univ.erase m).erase u :=
          Finset.mem_erase.mpr ⟨hku, Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩⟩
        have hex : ∃ j : Fin 3, r j = k := by
          have hsub : (Finset.univ.image r) = (Finset.univ.erase m).erase u := by
            refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_erase.mpr ⟨hru j, Finset.mem_erase.mpr ⟨hrm j, Finset.mem_univ _⟩⟩
            · rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hum, Finset.mem_univ u⟩),
                Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
          rw [← hsub] at hk_mem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk_mem
          exact ⟨j, hj⟩
        obtain ⟨j, rfl⟩ := hex
        have hAcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul htH'))
          j (Finset.mem_univ j)
        rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl _ htFm₁] at hAcl
        exact right_ne_zero_of_mul hAcl
      have hQ := hzero (update b (e 2) t) htG htFm₁ htA
      rwa [show Q0 = evalZeroVar (upSlot u m) Q from rfl, eval_evalZeroVar, update_idem]
    -- Now sweep `j = 1`:
    let Q1 : MvPolynomial NonTop4 K := aeval (update X (upSlot u (r 2)) (C z₂)) Q0
    have hev_Q1 (g : NonTop4 → K) : eval g Q1 = eval (update g (upSlot u (r 2)) z₂) Q0 := by
      dsimp only [Q1]
      induction Q0 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot u (r 2)
        · subst hw; simp
        · simp [hw]
    have hstep1 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) u)
          (upSlot u m) 0) (upSlot u (r 1)) z₁) Q1 = 0 := by
      refine h1step 1 b hbH Q1 (fun t htH ↦ ?_) z₁
      rw [hev_Q1]; exact hstep2 (update b (e 1) t) htH
    -- Finally sweep `j = 0`:
    let Q2 : MvPolynomial NonTop4 K := aeval (update X (upSlot u (r 1)) (C z₁)) Q1
    have hev_Q2 (g : NonTop4 → K) : eval g Q2 = eval (update g (upSlot u (r 1)) z₁) Q1 := by
      dsimp only [Q2]
      induction Q1 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot u (r 1)
        · subst hw; simp
        · simp [hw]
    have hstep0 := h1step 0 a haH Q2 (fun t htH ↦ by rw [hev_Q2]; exact hstep1 (update a (e 0) t) htH) z₀
    rw [hev_Q2, hev_Q1] at hstep0
    exact hstep0
  -- Conclude `Q0 = 0` by picking a generic assignment `a₀` with `eval a₀ H ≠ 0` and varying the 11 direct coords!
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
  -- Map `g : NonTop4 → K` to `InitialData 4 K` by placing `g` on the 11 direct coords of `U_u` and `a₀` elsewhere.
  let emb (g : NonTop4 → K) : InitialData 4 K := fun x ↦
    if hx : x.1 u = true then
      g ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
    else a₀ x
  let H_on_g : MvPolynomial NonTop4 K :=
    aeval (fun x : InitialVertex 4 ↦
      if hx : x.1 u = true then
        X ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
      else C (a₀ x)) H
  have hev_Hg (g : NonTop4 → K) : eval g H_on_g = eval (emb g) H := by
    dsimp only [H_on_g, emb]
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ x hp₁ =>
      simp only [map_mul, aeval_X, eval_X, hp₁]
      by_cases hx : x.1 u = true
      · simp [hx]
      · simp [hx]
  have hHg_ne : H_on_g ≠ 0 := by
    intro h0
    let g₀ : NonTop4 → K := fun w ↦
      if hw : Cube.weight (Fin.insertNth u true w.1) < 4 then a₀ ⟨Fin.insertNth u true w.1, hw⟩ else 0
    have hev := congrArg (MvPolynomial.eval g₀) h0
    rw [map_zero, hev_Hg] at hev
    have hemb : emb g₀ = a₀ := by
      funext x
      dsimp only [emb, g₀]
      by_cases hx : x.1 u = true
      · rw [dite_eq_left hx]
        have hx_eq : Fin.insertNth u true (Fin.removeNth u x.1) = x.1 := insertNth_removeNth_of_eq u true x.1 hx
        have hlt : Cube.weight (Fin.insertNth u true (Fin.removeNth u x.1)) < 4 := by
          rw [hx_eq]; exact x.2
        rw [dite_eq_left hlt]
        exact congrArg a₀ (Subtype.ext hx_eq)
      · rw [dite_eq_right hx]
    rw [hemb] at hev
    exact ha₀ hev
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := H_on_g) hHg_ne fun g hg ↦ ?_
  rw [hev_Hg] at hg
  have hsw := hsweep_at (emb g) hg (g (upSlot u (r 0))) (g (upSlot u (r 1))) (g (upSlot u (r 2)))
  have hcongr : eval g Q0 =
      eval (update (update (update (update (uProf P
          (update (emb g) xstar (-eval (emb g) Fm₀ / eval (emb g) Fm₁)) u)
          (upSlot u m) 0)
          (upSlot u (r 0)) (g (upSlot u (r 0))))
          (upSlot u (r 1)) (g (upSlot u (r 1))))
          (upSlot u (r 2)) (g (upSlot u (r 2)))) Q0 := by
    refine eval_congr_vars fun w hw ↦ ?_
    have hwm : w ≠ upSlot u m := fun h1 ↦ notMem_vars_evalZeroVar (upSlot u m) Q (by subst h1; exact hw)
    by_cases hwr2 : w = upSlot u (r 2)
    · subst hwr2; rw [update_self]
    · rw [update_of_ne hwr2]
      by_cases hwr1 : w = upSlot u (r 1)
      · subst hwr1; rw [update_self]
      · rw [update_of_ne hwr1]
        by_cases hwr0 : w = upSlot u (r 0)
        · subst hwr0; rw [update_self]
        · rw [update_of_ne hwr0, update_of_ne hwm]
          have hlt : Cube.weight (Fin.insertNth u true w.1) < 4 := by
            by_contra hge
            obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hge
            set k := missCoord (Fin.insertNth u true w.1)
            have hkm : k ≠ m := fun h1 ↦ hwm (by rw [heq, h1])
            have hk_mem : k ∈ (Finset.univ.erase m).erase u :=
              Finset.mem_erase.mpr ⟨hku, Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩⟩
            have hsub : (Finset.univ.image r) = (Finset.univ.erase m).erase u := by
              refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_erase.mpr ⟨hru j, Finset.mem_erase.mpr ⟨hrm j, Finset.mem_univ _⟩⟩
              · rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin,
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hum, Finset.mem_univ u⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
            rw [← hsub] at hk_mem
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk_mem
            fin_cases j
            · exact hwr0 (by rw [heq, ← hj]; rfl)
            · exact hwr1 (by rw [heq, ← hj]; rfl)
            · exact hwr2 (by rw [heq, ← hj]; rfl)
          rw [uProf_of_lt P _ u w hlt,
            update_of_ne (lowerInitSub_ne_upperDirect m u hum vstar hv_bit w hlt).symm]
          dsimp only [emb]
          have hbit : (⟨Fin.insertNth u true w.1, hlt⟩ : InitialVertex 4).1 u = true := by
            simp [Fin.insertNth_apply_same]
          rw [dite_eq_left hbit]
          exact (congrArg g (Subtype.ext (v5_removeNth_insertNth u true w.1))).symm
  rw [hcongr, hsw]

/-- Nondegeneracy of `clearedUpperZero P i₀ m R` modulo `F(L_m)` whenever `evalZeroVar (upSlot i₀ m) R ≠ 0`,
`F` has a variable avoiding `U_{i₀}`, and `F(L_m)` does not kill `L_r` (`r ≠ m, i₀`). -/
theorem not_dvd_clearedUpperZero_on_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    {m i₀ : Fin 5} (hi₀m : i₀ ≠ m)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv_bit : vstar.1 (dIdx5 m i₀ hi₀m) = false)
    (hLr : ∀ r : Fin 5, r ≠ m → r ≠ i₀ →
      ¬ (rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r) ∧
      ∀ hri : i₀ ≠ r, ¬ (rename (lowerInitSub m) F ∣
        rename (lowerInitSub r) (wronskianSub P (w3Sub (dIdx5 r i₀ hri)))))
    {R : MvPolynomial NonTop4 K} (hRdeg : ∀ w, R.degreeOf w ≤ 1)
    (hR0 : evalZeroVar (upSlot i₀ m) R ≠ 0) :
    ¬ (rename (lowerInitSub m) F ∣ clearedUpperZero P i₀ m R) := by
  intro hdvd
  apply hR0
  have hBne := topBSub_ne_zero' h
  have hBdeg := degreeOf_topBSub_le_one h.multiAffine
  have hFdeg : ∀ w, F.degreeOf w ≤ 1 := fun w ↦ (degreeOf_dvd_le hBne hF_dvd w).trans (hBdeg w)
  have hFm_deg : (rename (lowerInitSub m) F).degreeOf (lowerInitSub m vstar) ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective m) vstar).le.trans (hFdeg vstar)
  refine eq_zero_of_eval_upperZero_on_F h hF_irr hF_dvd hi₀m hvF hv_bit hLr (G := 1) one_ne_zero
    fun a _ hFm₁ hA ↦ ?_
  set a' := update a (lowerInitSub m vstar)
    (-eval a (evalZeroVar (lowerInitSub m vstar) (rename (lowerInitSub m) F)) /
      eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)))
  have hFm0 : eval a' (rename (lowerInitSub m) F) = 0 := eval_ratSub_self hFm_deg a hFm₁
  obtain ⟨q, hq⟩ := hdvd
  have hcl0 : eval a' (clearedUpperZero P i₀ m R) = 0 := by
    rw [hq, map_mul, hFm0, zero_mul]
  rw [eval_clearedUpperZero hi₀m.symm hRdeg a' hA] at hcl0
  have hprod_ne : (∏ k ∈ (Finset.univ.erase i₀).erase m, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      hA k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  exact (mul_eq_zero.mp hcl0).resolve_left hprod_ne

/-- If `F` has a variable `v` with `v.1 (dIdx5 m r hrm) = true`, then `F(L_m)` cannot divide any
nonzero polynomial supported on `L_r`. -/
theorem not_dvd_lower_of_exists_bit_true {F : MvPolynomial NonTop4 K}
    {m r : Fin 5} (hrm : r ≠ m)
    (hex : ∃ v ∈ F.vars, v.1 (dIdx5 m r hrm) = true)
    {R : MvPolynomial NonTop4 K} (hR : R ≠ 0) :
    ¬ (rename (lowerInitSub m) F ∣ rename (lowerInitSub r) R) := by
  intro hdvd
  obtain ⟨v, hvF, hv_bit⟩ := hex
  have hR_ne : rename (lowerInitSub r) R ≠ 0 := fun h0 ↦
    hR (rename_injective (lowerInitSub r) (lowerInitSub_injective r) (by rw [h0, map_zero]))
  have hv_mem : lowerInitSub m v ∈ (rename (lowerInitSub m) F).vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) F v).mpr hvF
  have hv_not : lowerInitSub m v ∉ (rename (lowerInitSub r) R).vars := fun hmem ↦ by
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub r) R hmem)
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 r) hw
    rw [lowerInitSub_bit_self r w, lowerInitSub_bit m r hrm v, hv_bit] at hb
    exact (fun h ↦ Bool.noConfusion h) hb
  exact notMem_vars_of_dvd hR_ne hdvd hv_not hv_mem

/-- `F(L_m)` cannot divide `lowerA4 m` when `Irreducible F` and `F ∣ topBSub P`. -/
theorem not_dvd_lowerA4_self [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P) (m : Fin 5) :
    ¬ (rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) m) := by
  rw [lowerA4_eq_rename_topASub h.multiAffine]
  intro hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hF_dvd_A : F ∣ topASub P := by
    have : Nonempty NonTop4 := ⟨bSub⟩
    let g := Function.invFun (lowerInitSub m)
    have hgf : g ∘ lowerInitSub m = id := funext (Function.leftInverse_invFun (lowerInitSub_injective m))
    have h1 := congrArg (rename g) hq
    rw [map_mul, rename_rename, rename_rename, hgf, rename_id, AlgHom.id_apply, AlgHom.id_apply] at h1
    exact ⟨rename g q, h1⟩
  exact hF_irr.not_isUnit ((coprime_topABSub h.irreducible h.fullSupport h.multiAffine).2.2 F hF_dvd_A hF_dvd)

theorem eq_zero_of_eval_upperZero_on_F_nd [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    {m u : Fin 5} (hum : u ≠ m)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv_bit : vstar.1 (dIdx5 m u hum) = false)
    (hLr : ∀ r : Fin 5, r ≠ m → r ≠ u →
      ¬ (rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r) ∧
      ∀ hru : u ≠ r, ¬ (rename (lowerInitSub m) F ∣
        rename (lowerInitSub r) (wronskianSub P (w3Sub (dIdx5 r u hru)))))
    {G : MvPolynomial (InitialVertex 4) K} (hG_nd : ¬ rename (lowerInitSub m) F ∣ G)
    (Q : MvPolynomial NonTop4 K)
    (hzero : ∀ a : InitialData 4 K,
      eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)) ≠ 0 →
      (∀ r : Fin 5, r ≠ u →
        eval (update a (lowerInitSub m vstar)
          (-eval a (evalZeroVar (lowerInitSub m vstar) (rename (lowerInitSub m) F)) /
            eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F))))
          (lowerA4 (polyFn P) r) ≠ 0) →
      eval (update a (lowerInitSub m vstar)
        (-eval a (evalZeroVar (lowerInitSub m vstar) (rename (lowerInitSub m) F)) /
          eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)))) G ≠ 0 →
      eval (update (uProf P (update a (lowerInitSub m vstar)
          (-eval a (evalZeroVar (lowerInitSub m vstar) (rename (lowerInitSub m) F)) /
            eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)))) u)
        (upSlot u m) 0) Q = 0) :
    evalZeroVar (upSlot u m) Q = 0 := by
  set Fm := rename (lowerInitSub m) F
  set xstar := lowerInitSub m vstar
  have hFm_irr : Irreducible Fm := irreducible_rename_of_injective (lowerInitSub_injective m) hF_irr
  have hFm_prime : Prime Fm := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFm_irr
  have hFm_deg : Fm.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective m) vstar).le.trans
      ((degreeOf_dvd_le (topBSub_ne_zero' h) hF_dvd vstar).trans (degreeOf_topBSub_le_one h.multiAffine vstar))
  have hxFm : xstar ∈ Fm.vars := (mem_vars_rename_of_injective (lowerInitSub_injective m) F vstar).mpr hvF
  have hAm_nd : ¬ Fm ∣ lowerA4 (polyFn P) m := not_dvd_lowerA4_self h hF_irr hF_dvd m
  have hGA_nd : ¬ Fm ∣ G * lowerA4 (polyFn P) m := fun hd ↦ (hFm_prime.dvd_or_dvd hd).elim hG_nd hAm_nd
  refine eq_zero_of_eval_upperZero_on_F h hF_irr hF_dvd hum hvF hv_bit hLr
    (ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm hGA_nd) fun a haGA hF1 hA' ↦ ?_
  rw [eval_ratSubClear _ _ xstar le_rfl a hF1] at haGA
  have hGA' := right_ne_zero_of_mul haGA
  rw [map_mul] at hGA'
  refine hzero a hF1 (fun r hru ↦ ?_) (left_ne_zero_of_mul hGA')
  by_cases hrm : r = m
  · subst hrm; exact right_ne_zero_of_mul hGA'
  · exact hA' r hru hrm

set_option maxHeartbeats 800000 in
/-- **Master zero-slot Wronskian propagation lemma on `H_m = {F(L_m) = 0}`:**
Given irreducible `F ∣ topBSub P`, distinct `m, i₀, u : Fin 5`, and a vertex `p : InitialVertex 4`
with `p.1 m = true`, `p.1 i₀ = false`, `p.1 u = false`:
if `U_u` sweeps `H_m` (`∃ v ∈ F.vars, v.1 (dIdx5 m u) = false`),
`U_{i₀}` is nondegenerate on `H_m` (`¬ Fm ∣ clearedUpperZero i₀ m A ∨ ¬ Fm ∣ clearedUpperZero i₀ m B`),
all `L_r` (`r ≠ m`) are unkilled by `Fm`,
every slot of `U_{i₀}` moved by `p` is already dead at `y_{dIdx5 i₀ m} = 0`,
and every slot of `U_u` moved by `p` EXCEPT `r_tgt` is already dead at `y_{dIdx5 u m} = 0`,
then `W_{upSlot u r_tgt}|_{upSlot u m = 0} = 0`! -/
theorem zeroSlot_propagate_on_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    {m i₀ u r_tgt : Fin 5} (hi₀m : i₀ ≠ m) (hum : u ≠ m) (_hi₀u : i₀ ≠ u)
    (hrtm : r_tgt ≠ m) (hrtu : r_tgt ≠ u)
    (p : InitialVertex 4) (hpm : p.1 m = true) (hpi₀ : p.1 i₀ = false)
    (hpu : p.1 u = false) (hprt : p.1 r_tgt = false)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv_bit : vstar.1 (dIdx5 m u hum) = false)
    (hLr : ∀ r : Fin 5, r ≠ m →
      ¬ (rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r) ∧
      ∀ s : NonTop4, ¬ (rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s)))
    (hi₀_nd : ¬ (rename (lowerInitSub m) F ∣ clearedUpperZero P i₀ m (topASub P)) ∨
              ¬ (rename (lowerInitSub m) F ∣ clearedUpperZero P i₀ m (topBSub P)))
    (hsrc_dead : ∀ r : Fin 5, r ≠ m → r ≠ i₀ → p.1 r = false →
      evalZeroVar (upSlot i₀ m) (wronskianSub P (upSlot i₀ r)) = 0)
    (hdst_dead : ∀ r : Fin 5, r ≠ m → r ≠ u → r ≠ r_tgt → p.1 r = false →
      evalZeroVar (upSlot u m) (wronskianSub P (upSlot u r)) = 0) :
    evalZeroVar (upSlot u m) (wronskianSub P (upSlot u r_tgt)) = 0 := by
  classical
  have hMA := h.multiAffine
  have hBne := topBSub_ne_zero' h
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hAdeg := degreeOf_topASub_le_one hMA
  have hFdeg : ∀ w, F.degreeOf w ≤ 1 := fun w ↦ (degreeOf_dvd_le hBne hF_dvd w).trans (hBdeg w)
  set Fm := rename (lowerInitSub m) F
  set xstar := lowerInitSub m vstar
  have hFm_irr : Irreducible Fm := irreducible_rename_of_injective (lowerInitSub_injective m) hF_irr
  have hFm_deg : Fm.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective m) vstar).le.trans (hFdeg vstar)
  have hxFm : xstar ∈ Fm.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) F vstar).mpr hvF
  set Fm₀ := evalZeroVar xstar Fm
  set Fm₁ := pderiv xstar Fm
  -- Coordinate of `p` inside `L_{r_tgt}`:
  let s_rt : NonTop4 := ⟨Fin.removeNth r_tgt p.1, removeNth_ne_top4V r_tgt p⟩
  have hp_eq_rt : p = lowerInitSub r_tgt s_rt :=
    Subtype.ext (insertNth_removeNth_of_eq r_tgt false p.1 hprt).symm
  have hp_not_Fm : p ∉ Fm.vars := fun hmem ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hmem)
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hv
    rw [lowerInitSub_bit_self m v, hpm] at hb
    exact (fun h ↦ Bool.noConfusion h) hb
  have hp_ne_xstar : p ≠ xstar := fun heq ↦ hp_not_Fm (heq ▸ hxFm)
  -- Also note `A|_{upSlot u m = 0}` and `B|_{upSlot u m = 0}` cannot both be 0 (coprimality!).
  have hu_not_both : evalZeroVar (upSlot u m) (topASub P) ≠ 0 ∨
      evalZeroVar (upSlot u m) (topBSub P) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hX_A : X (upSlot u m) ∣ topASub P := ⟨pderiv (upSlot u m) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (upSlot u m)); rwa [hboth.1, add_zero] at h1⟩
    have hX_B : X (upSlot u m) ∣ topBSub P := ⟨pderiv (upSlot u m) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (upSlot u m)); rwa [hboth.2, add_zero] at h1⟩
    have hunit := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (upSlot u m)) hX_A hX_B
    obtain ⟨uinv, huinv⟩ := hunit.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  have hu_nd : ¬ Fm ∣ clearedUpperZero P u m (topASub P) ∨
      ¬ Fm ∣ clearedUpperZero P u m (topBSub P) := by
    rcases hu_not_both with hA0 | hB0
    · left
      exact not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd hum hvF hv_bit
        (fun r hrm hru ↦ ⟨(hLr r hrm).1, fun _ ↦ (hLr r hrm).2 _⟩) hAdeg hA0
    · right
      exact not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd hum hvF hv_bit
        (fun r hrm hru ↦ ⟨(hLr r hrm).1, fun _ ↦ (hLr r hrm).2 _⟩) hBdeg hB0
  -- Pick fixed `R_i₀ ∈ {A, B}` and `R_u ∈ {A, B}` not divisible by `Fm` so BOTH `a'` and `a''` stay nonzero!
  have hnd_Am : ¬ Fm ∣ lowerA4 (polyFn P) m := not_dvd_lowerA4_self h hF_irr hF_dvd m
  have hnd_A : ∀ r : Fin 5, ¬ Fm ∣ lowerA4 (polyFn P) r := fun r ↦ by
    by_cases hrm : r = m
    · subst hrm; exact hnd_Am
    · exact (hLr r hrm).1
  have hnd_W : ¬ Fm ∣ rename (lowerInitSub r_tgt) (wronskianSub P s_rt) :=
    (hLr r_tgt hrtm).2 s_rt
  let prodA : MvPolynomial (InitialVertex 4) K :=
    ∏ r : Fin 5, ratSubClear Fm₀ Fm₁ xstar ((lowerA4 (polyFn P) r).degreeOf xstar) (lowerA4 (polyFn P) r)
  let Wcl := ratSubClear Fm₀ Fm₁ xstar
    ((rename (lowerInitSub r_tgt) (wronskianSub P s_rt)).degreeOf xstar)
    (rename (lowerInitSub r_tgt) (wronskianSub P s_rt))
  have hprodA_ne : prodA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦
    ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm (hnd_A r)
  have hWcl_ne : Wcl ≠ 0 := ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm hnd_W
  -- Helper: given `C_i₀` and `C_u` (each `A` or `B`) with `¬ Fm ∣ clearedUpperZero ...`, run the argument!
  have hcore : ∀ (Ri₀ Ru : MvPolynomial NonTop4 K),
      (Ri₀ = topASub P ∨ Ri₀ = topBSub P) → (Ru = topASub P ∨ Ru = topBSub P) →
      ¬ Fm ∣ clearedUpperZero P i₀ m Ri₀ → ¬ Fm ∣ clearedUpperZero P u m Ru →
      evalZeroVar (upSlot u m) (wronskianSub P (upSlot u r_tgt)) = 0 := by
    intro Ri₀ Ru hRi₀ hRu hnd_i₀ hnd_u
    have hRi₀_deg : ∀ w, Ri₀.degreeOf w ≤ 1 := by rcases hRi₀ with rfl | rfl <;> assumption
    have hRu_deg : ∀ w, Ru.degreeOf w ≤ 1 := by rcases hRu with rfl | rfl <;> assumption
    let Ci₀ := ratSubClear Fm₀ Fm₁ xstar
      ((clearedUpperZero P i₀ m Ri₀).degreeOf xstar) (clearedUpperZero P i₀ m Ri₀)
    let Cu := ratSubClear Fm₀ Fm₁ xstar
      ((clearedUpperZero P u m Ru).degreeOf xstar) (clearedUpperZero P u m Ru)
    let G : MvPolynomial (InitialVertex 4) K := prodA * Wcl * Ci₀ * Cu
    have hG_ne : G ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hprodA_ne hWcl_ne)
        (ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm hnd_i₀))
        (ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm hnd_u)
    have hG_extract (b : InitialData 4 K) (hbG : eval b G ≠ 0) (hbFm₁ : eval b Fm₁ ≠ 0) :
        let b' := update b xstar (-eval b Fm₀ / eval b Fm₁)
        (∀ r : Fin 5, eval b' (lowerA4 (polyFn P) r) ≠ 0) ∧
        eval (b' ∘ lowerInitSub r_tgt) (wronskianSub P s_rt) ≠ 0 ∧
        eval (update (uProf P b' i₀) (upSlot i₀ m) 0) Ri₀ ≠ 0 ∧
        eval (update (uProf P b' u) (upSlot u m) 0) Ru ≠ 0 := by
      have hbG' := hbG; dsimp only [G, prodA] at hbG'; simp only [map_mul, map_prod] at hbG'
      have hAall : ∀ r : Fin 5, eval (update b xstar (-eval b Fm₀ / eval b Fm₁)) (lowerA4 (polyFn P) r) ≠ 0 := by
        intro r
        have h1 := Finset.prod_ne_zero_iff.mp
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG'))) r (Finset.mem_univ r)
        rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl b hbFm₁] at h1
        exact right_ne_zero_of_mul h1
      have hWne : eval (update b xstar (-eval b Fm₀ / eval b Fm₁) ∘ lowerInitSub r_tgt) (wronskianSub P s_rt) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG'))
        rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl b hbFm₁, eval_rename] at h1
        exact right_ne_zero_of_mul h1
      have hCi₀ : eval (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) i₀) (upSlot i₀ m) 0) Ri₀ ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hbG')
        rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl b hbFm₁,
          eval_clearedUpperZero hi₀m.symm hRi₀_deg _ (fun k _ _ ↦ hAall k)] at h1
        exact right_ne_zero_of_mul (right_ne_zero_of_mul h1)
      have hCu : eval (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) u) (upSlot u m) 0) Ru ≠ 0 := by
        have h1 := right_ne_zero_of_mul hbG'
        rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl b hbFm₁,
          eval_clearedUpperZero hum.symm hRu_deg _ (fun k _ _ ↦ hAall k)] at h1
        exact right_ne_zero_of_mul (right_ne_zero_of_mul h1)
      exact ⟨hAall, hWne, hCi₀, hCu⟩
    refine eq_zero_of_eval_upperZero_on_F h hF_irr hF_dvd hum hvF hv_bit
      (fun r hrm hru ↦ ⟨(hLr r hrm).1, fun _ ↦ (hLr r hrm).2 _⟩) hG_ne fun a haG hFm₁ _ ↦ ?_
    set a' := update a xstar (-eval a Fm₀ / eval a Fm₁)
    obtain ⟨hAall, hWrt_ne, hRi₀_ne, _⟩ := hG_extract a haG hFm₁
    have hZm_eq : lowerZ P id a' m = 0 := by
      have hFm0 : eval a' Fm = 0 := eval_ratSub_self hFm_deg a hFm₁
      obtain ⟨q, hq⟩ := hF_dvd
      have hBm0 : eval a' (lowerB4 (polyFn P) m) = 0 := by
        rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul]
        change eval a' Fm * eval a' (rename (lowerInitSub m) q) = 0
        rw [hFm0, zero_mul]
      unfold lowerZ; simp only [Function.comp_id]; rw [hBm0, neg_zero, zero_div]
    have huProf_i₀_z : uProf P a' i₀ (upSlot i₀ m) = 0 := by
      rw [uProf_upSlot P a' hi₀m.symm, hZm_eq]
    have huProf_u_z : uProf P a' u (upSlot u m) = 0 := by
      rw [uProf_upSlot P a' hum.symm, hZm_eq]
    let toUniP (R : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
      aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a w)) R
    have hev_toUniP (R : MvPolynomial (InitialVertex 4) K) (t : K) :
        (toUniP R).eval t = eval (update a p t) R := by
      dsimp only [toUniP]
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
        by_cases hw : w = p
        · subst hw; simp
        · simp [hw]
    have hqG_ne : toUniP G * (Polynomial.X - Polynomial.C (a p)) ≠ 0 := by
      refine mul_ne_zero (fun h0 ↦ haG ?_) (Polynomial.X_sub_C_ne_zero _)
      have hev := congrArg (Polynomial.eval (a p)) h0
      rw [Polynomial.eval_zero, hev_toUniP, update_eq_self] at hev; exact hev
    obtain ⟨t, ht_ne⟩ : ∃ t : K, (toUniP G * (Polynomial.X - Polynomial.C (a p))).eval t ≠ 0 := by
      by_contra hall; push Not at hall
      exact hqG_ne (Polynomial.funext fun t ↦ by rw [Polynomial.eval_zero]; exact hall t)
    rw [Polynomial.eval_mul, hev_toUniP, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht_ne
    have htG : eval (update a p t) G ≠ 0 := left_ne_zero_of_mul ht_ne
    have ht_diff : t ≠ a p := sub_ne_zero.mp (right_ne_zero_of_mul ht_ne)
    have hFm₀_p : eval (update a p t) Fm₀ = eval a Fm₀ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_Fm (vars_evalZeroVar_subset xstar Fm hw))
    have hFm₁_p : eval (update a p t) Fm₁ = eval a Fm₁ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_Fm (vars_pderiv_subset xstar Fm hw))
    have ha''_eq : update (update a p t) xstar
        (-eval (update a p t) Fm₀ / eval (update a p t) Fm₁) = update a' p t := by
      rw [hFm₀_p, hFm₁_p, update_comm hp_ne_xstar]
    set a'' := update a' p t
    obtain ⟨hAall'', _, hRi₀_ne'', hRu_ne''⟩ := hG_extract (update a p t) htG (hFm₁_p.symm ▸ hFm₁)
    rw [ha''_eq] at hAall'' hRi₀_ne'' hRu_ne''
    have hZm''_eq : lowerZ P id a'' m = 0 := by
      have hFm0 : eval a'' Fm = 0 := by
        rw [← ha''_eq]; exact eval_ratSub_self hFm_deg (update a p t) (hFm₁_p.symm ▸ hFm₁)
      obtain ⟨q, hq⟩ := hF_dvd
      have hBm0 : eval a'' (lowerB4 (polyFn P) m) = 0 := by
        rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul]
        change eval a'' Fm * eval a'' (rename (lowerInitSub m) q) = 0
        rw [hFm0, zero_mul]
      unfold lowerZ; simp only [Function.comp_id]; rw [hBm0, neg_zero, zero_div]
    have huProf_i₀_z'' : uProf P a'' i₀ (upSlot i₀ m) = 0 := by
      rw [uProf_upSlot P a'' hi₀m.symm, hZm''_eq]
    have huProf_u_z'' : uProf P a'' u (upSlot u m) = 0 := by
      rw [uProf_upSlot P a'' hum.symm, hZm''_eq]
    -- 1. `U_{i₀}` is constant wrt `p`.
    have hi₀_const :
        eval (uProf P a' i₀) (topASub P) * eval (uProf P a'' i₀) (topBSub P) =
          eval (uProf P a'' i₀) (topASub P) * eval (uProf P a' i₀) (topBSub P) := by
      refine cross_eq_of_dead_diff_on_zeroSlot hMA (dIdx5 i₀ m hi₀m.symm)
        (by rw [← upSlot_eq_w3Sub_dIdx5 i₀ m hi₀m.symm, huProf_i₀_z])
        (by rw [← upSlot_eq_w3Sub_dIdx5 i₀ m hi₀m.symm, huProf_i₀_z''])
        fun s hs_diff ↦ ?_
      have hupd := uProf_update_of_bit_false hMA a' i₀ p hpi₀ t s
      by_cases hw : Cube.weight (Fin.insertNth i₀ true s.1) < 4
      · rw [dite_eq_left hw] at hupd; exact absurd hupd.symm hs_diff
      · rw [dite_eq_right hw] at hupd
        obtain ⟨heq, hki₀⟩ := eq_upSlot_of_not_lt i₀ s hw
        set k := missCoord (Fin.insertNth i₀ true s.1)
        by_cases hkm : k = m
        · exfalso; apply hs_diff
          rw [heq, hkm, huProf_i₀_z, huProf_i₀_z'']
        · by_cases hpk : p.1 k = false
          · rw [← upSlot_eq_w3Sub_dIdx5 i₀ m hi₀m.symm, heq]
            exact hsrc_dead k hkm hki₀ hpk
          · rw [ite_eq_right hpk] at hupd
            exfalso; apply hs_diff
            rw [heq, uProf_upSlot P a' hki₀, ← heq]; exact hupd.symm
    -- 2. By 5-cube consistency, `U_u` is also constant wrt `p`.
    have hcr' := cross_uProf h a' hAall i₀ u
    have hcr'' := cross_uProf h a'' hAall'' i₀ u
    have hRi₀_ne' : eval (uProf P a' i₀) Ri₀ ≠ 0 := by
      have hupd : update (uProf P a' i₀) (upSlot i₀ m) 0 = uProf P a' i₀ := by rw [← huProf_i₀_z, update_eq_self]
      rwa [hupd] at hRi₀_ne
    have hRi₀_ne''_clean : eval (uProf P a'' i₀) Ri₀ ≠ 0 := by
      have hupd : update (uProf P a'' i₀) (upSlot i₀ m) 0 = uProf P a'' i₀ := by rw [← huProf_i₀_z'', update_eq_self]
      rwa [hupd] at hRi₀_ne''
    have hu_const :
        eval (uProf P a' u) (topASub P) * eval (uProf P a'' u) (topBSub P) =
          eval (uProf P a'' u) (topASub P) * eval (uProf P a' u) (topBSub P) := by
      rcases hRi₀ with rfl | rfl
      · have hmul2 : eval (uProf P a' i₀) (topASub P) * eval (uProf P a'' i₀) (topASub P) *
            (eval (uProf P a' u) (topASub P) * eval (uProf P a'' u) (topBSub P) -
             eval (uProf P a'' u) (topASub P) * eval (uProf P a' u) (topBSub P)) = 0 := by
          linear_combination
            eval (uProf P a' i₀) (topASub P) * eval (uProf P a' u) (topASub P) * hcr''
            - eval (uProf P a'' i₀) (topASub P) * eval (uProf P a'' u) (topASub P) * hcr'
            + eval (uProf P a' u) (topASub P) * eval (uProf P a'' u) (topASub P) * hi₀_const
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_left (mul_ne_zero hRi₀_ne' hRi₀_ne''_clean))
      · have hmul2 : eval (uProf P a' i₀) (topBSub P) * eval (uProf P a'' i₀) (topBSub P) *
            (eval (uProf P a' u) (topASub P) * eval (uProf P a'' u) (topBSub P) -
             eval (uProf P a'' u) (topASub P) * eval (uProf P a' u) (topBSub P)) = 0 := by
          linear_combination
            -eval (uProf P a'' i₀) (topBSub P) * eval (uProf P a'' u) (topBSub P) * hcr'
            + eval (uProf P a' i₀) (topBSub P) * eval (uProf P a' u) (topBSub P) * hcr''
            + eval (uProf P a' u) (topBSub P) * eval (uProf P a'' u) (topBSub P) * hi₀_const
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_left (mul_ne_zero hRi₀_ne' hRi₀_ne''_clean))
    -- 3. Telescope all dead slots of `U_u` except `upSlot u r_tgt`:
    let g_mid := update (uProf P a' u) (upSlot u r_tgt) (lowerZ P id a'' r_tgt)
    have hmid_z : g_mid (upSlot u m) = 0 := by
      have hne : upSlot u m ≠ upSlot u r_tgt := fun heq ↦
        hrtm (upSlot_injective u hum.symm hrtu heq).symm
      dsimp only [g_mid]; rw [update_of_ne hne, huProf_u_z]
    have hmid_const :
        eval g_mid (topASub P) * eval (uProf P a'' u) (topBSub P) =
          eval (uProf P a'' u) (topASub P) * eval g_mid (topBSub P) := by
      refine cross_eq_of_dead_diff_on_zeroSlot hMA (dIdx5 u m hum.symm)
        (by rw [← upSlot_eq_w3Sub_dIdx5 u m hum.symm, hmid_z])
        (by rw [← upSlot_eq_w3Sub_dIdx5 u m hum.symm, huProf_u_z''])
        fun s hs_diff ↦ ?_
      have hupd := uProf_update_of_bit_false hMA a' u p hpu t s
      by_cases hsrt : s = upSlot u r_tgt
      · exfalso; apply hs_diff
        subst hsrt
        dsimp only [g_mid]; rw [update_self, uProf_upSlot P a'' hrtu]
      · dsimp only [g_mid] at hs_diff; rw [update_of_ne hsrt] at hs_diff
        by_cases hw : Cube.weight (Fin.insertNth u true s.1) < 4
        · rw [dite_eq_left hw] at hupd; exact absurd hupd.symm hs_diff
        · rw [dite_eq_right hw] at hupd
          obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u s hw
          set k := missCoord (Fin.insertNth u true s.1)
          by_cases hkm : k = m
          · exfalso; apply hs_diff
            rw [heq, hkm, huProf_u_z, huProf_u_z'']
          · have hkrt : k ≠ r_tgt := fun h1 ↦ hsrt (by rw [heq, h1])
            by_cases hpk : p.1 k = false
            · rw [← upSlot_eq_w3Sub_dIdx5 u m hum.symm, heq]
              exact hdst_dead k hkm hku hkrt hpk
            · rw [ite_eq_right hpk] at hupd
              exfalso; apply hs_diff
              rw [heq, uProf_upSlot P a' hku, ← heq]; exact hupd.symm
    -- Cancel `Ru(uProf P a'' u) ≠ 0` between `hu_const` and `hmid_const`!
    have hRu_ne''_clean : eval (uProf P a'' u) Ru ≠ 0 := by
      have hupd : update (uProf P a'' u) (upSlot u m) 0 = uProf P a'' u := by rw [← huProf_u_z'', update_eq_self]
      rwa [hupd] at hRu_ne''
    have hdiff_zero :
        eval (uProf P a' u) (topASub P) * eval g_mid (topBSub P) -
          eval g_mid (topASub P) * eval (uProf P a' u) (topBSub P) = 0 := by
      rcases hRu with rfl | rfl
      · have hmul : eval (uProf P a'' u) (topASub P) *
            (eval (uProf P a' u) (topASub P) * eval g_mid (topBSub P) -
             eval g_mid (topASub P) * eval (uProf P a' u) (topBSub P)) = 0 := by
          linear_combination
            eval g_mid (topASub P) * hu_const - eval (uProf P a' u) (topASub P) * hmid_const
        exact (mul_eq_zero.mp hmul).resolve_left hRu_ne''_clean
      · have hmul : eval (uProf P a'' u) (topBSub P) *
            (eval (uProf P a' u) (topASub P) * eval g_mid (topBSub P) -
             eval g_mid (topASub P) * eval (uProf P a' u) (topBSub P)) = 0 := by
          linear_combination
            eval g_mid (topBSub P) * hu_const - eval (uProf P a' u) (topBSub P) * hmid_const
        exact (mul_eq_zero.mp hmul).resolve_left hRu_ne''_clean
    -- 4. Apply `eval_wronskianSub_two_point_diff'` and cancel `Z_{r_tgt}(a'') - Z_{r_tgt}(a') ≠ 0`!
    have hZ_diff : lowerZ P id a'' r_tgt ≠ lowerZ P id a' r_tgt := by
      intro heq
      have hA1 := hAall r_tgt
      have hA2 := hAall'' r_tgt
      unfold lowerZ at heq
      simp only [Function.comp_id] at heq
      have hcross : eval a' (lowerA4 (polyFn P) r_tgt) * eval a'' (lowerB4 (polyFn P) r_tgt) -
          eval a'' (lowerA4 (polyFn P) r_tgt) * eval a' (lowerB4 (polyFn P) r_tgt) = 0 := by
        rw [div_eq_div_iff hA2 hA1] at heq
        linear_combination -heq
      rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        eval_rename, eval_rename, eval_rename, eval_rename] at hcross
      have hcomp : a'' ∘ lowerInitSub r_tgt = update (a' ∘ lowerInitSub r_tgt) s_rt t := by
        funext w
        by_cases hw : w = s_rt
        · subst hw; dsimp only [a'']; rw [comp_apply, ← hp_eq_rt, update_self, update_self]
        · dsimp only [a'']; simp only [comp_apply]
          rw [update_of_ne (fun h1 ↦ hw (lowerInitSub_injective r_tgt (h1.trans hp_eq_rt))),
            update_of_ne hw]; rfl
      rw [hcomp] at hcross
      have h2 := eval_wronskianSub_two_point_diff' hMA s_rt (a' ∘ lowerInitSub r_tgt) t (a' p)
      have hself : update (a' ∘ lowerInitSub r_tgt) s_rt (a' p) = a' ∘ lowerInitSub r_tgt := by
        rw [show a' p = (a' ∘ lowerInitSub r_tgt) s_rt by rw [comp_apply, ← hp_eq_rt], update_eq_self]
      rw [hself] at h2
      have hap : a' p = a p := update_of_ne hp_ne_xstar _ a
      rw [hap] at h2
      have hprod0 : (t - a p) * eval (a' ∘ lowerInitSub r_tgt) (wronskianSub P s_rt) = 0 := by
        linear_combination h2 - hcross
      exact mul_ne_zero (sub_ne_zero.mpr ht_diff) hWrt_ne hprod0
    have h2pt := eval_wronskianSub_two_point_diff' hMA (upSlot u r_tgt) (uProf P a' u)
      (lowerZ P id a'' r_tgt) (lowerZ P id a' r_tgt)
    have hself_u : update (uProf P a' u) (upSlot u r_tgt) (lowerZ P id a' r_tgt) = uProf P a' u := by
      rw [← uProf_upSlot P a' hrtu, update_eq_self]
    rw [hself_u] at h2pt
    have hW0 : (lowerZ P id a'' r_tgt - lowerZ P id a' r_tgt) *
        eval (uProf P a' u) (wronskianSub P (upSlot u r_tgt)) = 0 := by
      change _ = eval g_mid (topASub P) * eval (uProf P a' u) (topBSub P) -
        eval (uProf P a' u) (topASub P) * eval g_mid (topBSub P) at h2pt
      linear_combination h2pt - hdiff_zero
    have hW_u := (mul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr hZ_diff)
    exact eval_update_zero_eq_zero huProf_u_z hW_u
  rcases hi₀_nd with hA_i₀ | hB_i₀ <;> rcases hu_nd with hA_u | hB_u
  · exact hcore _ _ (Or.inl rfl) (Or.inl rfl) hA_i₀ hA_u
  · exact hcore _ _ (Or.inl rfl) (Or.inr rfl) hA_i₀ hB_u
  · exact hcore _ _ (Or.inr rfl) (Or.inl rfl) hB_i₀ hA_u
  · exact hcore _ _ (Or.inr rfl) (Or.inr rfl) hB_i₀ hB_u




end LeafBetaH2ClassAconstBranchIDeadInternal

end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
