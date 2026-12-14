/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroMasterCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroMoves
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR1Final

/-!
# R1 Exclusion Part 1: Alive Slice Structure, Normal Form on `u = s`, and Pre-Specialization `U₁`

Establishes the slice-level inputs for the unconditional R1 exclusion (Astra #8 §§6–7 and
Astra audit §6) directly from `SingData Q`, `hw3`, `KleinZero Q`, and `IsGlobalR1 Q`:
1. `r1_masterCore_setup`: `MasterMCore Q p q`, alive forward & reversed slices (`hWy0`, `hWy0_rev`),
   `2 * normA Q x 5 = (p' q - p q')(x 2) / q(x 2)^2`, and `p' q - p q' ≠ 0`.
2. `hS_notMem_a123`: `hS` is independent of `w2Sub 0 1, w2Sub 0 2, w2Sub 0 3`.
3. `coprime_not_both_vanish_on_phi`: coprime reduced slice factors `(α, β)` cannot both vanish on
   the hypersurface `q(s) l₀ - p(s) = 0`.
4. `hS_normal_form_u_eq_s`: exact rank-5 slice normal form on `u = s` (with `Z = p(s)/q(s)`),
   proved via middle upper faces `U₂` and `U₃`, Move 1 & Move 2 constancy, `∂_w z_M = 2P ≠ 0`, and
   `lagForm_normal_form`.
5. `r1_bL0_u1_hS_zero`: pre-specialization collapse on `U₁` (`e₁` free) cancelling `(α, β)` before
   setting `e₁ = s`.
-/

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open MvPolynomial Cube Matrix
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ## Section 1: Univariate Wronskian Constancy and Chain-Rule Helpers -/

/-- Lift a univariate polynomial into `MvPolynomial σ K` at variable `v`. -/
def liftVarR1 {σ : Type*} (v : σ) (f : Polynomial K) : MvPolynomial σ K :=
  Polynomial.aeval (X v : MvPolynomial σ K) f

theorem eval_liftVarR1 {σ : Type*} (v : σ) (f : Polynomial K) (g : σ → K) :
    eval g (liftVarR1 v f) = f.eval (g v) := by
  unfold liftVarR1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

theorem pderiv_liftVarR1_self {σ : Type*} [DecidableEq σ] (v : σ) (f : Polynomial K) :
    pderiv v (liftVarR1 v f) = liftVarR1 v f.derivative := by
  unfold liftVarR1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, MvPolynomial.algebraMap_eq]
    cases n with
    | zero => simp
    | succ m =>
      rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, pderiv_pow,
        pderiv_X, Pi.single_eq_same, mul_one, Polynomial.aeval_monomial,
        MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      simp only [map_mul, map_natCast, map_add, map_one, Nat.cast_add, Nat.cast_one]
      ring

private theorem liftVarR1_ne_zero [Infinite K] {σ : Type*} (v : σ) {f : Polynomial K}
    (hf : f ≠ 0) : liftVarR1 v f ≠ 0 := by
  intro h0; apply hf
  refine Polynomial.funext fun t ↦ ?_
  have he := congrArg (MvPolynomial.eval (fun _ : σ ↦ t)) h0
  rw [eval_liftVarR1, map_zero] at he
  rw [he, Polynomial.eval_zero]

private theorem eval_eq_of_eq_on_vars_r1 {σ : Type*} {f g : σ → K} {P : MvPolynomial σ K}
    (h : ∀ v ∈ P.vars, f v = g v) : eval f P = eval g P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1; refine Finsupp.prod_congr fun v hv ↦ ?_
  have hmem : v ∈ P.vars := by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hv⟩
  rw [h v hmem]

private theorem eval_aeval_r1 {σ τ : Type*} (f : σ → MvPolynomial τ K) (g : τ → K)
    (P : MvPolynomial σ K) : eval g (aeval f P) = eval (fun u ↦ eval g (f u)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem eval_extTop4_eq_r1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
  have hupd : extTop4 g t = update (extTop4 g 0) top4V t := by
    funext v; unfold extTop4
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]
  rw [hupd, eval_update_linear (hMA top4V), eval_evalZeroVar, eval_topBSub_eq_eval_killVarBT,
    eval_killVarBT, eval_topASub_eq_eval_pderiv]

private theorem eval_pderiv_extTop4_r1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (v : NonTop4) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) (pderiv v.1 Q) =
      eval g (pderiv v (topBSub Q)) + t * eval g (pderiv v (topASub Q)) := by
  have hQ1 := eval_update_linear (hMA v.1) (extTop4 g t) 1
  have hQ0 := eval_update_linear (hMA v.1) (extTop4 g t) 0
  have hupd (s : K) : update (extTop4 g t) v.1 s = extTop4 (update g v s) t := by
    funext w; unfold extTop4
    by_cases hw : w = top4V
    · subst hw; rw [update_of_ne v.2.symm]; simp
    · by_cases hwv : w = v.1
      · subst hwv; simp [v.2]
      · have hne : (⟨w, hw⟩ : NonTop4) ≠ v := fun h' ↦ hwv (congrArg Subtype.val h')
        simp [hw, hwv, hne]
  rw [hupd 1, eval_extTop4_eq_r1 hMA] at hQ1
  rw [hupd 0, eval_extTop4_eq_r1 hMA] at hQ0
  have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 1
  have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 0
  have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 1
  have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 0
  linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)

private theorem eval_lowerB4_eq_eval_topBSub [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (a : InitialData 4 K) (j : Fin 5) :
    eval a (lowerB4 (polyFn Q) j) = eval (a ∘ lowerInitSub j) (topBSub Q) := by
  rw [eval_lowerB4 (multiAffine4_polyFn hMA)]
  change eval (lower4 a j) Q = _
  have harg : lower4 a j = extTop4 (a ∘ lowerInitSub j) 0 := by
    funext v; unfold lower4 ext0 extTop4
    by_cases hv : v = top4V
    · subst hv
      have hnot : ¬Cube.weight (Fin.insertNth j false top4V) < 4 := by
        revert j; decide
      simp [hnot]
    · have hlt : Cube.weight (Fin.insertNth j false v) < 4 :=
        (show ∀ (r : Fin 5) (u : NonTop4), Cube.weight (Fin.insertNth r false u.1) < 4 by decide) j ⟨v, hv⟩
      simp only [dite_eq_left hlt, dite_eq_right hv, Function.comp_apply]; rfl
  rw [harg, eval_extTop4_eq_r1 hMA]; ring

private theorem eval_lowerA4_eq_eval_topASub [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (a : InitialData 4 K) (j : Fin 5) :
    eval a (lowerA4 (polyFn Q) j) = eval (a ∘ lowerInitSub j) (topASub Q) := by
  rw [eval_lowerA4 (multiAffine4_polyFn hMA)]
  unfold slope4
  change eval (update (lower4 a j) top4V 1) Q - eval (update (lower4 a j) top4V 0) Q = _
  have harg (t : K) : update (lower4 a j) top4V t = extTop4 (a ∘ lowerInitSub j) t := by
    funext v; unfold lower4 ext0 extTop4
    by_cases hv : v = top4V
    · subst hv; simp
    · have hlt : Cube.weight (Fin.insertNth j false v) < 4 :=
        (show ∀ (r : Fin 5) (u : NonTop4), Cube.weight (Fin.insertNth r false u.1) < 4 by decide) j ⟨v, hv⟩
      simp only [update_of_ne hv, dite_eq_left hlt, dite_eq_right hv, Function.comp_apply]; rfl
  rw [harg 1, harg 0, eval_extTop4_eq_r1 hMA, eval_extTop4_eq_r1 hMA]; ring

private theorem eval_wLow_phi_zero_r1 [Infinite K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (x : Fin 4 → K) :
    q.eval (x 2) * eval x (rename wLowCollapse (topBSub Q)) +
      p.eval (x 2) * eval x (rename wLowCollapse (topASub Q)) = 0 := by
  have hrel : liftVarR1 (2 : Fin 4) q * rename wLowCollapse (topBSub Q) +
      liftVarR1 (2 : Fin 4) p * rename wLowCollapse (topASub Q) = 0 := hcore.wLow_phi_zero
  have he := congrArg (eval x) hrel
  rwa [map_zero, map_add, map_mul, map_mul, eval_liftVarR1, eval_liftVarR1] at he

private theorem eval_splitProfX_pderiv_top_r1 {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    eval (splitProfX Q x) (pderiv top4V Q) = eval x (allDegA Q) := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  have hnt : top4V ∉ (pderiv top4V Q).vars := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
    exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have h1 : eval (splitProfX Q x) (pderiv top4V Q) =
      eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) := by
    refine eval_eq_of_eq_on_vars_r1 fun v hv ↦ ?_
    have hne : v ≠ top4V := fun h ↦ hnt (h ▸ hv)
    rw [splitProfX_eq_weightFin5]
    unfold topProfile
    have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hne⟩
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp [weightFin5, h0]
    · simp [weightFin5, h1]
    · simp [weightFin5, h2]
    · simp [weightFin5, h3]
  rw [h1, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, ← hx]

private theorem allDegA_ne_zero_r1p1 {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0) :
    allDegA Q ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
    unfold allDegA
    rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.pderiv_C]
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        rw [map_mul, rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, ih, smul_eq_mul,
          smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
        ring
    rw [hr, hr]; ring
  rw [h0, map_zero] at h1
  exact hα (rename_injective Fin.succ (Fin.succ_injective 3) (h1.symm.trans (map_zero _).symm))

/-- Evaluation of `pderiv v P` as derivative of the 1D polynomial slice along `v`. -/
private def slice1D {σ : Type*} [DecidableEq σ] (v : σ) (g : σ → K) (P : MvPolynomial σ K) :
    Polynomial K :=
  aeval (update (fun u ↦ Polynomial.C (g u)) v Polynomial.X) P

private theorem eval_slice1D {σ : Type*} [DecidableEq σ] (v : σ) (g : σ → K)
    (P : MvPolynomial σ K) (t : K) :
    (slice1D v g P).eval t = eval (update g v t) P := by
  unfold slice1D
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]

private theorem derivative_slice1D {σ : Type*} [DecidableEq σ] (v : σ) (g : σ → K)
    (P : MvPolynomial σ K) :
    (slice1D v g P).derivative = slice1D v g (pderiv v P) := by
  unfold slice1D
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq]
  | mul_X p u ih =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, ih, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X]
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, Polynomial.derivative_X, Pi.single_eq_same,
        map_one, mul_one]
      ring
    · simp only [Function.update_of_ne huv, Polynomial.derivative_C, Pi.single_eq_of_ne huv,
        map_zero, mul_zero, add_zero, zero_add]
      ring

/-- Chain rule for `pderiv v (rename f P)` over a finite variable type. -/
private theorem pderiv_rename_sum_r1 {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (f : σ → τ) (v : τ) (P : MvPolynomial σ K) :
    pderiv v (rename f P) =
      ∑ u ∈ Finset.univ.filter (fun u : σ ↦ f u = v), rename f (pderiv u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, ih,
      map_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    by_cases hfi : f i = v
    · rw [hfi, Pi.single_eq_same, mul_one]
      symm
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, map_one, mul_one]
      · intro b _ hbi
        rw [Pi.single_eq_of_ne (Ne.symm hbi), map_zero, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩))
    · rw [Pi.single_eq_of_ne hfi, mul_zero]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbi : i ≠ b := fun h ↦ hfi (h ▸ (Finset.mem_filter.mp hb).2)
      rw [Pi.single_eq_of_ne hbi, map_zero, mul_zero]

/-- In characteristic zero, a zero polynomial Wronskian `f' * g = f * g'` forces `f(s) * g = g(s) * f`. -/
theorem poly_proportional_of_wronskian_zero [CharZero K] {f g : Polynomial K}
    (hw : f.derivative * g = f * g.derivative) (s : K) (hfs : f.eval s ≠ 0) :
    Polynomial.C (f.eval s) * g = Polynomial.C (g.eval s) * f := by
  classical
  have hf_ne : f ≠ 0 := fun h0 ↦ hfs (by rw [h0, Polynomial.eval_zero])
  set d := EuclideanDomain.gcd f g with hd_def
  have hd_ne : d ≠ 0 := fun h0 ↦ hf_ne <| by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left f g
    rw [← hd_def, h0, zero_mul] at hq; exact hq
  obtain ⟨f0, hf0⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨g0, hg0⟩ := EuclideanDomain.gcd_dvd_right f g
  rw [← hd_def] at hf0 hg0
  have hf0_ne : f0 ≠ 0 := fun h0 ↦ hf_ne (by rw [hf0, h0, mul_zero])
  have hcop : IsRelPrime f0 g0 := by
    intro r hrf hrg
    have hdr_f : d * r ∣ f := hf0 ▸ mul_dvd_mul_left d hrf
    have hdr_g : d * r ∣ g := hg0 ▸ mul_dvd_mul_left d hrg
    obtain ⟨c, hc⟩ := EuclideanDomain.dvd_gcd hdr_f hdr_g
    rw [← hd_def] at hc
    have h1 : d * (r * c) = d * 1 := by linear_combination -hc
    have h2 : r * c = 1 := mul_left_cancel₀ hd_ne h1
    exact isUnit_iff_exists_inv.mpr ⟨c, h2⟩
  have hw0 : f0.derivative * g0 = f0 * g0.derivative := by
    rw [hf0, hg0, Polynomial.derivative_mul, Polynomial.derivative_mul] at hw
    have h1 : d ^ 2 * (f0.derivative * g0 - f0 * g0.derivative) = 0 := by
      linear_combination hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hd_ne))
  have hf0_dvd : f0 ∣ f0.derivative :=
    hcop.dvd_of_dvd_mul_right ⟨g0.derivative, by linear_combination hw0⟩
  have hf0_deg : f0.natDegree = 0 := by
    by_cases hder0 : f0.derivative = 0
    · exact Polynomial.natDegree_eq_zero_of_derivative_eq_zero hder0
    · by_contra hpos
      have hle := Polynomial.natDegree_le_of_dvd hf0_dvd hder0
      have hlt := Polynomial.natDegree_derivative_lt hpos
      omega
  have hg0_deg : g0.natDegree = 0 := by
    by_cases hder0 : g0.derivative = 0
    · exact Polynomial.natDegree_eq_zero_of_derivative_eq_zero hder0
    · have hg0_dvd : g0 ∣ g0.derivative :=
        hcop.symm.dvd_of_dvd_mul_right ⟨f0.derivative, by linear_combination -hw0⟩
      by_contra hpos
      have hle := Polynomial.natDegree_le_of_dvd hg0_dvd hder0
      have hlt := Polynomial.natDegree_derivative_lt hpos
      omega
  set cf := f0.coeff 0
  set cg := g0.coeff 0
  have hf0_C : f0 = Polynomial.C cf := Polynomial.eq_C_of_natDegree_eq_zero hf0_deg
  have hg0_C : g0 = Polynomial.C cg := Polynomial.eq_C_of_natDegree_eq_zero hg0_deg
  have hrel_fg : Polynomial.C cf * g = Polynomial.C cg * f := by
    rw [hf0, hg0, hf0_C, hg0_C]; ring
  have hf0c_ne : cf ≠ 0 := fun h0 ↦ hf0_ne (by rw [hf0_C, h0, map_zero])
  have hev := congrArg (Polynomial.eval s) hrel_fg
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev
  apply mul_left_cancel₀ (show Polynomial.C cf ≠ 0 by simp [hf0c_ne])
  calc
    Polynomial.C cf * (Polynomial.C (f.eval s) * g)
        = Polynomial.C (f.eval s) * (Polynomial.C cf * g) := by ring
    _ = Polynomial.C (f.eval s) * (Polynomial.C cg * f) := by rw [hrel_fg]
    _ = Polynomial.C (f.eval s * cg) * f := by rw [← mul_assoc, ← Polynomial.C_mul]
    _ = Polynomial.C (cf * g.eval s) * f := by rw [show f.eval s * cg =
        cf * g.eval s by linear_combination -hev]
    _ = Polynomial.C cf * (Polynomial.C (g.eval s) * f) := by
          rw [map_mul, mul_assoc]

/-- Nonconstant rational function `g / f` (nonzero Wronskian at `s` with `f(s) ≠ 0`) cannot be
annihilated by a nonzero univariate polynomial `R` on a cofinite set! -/
theorem poly_eq_zero_of_eval_rat_zero [CharZero K] {R f g : Polynomial K} (s : K)
    (hfs : f.eval s ≠ 0)
    (hw : f.derivative.eval s * g.eval s ≠ f.eval s * g.derivative.eval s)
    {G : Polynomial K} (hG : G ≠ 0)
    (hvan : ∀ w : K, G.eval w ≠ 0 → f.eval w ≠ 0 → R.eval (g.eval w / f.eval w) = 0) :
    R = 0 := by
  by_contra hR_ne
  classical
  -- On the cofinite set `{w | G(w) ≠ 0 ∧ f(w) ≠ 0}`, `g(w)/f(w)` lands in the finite set `R.roots`!
  -- Hence `∏ r ∈ R.roots.toFinset, (g - C r * f)` vanishes on a cofinite set, so is 0!
  have hf_ne : f ≠ 0 := fun h0 ↦ hfs (by rw [h0, Polynomial.eval_zero])
  set Pprod : Polynomial K := ∏ r ∈ R.roots.toFinset, (g - Polynomial.C r * f)
  have hP0 : Pprod = 0 := by
    by_contra hP_ne
    obtain ⟨w, hw_not⟩ := Infinite.exists_notMem_finset (G * f * Pprod).roots.toFinset
    have hmul_ne : G * f * Pprod ≠ 0 := mul_ne_zero (mul_ne_zero hG hf_ne) hP_ne
    have hne : (G * f * Pprod).eval w ≠ 0 := fun hz ↦
      hw_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmul_ne).mpr hz))
    simp only [Polynomial.eval_mul, mul_ne_zero_iff] at hne
    obtain ⟨⟨hGw, hfw⟩, hPw⟩ := hne
    have hroot : g.eval w / f.eval w ∈ R.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr (hvan w hGw hfw))
    apply hPw
    rw [show Pprod.eval w = ∏ r ∈ R.roots.toFinset, (g.eval w - r * f.eval w) by
      simp [Pprod, Polynomial.eval_prod]]
    refine Finset.prod_eq_zero hroot ?_
    field_simp [hfw]; ring
  -- Since `Polynomial K` is a domain, some factor `g - C r * f = 0`, contradicting `hw`!
  obtain ⟨r, -, hr⟩ := Finset.prod_eq_zero_iff.mp hP0
  have hgf : g = Polynomial.C r * f := sub_eq_zero.mp hr
  apply hw
  rw [hgf, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-! ## Section 2: MasterCore Setup, `2 P = φ'`, and `hS` Free of `a₁, a₂, a₃` -/

/-- Exact relation between `normA Q x 5` and `φ' = (p' q - p q') / q^2` under `IsGlobalR1 Q`. -/
theorem r1_phi_deriv_eq_two_P [Infinite K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (hΔ : allDegDisc Q = 0) (hR1 : IsGlobalR1 Q)
    (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (hqx : q.eval (x 2) ≠ 0) :
    2 * normA Q x 5 =
      (p.derivative * q - p * q.derivative).eval (x 2) / (q.eval (x 2)) ^ 2 := by
  have hMA := hcore.cand.multiAffine
  have hrel : liftVarR1 (2 : Fin 4) q * rename wLowCollapse (topBSub Q) +
      liftVarR1 (2 : Fin 4) p * rename wLowCollapse (topASub Q) = 0 := hcore.wLow_phi_zero
  -- Differentiate `liftVarR1 2 q * B_low + liftVarR1 2 p * A_low = 0` wrt variable `2 : Fin 4`.
  have hd := congrArg (pderiv (2 : Fin 4)) hrel
  rw [map_zero, map_add, Derivation.leibniz, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hd
  -- Evaluate `hd` at `x`!
  have hev := congrArg (MvPolynomial.eval x) hd
  rw [map_zero, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    pderiv_liftVarR1_self, pderiv_liftVarR1_self, eval_liftVarR1, eval_liftVarR1,
    eval_liftVarR1, eval_liftVarR1] at hev
  -- Replace `pderiv 2 (rename wLowCollapse _)` via chain rule `pderiv_rename_sum_r1`!
  have hfilt : Finset.univ.filter (fun u : NonTop4 ↦ wLowCollapse u = (2 : Fin 4)) =
      Finset.univ.image (fun r : Fin 6 ↦ (⟨w2V r, by fin_cases r <;> decide⟩ : NonTop4)) := by
    decide
  have hchain (P : MvPolynomial NonTop4 K) :
      eval x (pderiv (2 : Fin 4) (rename wLowCollapse P)) =
        ∑ r : Fin 6, eval (wLowNonTop (x 0) (x 1) (x 2) (x 3))
          (pderiv ⟨w2V r, by fin_cases r <;> decide⟩ P) := by
    rw [pderiv_rename_sum_r1, hfilt, map_sum,
      Finset.sum_image (fun r1 _ r2 _ heq ↦ by
        have h1 : ∀ a b : Fin 6, w2V a = w2V b → a = b := by decide
        exact h1 r1 r2 (congrArg Subtype.val heq))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [eval_rename]
    refine congrArg (fun f ↦ eval f _) (funext fun w ↦ ?_)
    unfold wLowNonTop wLowCollapse; fin_cases w <;> rfl
  let g := wLowNonTop (x 0) (x 1) (x 2) (x 3)
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  have hprof : splitProfX Q x = extTop4 g (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 g wLowNonTop wLowCollapse
    fin_cases w <;> rfl
  have hA_low : eval x (rename wLowCollapse (topASub Q)) = eval x (allDegA Q) := by
    rw [hx, eval_rename_wLowCollapse, eval_topASub_eq_eval_pderiv]
    have hnt : top4V ∉ (pderiv top4V Q).vars := by
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
      exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have h1 : eval (extTop4 g 0) (pderiv top4V Q) = eval (splitProfX Q x) (pderiv top4V Q) := by
      rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun w hw ↦ ?_
      have hne : w ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hw)
      unfold extTop4; simp [hne]
    change eval (extTop4 g 0) (pderiv top4V Q) = eval ![x 0, x 1, x 2, x 3] (allDegA Q)
    rw [h1, eval_splitProfX_pderiv_top_r1 hMA, ← hx]
  have hB_low : eval x (rename wLowCollapse (topBSub Q)) =
      -(p.eval (x 2) / q.eval (x 2)) * eval x (allDegA Q) := by
    have h0 := eval_wLow_phi_zero_r1 hcore x
    rw [hA_low] at h0
    field_simp [hqx]; linear_combination h0
  have hx4 : x4Val Q x = p.eval (x 2) / q.eval (x 2) := by
    have h0 := eval_wLow_phi_zero_r1 hcore x
    have hroot := eval_splitProfX_eq_zero hMA hΔ hαx
    rw [hprof, eval_extTop4_eq_r1 hMA] at hroot
    have hA_g : eval g (topASub Q) = eval x (allDegA Q) := by
      rw [← hA_low, hx, eval_rename_wLowCollapse]
    have hB_g : eval x (rename wLowCollapse (topBSub Q)) = -x4Val Q x * eval x (allDegA Q) := by
      conv_lhs => rw [hx, eval_rename_wLowCollapse]
      rw [hA_g] at hroot; linear_combination hroot
    rw [hA_low, hB_g] at h0
    field_simp [hqx]
    apply mul_right_cancel₀ hAx
    linear_combination -h0
  -- Relate `q(x 2) * ∑_r B_{w2V r} + p(x 2) * ∑_r A_{w2V r}` to `-q(x 2) * A_low * ∑_r normA Q x r`!
  have hsum_w2 :
      q.eval (x 2) * eval x (pderiv (2 : Fin 4) (rename wLowCollapse (topBSub Q))) +
        p.eval (x 2) * eval x (pderiv (2 : Fin 4) (rename wLowCollapse (topASub Q))) =
        -q.eval (x 2) * eval x (allDegA Q) * ∑ r : Fin 6, normA Q x r := by
    rw [hchain (topBSub Q), hchain (topASub Q), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpdQ : eval (splitProfX Q x) (pderiv (w2V r) Q) =
        eval g (pderiv ⟨w2V r, by fin_cases r <;> decide⟩ (topBSub Q)) +
          x4Val Q x * eval g (pderiv ⟨w2V r, by fin_cases r <;> decide⟩ (topASub Q)) := by
      rw [hprof]
      exact eval_pderiv_extTop4_r1 hMA ⟨w2V r, by fin_cases r <;> decide⟩ g (x4Val Q x)
    have hnorm : eval (splitProfX Q x) (pderiv (w2V r) Q) = -eval x (allDegA Q) * normA Q x r := by
      unfold normA; field_simp [hAx]
    rw [hnorm, hx4] at hpdQ
    have hmul := congrArg (fun z ↦ q.eval (x 2) * z) hpdQ
    field_simp [hqx] at hmul
    linear_combination -hmul
  -- Combine `hev` with `hsum_w2` and `∑ r : Fin 6, normA Q x r = 2 * normA Q x 5`!
  have hsum_r1 : ∑ r : Fin 6, normA Q x r = 2 * normA Q x 5 := by
    have h0 := hR1.2.2 x hαx hAx 0
    have h1 := hR1.2.2 x hαx hAx 1
    have h2 := hR1.2.2 x hαx hAx 2
    have h3 := hR1.2.2 x hαx hAx 3
    have h4 := hR1.2.2 x hαx hAx 4
    have h5 := hR1.2.2 x hαx hAx 5
    have hs0 : r1Sign (K := K) 0 = 1 := by simp [r1Sign]
    have hs1 : r1Sign (K := K) 1 = -1 := by simp [r1Sign]
    have hs2 : r1Sign (K := K) 2 = 1 := by simp [r1Sign]
    have hs3 : r1Sign (K := K) 3 = 1 := by simp [r1Sign]
    have hs4 : r1Sign (K := K) 4 = -1 := by simp [r1Sign]
    have hs5 : r1Sign (K := K) 5 = 1 := by simp [r1Sign]
    rw [hs0, one_mul] at h0; rw [hs1, neg_one_mul] at h1; rw [hs2, one_mul] at h2
    rw [hs3, one_mul] at h3; rw [hs4, neg_one_mul] at h4; rw [hs5, one_mul] at h5
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; ring
  rw [hsum_r1] at hsum_w2
  rw [hA_low, hB_low] at hev
  have hcomb : -q.eval (x 2) * eval x (allDegA Q) * (2 * normA Q x 5) +
      (p.derivative.eval (x 2) - q.derivative.eval (x 2) * (p.eval (x 2) / q.eval (x 2))) *
        eval x (allDegA Q) = 0 := by
    linear_combination hev - hsum_w2
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  field_simp [hqx] at hcomb ⊢
  apply mul_right_cancel₀ hAx
  linear_combination -hcomb

/-- Complete `MasterCore` setup under `IsGlobalR1 Q`: both forward and reversed slices are alive,
and `φ' = (p' q - p q') / q^2 ≠ 0`. -/
theorem r1_masterCore_setup [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hK : KleinZero Q) (hR1 : IsGlobalR1 Q) :
    ∃ p q : Polynomial K,
      MasterMCore Q p q ∧
      (∀ m : Fin 3 → K, q.eval (m 1) * eval m (allDegBeta Q) +
        p.eval (m 1) * eval m (allDegAlpha Q) = 0) ∧
      rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 ∧
      rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0 ∧
      p.derivative * q - p * q.derivative ≠ 0 := by
  obtain ⟨p, q, hcore, hrel⟩ := exists_masterMCore h hw3 hK
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    h.hα (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_r1p1 h.hα
  have hP_ne : clearedGradX Q (w2V 5) ≠ 0 := hR1.2.1
  have hq_ne4 : liftVarR1 (2 : Fin 4) q ≠ 0 := liftVarR1_ne_zero (2 : Fin 4) hcore.hq_ne
  -- Pick a regular point `x` where `α ≠ 0`, `A ≠ 0`, `clearedGradX (w2V 5) ≠ 0`, `q(x 2) ≠ 0`.
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4 hA_ne) hP_ne) hq_ne4)
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, eval_liftVarR1, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hαx, hAx⟩, hPx⟩, hqx⟩ := hx
  have hP5_ne : normA Q x 5 ≠ 0 := by
    intro h0; apply hPx
    rw [eval_clearedGradX Q (w2V 5) x hαx]
    have hp0 : eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 := by
      unfold normA at h0; field_simp [hAx] at h0; rw [mul_zero] at h0; exact neg_eq_zero.mp h0
    rw [hp0, mul_zero]
  have hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    fun hdead ↦ hP_ne (dead_a01_zero hcore h.hα h.hΔ hdead)
  have hWy0_rev : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) ≠ 0 := by
    intro hdead
    have hrev_sd := singData_revDirPoly h
    have ha01_0 := dead_a01_zero (hcore.revDirPoly h) hrev_sd.hα hrev_sd.hΔ hdead
    have h0 := congrArg (eval x) ha01_0
    have hαx_rev : eval (midTriple x) (allDegAlpha (revDirPoly Q)) ≠ 0 := by
      rwa [allDegAlpha_revDirPoly]
    rw [map_zero, eval_clearedGradX (revDirPoly Q) (w2V 5) x hαx_rev] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx_rev)
    rw [pderiv_revDirPoly] at hp0
    have hev_rev : eval (splitProfX (revDirPoly Q) x) (revDirPoly (pderiv (revVertex (w2V 5)) Q)) =
        eval (splitProfX (revDirPoly Q) x ∘ revVertex) (pderiv (revVertex (w2V 5)) Q) := by
      unfold revDirPoly; exact eval_rename _ _ _
    have hprof : splitProfX (revDirPoly Q) x ∘ revVertex = splitProfX Q x := by
      funext w
      rw [Function.comp_apply, splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
      dsimp only
      have hwt : weightFin5 (revVertex w) = weightFin5 w :=
        (show ∀ u : Vertex 4, weightFin5 (revVertex u) = weightFin5 u by decide) w
      have hx4 : x4Val (revDirPoly Q) x = x4Val Q x := by
        unfold x4Val; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]
      rw [hwt, hx4]
    rw [hev_rev, hprof, show revVertex (w2V 5) = w2V 0 by decide] at hp0
    have hna0 : normA Q x 0 = 0 := by unfold normA; simp [hp0]
    have hpt0 := hR1.2.2 x hαx hAx 0
    simp only [r1Sign, Matrix.cons_val_zero, one_mul] at hpt0
    exact hP5_ne (hpt0.symm.trans hna0)
  have hφ'_ne : p.derivative * q - p * q.derivative ≠ 0 := by
    intro h0
    have heq := r1_phi_deriv_eq_two_P hcore h.hΔ hR1 x hαx hAx hqx
    rw [h0, Polynomial.eval_zero, zero_div] at heq
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    exact hP5_ne ((mul_eq_zero.mp heq).resolve_left h2)
  exact ⟨p, q, hcore, hrel, hWy0, hWy0_rev, hφ'_ne⟩

/-- Under `IsGlobalR1 Q`, the common alive slice factor `hS` is independent of the three
uncollapsed weight-2 variables `w2Sub 0 1`, `w2Sub 0 2`, `w2Sub 0 3`. -/
theorem hS_notMem_a123 [CharZero K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (hα_Q : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hR1 : IsGlobalR1 Q)
    {hS α β : MvPolynomial NonTop4 K}
    (hhS_ne : hS ≠ 0) (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0)
    (hAeq : rename s1Collapse4 (topASub Q) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub Q) = hS * β) :
    w2Sub 0 1 (by decide) ∉ hS.vars ∧
    w2Sub 0 2 (by decide) ∉ hS.vars ∧
    w2Sub 0 3 (by decide) ∉ hS.vars := by
  have hMA := hcore.cand.multiAffine
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα_Q (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_r1p1 hα_Q
  have hP_ne : clearedGradX Q (w2V 5) ≠ 0 := hR1.2.1
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero hα4 hA_ne) hP_ne)
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hPx⟩ := hx
  have hP5_ne : normA Q x 5 ≠ 0 := by
    intro h0; apply hPx
    rw [eval_clearedGradX Q (w2V 5) x hαx]
    have hp0 : eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 := by
      unfold normA at h0; field_simp [hAx] at h0; rw [mul_zero] at h0; exact neg_eq_zero.mp h0
    rw [hp0, mul_zero]
  have hkill_one (r : Fin 3) (v : NonTop4) (hv_eq : v.1 = w2V ⟨5 - r.val, by omega⟩)
      (hv_uniq : ∀ u : NonTop4, s1Collapse4 u = v ↔ u = v) : v ∉ hS.vars := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
    have hdeg_le (P : MvPolynomial NonTop4 K) (hP : ∀ u, P.degreeOf u ≤ 1) :
        (rename s1Collapse4 P).degreeOf v ≤ 1 := by
      have hfix : s1Collapse4 v = v := (hv_uniq v).mpr rfl
      have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 P v
        (fun u hu ↦ (hv_uniq u).mp (by rwa [hfix] at hu))
      rw [hfix] at h1
      exact h1.trans (hP v)
    have hdegA : (hS * α).degreeOf v ≤ 1 := hAeq ▸ hdeg_le (topASub Q) (degreeOf_topASub_le_one hMA)
    have hdegB : (hS * β).degreeOf v ≤ 1 := hBeq ▸ hdeg_le (topBSub Q) (degreeOf_topBSub_le_one hMA)
    rw [MvPolynomial.degreeOf_mul_eq hhS_ne hα_ne] at hdegA
    rw [MvPolynomial.degreeOf_mul_eq hhS_ne hβ_ne] at hdegB
    by_contra hhS_pos
    have hα0 : α.degreeOf v = 0 := by omega
    have hβ0 : β.degreeOf v = 0 := by omega
    have hpα : pderiv v α = 0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (by rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]; exact hα0)
    have hpβ : pderiv v β = 0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (by rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]; exact hβ0)
    have hw0 : pderiv v (rename s1Collapse4 (topASub Q)) * rename s1Collapse4 (topBSub Q) -
        rename s1Collapse4 (topASub Q) * pderiv v (rename s1Collapse4 (topBSub Q)) = 0 := by
      rw [hAeq, hBeq, Derivation.leibniz, Derivation.leibniz, hpα, hpβ]
      simp only [smul_eq_mul]; ring
    have hpd_comm (P : MvPolynomial NonTop4 K) :
        pderiv v (rename s1Collapse4 P) = rename s1Collapse4 (pderiv v P) := by
      rw [pderiv_rename_sum_r1]
      have hf : Finset.univ.filter (fun u : NonTop4 ↦ s1Collapse4 u = v) = {v} := by
        ext u; simp [hv_uniq]
      rw [hf, Finset.sum_singleton]
    rw [hpd_comm, hpd_comm] at hw0
    have hcomp : wLowCollapse ∘ s1Collapse4 = wLowCollapse :=
      funext wLowCollapse_comp_s1Collapse4
    have hw_low := congrArg (eval x) (congrArg (rename wLowCollapse) hw0)
    rw [map_zero, map_zero, map_sub, map_mul, map_mul, rename_rename, rename_rename, rename_rename,
      rename_rename, hcomp, map_sub, map_mul, map_mul] at hw_low
    have hxvec : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [hxvec, eval_rename_wLowCollapse, eval_rename_wLowCollapse, eval_rename_wLowCollapse,
      eval_rename_wLowCollapse] at hw_low
    let g := wLowNonTop (x 0) (x 1) (x 2) (x 3)
    have hprof : splitProfX Q x = extTop4 g (x4Val Q x) := by
      funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 g wLowNonTop wLowCollapse
      fin_cases w <;> rfl
    have hA_g : eval g (topASub Q) = eval x (allDegA Q) := by
      rw [eval_topASub_eq_eval_pderiv]
      have hnt : top4V ∉ (pderiv top4V Q).vars := by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
        exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have h1 : eval (extTop4 g 0) (pderiv top4V Q) = eval (splitProfX Q x) (pderiv top4V Q) := by
        rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun w hw ↦ ?_
        have hne : w ≠ top4V := fun h0 ↦ hnt (h0 ▸ hw)
        unfold extTop4; simp [hne]
      rw [h1, eval_splitProfX_pderiv_top_r1 hMA]
    have hB_g : eval g (topBSub Q) + x4Val Q x * eval g (topASub Q) = 0 := by
      have hroot := eval_splitProfX_eq_zero hMA hΔ hαx
      rw [hprof, eval_extTop4_eq_r1 hMA] at hroot
      exact hroot
    have hpd_v : eval (splitProfX Q x) (pderiv v.1 Q) =
        eval g (pderiv v (topBSub Q)) + x4Val Q x * eval g (pderiv v (topASub Q)) := by
      rw [hprof]; exact eval_pderiv_extTop4_r1 hMA v g (x4Val Q x)
    have hmul0 : eval g (topASub Q) * eval (splitProfX Q x) (pderiv v.1 Q) = 0 := by
      rw [hpd_v]
      linear_combination eval g (pderiv v (topASub Q)) * hB_g - hw_low
    have hp0 : eval (splitProfX Q x) (pderiv v.1 Q) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (hA_g ▸ hAx)
    have hna : normA Q x ⟨5 - r.val, by omega⟩ = 0 := by
      unfold normA; rw [← hv_eq, hp0]; simp
    have hpt := hR1.2.2 x hαx hAx ⟨5 - r.val, by omega⟩
    have hsign_ne : r1Sign (K := K) ⟨5 - r.val, by omega⟩ ≠ 0 := by
      fin_cases r <;> simp [r1Sign]
    exact hP5_ne ((mul_eq_zero.mp (hpt.symm.trans hna)).resolve_left hsign_ne)
  refine ⟨hkill_one 0 (w2Sub 0 1 (by decide)) (by decide) (by decide),
    hkill_one 1 (w2Sub 0 2 (by decide)) (by decide) (by decide),
    hkill_one 2 (w2Sub 0 3 (by decide)) (by decide) (by decide)⟩

/-! ## Section 3: Coprime Slice Factors Cannot Both Vanish on `l₀ = φ(s)` -/

/-- If `(p, q)` are coprime with `q ≠ 0` and `(α, β)` are coprime with degree `≤ 1` in `w3Sub 0`,
then substituting `w3Sub 0 = p(w1Sub 1) / q(w1Sub 1)` (cleared by `q(w1Sub 1)`) cannot kill both
`α` and `β`. -/
theorem coprime_not_both_vanish_on_phi [Infinite K] {p q : Polynomial K}
    (hq_ne : q ≠ 0) (hcop_pq : ∀ r : Polynomial K, r ∣ p → r ∣ q → IsUnit r)
    {α β : MvPolynomial NonTop4 K}
    (hcop_ab : ∀ r, r ∣ α → r ∣ β → IsUnit r)
    (hα_deg : α.degreeOf (w3Sub 0) ≤ 1) (hβ_deg : β.degreeOf (w3Sub 0) ≤ 1) :
    liftVarR1 (w1Sub 1) q * evalZeroVar (w3Sub 0) α +
        liftVarR1 (w1Sub 1) p * pderiv (w3Sub 0) α ≠ 0 ∨
      liftVarR1 (w1Sub 1) q * evalZeroVar (w3Sub 0) β +
        liftVarR1 (w1Sub 1) p * pderiv (w3Sub 0) β ≠ 0 := by
  classical
  by_contra hboth; push Not at hboth
  obtain ⟨hα0, hβ0⟩ := hboth
  -- Bézout identity `u * p + v * q = 1` in `Polynomial K`.
  have hg_unit : IsUnit (EuclideanDomain.gcd p q) :=
    hcop_pq _ (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q)
  obtain ⟨c, hc⟩ := hg_unit.exists_right_inv
  have hbez_poly : (c * EuclideanDomain.gcdA p q) * p + (c * EuclideanDomain.gcdB p q) * q = 1 := by
    have h1 := EuclideanDomain.gcd_eq_gcd_ab p q
    calc
      (c * EuclideanDomain.gcdA p q) * p + (c * EuclideanDomain.gcdB p q) * q
          = (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) * c := by ring
      _ = EuclideanDomain.gcd p q * c := by rw [← h1]
      _ = 1 := hc
  let U : MvPolynomial NonTop4 K := liftVarR1 (w1Sub 1) (c * EuclideanDomain.gcdA p q)
  let V : MvPolynomial NonTop4 K := liftVarR1 (w1Sub 1) (c * EuclideanDomain.gcdB p q)
  let P : MvPolynomial NonTop4 K := liftVarR1 (w1Sub 1) p
  let Qv : MvPolynomial NonTop4 K := liftVarR1 (w1Sub 1) q
  have hbez : U * P + V * Qv = 1 := by
    have hmap := congrArg (Polynomial.aeval (X (w1Sub 1) : MvPolynomial NonTop4 K)) hbez_poly
    simpa only [U, V, P, Qv, liftVarR1, map_add, map_mul, map_one] using hmap
  let L : MvPolynomial NonTop4 K := Qv * X (w3Sub 0) - P
  have hdvd (F : MvPolynomial NonTop4 K) (hF_deg : F.degreeOf (w3Sub 0) ≤ 1)
      (hF0 : Qv * evalZeroVar (w3Sub 0) F + P * pderiv (w3Sub 0) F = 0) : L ∣ F := by
    refine ⟨V * pderiv (w3Sub 0) F - U * evalZeroVar (w3Sub 0) F, ?_⟩
    have hdecomp := eq_X_mul_pderiv_add_evalZeroVar hF_deg
    have h1 : (V * pderiv (w3Sub 0) F - U * evalZeroVar (w3Sub 0) F) * Qv =
        pderiv (w3Sub 0) F := by
      linear_combination pderiv (w3Sub 0) F * hbez - U * hF0
    have h2 : -(V * pderiv (w3Sub 0) F - U * evalZeroVar (w3Sub 0) F) * P =
        evalZeroVar (w3Sub 0) F := by
      linear_combination evalZeroVar (w3Sub 0) F * hbez - V * hF0
    dsimp only [L]
    linear_combination hdecomp - X (w3Sub 0) * h1 - h2
  have hL_unit : IsUnit L := hcop_ab L (hdvd α hα_deg hα0) (hdvd β hβ_deg hβ0)
  obtain ⟨M, hLM⟩ := hL_unit.exists_right_inv
  have hL_ne : L ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hLM, h0, zero_mul])
  have hM_ne : M ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hLM, h0, mul_zero])
  have hdeg0 : L.degreeOf (w3Sub 0) = 0 := by
    have h1 : (L * M).degreeOf (w3Sub 0) = 0 := by rw [hLM]; simp
    rw [MvPolynomial.degreeOf_mul_eq hL_ne hM_ne] at h1
    omega
  have hpdL0 : pderiv (w3Sub 0) L = 0 :=
    MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (by rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]; exact hdeg0)
  have hnot_vars (f : Polynomial K) : w3Sub 0 ∉ (liftVarR1 (w1Sub 1) f).vars := by
    have hsub : ∀ g : Polynomial K, (liftVarR1 (w1Sub 1) g).vars ⊆ {w1Sub 1} := fun g ↦ by
      induction g using Polynomial.induction_on' with
      | add f1 f2 hf1 hf2 =>
        intro u hu; rw [liftVarR1, map_add] at hu
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
        · exact hf1 h1
        · exact hf2 h2
      | monomial n a =>
        intro u hu; rw [liftVarR1, Polynomial.aeval_monomial] at hu
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu) with h1 | h2
        · rw [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at h1
          exact False.elim (Finset.notMem_empty u h1)
        · have h3 := MvPolynomial.vars_pow (X (w1Sub 1) : MvPolynomial NonTop4 K) n h2
          rwa [MvPolynomial.vars_X] at h3
    intro hm
    exact (show w3Sub 0 ≠ w1Sub 1 by decide) (Finset.mem_singleton.mp (hsub f hm))
  have hpdL : pderiv (w3Sub 0) L = Qv := by
    dsimp only [L]
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_eq_same, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnot_vars q),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnot_vars p)]
    ring
  rw [hpdL] at hpdL0
  exact liftVarR1_ne_zero (w1Sub 1) hq_ne hpdL0

/-! ## Section 4: Parametric `bL0` Collapse for `hS` (`k ∈ {1, 2, 3, 4}`) -/

/-- `eval_clearedUpperEval` assuming only `G.degreeOf (w3Sub j) ≤ 1` for `j : Fin 4`. -/
theorem eval_clearedUpperEval_of_w3_le_one {P : MvPolynomial (Vertex 4) K} (r : Fin 5)
    {G : MvPolynomial NonTop4 K} (hG : ∀ j : Fin 4, G.degreeOf (w3Sub j) ≤ 1)
    (a : InitialData 4 K) (haA : ∀ k : Fin 5, k ≠ r → eval a (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clearedUpperEval P r G) =
      (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
        eval (upperProf P a r) G := by
  classical
  have hsum_G : eval (upperProf P a r) G =
      ∑ d ∈ G.support, G.coeff d * ∏ u : NonTop4, (upperProf P a r u) ^ d u := by
    conv_lhs => rw [G.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    · exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, eval_X]
    · intro u _ hu
      have h0 : d u = 0 := Finsupp.notMem_support_iff.mp hu
      simp [h0]
  rw [hsum_G, Finset.mul_sum]
  unfold clearedUpperEval
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, eval_C, map_prod]
  have hsplit : (∏ u : NonTop4,
      eval a (if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else
        let k := missCoord (Fin.insertNth r true u.1)
        if d u = 0 then lowerA4 (polyFn P) k else -lowerB4 (polyFn P) k)) =
      (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) *
        (∏ u : NonTop4, (upperProf P a r u) ^ d u) := by
    have hprod_eq : (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) =
        ∏ u : NonTop4,
          if Cube.weight (Fin.insertNth r true u.1) < 4 then 1
          else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1))) := by
      have hfilt_eq : Finset.univ.filter (fun u : NonTop4 ↦ ¬Cube.weight (Fin.insertNth r true u.1) < 4) =
          (Finset.univ.erase r).image (upSlot r) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
        constructor
        · intro hnot
          obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hnot
          exact ⟨missCoord (Fin.insertNth r true u.1), ⟨hne, trivial⟩, heq.symm⟩
        · rintro ⟨k, ⟨hkr, _⟩, rfl⟩
          exact not_lt_upSlot hkr
      symm
      rw [← Finset.prod_filter_ne_one]
      have hsub : (Finset.univ.filter fun u : NonTop4 ↦
            (if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
              else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) ≠ 1) ⊆
          Finset.univ.filter (fun u : NonTop4 ↦ ¬Cube.weight (Fin.insertNth r true u.1) < 4) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        intro hlt; exact hu (by simp [hlt])
      rw [Finset.prod_subset hsub (fun u _ hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu; exact hu)]
      rw [hfilt_eq, Finset.prod_image (fun k1 hk1 k2 hk2 heq ↦
        upSlot_injective r (Finset.mem_erase.mp hk1).1 (Finset.mem_erase.mp hk2).1 heq)]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
      have hmc : missCoord (Fin.insertNth r true (upSlot r k).1) = k :=
        (show ∀ r0 k0 : Fin 5, k0 ≠ r0 → missCoord (Fin.insertNth r0 true (upSlot r0 k0).1) = k0 by
          decide) r k hkr
      rw [if_neg (not_lt_upSlot hkr), hmc]
    rw [hprod_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · simp only [dite_eq_left hw, if_pos hw, one_mul, map_pow, eval_X, upperProf_of_lt _ _ _ _ hw]
    · simp only [dite_eq_right hw, if_neg hw]
      obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
      set k := missCoord (Fin.insertNth r true u.1)
      have hdu_le : d u ≤ 1 := by
        have hw3 : ∃ j : Fin 4, u = w3Sub j :=
          (show ∀ (r0 : Fin 5) (v : NonTop4),
            ¬Cube.weight (Fin.insertNth r0 true v.1) < 4 → ∃ j : Fin 4, v = w3Sub j by decide) r u hw
        obtain ⟨j, rfl⟩ := hw3
        have h1 := hG j
        rw [MvPolynomial.degreeOf_eq_sup] at h1
        exact (Finset.le_sup (f := fun m : NonTop4 →₀ ℕ ↦ m (w3Sub j)) hd).trans h1
      have hup_val : upperProf P a r u = -eval a (lowerB4 (polyFn P) k) / eval a (lowerA4 (polyFn P) k) := by
        rw [heq, upperProf_upSlot _ _ hne]; unfold lowerZ; simp only [Function.comp_id]
      have hAk : eval a (lowerA4 (polyFn P) k) ≠ 0 := haA k hne
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdu_le with h0 | h1
      · simp [h0]
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte, map_neg, pow_one, hup_val]
        field_simp [hAk]
  rw [hsplit]; ring

/-- 14-parameter specialization of `bL0Collapse` with `y_0 = y_1 = r`:
`0=b0, 1=r, 2=s, 3=v, 4=e1, 5=e2, 6=e3, 7=e4, 8=f12, 9=f13, 10=f14, 11=f23, 12=f24, 13=f34`. -/
def yParamMap : InitialVertex 4 → Fin 14 := fun w ↦
  let v := w.1
  let wt := Cube.weight v
  if wt = 0 then 0
  else if wt = 1 then 1
  else if wt = 2 then
    if v 0 then
      if v 1 then 4 else if v 2 then 5 else if v 3 then 6 else 7
    else 2
  else
    if v 0 then
      if v 1 then (if v 2 then 8 else if v 3 then 9 else 10)
      else if v 2 then (if v 3 then 11 else 12)
      else 13
    else 3

theorem yParamMap_comp_bL0Collapse : yParamMap ∘ bL0Collapse = yParamMap := by
  funext w; exact (show ∀ u : InitialVertex 4, yParamMap (bL0Collapse u) = yParamMap u by decide) w

/-- Map from `NonTop4` to `Fin 14` induced by upper face `k` (`k ≠ 0`) on `yParamMap`, on weight `≤ 2`
vertices (sending weight 3 to `0` since `α_phi, β_phi` do not depend on weight 3). -/
def upMap14 (k : Fin 5) (u : NonTop4) : Fin 14 :=
  if hw : Cube.weight (Fin.insertNth k true u.1) < 4 then
    yParamMap ⟨Fin.insertNth k true u.1, hw⟩
  else 0

/-- Parametric evaluation of `hS` on the `s1Collapse4`-image slice (where `w2Sub 0 1..3` and
`w3Sub 0` do not appear). -/
def evalS1H (b u s t l1 l2 l3 : K) (v : NonTop4) : K :=
  if v = bSub then b
  else if v = w1Sub 0 then u
  else if Cube.weight v.1 = 1 then s
  else if Cube.weight v.1 = 2 then t
  else if v = w3Sub 1 then l1
  else if v = w3Sub 2 then l2
  else if v = w3Sub 3 then l3
  else 0

/-- Under `IsGlobalR1 Q`, the cleared upper-face evaluation of `hS` vanishes identically on the
14-parameter `yParamMap` family for every upper face `k ∈ {1, 2, 3, 4}` (with `e_k` free!). -/
theorem r1_bL0_hS_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    {hS α β : MvPolynomial NonTop4 K}
    (hAeq : rename s1Collapse4 (topASub Q) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub Q) = hS * β)
    (hcop_ab : ∀ r, r ∣ α → r ∣ β → IsUnit r)
    (hα_sub : ∀ u ∈ α.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hβ_sub : ∀ u ∈ β.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hhS_deg : ∀ j : Fin 4, hS.degreeOf (w3Sub j) ≤ 1)
    (k : Fin 5) (hk : k ≠ 0) :
    rename yParamMap (clearedUpperEval Q k hS) = 0 := by
  have hMA := hcore.cand.multiAffine
  have hcoll := collapse_bL0 hcore hWy0 k hk
  have hA_y0 : rename yParamMap (clearedUpperEval Q k (topASub Q)) = 0 := by
    rw [← yParamMap_comp_bL0Collapse, ← rename_rename, hcoll.1, map_zero]
  have hB_y0 : rename yParamMap (clearedUpperEval Q k (topBSub Q)) = 0 := by
    rw [← yParamMap_comp_bL0Collapse, ← rename_rename, hcoll.2, map_zero]
  -- Check `α.degreeOf (w3Sub 0) ≤ 1` and `β.degreeOf (w3Sub 0) ≤ 1`.
  have hdeg_y0_s1 (P : MvPolynomial NonTop4 K) (hP : ∀ u, P.degreeOf u ≤ 1) :
      (rename s1Collapse4 P).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 P (w3Sub 0)
      (fun u hu ↦ (show ∀ z : NonTop4, s1Collapse4 z = w3Sub 0 ↔ z = w3Sub 0 by decide) u |>.mp
        (by rwa [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at hu))
    rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
    exact h1.trans (hP (w3Sub 0))
  have hhS_ne : hS ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, zero_mul])
  have hα_ne : α ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, mul_zero])
  have hα_deg0 : α.degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := hdeg_y0_s1 (topASub Q) (degreeOf_topASub_le_one hMA)
    rw [hAeq, MvPolynomial.degreeOf_mul_eq hhS_ne hα_ne] at h1; omega
  have hβ_deg0 : β.degreeOf (w3Sub 0) ≤ 1 := by
    by_cases hβ0 : β = 0
    · simp [hβ0]
    · have h1 := hdeg_y0_s1 (topBSub Q) (degreeOf_topBSub_le_one hMA)
      rw [hBeq, MvPolynomial.degreeOf_mul_eq hhS_ne hβ0] at h1; omega
  -- Define cleared `α_phi` and `β_phi` on `NonTop4` (vars ⊆ S7).
  let α_phi : MvPolynomial NonTop4 K :=
    liftVarR1 (w1Sub 1) q * evalZeroVar (w3Sub 0) α + liftVarR1 (w1Sub 1) p * pderiv (w3Sub 0) α
  let β_phi : MvPolynomial NonTop4 K :=
    liftVarR1 (w1Sub 1) q * evalZeroVar (w3Sub 0) β + liftVarR1 (w1Sub 1) p * pderiv (w3Sub 0) β
  have hne_or := coprime_not_both_vanish_on_phi hcore.hq_ne hcore.hcop_pq hcop_ab hα_deg0 hβ_deg0
  -- All vars of `α_phi` and `β_phi` lie in `S7 := {u | wt u ≤ 2 ∧ s1Collapse4 u = u}`.
  let S7 : Finset NonTop4 := Finset.univ.filter (fun u : NonTop4 ↦ Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u)
  have hvars_S7 (F : MvPolynomial NonTop4 K) (hF_deg : F.degreeOf (w3Sub 0) ≤ 1)
      (hF : ∀ u ∈ F.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u) :
      (liftVarR1 (w1Sub 1) q * evalZeroVar (w3Sub 0) F + liftVarR1 (w1Sub 1) p * pderiv (w3Sub 0) F).vars ⊆ S7 := by
    classical
    intro u hu
    have hlv_sub (f : Polynomial K) : (liftVarR1 (w1Sub 1) f).vars ⊆ {w1Sub 1} := by
      induction f using Polynomial.induction_on' with
      | add f1 f2 hf1 hf2 =>
        intro z hz; rw [liftVarR1, map_add] at hz
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hz) with h1 | h2
        · exact hf1 h1
        · exact hf2 h2
      | monomial n a =>
        intro z hz; rw [liftVarR1, Polynomial.aeval_monomial] at hz
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hz) with h1 | h2
        · rw [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at h1
          exact False.elim (Finset.notMem_empty z h1)
        · have h3 := MvPolynomial.vars_pow (X (w1Sub 1) : MvPolynomial NonTop4 K) n h2
          rwa [MvPolynomial.vars_X] at h3
    have hmem_F (huF : u ∈ F.vars) (hne0 : u ≠ w3Sub 0) : u ∈ S7 := by
      obtain ⟨hnot3, hs1⟩ := hF u huF
      have hle2 : Cube.weight u.1 ≤ 2 := by
        have hlt4 : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
        by_contra hgt; push Not at hgt
        have hw3 : Cube.weight u.1 = 3 := by omega
        have hcases := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hcases with rfl | rfl | rfl | rfl
        · exact hne0 rfl
        · exact hnot3 (by simp)
        · exact hnot3 (by simp)
        · exact hnot3 (by simp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hle2, hs1⟩
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with hq' | hF'
      · rw [Finset.mem_singleton.mp (hlv_sub q hq')]; decide
      · exact hmem_F (vars_evalZeroVar_subset _ _ hF')
          (fun h0 ↦ notMem_vars_evalZeroVar (w3Sub 0) F (h0 ▸ hF'))
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hp' | hF'
      · rw [Finset.mem_singleton.mp (hlv_sub p hp')]; decide
      · exact hmem_F (vars_pderiv_sub _ _ hF')
          (fun h0 ↦ by
            have hnd : (pderiv (w3Sub 0) F).degreeOf (w3Sub 0) = 0 :=
              degreeOf_pderiv_self_eq_zero_bt hF_deg
            rw [h0, MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hF'; exact hF' hnd)
  have hα_phi_S7 : α_phi.vars ⊆ S7 := hvars_S7 α hα_deg0 hα_sub
  have hβ_phi_S7 : β_phi.vars ⊆ S7 := hvars_S7 β hβ_deg0 hβ_sub
  -- `upMap14 k` is injective on `S7` for every `k ≠ 0`!
  have hup_inj : ∀ u ∈ S7, ∀ v ∈ S7, upMap14 k u = upMap14 k v → u = v := by
    have hall : ∀ r : Fin 5, r ≠ 0 → ∀ u ∈ S7, ∀ v ∈ S7, upMap14 r u = upMap14 r v → u = v := by
      decide
    exact hall k hk
  have hrename_ne (F : MvPolynomial NonTop4 K) (hF_S7 : F.vars ⊆ S7) (hF_ne : F ≠ 0) :
      rename (upMap14 k) F ≠ 0 := by
    intro h0; apply hF_ne
    let S := {u : NonTop4 // u ∈ S7}
    obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := F)
      (fun u hu ↦ ⟨⟨u, hF_S7 hu⟩, rfl⟩)
    have hinj : Injective (fun u : S ↦ upMap14 k u.1) := fun a b hab ↦
      Subtype.ext (hup_inj a.1 a.2 b.1 b.2 hab)
    rw [← hF', rename_rename] at h0
    rw [← hF', rename_injective _ hinj (h0.trans (map_zero _).symm), map_zero]
  -- Nonzero open locus: `liftVarR1 2 q * ∏ m ≠ k, rename yParamMap (lowerA4 (polyFn Q) m)`.
  have hq_ne14 : liftVarR1 (2 : Fin 14) q ≠ 0 := liftVarR1_ne_zero (2 : Fin 14) hcore.hq_ne
  have hA_low_ne14 (m : Fin 5) : rename yParamMap (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro h0; apply hcore.wLowA_ne
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hcore.wLowA_ne
    exfalso; apply hx
    let a : Fin 14 → K := ![x 0, x 1, x 2, x 3, x 2, x 2, x 2, x 2, x 3, x 3, x 3, x 3, x 3, x 3]
    have he := congrArg (eval a) h0
    rw [map_zero, eval_rename] at he
    have hlow_eq : eval (a ∘ yParamMap) (lowerA4 (polyFn Q) m) =
        eval (a ∘ yParamMap ∘ lowerInitSub m) (topASub Q) := by
      have h1 := eval_lowerA4_eq_eval_topASub hMA (a ∘ yParamMap) m
      exact h1
    rw [hlow_eq] at he
    have hcomp : a ∘ yParamMap ∘ lowerInitSub m = x ∘ wLowCollapse := by
      funext u; dsimp only [Function.comp_apply]
      have hidx : ∀ r : Fin 5, ∀ v : NonTop4,
          (![(0 : Fin 4), 1, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] : Fin 14 → Fin 4)
            (yParamMap (lowerInitSub r v)) = wLowCollapse v := by decide
      have hval : ∀ j : Fin 14, a j = x (![(0 : Fin 4), 1, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] j) := by
        intro j; fin_cases j <;> rfl
      rw [hval, hidx m u]
    rw [hcomp, ← eval_rename] at he
    exact he
  let G_open : MvPolynomial (Fin 14) K :=
    liftVarR1 (2 : Fin 14) q * ∏ m ∈ Finset.univ.erase k, rename yParamMap (lowerA4 (polyFn Q) m)
  have hG_ne : G_open ≠ 0 :=
    mul_ne_zero hq_ne14 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_low_ne14 m)
  -- Show `rename yParamMap (clearedUpperEval Q k hS) * rename (upMap14 k) F_phi = 0` for `F = α` and `F = β`.
  have hkill_prod (F : MvPolynomial NonTop4 K) (hF_deg : F.degreeOf (w3Sub 0) ≤ 1)
      (hF_sub : ∀ u ∈ F.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
      (hF_eq : rename s1Collapse4 (topASub Q) = hS * F ∨ rename s1Collapse4 (topBSub Q) = hS * F) :
      rename yParamMap (clearedUpperEval Q k hS) *
        rename (upMap14 k) (liftVarR1 (w1Sub 1) q * evalZeroVar (w3Sub 0) F +
          liftVarR1 (w1Sub 1) p * pderiv (w3Sub 0) F) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
    simp only [G_open, map_mul, eval_liftVarR1, map_prod, eval_rename, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff] at ha
    obtain ⟨hqs, haA_mem⟩ := ha
    have haA : ∀ m : Fin 5, m ≠ k → eval (a ∘ yParamMap) (lowerA4 (polyFn Q) m) ≠ 0 := fun m hm ↦
      haA_mem m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    -- `eval (upperProf Q (a ∘ yParamMap) k) (topASub Q) = 0` and same for `topBSub Q`.
    have hup_A0 : eval (upperProf Q (a ∘ yParamMap) k) (topASub Q) = 0 := by
      have he := congrArg (eval a) hA_y0
      rw [map_zero, eval_rename, eval_clearedUpperEval k (degreeOf_topASub_le_one hMA) (a ∘ yParamMap) haA] at he
      exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
        haA m (Finset.mem_erase.mp hm).1)
    have hup_B0 : eval (upperProf Q (a ∘ yParamMap) k) (topBSub Q) = 0 := by
      have he := congrArg (eval a) hB_y0
      rw [map_zero, eval_rename, eval_clearedUpperEval k (degreeOf_topBSub_le_one hMA) (a ∘ yParamMap) haA] at he
      exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
        haA m (Finset.mem_erase.mp hm).1)
    -- `upperProf Q (a ∘ yParamMap) k` is `s1Collapse4`-invariant!
    have hup_s1 : upperProf Q (a ∘ yParamMap) k ∘ s1Collapse4 = upperProf Q (a ∘ yParamMap) k := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hw : Cube.weight (Fin.insertNth k true u.1) < 4
      · have hw' : Cube.weight (Fin.insertNth k true (s1Collapse4 u).1) < 4 := by
          have hall : ∀ r : Fin 5, r ≠ 0 → ∀ v : NonTop4,
              Cube.weight (Fin.insertNth r true v.1) < 4 →
              Cube.weight (Fin.insertNth r true (s1Collapse4 v).1) < 4 := by decide
          exact hall k hk u hw
        rw [upperProf_of_lt _ _ _ _ hw', upperProf_of_lt _ _ _ _ hw]
        dsimp only [Function.comp_apply]
        congr 1
        have hall : ∀ r : Fin 5, r ≠ 0 → ∀ v : NonTop4,
            (h1 : Cube.weight (Fin.insertNth r true v.1) < 4) →
            (h2 : Cube.weight (Fin.insertNth r true (s1Collapse4 v).1) < 4) →
            yParamMap ⟨Fin.insertNth r true (s1Collapse4 v).1, h2⟩ =
              yParamMap ⟨Fin.insertNth r true v.1, h1⟩ := by decide
        exact hall k hk u hw hw'
      · have hfix : s1Collapse4 u = u := by
          have hall : ∀ r : Fin 5, ∀ v : NonTop4,
              ¬Cube.weight (Fin.insertNth r true v.1) < 4 → s1Collapse4 v = v := by decide
          exact hall k u hw
        rw [hfix]
    have hprod_0 : eval (upperProf Q (a ∘ yParamMap) k) hS * eval (upperProf Q (a ∘ yParamMap) k) F = 0 := by
      rcases hF_eq with hAe | hBe
      · rw [← map_mul, ← hAe, eval_rename, hup_s1]; exact hup_A0
      · rw [← map_mul, ← hBe, eval_rename, hup_s1]; exact hup_B0
    -- Identify `upperProf Q (a ∘ yParamMap) k (w3Sub 0) = p.eval (a 2) / q.eval (a 2)`!
    have hup_w30 : upperProf Q (a ∘ yParamMap) k (w3Sub 0) = p.eval (a 2) / q.eval (a 2) := by
      have hslot0 : upSlot k 0 = w3Sub 0 := by
        have hall : ∀ r : Fin 5, r ≠ 0 → upSlot r 0 = w3Sub 0 := by decide
        exact hall k hk
      rw [← hslot0, upperProf_upSlot _ _ hk.symm]
      unfold lowerZ; simp only [Function.comp_id]
      have hL0A : eval (a ∘ yParamMap) (lowerA4 (polyFn Q) 0) =
          eval (a ∘ yParamMap ∘ lowerInitSub 0) (topASub Q) :=
        eval_lowerA4_eq_eval_topASub hMA (a ∘ yParamMap) 0
      have hL0B : eval (a ∘ yParamMap) (lowerB4 (polyFn Q) 0) =
          eval (a ∘ yParamMap ∘ lowerInitSub 0) (topBSub Q) :=
        eval_lowerB4_eq_eval_topBSub hMA (a ∘ yParamMap) 0
      have hL0_wLow : a ∘ yParamMap ∘ lowerInitSub 0 = wLowNonTop (a 0) (a 1) (a 2) (a 3) := by
        funext u; dsimp only [Function.comp_apply]
        have hidx : ∀ v : NonTop4, yParamMap (lowerInitSub 0 v) =
            (![(0 : Fin 14), 1, 2, 3] : Fin 4 → Fin 14) (wLowCollapse v) := by decide
        rw [hidx u]; unfold wLowNonTop
        generalize wLowCollapse u = c; fin_cases c <;> rfl
      have hA0_ne : eval (a ∘ yParamMap) (lowerA4 (polyFn Q) 0) ≠ 0 := haA 0 hk.symm
      rw [hL0A] at hA0_ne
      rw [hL0A, hL0B]
      change -eval (a ∘ yParamMap ∘ lowerInitSub 0) (topBSub Q) /
        eval (a ∘ yParamMap ∘ lowerInitSub 0) (topASub Q) = _
      change eval (a ∘ yParamMap ∘ lowerInitSub 0) (topASub Q) ≠ 0 at hA0_ne
      rw [hL0_wLow] at hA0_ne ⊢
      have hrel0 := eval_wLow_phi_zero_r1 hcore ![a 0, a 1, a 2, a 3]
      rw [eval_rename_wLowCollapse, eval_rename_wLowCollapse] at hrel0
      change q.eval (a 2) * eval (wLowNonTop (a 0) (a 1) (a 2) (a 3)) (topBSub Q) +
        p.eval (a 2) * eval (wLowNonTop (a 0) (a 1) (a 2) (a 3)) (topASub Q) = 0 at hrel0
      field_simp [hA0_ne, hqs]
      linear_combination -hrel0
    -- Identify `eval a (rename (upMap14 k) F_phi) = q.eval (a 2) * eval (upperProf Q (a ∘ yParamMap) k) F`!
    have hF_phi_ev : eval a (rename (upMap14 k) (liftVarR1 (w1Sub 1) q * evalZeroVar (w3Sub 0) F +
          liftVarR1 (w1Sub 1) p * pderiv (w3Sub 0) F)) =
        q.eval (a 2) * eval (upperProf Q (a ∘ yParamMap) k) F := by
      have hup_w11 : upMap14 k (w1Sub 1) = 2 := by
        have hall : ∀ r : Fin 5, r ≠ 0 → upMap14 r (w1Sub 1) = 2 := by decide
        exact hall k hk
      rw [eval_rename, map_add, map_mul, map_mul, eval_liftVarR1, eval_liftVarR1]
      dsimp only [Function.comp_apply]; rw [hup_w11]
      have hagree (G : MvPolynomial NonTop4 K) (hG_S7 : G.vars ⊆ S7) :
          eval (a ∘ upMap14 k) G = eval (upperProf Q (a ∘ yParamMap) k) G := by
        refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
        have huS7 := hG_S7 hu
        have hlt : Cube.weight (Fin.insertNth k true u.1) < 4 := by
          have hw2 : Cube.weight u.1 ≤ 2 := (Finset.mem_filter.mp huS7).2.1
          exact (show ∀ (r : Fin 5) (v : NonTop4), Cube.weight v.1 ≤ 2 →
            Cube.weight (Fin.insertNth r true v.1) < 4 by decide) k u hw2
        dsimp only [Function.comp_apply, upMap14]
        rw [dite_eq_left hlt, upperProf_of_lt _ _ _ _ hlt]; rfl
      have hS7_ez : (evalZeroVar (w3Sub 0) F).vars ⊆ S7 := by
        intro u hu
        have huF := vars_evalZeroVar_subset _ _ hu
        have hne0 : u ≠ w3Sub 0 := fun h0 ↦ notMem_vars_evalZeroVar (w3Sub 0) F (h0 ▸ hu)
        obtain ⟨hnot3, hs1⟩ := hF_sub u huF
        have hle2 : Cube.weight u.1 ≤ 2 := by
          have hlt4 : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
          by_contra hgt; push Not at hgt
          have hw3 : Cube.weight u.1 = 3 := by omega
          have hcases := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
            v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hcases with rfl | rfl | rfl | rfl
          · exact hne0 rfl
          · exact hnot3 (by simp)
          · exact hnot3 (by simp)
          · exact hnot3 (by simp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hle2, hs1⟩
      have hS7_pd : (pderiv (w3Sub 0) F).vars ⊆ S7 := by
        intro u hu
        have huF := vars_pderiv_sub _ _ hu
        have hne0 : u ≠ w3Sub 0 := fun h0 ↦ by
          have hnd : (pderiv (w3Sub 0) F).degreeOf (w3Sub 0) = 0 :=
            degreeOf_pderiv_self_eq_zero_bt hF_deg
          rw [h0, MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hu; exact hu hnd
        obtain ⟨hnot3, hs1⟩ := hF_sub u huF
        have hle2 : Cube.weight u.1 ≤ 2 := by
          have hlt4 : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
          by_contra hgt; push Not at hgt
          have hw3 : Cube.weight u.1 = 3 := by omega
          have hcases := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
            v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hcases with rfl | rfl | rfl | rfl
          · exact hne0 rfl
          · exact hnot3 (by simp)
          · exact hnot3 (by simp)
          · exact hnot3 (by simp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hle2, hs1⟩
      rw [hagree _ hS7_ez, hagree _ hS7_pd]
      have hdec := congrArg (eval (upperProf Q (a ∘ yParamMap) k))
        (eq_X_mul_pderiv_add_evalZeroVar hF_deg)
      rw [map_add, map_mul, eval_X, hup_w30] at hdec
      rw [hdec]; field_simp [hqs]; ring
    rw [map_mul, eval_rename, eval_clearedUpperEval_of_w3_le_one k hhS_deg (a ∘ yParamMap) haA,
      hF_phi_ev]
    calc
      (∏ m ∈ Finset.univ.erase k, eval (a ∘ yParamMap) (lowerA4 (polyFn Q) m)) *
          eval (upperProf Q (a ∘ yParamMap) k) hS *
          (q.eval (a 2) * eval (upperProf Q (a ∘ yParamMap) k) F)
          = (∏ m ∈ Finset.univ.erase k, eval (a ∘ yParamMap) (lowerA4 (polyFn Q) m)) *
              q.eval (a 2) *
              (eval (upperProf Q (a ∘ yParamMap) k) hS * eval (upperProf Q (a ∘ yParamMap) k) F) := by ring
      _ = 0 := by rw [hprod_0, mul_zero]
  rcases hne_or with hα_phi_ne | hβ_phi_ne
  · exact (mul_eq_zero.mp (hkill_prod α hα_deg0 hα_sub (Or.inl hAeq))).resolve_right
      (hrename_ne α_phi hα_phi_S7 hα_phi_ne)
  · exact (mul_eq_zero.mp (hkill_prod β hβ_deg0 hβ_sub (Or.inr hBeq))).resolve_right
      (hrename_ne β_phi hβ_phi_S7 hβ_phi_ne)

/-! ## Section 5: Normal Form on `u = s` and Final `U₁` Coefficient-Kill -/

/-- The 8 coefficient polynomials of `hS` in `(w3Sub 1, w3Sub 2, w3Sub 3)` (indexed to match `lagForm`). -/
def hSCoeffPoly (hS : MvPolynomial NonTop4 K) : Fin 8 → MvPolynomial NonTop4 K
  | 0 => evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 3) hS))
  | 1 => pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 3) hS))
  | 2 => evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) (evalZeroVar (w3Sub 3) hS))
  | 3 => pderiv (w3Sub 1) (pderiv (w3Sub 2) (evalZeroVar (w3Sub 3) hS))
  | 4 => evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) (pderiv (w3Sub 3) hS))
  | 5 => pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) (pderiv (w3Sub 3) hS))
  | 6 => evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) (pderiv (w3Sub 3) hS))
  | 7 => pderiv (w3Sub 1) (pderiv (w3Sub 2) (pderiv (w3Sub 3) hS))

theorem eval_evalS1H_eq_lagForm [Infinite K] {hS : MvPolynomial NonTop4 K}
    (hhS_deg : ∀ j : Fin 4, hS.degreeOf (w3Sub j) ≤ 1)
    (b u s t x y z : K) :
    eval (evalS1H b u s t x y z) hS =
      lagForm (fun i ↦ eval (evalS1H b u s t 0 0 0) (hSCoeffPoly hS i)) x y z := by
  have hdeg_le_ez (v w : NonTop4) (P : MvPolynomial NonTop4 K) (hP : P.degreeOf w ≤ 1) :
      (evalZeroVar v P).degreeOf w ≤ 1 := by
    by_cases hvw : v = w
    · subst hvw
      rw [notMem_vars_iff_degreeOf_eq_zero.mp (notMem_vars_evalZeroVar v P)]; omega
    · refine (MvPolynomial.degreeOf_eq_sup w _).le.trans ?_
      refine Finset.sup_le fun d hd ↦ ?_
      have hne : (evalZeroVar v P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hpd_mem : d ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]; intro h0; apply hne
        unfold evalZeroVar
        rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        by_cases hev : e v = 0
        · have hterm : aeval (fun w : NonTop4 ↦ if w = v then (0 : MvPolynomial NonTop4 K) else X w)
              (monomial e (P.coeff e)) = monomial e (P.coeff e) := by
            rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
            congr 1; refine Finset.prod_congr rfl fun u hu ↦ ?_
            have huv : u ≠ v := fun h ↦ (Finsupp.mem_support_iff.mp hu) (h ▸ hev)
            rw [map_pow, aeval_X, if_neg huv]
          rw [hterm, MvPolynomial.coeff_monomial]; split_ifs with hed
          · rw [hed]; exact h0
          · rfl
        · have hterm : aeval (fun w : NonTop4 ↦ if w = v then (0 : MvPolynomial NonTop4 K) else X w)
              (monomial e (P.coeff e)) = 0 := by
            rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
            have hmem : v ∈ e.support := Finsupp.mem_support_iff.mpr hev
            rw [Finset.prod_eq_zero hmem (by rw [map_pow, aeval_X, if_pos rfl, zero_pow hev]), mul_zero]
          rw [hterm]; rfl
      have h1 := hP
      rw [MvPolynomial.degreeOf_eq_sup] at h1
      exact (Finset.le_sup (f := fun m : NonTop4 →₀ ℕ ↦ m w) hpd_mem).trans h1
  have hdeg_le_pd (v w : NonTop4) (P : MvPolynomial NonTop4 K) (hP : P.degreeOf w ≤ 1) :
      (pderiv v P).degreeOf w ≤ 1 := by
    have h1 := degreeOf_pderiv_le v w P
    exact h1.trans hP
  -- Decompose `hS` along `w3Sub 3`, then `w3Sub 2`, then `w3Sub 1`!
  have h3 := eq_X_mul_pderiv_add_evalZeroVar (hhS_deg 3)
  have h2a := eq_X_mul_pderiv_add_evalZeroVar (hdeg_le_ez (w3Sub 3) (w3Sub 2) hS (hhS_deg 2))
  have h2b := eq_X_mul_pderiv_add_evalZeroVar (hdeg_le_pd (w3Sub 3) (w3Sub 2) hS (hhS_deg 2))
  have h1aa := eq_X_mul_pderiv_add_evalZeroVar
    (hdeg_le_ez (w3Sub 2) (w3Sub 1) _ (hdeg_le_ez (w3Sub 3) (w3Sub 1) hS (hhS_deg 1)))
  have h1ab := eq_X_mul_pderiv_add_evalZeroVar
    (hdeg_le_pd (w3Sub 2) (w3Sub 1) _ (hdeg_le_ez (w3Sub 3) (w3Sub 1) hS (hhS_deg 1)))
  have h1ba := eq_X_mul_pderiv_add_evalZeroVar
    (hdeg_le_ez (w3Sub 2) (w3Sub 1) _ (hdeg_le_pd (w3Sub 3) (w3Sub 1) hS (hhS_deg 1)))
  have h1bb := eq_X_mul_pderiv_add_evalZeroVar
    (hdeg_le_pd (w3Sub 2) (w3Sub 1) _ (hdeg_le_pd (w3Sub 3) (w3Sub 1) hS (hhS_deg 1)))
  have hexp : hS =
      hSCoeffPoly hS 0 + X (w3Sub 1) * hSCoeffPoly hS 1 +
      X (w3Sub 2) * (hSCoeffPoly hS 2 + X (w3Sub 1) * hSCoeffPoly hS 3) +
      X (w3Sub 3) * (hSCoeffPoly hS 4 + X (w3Sub 1) * hSCoeffPoly hS 5 +
        X (w3Sub 2) * (hSCoeffPoly hS 6 + X (w3Sub 1) * hSCoeffPoly hS 7)) := by
    unfold hSCoeffPoly
    linear_combination h3 + X (w3Sub 3) * h2b + h2a +
      X (w3Sub 3) * (X (w3Sub 2) * h1bb + h1ba) + (X (w3Sub 2) * h1ab + h1aa)
  -- Each `hSCoeffPoly hS i` does not depend on `w3Sub 1, w3Sub 2, w3Sub 3`!
  have hnot_w3 (i : Fin 8) (j : Fin 3) : w3Sub j.succ ∉ (hSCoeffPoly hS i).vars := by
    have hnot_pd (v : NonTop4) (P : MvPolynomial NonTop4 K) (hP : P.degreeOf v ≤ 1) :
        v ∉ (pderiv v P).vars := by
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
      exact degreeOf_pderiv_self_eq_zero_bt hP
    fin_cases i <;> fin_cases j <;> dsimp only [hSCoeffPoly, Fin.succ]
    · exact notMem_vars_evalZeroVar _ _
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ h)
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h))
    · exact hnot_pd _ _ (hdeg_le_ez _ _ _ (hdeg_le_ez _ _ _ (hhS_deg 1)))
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ h)
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h))
    · exact notMem_vars_evalZeroVar _ _
    · exact fun h ↦ hnot_pd _ _ (hdeg_le_ez _ _ _ (hhS_deg 2)) (vars_evalZeroVar_subset _ _ h)
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h))
    · exact hnot_pd _ _ (hdeg_le_pd _ _ _ (hdeg_le_ez _ _ _ (hhS_deg 1)))
    · exact fun h ↦ hnot_pd _ _ (hdeg_le_ez _ _ _ (hhS_deg 2)) (vars_pderiv_sub _ _ h)
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h))
    · exact notMem_vars_evalZeroVar _ _
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ h)
    · exact fun h ↦ hnot_pd _ _ (hhS_deg 3) (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h))
    · exact hnot_pd _ _ (hdeg_le_ez _ _ _ (hdeg_le_pd _ _ _ (hhS_deg 1)))
    · exact fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ h)
    · exact fun h ↦ hnot_pd _ _ (hhS_deg 3) (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h))
    · exact notMem_vars_evalZeroVar _ _
    · exact fun h ↦ hnot_pd _ _ (hdeg_le_pd _ _ _ (hhS_deg 2)) (vars_evalZeroVar_subset _ _ h)
    · exact fun h ↦ hnot_pd _ _ (hhS_deg 3) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h))
    · exact hnot_pd _ _ (hdeg_le_pd _ _ _ (hdeg_le_pd _ _ _ (hhS_deg 1)))
    · exact fun h ↦ hnot_pd _ _ (hdeg_le_pd _ _ _ (hhS_deg 2)) (vars_pderiv_sub _ _ h)
    · exact fun h ↦ hnot_pd _ _ (hhS_deg 3) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h))
  have hev_c (i : Fin 8) :
      eval (evalS1H b u s t x y z) (hSCoeffPoly hS i) =
        eval (evalS1H b u s t 0 0 0) (hSCoeffPoly hS i) := by
    refine eval_eq_of_eq_on_vars_r1 fun v hv ↦ ?_
    have h1 : v ≠ w3Sub 1 := fun h ↦ hnot_w3 i 0 (h ▸ hv)
    have h2 : v ≠ w3Sub 2 := fun h ↦ hnot_w3 i 1 (h ▸ hv)
    have h3 : v ≠ w3Sub 3 := fun h ↦ hnot_w3 i 2 (h ▸ hv)
    unfold evalS1H; simp [h1, h2, h3]
  have hev1 : evalS1H b u s t x y z (w3Sub 1) = x := by
    unfold evalS1H
    simp [show w3Sub 1 ≠ bSub by decide, show w3Sub 1 ≠ w1Sub 0 by decide,
      show Cube.weight (w3Sub 1).1 = 3 by decide]
  have hev2 : evalS1H b u s t x y z (w3Sub 2) = y := by
    unfold evalS1H
    simp [show w3Sub 2 ≠ bSub by decide, show w3Sub 2 ≠ w1Sub 0 by decide,
      show Cube.weight (w3Sub 2).1 = 3 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
  have hev3 : evalS1H b u s t x y z (w3Sub 3) = z := by
    unfold evalS1H
    simp [show w3Sub 3 ≠ bSub by decide, show w3Sub 3 ≠ w1Sub 0 by decide,
      show Cube.weight (w3Sub 3).1 = 3 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
      show w3Sub 3 ≠ w3Sub 2 by decide]
  conv_lhs => rw [hexp]
  simp only [map_add, map_mul, eval_X, hev1, hev2, hev3, hev_c]
  unfold lagForm; ring

/-- Helper: if `hS` depends only on `s1Collapse4`-image vars and is independent of `w2Sub 0 1..3`
and `w3Sub 0`, then `eval g hS = eval (evalS1H ...) hS`. -/
theorem eval_hS_eq_evalS1H {hS : MvPolynomial NonTop4 K}
    (hhS_s1 : ∀ u ∈ hS.vars, s1Collapse4 u = u)
    (hhS_not0 : w3Sub 0 ∉ hS.vars)
    (hhS_not1 : w2Sub 0 1 (by decide) ∉ hS.vars)
    (hhS_not2 : w2Sub 0 2 (by decide) ∉ hS.vars)
    (hhS_not3 : w2Sub 0 3 (by decide) ∉ hS.vars)
    (g : NonTop4 → K) :
    eval g hS = eval (evalS1H (g bSub) (g (w1Sub 0)) (g (w1Sub 1)) (g (w2Sub 1 2 (by decide)))
      (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))) hS := by
  refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
  have hs1 := hhS_s1 u hu
  have hcases : ∀ v : NonTop4, s1Collapse4 v = v →
      v = bSub ∨ v = w1Sub 0 ∨ v = w1Sub 1 ∨ v = w2Sub 0 1 (by decide) ∨
      v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide) ∨ v = w2Sub 1 2 (by decide) ∨
      v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 := by decide
  rcases hcases u hs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [evalS1H]
  · simp [evalS1H, show w1Sub 0 ≠ bSub by decide]
  · simp [evalS1H, show w1Sub 1 ≠ bSub by decide, show w1Sub 1 ≠ w1Sub 0 by decide,
      show Cube.weight (w1Sub 1).1 = 1 by decide]
  · exact False.elim (hhS_not1 hu)
  · exact False.elim (hhS_not2 hu)
  · exact False.elim (hhS_not3 hu)
  · simp [evalS1H, show w2Sub 1 2 (by decide) ≠ bSub by decide,
      show w2Sub 1 2 (by decide) ≠ w1Sub 0 by decide,
      show Cube.weight (w2Sub 1 2 (by decide)).1 = 2 by decide]
  · exact False.elim (hhS_not0 hu)
  · simp [evalS1H, show w3Sub 1 ≠ bSub by decide, show w3Sub 1 ≠ w1Sub 0 by decide,
      show Cube.weight (w3Sub 1).1 = 3 by decide]
  · simp [evalS1H, show w3Sub 2 ≠ bSub by decide, show w3Sub 2 ≠ w1Sub 0 by decide,
      show Cube.weight (w3Sub 2).1 = 3 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
  · simp [evalS1H, show w3Sub 3 ≠ bSub by decide, show w3Sub 3 ≠ w1Sub 0 by decide,
      show Cube.weight (w3Sub 3).1 = 3 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
      show w3Sub 3 ≠ w3Sub 2 by decide]

/-- 1D Wronskian of `topASub Q` and `topBSub Q` along a linear perturbation `w ↦ w0 + w * dir` of
the three uncollapsed weight-2 variables `(w2Sub 0 1, w2Sub 0 2, w2Sub 0 3)` around a regular
layered point `x = ![b0, r, s, v]`. -/
private theorem lower_lin_wronskian_at_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (c1 c2 c3 : K) :
    let fA : Polynomial K := aeval (fun u : NonTop4 ↦
      if u = w2Sub 0 1 (by decide) then Polynomial.C (x 2) + Polynomial.C c1 * Polynomial.X
      else if u = w2Sub 0 2 (by decide) then Polynomial.C (x 2) + Polynomial.C c2 * Polynomial.X
      else if u = w2Sub 0 3 (by decide) then Polynomial.C (x 2) + Polynomial.C c3 * Polynomial.X
      else Polynomial.C (wLowNonTop (x 0) (x 1) (x 2) (x 3) u)) (topASub Q)
    let fB : Polynomial K := aeval (fun u : NonTop4 ↦
      if u = w2Sub 0 1 (by decide) then Polynomial.C (x 2) + Polynomial.C c1 * Polynomial.X
      else if u = w2Sub 0 2 (by decide) then Polynomial.C (x 2) + Polynomial.C c2 * Polynomial.X
      else if u = w2Sub 0 3 (by decide) then Polynomial.C (x 2) + Polynomial.C c3 * Polynomial.X
      else Polynomial.C (wLowNonTop (x 0) (x 1) (x 2) (x 3) u)) (topBSub Q)
    fA.eval 0 = eval x (allDegA Q) ∧
    fB.eval 0 = -x4Val Q x * eval x (allDegA Q) ∧
    fA.derivative.eval 0 * (-fB.eval 0) - fA.eval 0 * (-fB.derivative.eval 0) =
      -(eval x (allDegA Q)) ^ 2 * (c1 * normA Q x 5 + c2 * normA Q x 4 + c3 * normA Q x 3) := by
  intro fA fB
  let g := wLowNonTop (x 0) (x 1) (x 2) (x 3)
  let σ : NonTop4 → Polynomial K := fun u ↦
    if u = w2Sub 0 1 (by decide) then Polynomial.C (x 2) + Polynomial.C c1 * Polynomial.X
    else if u = w2Sub 0 2 (by decide) then Polynomial.C (x 2) + Polynomial.C c2 * Polynomial.X
    else if u = w2Sub 0 3 (by decide) then Polynomial.C (x 2) + Polynomial.C c3 * Polynomial.X
    else Polynomial.C (g u)
  have hσ0 (u : NonTop4) : (σ u).eval 0 = g u := by
    dsimp only [σ, g, wLowNonTop, wLowCollapse]
    split_ifs with h1 h2 h3
    · subst h1; simp [show Cube.weight (w2Sub 0 1 (by decide)).1 = 2 by decide]
    · subst h2; simp [show Cube.weight (w2Sub 0 2 (by decide)).1 = 2 by decide]
    · subst h3; simp [show Cube.weight (w2Sub 0 3 (by decide)).1 = 2 by decide]
    · simp
  have hev0 (P : MvPolynomial NonTop4 K) : (aeval σ P).eval 0 = eval g P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p u ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih, hσ0]
  have hderiv0 (P : MvPolynomial NonTop4 K) :
      (aeval σ P).derivative.eval 0 =
        c1 * eval g (pderiv (w2Sub 0 1 (by decide)) P) +
        c2 * eval g (pderiv (w2Sub 0 2 (by decide)) P) +
        c3 * eval g (pderiv (w2Sub 0 3 (by decide)) P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      simp only [map_add, Polynomial.derivative_add, Polynomial.eval_add, hp, hq]
      ring
    | mul_X p u ih =>
      rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, ih, hev0, hσ0]
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, map_mul, eval_X]
      have hdσ : (σ u).derivative.eval 0 =
          c1 * eval g ((Pi.single u (1 : MvPolynomial NonTop4 K) : NonTop4 → MvPolynomial NonTop4 K) (w2Sub 0 1 (by decide))) +
          c2 * eval g ((Pi.single u (1 : MvPolynomial NonTop4 K) : NonTop4 → MvPolynomial NonTop4 K) (w2Sub 0 2 (by decide))) +
          c3 * eval g ((Pi.single u (1 : MvPolynomial NonTop4 K) : NonTop4 → MvPolynomial NonTop4 K) (w2Sub 0 3 (by decide))) := by
        dsimp only [σ]
        by_cases h1 : u = w2Sub 0 1 (by decide)
        · subst h1
          simp [show w2Sub 0 1 (by decide) ≠ w2Sub 0 2 (by decide) by decide,
            show w2Sub 0 1 (by decide) ≠ w2Sub 0 3 (by decide) by decide,
            Pi.single_eq_same, Pi.single_eq_of_ne]
        · by_cases h2 : u = w2Sub 0 2 (by decide)
          · subst h2
            simp [h1, show w2Sub 0 2 (by decide) ≠ w2Sub 0 1 (by decide) by decide,
              show w2Sub 0 2 (by decide) ≠ w2Sub 0 3 (by decide) by decide,
              Pi.single_eq_same, Pi.single_eq_of_ne]
          · by_cases h3 : u = w2Sub 0 3 (by decide)
            · subst h3
              simp [h1, h2, show w2Sub 0 3 (by decide) ≠ w2Sub 0 1 (by decide) by decide,
                show w2Sub 0 3 (by decide) ≠ w2Sub 0 2 (by decide) by decide,
                Pi.single_eq_same, Pi.single_eq_of_ne]
            · simp [h1, h2, h3, Pi.single_eq_of_ne (Ne.symm h1),
                Pi.single_eq_of_ne (Ne.symm h2), Pi.single_eq_of_ne (Ne.symm h3)]
      have hpeq (v : NonTop4) : eval g ((Pi.single v (1 : MvPolynomial NonTop4 K) : NonTop4 → MvPolynomial NonTop4 K) u) =
          eval g ((Pi.single u (1 : MvPolynomial NonTop4 K) : NonTop4 → MvPolynomial NonTop4 K) v) := by
        by_cases h : v = u
        · subst h; rfl
        · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne h]
      rw [hpeq (w2Sub 0 1 (by decide)), hpeq (w2Sub 0 2 (by decide)), hpeq (w2Sub 0 3 (by decide))]
      linear_combination eval g p * hdσ
  have hprof : splitProfX Q x = extTop4 g (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 g wLowNonTop wLowCollapse
    fin_cases w <;> rfl
  have hA_g : eval g (topASub Q) = eval x (allDegA Q) := by
    rw [eval_topASub_eq_eval_pderiv]
    have hnt : top4V ∉ (pderiv top4V Q).vars := by
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
      exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have h1 : eval (extTop4 g 0) (pderiv top4V Q) = eval (splitProfX Q x) (pderiv top4V Q) := by
      rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun w hw ↦ ?_
      have hne : w ≠ top4V := fun h0 ↦ hnt (h0 ▸ hw)
      unfold extTop4; simp [hne]
    rw [h1, eval_splitProfX_pderiv_top_r1 hMA]
  have hB_g : eval g (topBSub Q) = -x4Val Q x * eval x (allDegA Q) := by
    have hroot := eval_splitProfX_eq_zero hMA hΔ hαx
    rw [hprof, eval_extTop4_eq_r1 hMA, hA_g] at hroot
    linear_combination hroot
  have hpd_v (v : NonTop4) (r : Fin 6) (hv : v.1 = w2V r) :
      eval g (pderiv v (topBSub Q)) + x4Val Q x * eval g (pderiv v (topASub Q)) =
        -eval x (allDegA Q) * normA Q x r := by
    have h1 := eval_pderiv_extTop4_r1 hMA v g (x4Val Q x)
    rw [← hprof] at h1
    have hna : eval (splitProfX Q x) (pderiv v.1 Q) = -eval x (allDegA Q) * normA Q x r := by
      unfold normA; rw [hv]; field_simp [hAx]
    exact h1.symm.trans hna
  refine ⟨(hev0 (topASub Q)).trans hA_g, (hev0 (topBSub Q)).trans hB_g, ?_⟩
  rw [hev0, hev0, hderiv0, hderiv0, hA_g, hB_g]
  have h1 := hpd_v (w2Sub 0 1 (by decide)) 5 (by decide)
  have h2 := hpd_v (w2Sub 0 2 (by decide)) 4 (by decide)
  have h3 := hpd_v (w2Sub 0 3 (by decide)) 3 (by decide)
  linear_combination eval x (allDegA Q) * (c1 * h1 + c2 * h2 + c3 * h3)

/-- Fast finite-table evaluation of `a ∘ yParamMap ∘ lowerInitSub m` when `a 8..13 = v`:
reduces all 15 vertices to a single `decide` check instead of repeated `fin_cases` + `simp`. -/
private theorem yParamMap_lowerInitSub_table :
    ∀ (m : Fin 5) (u : NonTop4),
      yParamMap (lowerInitSub m u) =
        if u = w2Sub 0 1 (by decide) then (![(2 : Fin 14), 5, 4, 4, 4] m)
        else if u = w2Sub 0 2 (by decide) then (![(2 : Fin 14), 6, 6, 5, 5] m)
        else if u = w2Sub 0 3 (by decide) then (![(2 : Fin 14), 7, 7, 7, 6] m)
        else if Cube.weight u.1 = 0 then 0
        else if Cube.weight u.1 = 1 then 1
        else if Cube.weight u.1 = 2 then 2
        else if u = w3Sub 0 then 3
        else yParamMap (lowerInitSub m u) := by
  decide

private theorem yParamMap_lowerInitSub_w3_ge8 :
    ∀ (m : Fin 5) (u : NonTop4),
      Cube.weight u.1 = 3 → u ≠ w3Sub 0 →
        yParamMap (lowerInitSub m u) = 3 ∨ 8 ≤ (yParamMap (lowerInitSub m u)).val := by
  decide

private theorem hall1_r1 (v : NonTop4) :
    (v = w2Sub 0 1 (by decide) → dmap1 (s1Collapse4 v) = w2Sub 0 1 (by decide)) ∧
    (v = w2Sub 0 2 (by decide) → dmap1 (s1Collapse4 v) = w2Sub 0 2 (by decide)) ∧
    (v = w2Sub 0 3 (by decide) → dmap1 (s1Collapse4 v) = w2Sub 0 2 (by decide)) ∧
    (v ≠ w2Sub 0 1 (by decide) → v ≠ w2Sub 0 2 (by decide) → v ≠ w2Sub 0 3 (by decide) →
      dmap1 (s1Collapse4 v) ≠ w2Sub 0 2 (by decide) ∧
      wLowCollapse (dmap1 (s1Collapse4 v)) = wLowCollapse v) := by
  refine ⟨fun h ↦ by subst h; decide, fun h ↦ by subst h; decide, fun h ↦ by subst h; decide,
    fun h1 h2 h3 ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hcases : ∀ u : NonTop4, dmap1 (s1Collapse4 u) = w2Sub 0 2 (by decide) →
        u = w2Sub 0 2 (by decide) ∨ u = w2Sub 0 3 (by decide) := by decide
    rcases hcases v heq with rfl | rfl
    · exact h2 rfl
    · exact h3 rfl
  · exact (show ∀ u : NonTop4, wLowCollapse (dmap1 (s1Collapse4 u)) = wLowCollapse u by decide) v

private theorem hall2_r1 (v : NonTop4) :
    (v = w2Sub 0 1 (by decide) → dmap2 (s1Collapse4 v) = w2Sub 0 1 (by decide)) ∧
    (v = w2Sub 0 2 (by decide) → dmap2 (s1Collapse4 v) = w2Sub 0 1 (by decide)) ∧
    (v = w2Sub 0 3 (by decide) → dmap2 (s1Collapse4 v) = w2Sub 0 3 (by decide)) ∧
    (v ≠ w2Sub 0 1 (by decide) → v ≠ w2Sub 0 2 (by decide) → v ≠ w2Sub 0 3 (by decide) →
      dmap2 (s1Collapse4 v) ≠ w2Sub 0 1 (by decide) ∧
      wLowCollapse (dmap2 (s1Collapse4 v)) = wLowCollapse v) := by
  refine ⟨fun h ↦ by subst h; decide, fun h ↦ by subst h; decide, fun h ↦ by subst h; decide,
    fun h1 h2 h3 ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hcases : ∀ u : NonTop4, dmap2 (s1Collapse4 u) = w2Sub 0 1 (by decide) →
        u = w2Sub 0 1 (by decide) ∨ u = w2Sub 0 2 (by decide) := by decide
    rcases hcases v heq with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  · exact (show ∀ u : NonTop4, wLowCollapse (dmap2 (s1Collapse4 u)) = wLowCollapse u by decide) v

private theorem comp_yParam_lowerInit_eq_lin {b0 r s v e1 e2 e3 e4 c1 c2 c3 δ : K}
    (m : Fin 5)
    (he1 : (![s, e2, e1, e1, e1] : Fin 5 → K) m = s + c1 * δ)
    (he2 : (![s, e3, e3, e2, e2] : Fin 5 → K) m = s + c2 * δ)
    (he3 : (![s, e4, e4, e4, e3] : Fin 5 → K) m = s + c3 * δ) :
    ((![b0, r, s, v, e1, e2, e3, e4, v, v, v, v, v, v] : Fin 14 → K) ∘ yParamMap) ∘
        lowerInitSub m =
      fun u : NonTop4 ↦
        (if u = w2Sub 0 1 (by decide) then Polynomial.C s + Polynomial.C c1 * Polynomial.X
         else if u = w2Sub 0 2 (by decide) then Polynomial.C s + Polynomial.C c2 * Polynomial.X
         else if u = w2Sub 0 3 (by decide) then Polynomial.C s + Polynomial.C c3 * Polynomial.X
         else Polynomial.C (wLowNonTop b0 r s v u)).eval δ := by
  funext u
  dsimp only [Function.comp_apply]
  let a : Fin 14 → K := ![b0, r, s, v, e1, e2, e3, e4, v, v, v, v, v, v]
  change a (yParamMap (lowerInitSub m u)) = _
  have htab := yParamMap_lowerInitSub_table m u
  by_cases h1 : u = w2Sub 0 1 (by decide)
  · rw [if_pos h1] at htab ⊢
    rw [htab]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← he1]; fin_cases m <;> rfl
  · rw [if_neg h1] at htab ⊢
    by_cases h2 : u = w2Sub 0 2 (by decide)
    · rw [if_pos h2] at htab ⊢
      rw [htab]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← he2]; fin_cases m <;> rfl
    · rw [if_neg h2] at htab ⊢
      by_cases h3 : u = w2Sub 0 3 (by decide)
      · rw [if_pos h3] at htab ⊢
        rw [htab]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [← he3]; fin_cases m <;> rfl
      · rw [if_neg h3] at htab ⊢
        rw [Polynomial.eval_C]
        have hlt : Cube.weight u.1 < 4 := (show ∀ z : NonTop4, Cube.weight z.1 < 4 by decide) u
        by_cases hw0 : Cube.weight u.1 = 0
        · rw [if_pos hw0] at htab; rw [htab]; unfold wLowNonTop wLowCollapse; simp [hw0, a]
        · rw [if_neg hw0] at htab
          by_cases hw1 : Cube.weight u.1 = 1
          · rw [if_pos hw1] at htab; rw [htab]; unfold wLowNonTop wLowCollapse; simp [hw1, a]
          · rw [if_neg hw1] at htab
            by_cases hw2 : Cube.weight u.1 = 2
            · rw [if_pos hw2] at htab; rw [htab]; unfold wLowNonTop wLowCollapse; simp [hw2, a]
            · rw [if_neg hw2] at htab
              have hw3 : Cube.weight u.1 = 3 := by omega
              have hval : wLowNonTop b0 r s v u = v := by unfold wLowNonTop wLowCollapse; simp [hw3]
              rw [hval]
              by_cases hu0 : u = w3Sub 0
              · rw [if_pos hu0] at htab; rw [htab]; rfl
              · have hge := yParamMap_lowerInitSub_w3_ge8 m u hw3 hu0
                generalize yParamMap (lowerInitSub m u) = idx at hge ⊢
                rcases hge with rfl | h8
                · rfl
                · fin_cases idx <;> simp_all [a]

private theorem eval_poly_sub_r1 (σ : NonTop4 → Polynomial K) (δ : K) (P : MvPolynomial NonTop4 K) :
    eval (fun u ↦ (σ u).eval δ) P = (aeval σ P).eval δ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]

set_option maxHeartbeats 3200000 in
/-- Exact rank-5 normal form of `hS` on the slice `u = s` (valid for ALL `b, s, t, x, y, z : K`
with `q.eval s ≠ 0`). -/
theorem hS_normal_form_u_eq_s [CharZero K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (hα_Q : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    {hS α β : MvPolynomial NonTop4 K}
    (hAeq : rename s1Collapse4 (topASub Q) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub Q) = hS * β)
    (hcop_ab : ∀ r, r ∣ α → r ∣ β → IsUnit r)
    (hα_sub : ∀ u ∈ α.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hβ_sub : ∀ u ∈ β.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hhS_not0 : w3Sub 0 ∉ hS.vars)
    (hhS_deg : ∀ j : Fin 4, hS.degreeOf (w3Sub j) ≤ 1)
    (hwLow_hS : rename wLowCollapse hS ≠ 0) (hwLow_α : rename wLowCollapse α ≠ 0)
    (b s t x y z : K) (hqs : q.eval s ≠ 0) :
    let Z := p.eval s / q.eval s
    let h1 := eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 1)
    let h5 := eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 5)
    let h7 := eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 7)
    eval (evalS1H b s s t x y z) hS =
      (x - Z) * (z - Z) * (h5 + h7 * y) + (h1 + Z * h5) * (x - y + z - Z) := by
  have hMA := hcore.cand.multiAffine
  have hhS_ne : hS ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, zero_mul])
  have hα_ne : α ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, mul_zero])
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hB0 : rename s1Collapse4 (topBSub Q) = 0 := by rw [hBeq, hβ0, mul_zero]
    apply hWy0
    rw [wronskianSub, map_sub, map_mul, map_mul]
    have hpd_comm : rename s1Collapse4 (pderiv (w3Sub 0) (topBSub Q)) =
        pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q)) := by
      rw [pderiv_rename_sum_r1]
      have hf : Finset.univ.filter (fun u : NonTop4 ↦ s1Collapse4 u = w3Sub 0) = {w3Sub 0} := by
        decide
      rw [hf, Finset.sum_singleton]
    rw [hpd_comm, hB0, map_zero, mul_zero, mul_zero, sub_self]
  have hhS_s1 : ∀ u ∈ hS.vars, s1Collapse4 u = u := fun u hu ↦ by
    have h1 : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
      by_contra hnot; exact notMem_vars_of_dvd hcore.s1A_ne ⟨α, hAeq⟩ hnot hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) h1)
    exact (show ∀ v : NonTop4, s1Collapse4 (s1Collapse4 v) = s1Collapse4 v by decide) w
  obtain ⟨hhS_a1, hhS_a2, hhS_a3⟩ := hS_notMem_a123 hcore hα_Q hΔ hR1 hhS_ne hα_ne hβ_ne hAeq hBeq
  -- Move 1 & Move 2 constancy Wronskians!
  obtain ⟨hm1, hm2⟩ :=
    move_constancy_wronskian hcore hWy0 hAeq hBeq hα_sub hβ_sub hhS_not0 hwLow_hS hwLow_α
  -- Cleared `U_2` and `U_3` collapse identities!
  have hU2_0 := r1_bL0_hS_zero hcore hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub hhS_deg 2 (by decide)
  have hU3_0 := r1_bL0_hS_zero hcore hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub hhS_deg 3 (by decide)
  -- Lift the cleared polynomial identity into `MvPolynomial (Fin 7) K` (`0=b0, 1=b, 2=s, 3=t, 4=x, 5=y, 6=z`)!
  let subS1 : NonTop4 → MvPolynomial (Fin 7) K := fun v ↦
    if v = bSub then X 1
    else if v = w1Sub 0 then X 2
    else if Cube.weight v.1 = 1 then X 2
    else if Cube.weight v.1 = 2 then X 3
    else if v = w3Sub 1 then X 4
    else if v = w3Sub 2 then X 5
    else if v = w3Sub 3 then X 6
    else 0
  let subS1_0 : NonTop4 → MvPolynomial (Fin 7) K := fun v ↦
    if v = bSub then X 1
    else if v = w1Sub 0 then X 2
    else if Cube.weight v.1 = 1 then X 2
    else if Cube.weight v.1 = 2 then X 3
    else 0
  let Qv := liftVarR1 (2 : Fin 7) q
  let Pv := liftVarR1 (2 : Fin 7) p
  let H1 := aeval subS1_0 (hSCoeffPoly hS 1)
  let H5 := aeval subS1_0 (hSCoeffPoly hS 5)
  let H7 := aeval subS1_0 (hSCoeffPoly hS 7)
  let Diff : MvPolynomial (Fin 7) K :=
    Qv ^ 2 * aeval subS1 hS -
      ((Qv * X 4 - Pv) * (Qv * X 6 - Pv) * (H5 + H7 * X 5) +
        (Qv * H1 + Pv * H5) * (Qv * (X 4 - X 5 + X 6) - Pv))
  -- Nonzero open locus in `Fin 7` (depends only on `0, 1, 2, 3`)!
  let emb4 : Fin 4 → Fin 7 := ![0, 1, 2, 3]
  have hemb4_inj : Injective emb4 := by decide
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα_Q (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm))
  have hA4 : allDegA Q ≠ 0 := allDegA_ne_zero_r1p1 hα_Q
  have hq4 : liftVarR1 (2 : Fin 4) q ≠ 0 := liftVarR1_ne_zero (2 : Fin 4) hcore.hq_ne
  let Open4 : MvPolynomial (Fin 4) K :=
    rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) * allDegA Q * clearedGradX Q (w2V 5) *
      liftVarR1 (2 : Fin 4) q
  have hOpen4_ne : Open4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hα4 hA4) hR1.2.1) hq4
  have hOpen7_ne : rename emb4 Open4 ≠ 0 := fun h0 ↦
    hOpen4_ne (rename_injective emb4 hemb4_inj (h0.trans (map_zero _).symm))
  -- Prove `Diff = 0` by checking at every `v : Fin 7 → K` in the open locus `rename emb4 Open4 ≠ 0`!
  have hDiff0 : Diff = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hOpen7_ne fun w hw ↦ ?_
    let xv : Fin 4 → K := w ∘ emb4
    have hxv_eq : xv = ![w 0, w 1, w 2, w 3] := by funext i; fin_cases i <;> rfl
    rw [eval_rename] at hw
    change eval xv Open4 ≠ 0 at hw
    simp only [Open4, map_mul, eval_rename, eval_liftVarR1, mul_ne_zero_iff] at hw
    have hmid : xv ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple xv := funext fun i ↦ by fin_cases i <;> rfl
    rw [hmid] at hw
    obtain ⟨⟨⟨hαx, hAx⟩, hPx⟩, hqx⟩ := hw
    have hqx' : q.eval (w 2) ≠ 0 := hqx
    have hP5_ne : normA Q xv 5 ≠ 0 := by
      intro h0; apply hPx; rw [eval_clearedGradX Q (w2V 5) xv hαx]
      have hp0 : eval (splitProfX Q xv) (pderiv (w2V 5) Q) = 0 := by
        unfold normA at h0; field_simp [hAx] at h0; rw [mul_zero] at h0; exact neg_eq_zero.mp h0
      rw [hp0, mul_zero]
    have hx4 : x4Val Q xv = p.eval (w 2) / q.eval (w 2) := by
      have hrel := eval_wLow_phi_zero_r1 hcore xv
      have hxv2 : xv 2 = w 2 := rfl
      rw [hxv2] at hrel
      have hA_low : eval xv (rename wLowCollapse (topASub Q)) = eval xv (allDegA Q) := by
        rw [hxv_eq, eval_rename_wLowCollapse, eval_topASub_eq_eval_pderiv]
        have hprof : splitProfX Q ![w 0, w 1, w 2, w 3] =
            extTop4 (wLowNonTop (w 0) (w 1) (w 2) (w 3)) (x4Val Q ![w 0, w 1, w 2, w 3]) := by
          funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
          fin_cases u <;> rfl
        have hnt : top4V ∉ (pderiv top4V Q).vars := by
          rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
          exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
        have h1 : eval (extTop4 (wLowNonTop (w 0) (w 1) (w 2) (w 3)) 0) (pderiv top4V Q) =
            eval (splitProfX Q ![w 0, w 1, w 2, w 3]) (pderiv top4V Q) := by
          rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
          have hne : u ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hu)
          unfold extTop4; simp [hne]
        rw [h1, eval_splitProfX_pderiv_top_r1 hMA, ← hxv_eq]
      have hB_low : eval xv (rename wLowCollapse (topBSub Q)) = -x4Val Q xv * eval xv (allDegA Q) := by
        have hroot := eval_splitProfX_eq_zero hMA hΔ hαx
        have hprof : splitProfX Q xv =
            extTop4 (wLowNonTop (w 0) (w 1) (w 2) (w 3)) (x4Val Q xv) := by
          funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
          fin_cases u <;> rfl
        rw [hprof, eval_extTop4_eq_r1 hMA] at hroot
        have hA' : eval (wLowNonTop (w 0) (w 1) (w 2) (w 3)) (topASub Q) = eval xv (allDegA Q) := by
          rw [← hA_low, hxv_eq, eval_rename_wLowCollapse]
        conv_lhs => rw [hxv_eq, eval_rename_wLowCollapse]
        rw [hA'] at hroot; linear_combination hroot
      rw [hA_low, hB_low] at hrel
      field_simp [hqx']; apply mul_right_cancel₀ hAx; linear_combination -hrel
    -- Helper polynomials in `δ` for the middle face `L_M(δ) = (w 2 + δ, w 2, w 2 + δ)`.
    let σM : NonTop4 → Polynomial K := fun u ↦
      if u = w2Sub 0 1 (by decide) then Polynomial.C (w 2) + Polynomial.C 1 * Polynomial.X
      else if u = w2Sub 0 2 (by decide) then Polynomial.C (w 2) + Polynomial.C 0 * Polynomial.X
      else if u = w2Sub 0 3 (by decide) then Polynomial.C (w 2) + Polynomial.C 1 * Polynomial.X
      else Polynomial.C (wLowNonTop (w 0) (w 1) (w 2) (w 3) u)
    let fAM : Polynomial K := aeval σM (topASub Q)
    let fBM : Polynomial K := aeval σM (topBSub Q)
    have hM_prop := lower_lin_wronskian_at_zero hMA hΔ xv hαx hAx 1 0 1
    change fAM.eval 0 = eval xv (allDegA Q) ∧ fBM.eval 0 = -x4Val Q xv * eval xv (allDegA Q) ∧
      fAM.derivative.eval 0 * (-fBM.eval 0) - fAM.eval 0 * (-fBM.derivative.eval 0) =
        -(eval xv (allDegA Q)) ^ 2 * (1 * normA Q xv 5 + 0 * normA Q xv 4 + 1 * normA Q xv 3) at hM_prop
    have hfAM0 : fAM.eval 0 ≠ 0 := hM_prop.1 ▸ hAx
    have hWM_ne : fAM.derivative.eval 0 * (-fBM).eval 0 ≠ fAM.eval 0 * (-fBM).derivative.eval 0 := by
      have hpt3 := hR1.2.2 xv hαx hAx 3
      have hr1_3 : r1Sign (K := K) 3 = 1 := by simp [r1Sign]
      rw [hr1_3, one_mul] at hpt3
      rw [Polynomial.eval_neg, Polynomial.derivative_neg, Polynomial.eval_neg]
      intro heq
      have h0 : fAM.derivative.eval 0 * (-fBM.eval 0) - fAM.eval 0 * (-fBM.derivative.eval 0) = 0 :=
        sub_eq_zero.mpr heq
      rw [hM_prop.2.2, hpt3] at h0
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have hsq : -(eval xv (allDegA Q)) ^ 2 * (2 * normA Q xv 5) = 0 := by
        linear_combination h0
      exact hP5_ne ((mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left
        (neg_ne_zero.mpr (pow_ne_zero 2 hAx)))).resolve_left h2)
    -- Step A: `∀ t', lagForm h_coeff Z t' t' = 0` via `U_2` with `e2 = w 2, e1 = e3 = e4 = w 2 + δ`!
    let h_c : Fin 8 → K := fun i ↦ eval (evalS1H (w 1) (w 2) (w 2) (w 3) 0 0 0) (hSCoeffPoly hS i)
    let Z : K := p.eval (w 2) / q.eval (w 2)
    -- `L_1` in `U_2`: `(w 2, w 2 + δ, w 2 + δ)`, Move 1 constancy forces `Z_1 = Z`!
    let σ1 : NonTop4 → Polynomial K := fun u ↦
      if u = w2Sub 0 1 (by decide) then Polynomial.C (w 2) + Polynomial.C 0 * Polynomial.X
      else if u = w2Sub 0 2 (by decide) then Polynomial.C (w 2) + Polynomial.C 1 * Polynomial.X
      else if u = w2Sub 0 3 (by decide) then Polynomial.C (w 2) + Polynomial.C 1 * Polynomial.X
      else Polynomial.C (wLowNonTop (w 0) (w 1) (w 2) (w 3) u)
    let fA1 : Polynomial K := aeval σ1 (topASub Q)
    let fB1 : Polynomial K := aeval σ1 (topBSub Q)
    have h1_prop := lower_lin_wronskian_at_zero hMA hΔ xv hαx hAx 0 1 1
    change fA1.eval 0 = eval xv (allDegA Q) ∧ fB1.eval 0 = -x4Val Q xv * eval xv (allDegA Q) ∧ _ at h1_prop
    have hfA1_ne : fA1 ≠ 0 := fun h0 ↦ hAx (by rw [← h1_prop.1, h0, Polynomial.eval_zero])
    have hL1_const : ∀ δ : K, fA1.eval δ ≠ 0 → -fB1.eval δ / fA1.eval δ = Z := by
      -- Wronskian of `fA1, fB1` is identically 0 by Move 1 (`hm1`)!
      let g1 (δ : K) : NonTop4 → K := update (wLowNonTop (w 0) (w 1) (w 2) (w 3))
        (w2Sub 0 2 (by decide)) (w 2 + δ)
      have hσ1_eq (δ : K) (P : MvPolynomial NonTop4 K) :
          (aeval σ1 P).eval δ = eval (g1 δ ∘ dmap1 ∘ s1Collapse4) P := by
        have hcomp : (fun u ↦ (σ1 u).eval δ) = g1 δ ∘ dmap1 ∘ s1Collapse4 := by
          funext u; dsimp only [σ1, g1, Function.comp_apply]
          obtain ⟨hc1, hc2, hc3, hco⟩ := hall1_r1 u
          by_cases h1 : u = w2Sub 0 1 (by decide)
          · rw [if_pos h1, hc1 h1, update_of_ne (by decide)]
            simp [wLowNonTop, wLowCollapse, show Cube.weight (w2Sub 0 1 (by decide)).1 = 2 by decide]
          · by_cases h2 : u = w2Sub 0 2 (by decide)
            · rw [if_neg h1, if_pos h2, hc2 h2, update_self]; simp
            · by_cases h3 : u = w2Sub 0 3 (by decide)
              · rw [if_neg h1, if_neg h2, if_pos h3, hc3 h3, update_self]; simp
              · rw [if_neg h1, if_neg h2, if_neg h3, update_of_ne (hco h1 h2 h3).1]
                simp [wLowNonTop, (hco h1 h2 h3).2]
        rw [← hcomp]
        induction P using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.algebraMap_eq]
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p u ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
      have hfA1_s : fA1 = (slice1D (w2Sub 0 2 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
          (rename dmap1 (rename s1Collapse4 (topASub Q)))).comp (Polynomial.C (w 2) + Polynomial.X) := by
        apply Polynomial.funext; intro δ
        rw [hσ1_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          eval_slice1D, eval_rename, eval_rename]; rfl
      have hfB1_s : fB1 = (slice1D (w2Sub 0 2 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
          (rename dmap1 (rename s1Collapse4 (topBSub Q)))).comp (Polynomial.C (w 2) + Polynomial.X) := by
        apply Polynomial.funext; intro δ
        rw [hσ1_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          eval_slice1D, eval_rename, eval_rename]; rfl
      have hw1_s : slice1D (w2Sub 0 2 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
            (rename dmap1 (rename s1Collapse4 (topASub Q))) |> fun F ↦
          slice1D (w2Sub 0 2 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
            (rename dmap1 (rename s1Collapse4 (topBSub Q))) |> fun G ↦
          F.derivative * G = F * G.derivative := by
        dsimp only
        rw [derivative_slice1D, derivative_slice1D]
        have hlift : pderiv (w2Sub 0 2 (by decide)) (rename dmap1 (rename s1Collapse4 (topASub Q))) *
              rename dmap1 (rename s1Collapse4 (topBSub Q)) -
            rename dmap1 (rename s1Collapse4 (topASub Q)) *
              pderiv (w2Sub 0 2 (by decide)) (rename dmap1 (rename s1Collapse4 (topBSub Q))) = 0 := by
          rw [hAeq, hBeq, map_mul (rename dmap1), map_mul (rename dmap1),
            Derivation.leibniz, Derivation.leibniz,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          linear_combination (rename dmap1 hS * rename dmap1 hS) * hm1 (w2Sub 0 2 (by decide)) (by decide)
        have hm := congrArg (slice1D (w2Sub 0 2 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))) hlift
        unfold slice1D at hm ⊢
        rw [map_zero, map_sub, map_mul, map_mul] at hm
        exact sub_eq_zero.mp hm
      have hw1 : fA1.derivative * fB1 = fA1 * fB1.derivative := by
        rw [hfA1_s, hfB1_s, Polynomial.derivative_comp, Polynomial.derivative_comp]
        have hdlin : (Polynomial.C (w 2) + Polynomial.X).derivative = 1 := by simp
        rw [hdlin, one_mul, one_mul]
        have h1 := congrArg (fun P ↦ P.comp (Polynomial.C (w 2) + Polynomial.X)) hw1_s
        simpa only [Polynomial.mul_comp] using h1
      have hprop := poly_proportional_of_wronskian_zero hw1 0 (h1_prop.1 ▸ hAx)
      intro δ hδ
      have hev := congrArg (Polynomial.eval δ) hprop
      simp only [Polynomial.eval_mul, Polynomial.eval_C, h1_prop.1, h1_prop.2.1, hx4] at hev
      field_simp [hδ]
      apply mul_left_cancel₀ hAx
      linear_combination -hev
    have h23 : ∀ t' : K, lagForm h_c Z t' t' = 0 := by
      let R23 : Polynomial K :=
        Polynomial.C (h_c 0 + h_c 1 * Z) +
        Polynomial.C (h_c 2 + h_c 3 * Z + h_c 4 + h_c 5 * Z) * Polynomial.X +
        Polynomial.C (h_c 6 + h_c 7 * Z) * Polynomial.X ^ 2
      have hR23_eval (t' : K) : R23.eval t' = lagForm h_c Z t' t' := by
        simp only [R23, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, lagForm]; ring
      have hR23_0 : R23 = 0 := by
        refine poly_eq_zero_of_eval_rat_zero (R := R23) (f := fAM) (g := -fBM) 0 hfAM0 hWM_ne
          hfA1_ne fun δ hA1δ hAMδ ↦ ?_
        rw [hR23_eval, Polynomial.eval_neg]
        -- Evaluate `hU2_0` at `a2 δ := ![w 0, w 1, w 2, w 3, w 2 + δ, w 2, w 2 + δ, w 2 + δ, w 3, w 3, w 3, w 3, w 3, w 3]`!
        let a2 : Fin 14 → K :=
          ![w 0, w 1, w 2, w 3, w 2 + δ, w 2, w 2 + δ, w 2 + δ, w 3, w 3, w 3, w 3, w 3, w 3]
        have hL1 : (a2 ∘ yParamMap) ∘ lowerInitSub 1 = fun u ↦ (σ1 u).eval δ :=
          comp_yParam_lowerInit_eq_lin 1 (by simp) (by simp) (by simp)
        have hL3 : (a2 ∘ yParamMap) ∘ lowerInitSub 3 = fun u ↦ (σM u).eval δ :=
          comp_yParam_lowerInit_eq_lin 3 (by simp) (by simp) (by simp)
        have hL4 : (a2 ∘ yParamMap) ∘ lowerInitSub 4 = fun u ↦ (σM u).eval δ :=
          comp_yParam_lowerInit_eq_lin 4 (by simp) (by simp) (by simp)
        have hLA_eq (m : Fin 5) (hm : m ≠ 2) :
            eval (a2 ∘ yParamMap) (lowerA4 (polyFn Q) m) =
              if m = 0 then eval xv (allDegA Q)
              else if m = 1 then fA1.eval δ
              else fAM.eval δ := by
          rw [eval_lowerA4_eq_eval_topASub hMA]
          fin_cases m
          · change eval ((a2 ∘ yParamMap) ∘ lowerInitSub 0) (topASub Q) = eval xv (allDegA Q)
            have hL0 : (a2 ∘ yParamMap) ∘ lowerInitSub 0 = wLowNonTop (w 0) (w 1) (w 2) (w 3) := by
              funext u; dsimp only [Function.comp_apply, a2]
              have hidx : ∀ v : NonTop4, yParamMap (lowerInitSub 0 v) =
                  (![(0 : Fin 14), 1, 2, 3] : Fin 4 → Fin 14) (wLowCollapse v) := by decide
              rw [hidx u]; unfold wLowNonTop; generalize wLowCollapse u = c; fin_cases c <;> rfl
            rw [hL0, eval_topASub_eq_eval_pderiv]
            have hprof : splitProfX Q ![w 0, w 1, w 2, w 3] =
                extTop4 (wLowNonTop (w 0) (w 1) (w 2) (w 3)) (x4Val Q ![w 0, w 1, w 2, w 3]) := by
              funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
              fin_cases u <;> rfl
            have hnt : top4V ∉ (pderiv top4V Q).vars := by
              rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
              exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
            rw [show eval (extTop4 (wLowNonTop (w 0) (w 1) (w 2) (w 3)) 0) (pderiv top4V Q) =
                eval (splitProfX Q ![w 0, w 1, w 2, w 3]) (pderiv top4V Q) from by
              rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
              have hne : u ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hu)
              unfold extTop4; simp [hne]]
            rw [eval_splitProfX_pderiv_top_r1 hMA, ← hxv_eq]
          · change eval ((a2 ∘ yParamMap) ∘ lowerInitSub 1) (topASub Q) = fA1.eval δ
            rw [hL1, eval_poly_sub_r1]
          · exact False.elim (hm rfl)
          · change eval ((a2 ∘ yParamMap) ∘ lowerInitSub 3) (topASub Q) = fAM.eval δ
            rw [hL3, eval_poly_sub_r1]
          · change eval ((a2 ∘ yParamMap) ∘ lowerInitSub 4) (topASub Q) = fAM.eval δ
            rw [hL4, eval_poly_sub_r1]
        have haA2 : ∀ m : Fin 5, m ≠ 2 → eval (a2 ∘ yParamMap) (lowerA4 (polyFn Q) m) ≠ 0 := fun m hm ↦ by
          rw [hLA_eq m hm]; split_ifs <;> assumption
        have hev2 := congrArg (eval a2) hU2_0
        rw [map_zero, eval_rename, eval_clearedUpperEval_of_w3_le_one 2 hhS_deg (a2 ∘ yParamMap) haA2] at hev2
        have hhS2 := (mul_eq_zero.mp hev2).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
          haA2 m (Finset.mem_erase.mp hm).1)
        rw [eval_hS_eq_evalS1H hhS_s1 hhS_not0 hhS_a1 hhS_a2 hhS_a3] at hhS2
        -- Compute the 7 slots of `upperProf Q (a2 ∘ yParamMap) 2`!
        have hb : upperProf Q (a2 ∘ yParamMap) 2 bSub = w 1 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have hu0 : upperProf Q (a2 ∘ yParamMap) 2 (w1Sub 0) = w 2 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have hu1 : upperProf Q (a2 ∘ yParamMap) 2 (w1Sub 1) = w 2 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have ht : upperProf Q (a2 ∘ yParamMap) 2 (w2Sub 1 2 (by decide)) = w 3 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have hl1 : upperProf Q (a2 ∘ yParamMap) 2 (w3Sub 1) = Z := by
          rw [show w3Sub 1 = upSlot 2 1 by decide, upperProf_upSlot _ _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]
          rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL1,
            eval_poly_sub_r1, eval_poly_sub_r1]
          exact hL1_const δ hA1δ
        have hl2 : upperProf Q (a2 ∘ yParamMap) 2 (w3Sub 2) = -fBM.eval δ / fAM.eval δ := by
          rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot _ _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]
          rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL3,
            eval_poly_sub_r1, eval_poly_sub_r1]
        have hl3 : upperProf Q (a2 ∘ yParamMap) 2 (w3Sub 3) = -fBM.eval δ / fAM.eval δ := by
          rw [show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot _ _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]
          rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL4,
            eval_poly_sub_r1, eval_poly_sub_r1]
        rw [hb, hu0, hu1, ht, hl1, hl2, hl3, eval_evalS1H_eq_lagForm hhS_deg] at hhS2
        exact hhS2
      intro t'; rw [← hR23_eval, hR23_0, Polynomial.eval_zero]
    -- Step B: `∀ t', lagForm h_c t' t' Z = 0` via `U_3` with `e3 = w 2, e1 = e2 = e4 = w 2 + δ`!
    let σ4 : NonTop4 → Polynomial K := fun u ↦
      if u = w2Sub 0 1 (by decide) then Polynomial.C (w 2) + Polynomial.C 1 * Polynomial.X
      else if u = w2Sub 0 2 (by decide) then Polynomial.C (w 2) + Polynomial.C 1 * Polynomial.X
      else if u = w2Sub 0 3 (by decide) then Polynomial.C (w 2) + Polynomial.C 0 * Polynomial.X
      else Polynomial.C (wLowNonTop (w 0) (w 1) (w 2) (w 3) u)
    let fA4 : Polynomial K := aeval σ4 (topASub Q)
    let fB4 : Polynomial K := aeval σ4 (topBSub Q)
    have h4_prop := lower_lin_wronskian_at_zero hMA hΔ xv hαx hAx 1 1 0
    change fA4.eval 0 = eval xv (allDegA Q) ∧ fB4.eval 0 = -x4Val Q xv * eval xv (allDegA Q) ∧ _ at h4_prop
    have hfA4_ne : fA4 ≠ 0 := fun h0 ↦ hAx (by rw [← h4_prop.1, h0, Polynomial.eval_zero])
    have hL4_const : ∀ δ : K, fA4.eval δ ≠ 0 → -fB4.eval δ / fA4.eval δ = Z := by
      let g4 (δ : K) : NonTop4 → K := update (wLowNonTop (w 0) (w 1) (w 2) (w 3))
        (w2Sub 0 1 (by decide)) (w 2 + δ)
      have hσ4_eq (δ : K) (P : MvPolynomial NonTop4 K) :
          (aeval σ4 P).eval δ = eval (g4 δ ∘ dmap2 ∘ s1Collapse4) P := by
        have hcomp : (fun u ↦ (σ4 u).eval δ) = g4 δ ∘ dmap2 ∘ s1Collapse4 := by
          funext u; dsimp only [σ4, g4, Function.comp_apply]
          obtain ⟨hc1, hc2, hc3, hco⟩ := hall2_r1 u
          by_cases h1 : u = w2Sub 0 1 (by decide)
          · rw [if_pos h1, hc1 h1, update_self]; simp
          · by_cases h2 : u = w2Sub 0 2 (by decide)
            · rw [if_neg h1, if_pos h2, hc2 h2, update_self]; simp
            · by_cases h3 : u = w2Sub 0 3 (by decide)
              · rw [if_neg h1, if_neg h2, if_pos h3, hc3 h3, update_of_ne (by decide)]
                simp [wLowNonTop, wLowCollapse, show Cube.weight (w2Sub 0 3 (by decide)).1 = 2 by decide]
              · rw [if_neg h1, if_neg h2, if_neg h3, update_of_ne (hco h1 h2 h3).1]
                simp [wLowNonTop, (hco h1 h2 h3).2]
        rw [← hcomp]
        induction P using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.algebraMap_eq]
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p u ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
      have hfA4_s : fA4 = (slice1D (w2Sub 0 1 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
          (rename dmap2 (rename s1Collapse4 (topASub Q)))).comp (Polynomial.C (w 2) + Polynomial.X) := by
        apply Polynomial.funext; intro δ
        rw [hσ4_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          eval_slice1D, eval_rename, eval_rename]; rfl
      have hfB4_s : fB4 = (slice1D (w2Sub 0 1 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
          (rename dmap2 (rename s1Collapse4 (topBSub Q)))).comp (Polynomial.C (w 2) + Polynomial.X) := by
        apply Polynomial.funext; intro δ
        rw [hσ4_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          eval_slice1D, eval_rename, eval_rename]; rfl
      have hw4_s : slice1D (w2Sub 0 1 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
            (rename dmap2 (rename s1Collapse4 (topASub Q))) |> fun F ↦
          slice1D (w2Sub 0 1 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))
            (rename dmap2 (rename s1Collapse4 (topBSub Q))) |> fun G ↦
          F.derivative * G = F * G.derivative := by
        dsimp only
        rw [derivative_slice1D, derivative_slice1D]
        have hlift : pderiv (w2Sub 0 1 (by decide)) (rename dmap2 (rename s1Collapse4 (topASub Q))) *
              rename dmap2 (rename s1Collapse4 (topBSub Q)) -
            rename dmap2 (rename s1Collapse4 (topASub Q)) *
              pderiv (w2Sub 0 1 (by decide)) (rename dmap2 (rename s1Collapse4 (topBSub Q))) = 0 := by
          rw [hAeq, hBeq, map_mul (rename dmap2), map_mul (rename dmap2),
            Derivation.leibniz, Derivation.leibniz,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          linear_combination (rename dmap2 hS * rename dmap2 hS) * hm2 (w2Sub 0 1 (by decide)) (by decide)
        have hm := congrArg (slice1D (w2Sub 0 1 (by decide)) (wLowNonTop (w 0) (w 1) (w 2) (w 3))) hlift
        unfold slice1D at hm ⊢
        rw [map_zero, map_sub, map_mul, map_mul] at hm
        exact sub_eq_zero.mp hm
      have hw4 : fA4.derivative * fB4 = fA4 * fB4.derivative := by
        rw [hfA4_s, hfB4_s, Polynomial.derivative_comp, Polynomial.derivative_comp]
        have hdlin : (Polynomial.C (w 2) + Polynomial.X).derivative = 1 := by simp
        rw [hdlin, one_mul, one_mul]
        have h1 := congrArg (fun P ↦ P.comp (Polynomial.C (w 2) + Polynomial.X)) hw4_s
        simpa only [Polynomial.mul_comp] using h1
      have hprop := poly_proportional_of_wronskian_zero hw4 0 (h4_prop.1 ▸ hAx)
      intro δ hδ
      have hev := congrArg (Polynomial.eval δ) hprop
      simp only [Polynomial.eval_mul, Polynomial.eval_C, h4_prop.1, h4_prop.2.1, hx4] at hev
      field_simp [hδ]
      apply mul_left_cancel₀ hAx
      linear_combination -hev
    have h12 : ∀ t' : K, lagForm h_c t' t' Z = 0 := by
      let R12 : Polynomial K :=
        Polynomial.C (h_c 0 + h_c 4 * Z) +
        Polynomial.C (h_c 1 + h_c 2 + h_c 5 * Z + h_c 6 * Z) * Polynomial.X +
        Polynomial.C (h_c 3 + h_c 7 * Z) * Polynomial.X ^ 2
      have hR12_eval (t' : K) : R12.eval t' = lagForm h_c t' t' Z := by
        simp only [R12, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, lagForm]; ring
      have hR12_0 : R12 = 0 := by
        refine poly_eq_zero_of_eval_rat_zero (R := R12) (f := fAM) (g := -fBM) 0 hfAM0 hWM_ne
          hfA4_ne fun δ hA4δ hAMδ ↦ ?_
        rw [hR12_eval, Polynomial.eval_neg]
        let a3 : Fin 14 → K :=
          ![w 0, w 1, w 2, w 3, w 2 + δ, w 2 + δ, w 2, w 2 + δ, w 3, w 3, w 3, w 3, w 3, w 3]
        have hL1 : (a3 ∘ yParamMap) ∘ lowerInitSub 1 = fun u ↦ (σM u).eval δ :=
          comp_yParam_lowerInit_eq_lin 1 (by simp) (by simp) (by simp)
        have hL2 : (a3 ∘ yParamMap) ∘ lowerInitSub 2 = fun u ↦ (σM u).eval δ :=
          comp_yParam_lowerInit_eq_lin 2 (by simp) (by simp) (by simp)
        have hL4 : (a3 ∘ yParamMap) ∘ lowerInitSub 4 = fun u ↦ (σ4 u).eval δ :=
          comp_yParam_lowerInit_eq_lin 4 (by simp) (by simp) (by simp)
        have hLA_eq (m : Fin 5) (hm : m ≠ 3) :
            eval (a3 ∘ yParamMap) (lowerA4 (polyFn Q) m) =
              if m = 0 then eval xv (allDegA Q)
              else if m = 4 then fA4.eval δ
              else fAM.eval δ := by
          rw [eval_lowerA4_eq_eval_topASub hMA]
          fin_cases m
          · change eval ((a3 ∘ yParamMap) ∘ lowerInitSub 0) (topASub Q) = eval xv (allDegA Q)
            have hL0 : (a3 ∘ yParamMap) ∘ lowerInitSub 0 = wLowNonTop (w 0) (w 1) (w 2) (w 3) := by
              funext u; dsimp only [Function.comp_apply, a3]
              have hidx : ∀ v : NonTop4, yParamMap (lowerInitSub 0 v) =
                  (![(0 : Fin 14), 1, 2, 3] : Fin 4 → Fin 14) (wLowCollapse v) := by decide
              rw [hidx u]; unfold wLowNonTop; generalize wLowCollapse u = c; fin_cases c <;> rfl
            rw [hL0, eval_topASub_eq_eval_pderiv]
            have hprof : splitProfX Q ![w 0, w 1, w 2, w 3] =
                extTop4 (wLowNonTop (w 0) (w 1) (w 2) (w 3)) (x4Val Q ![w 0, w 1, w 2, w 3]) := by
              funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
              fin_cases u <;> rfl
            have hnt : top4V ∉ (pderiv top4V Q).vars := by
              rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
              exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
            rw [show eval (extTop4 (wLowNonTop (w 0) (w 1) (w 2) (w 3)) 0) (pderiv top4V Q) =
                eval (splitProfX Q ![w 0, w 1, w 2, w 3]) (pderiv top4V Q) from by
              rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
              have hne : u ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hu)
              unfold extTop4; simp [hne]]
            rw [eval_splitProfX_pderiv_top_r1 hMA, ← hxv_eq]
          · change eval ((a3 ∘ yParamMap) ∘ lowerInitSub 1) (topASub Q) = fAM.eval δ
            rw [hL1, eval_poly_sub_r1]
          · change eval ((a3 ∘ yParamMap) ∘ lowerInitSub 2) (topASub Q) = fAM.eval δ
            rw [hL2, eval_poly_sub_r1]
          · exact False.elim (hm rfl)
          · change eval ((a3 ∘ yParamMap) ∘ lowerInitSub 4) (topASub Q) = fA4.eval δ
            rw [hL4, eval_poly_sub_r1]
        have haA3 : ∀ m : Fin 5, m ≠ 3 → eval (a3 ∘ yParamMap) (lowerA4 (polyFn Q) m) ≠ 0 := fun m hm ↦ by
          rw [hLA_eq m hm]; split_ifs <;> assumption
        have hev3 := congrArg (eval a3) hU3_0
        rw [map_zero, eval_rename, eval_clearedUpperEval_of_w3_le_one 3 hhS_deg (a3 ∘ yParamMap) haA3] at hev3
        have hhS3 := (mul_eq_zero.mp hev3).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
          haA3 m (Finset.mem_erase.mp hm).1)
        rw [eval_hS_eq_evalS1H hhS_s1 hhS_not0 hhS_a1 hhS_a2 hhS_a3] at hhS3
        have hb : upperProf Q (a3 ∘ yParamMap) 3 bSub = w 1 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have hu0 : upperProf Q (a3 ∘ yParamMap) 3 (w1Sub 0) = w 2 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have hu1 : upperProf Q (a3 ∘ yParamMap) 3 (w1Sub 1) = w 2 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have ht : upperProf Q (a3 ∘ yParamMap) 3 (w2Sub 1 2 (by decide)) = w 3 := by
          rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
        have hl1 : upperProf Q (a3 ∘ yParamMap) 3 (w3Sub 1) = -fBM.eval δ / fAM.eval δ := by
          rw [show w3Sub 1 = upSlot 3 1 by decide, upperProf_upSlot _ _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]
          rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL1,
            eval_poly_sub_r1, eval_poly_sub_r1]
        have hl2 : upperProf Q (a3 ∘ yParamMap) 3 (w3Sub 2) = -fBM.eval δ / fAM.eval δ := by
          rw [show w3Sub 2 = upSlot 3 2 by decide, upperProf_upSlot _ _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]
          rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL2,
            eval_poly_sub_r1, eval_poly_sub_r1]
        have hl3 : upperProf Q (a3 ∘ yParamMap) 3 (w3Sub 3) = Z := by
          rw [show w3Sub 3 = upSlot 3 4 by decide, upperProf_upSlot _ _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]
          rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL4,
            eval_poly_sub_r1, eval_poly_sub_r1]
          exact hL4_const δ hA4δ
        rw [hb, hu0, hu1, ht, hl1, hl2, hl3, eval_evalS1H_eq_lagForm hhS_deg] at hhS3
        exact hhS3
      intro t'; rw [← hR12_eval, hR12_0, Polynomial.eval_zero]
    -- Apply `lagForm_normal_form` at `(w 4, w 5, w 6)`!
    have hnf := lagForm_normal_form h_c Z h23 h12 (w 4) (w 5) (w 6)
    rw [← eval_evalS1H_eq_lagForm hhS_deg] at hnf
    have hsub_ev (P : MvPolynomial NonTop4 K) :
        eval w (aeval subS1 P) = eval (evalS1H (w 1) (w 2) (w 2) (w 3) (w 4) (w 5) (w 6)) P := by
      rw [eval_aeval_r1]
      refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
      dsimp only [subS1, evalS1H]
      by_cases h1 : u = bSub
      · simp only [if_pos h1, eval_X]
      · simp only [if_neg h1]
        by_cases h2 : u = w1Sub 0
        · simp only [if_pos h2, eval_X]
        · simp only [if_neg h2]
          by_cases h3 : Cube.weight u.1 = 1
          · simp only [if_pos h3, eval_X]
          · simp only [if_neg h3]
            by_cases h4 : Cube.weight u.1 = 2
            · simp only [if_pos h4, eval_X]
            · simp only [if_neg h4]
              by_cases h5 : u = w3Sub 1
              · simp only [if_pos h5, eval_X]
              · simp only [if_neg h5]
                by_cases h6 : u = w3Sub 2
                · simp only [if_pos h6, eval_X]
                · simp only [if_neg h6]
                  by_cases h7 : u = w3Sub 3
                  · simp only [if_pos h7, eval_X]
                  · simp only [if_neg h7, map_zero]
    have hsub0_ev (P : MvPolynomial NonTop4 K) :
        eval w (aeval subS1_0 P) = eval (evalS1H (w 1) (w 2) (w 2) (w 3) 0 0 0) P := by
      rw [eval_aeval_r1]
      refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
      dsimp only [subS1_0, evalS1H]
      by_cases h1 : u = bSub
      · simp only [if_pos h1, eval_X]
      · simp only [if_neg h1]
        by_cases h2 : u = w1Sub 0
        · simp only [if_pos h2, eval_X]
        · simp only [if_neg h2]
          by_cases h3 : Cube.weight u.1 = 1
          · simp only [if_pos h3, eval_X]
          · simp only [if_neg h3]
            by_cases h4 : Cube.weight u.1 = 2
            · simp only [if_pos h4, eval_X]
            · simp only [if_neg h4, map_zero, ite_self]
    simp only [Diff, Qv, Pv, H1, H5, H7, map_sub, map_add, map_mul, map_pow, eval_X,
      eval_liftVarR1, hsub_ev, hsub0_ev]
    change (q.eval (w 2)) ^ 2 * eval (evalS1H (w 1) (w 2) (w 2) (w 3) (w 4) (w 5) (w 6)) hS -
      ((q.eval (w 2) * w 4 - p.eval (w 2)) * (q.eval (w 2) * w 6 - p.eval (w 2)) * (h_c 5 + h_c 7 * w 5) +
        (q.eval (w 2) * h_c 1 + p.eval (w 2) * h_c 5) * (q.eval (w 2) * (w 4 - w 5 + w 6) - p.eval (w 2))) = 0
    rw [hnf]; dsimp only [Z]
    field_simp [hqx']; ring
  -- Evaluate `Diff = 0` at `![0, b, s, t, x, y, z]` and divide by `q.eval s ^ 2`!
  let w0 : Fin 7 → K := ![0, b, s, t, x, y, z]
  have he := congrArg (eval w0) hDiff0
  have hsub_ev (P : MvPolynomial NonTop4 K) :
      eval w0 (aeval subS1 P) = eval (evalS1H b s s t x y z) P := by
    rw [eval_aeval_r1]
    refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
    dsimp only [subS1, evalS1H]
    by_cases h1 : u = bSub
    · simp only [if_pos h1, eval_X]; rfl
    · simp only [if_neg h1]
      by_cases h2 : u = w1Sub 0
      · simp only [if_pos h2, eval_X]; rfl
      · simp only [if_neg h2]
        by_cases h3 : Cube.weight u.1 = 1
        · simp only [if_pos h3, eval_X]; rfl
        · simp only [if_neg h3]
          by_cases h4 : Cube.weight u.1 = 2
          · simp only [if_pos h4, eval_X]; rfl
          · simp only [if_neg h4]
            by_cases h5 : u = w3Sub 1
            · simp only [if_pos h5, eval_X]; rfl
            · simp only [if_neg h5]
              by_cases h6 : u = w3Sub 2
              · simp only [if_pos h6, eval_X]; rfl
              · simp only [if_neg h6]
                by_cases h7 : u = w3Sub 3
                · simp only [if_pos h7, eval_X]; rfl
                · simp only [if_neg h7, map_zero]
  have hsub0_ev (P : MvPolynomial NonTop4 K) :
      eval w0 (aeval subS1_0 P) = eval (evalS1H b s s t 0 0 0) P := by
    rw [eval_aeval_r1]
    refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
    dsimp only [subS1_0, evalS1H]
    by_cases h1 : u = bSub
    · simp only [if_pos h1, eval_X]; rfl
    · simp only [if_neg h1]
      by_cases h2 : u = w1Sub 0
      · simp only [if_pos h2, eval_X]; rfl
      · simp only [if_neg h2]
        by_cases h3 : Cube.weight u.1 = 1
        · simp only [if_pos h3, eval_X]; rfl
        · simp only [if_neg h3]
          by_cases h4 : Cube.weight u.1 = 2
          · simp only [if_pos h4, eval_X]; rfl
          · simp only [if_neg h4, map_zero, ite_self]
  simp only [Diff, Qv, Pv, H1, H5, H7, map_zero, map_sub, map_add, map_mul, map_pow, eval_X,
    eval_liftVarR1, hsub_ev, hsub0_ev] at he
  have hw0_2 : w0 2 = s := rfl
  have hw0_4 : w0 4 = x := rfl
  have hw0_5 : w0 5 = y := rfl
  have hw0_6 : w0 6 = z := rfl
  rw [hw0_2, hw0_4, hw0_5, hw0_6] at he
  dsimp only
  field_simp [hqs]
  linear_combination he

/-- Corollary: `hS` vanishes identically on the diagonal `(l1, l2, l3) = (φ(s), φ(s), φ(s))` on `u = s`. -/
theorem hS_vanish_diag_phi [CharZero K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (hα_Q : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    {hS α β : MvPolynomial NonTop4 K}
    (hAeq : rename s1Collapse4 (topASub Q) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub Q) = hS * β)
    (hcop_ab : ∀ r, r ∣ α → r ∣ β → IsUnit r)
    (hα_sub : ∀ u ∈ α.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hβ_sub : ∀ u ∈ β.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hhS_not0 : w3Sub 0 ∉ hS.vars)
    (hhS_deg : ∀ j : Fin 4, hS.degreeOf (w3Sub j) ≤ 1)
    (hwLow_hS : rename wLowCollapse hS ≠ 0) (hwLow_α : rename wLowCollapse α ≠ 0)
    (b s t : K) (hqs : q.eval s ≠ 0) :
    eval (evalS1H b s s t (p.eval s / q.eval s) (p.eval s / q.eval s) (p.eval s / q.eval s)) hS = 0 := by
  rw [hS_normal_form_u_eq_s hcore hα_Q hΔ hR1 hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub
    hhS_not0 hhS_deg hwLow_hS hwLow_α b s t _ _ _ hqs]
  ring

/-- Endpoint contradiction (Astra §7): once `ν = h₁ + φ(s) h₅ = 0` on `u = s`, the pre-specialization
collapse on `U₁` (`e₁ = s, e₂ = s, e₃ = s + δ, e₄ = s - δ`) kills `h₅` and `h₇`, forcing
`rename wLowCollapse hS = 0`, contradicting `hwLow_hS`. -/
theorem false_of_r1_nu_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K} {p q : Polynomial K}
    (hcore : MasterMCore Q p q) (hα_Q : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hR1 : IsGlobalR1 Q)
    (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    {hS α β : MvPolynomial NonTop4 K}
    (hAeq : rename s1Collapse4 (topASub Q) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub Q) = hS * β)
    (hcop_ab : ∀ r, r ∣ α → r ∣ β → IsUnit r)
    (hα_sub : ∀ u ∈ α.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hβ_sub : ∀ u ∈ β.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u)
    (hhS_not0 : w3Sub 0 ∉ hS.vars)
    (hhS_deg : ∀ j : Fin 4, hS.degreeOf (w3Sub j) ≤ 1)
    (hwLow_hS : rename wLowCollapse hS ≠ 0) (hwLow_α : rename wLowCollapse α ≠ 0)
    (hnu0 : ∀ b s t : K, q.eval s ≠ 0 →
      eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 1) +
        (p.eval s / q.eval s) * eval (evalS1H b s s t 0 0 0) (hSCoeffPoly hS 5) = 0) :
    False := by
  have hMA := hcore.cand.multiAffine
  have hhS_ne : hS ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, zero_mul])
  have hα_ne : α ≠ 0 := fun h0 ↦ hcore.s1A_ne (by rw [hAeq, h0, mul_zero])
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hB0 : rename s1Collapse4 (topBSub Q) = 0 := by rw [hBeq, hβ0, mul_zero]
    apply hWy0
    rw [wronskianSub, map_sub, map_mul, map_mul]
    have hpd_comm : rename s1Collapse4 (pderiv (w3Sub 0) (topBSub Q)) =
        pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q)) := by
      rw [pderiv_rename_sum_r1]
      have hf : Finset.univ.filter (fun u : NonTop4 ↦ s1Collapse4 u = w3Sub 0) = {w3Sub 0} := by
        decide
      rw [hf, Finset.sum_singleton]
    rw [hpd_comm, hB0, map_zero, mul_zero, mul_zero, sub_self]
  have hhS_s1 : ∀ u ∈ hS.vars, s1Collapse4 u = u := fun u hu ↦ by
    have h1 : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
      by_contra hnot; exact notMem_vars_of_dvd hcore.s1A_ne ⟨α, hAeq⟩ hnot hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) h1)
    exact (show ∀ v : NonTop4, s1Collapse4 (s1Collapse4 v) = s1Collapse4 v by decide) w
  obtain ⟨hhS_a1, hhS_a2, hhS_a3⟩ := hS_notMem_a123 hcore hα_Q hΔ hR1 hhS_ne hα_ne hβ_ne hAeq hBeq
  -- Cleared `U_1` collapse identity!
  have hU1_0 := r1_bL0_hS_zero hcore hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub hhS_deg 1 (by decide)
  -- Show `h5` and `h7` vanish on the nonempty open set `Open4` in `Fin 4 → K` (`x = ![b0, r, s, v]`),
  -- hence vanish identically as 3-variable polynomials in `(b, s, t)`!
  let sub3 : NonTop4 → MvPolynomial (Fin 3) K := fun v ↦
    if v = bSub then X 0
    else if v = w1Sub 0 then X 1
    else if Cube.weight v.1 = 1 then X 1
    else if Cube.weight v.1 = 2 then X 2
    else 0
  have hsub3_ev (P : MvPolynomial NonTop4 K) (b s t : K) :
      eval ![b, s, t] (aeval sub3 P) = eval (evalS1H b s s t 0 0 0) P := by
    rw [eval_aeval_r1]
    refine congrArg (fun f ↦ eval f P) (funext fun u ↦ ?_)
    dsimp only [sub3, evalS1H]; split_ifs <;> simp
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα_Q (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm))
  have hA4 : allDegA Q ≠ 0 := allDegA_ne_zero_r1p1 hα_Q
  have hq4 : liftVarR1 (2 : Fin 4) q ≠ 0 := liftVarR1_ne_zero (2 : Fin 4) hcore.hq_ne
  let Open4 : MvPolynomial (Fin 4) K :=
    rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) * allDegA Q * clearedGradX Q (w2V 5) *
      liftVarR1 (2 : Fin 4) q
  have hOpen4_ne : Open4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hα4 hA4) hR1.2.1) hq4
  have hkill_57 : ∀ x : Fin 4 → K, eval x Open4 ≠ 0 →
      eval (evalS1H (x 1) (x 2) (x 2) (x 3) 0 0 0) (hSCoeffPoly hS 5) = 0 ∧
      eval (evalS1H (x 1) (x 2) (x 2) (x 3) 0 0 0) (hSCoeffPoly hS 7) = 0 := by
    intro x hx
    simp only [Open4, map_mul, eval_rename, eval_liftVarR1, mul_ne_zero_iff] at hx
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
    rw [hmid] at hx
    obtain ⟨⟨⟨hαx, hAx⟩, hPx⟩, hqx⟩ := hx
    have hP5_ne : normA Q x 5 ≠ 0 := by
      intro h0; apply hPx; rw [eval_clearedGradX Q (w2V 5) x hαx]
      have hp0 : eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 := by
        unfold normA at h0; field_simp [hAx] at h0; rw [mul_zero] at h0; exact neg_eq_zero.mp h0
      rw [hp0, mul_zero]
    have hxvec : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    have hx4 : x4Val Q x = p.eval (x 2) / q.eval (x 2) := by
      have hrel := eval_wLow_phi_zero_r1 hcore x
      have hA_low : eval x (rename wLowCollapse (topASub Q)) = eval x (allDegA Q) := by
        rw [hxvec, eval_rename_wLowCollapse, eval_topASub_eq_eval_pderiv]
        have hprof : splitProfX Q ![x 0, x 1, x 2, x 3] =
            extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q ![x 0, x 1, x 2, x 3]) := by
          funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
          fin_cases u <;> rfl
        have hnt : top4V ∉ (pderiv top4V Q).vars := by
          rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
          exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
        rw [show eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (pderiv top4V Q) =
            eval (splitProfX Q ![x 0, x 1, x 2, x 3]) (pderiv top4V Q) from by
          rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
          have hne : u ≠ top4V := fun h0 ↦ hnt (h0 ▸ hu)
          unfold extTop4; simp [hne]]
        rw [eval_splitProfX_pderiv_top_r1 hMA]
      have hB_low : eval x (rename wLowCollapse (topBSub Q)) = -x4Val Q x * eval x (allDegA Q) := by
        have hroot := eval_splitProfX_eq_zero hMA hΔ hαx
        have hprof : splitProfX Q x =
            extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
          funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
          fin_cases u <;> rfl
        rw [hprof, eval_extTop4_eq_r1 hMA] at hroot
        have hA' : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = eval x (allDegA Q) := by
          rw [← hA_low]; conv_rhs => rw [hxvec]
          rw [eval_rename_wLowCollapse]
        conv_lhs => rw [hxvec, eval_rename_wLowCollapse]
        rw [hA'] at hroot; linear_combination hroot
      rw [hA_low, hB_low] at hrel
      field_simp [hqx]; apply mul_right_cancel₀ hAx; linear_combination -hrel
    -- Three 1D paths `L_2` `(0, 1, -1)`, `L_3` `(0, 0, -1)`, `L_4` `(0, 0, 1)` along `δ`!
    let mkσ (c1 c2 c3 : K) : NonTop4 → Polynomial K := fun u ↦
      if u = w2Sub 0 1 (by decide) then Polynomial.C (x 2) + Polynomial.C c1 * Polynomial.X
      else if u = w2Sub 0 2 (by decide) then Polynomial.C (x 2) + Polynomial.C c2 * Polynomial.X
      else if u = w2Sub 0 3 (by decide) then Polynomial.C (x 2) + Polynomial.C c3 * Polynomial.X
      else Polynomial.C (wLowNonTop (x 0) (x 1) (x 2) (x 3) u)
    let fA2 := aeval (mkσ 0 1 (-1)) (topASub Q)
    let fB2 := aeval (mkσ 0 1 (-1)) (topBSub Q)
    let fA3 := aeval (mkσ 0 0 (-1)) (topASub Q)
    let fB3 := aeval (mkσ 0 0 (-1)) (topBSub Q)
    let fA4 := aeval (mkσ 0 0 1) (topASub Q)
    let fB4 := aeval (mkσ 0 0 1) (topBSub Q)
    have hp2 := lower_lin_wronskian_at_zero hMA hΔ x hαx hAx 0 1 (-1)
    have hp3 := lower_lin_wronskian_at_zero hMA hΔ x hαx hAx 0 0 (-1)
    have hp4 := lower_lin_wronskian_at_zero hMA hΔ x hαx hAx 0 0 1
    change fA2.eval 0 = eval x (allDegA Q) ∧ fB2.eval 0 = -x4Val Q x * eval x (allDegA Q) ∧
      fA2.derivative.eval 0 * (-fB2.eval 0) - fA2.eval 0 * (-fB2.derivative.eval 0) =
        -(eval x (allDegA Q)) ^ 2 * (0 * normA Q x 5 + 1 * normA Q x 4 + (-1) * normA Q x 3) at hp2
    change fA3.eval 0 = eval x (allDegA Q) ∧ fB3.eval 0 = -x4Val Q x * eval x (allDegA Q) ∧
      fA3.derivative.eval 0 * (-fB3.eval 0) - fA3.eval 0 * (-fB3.derivative.eval 0) =
        -(eval x (allDegA Q)) ^ 2 * (0 * normA Q x 5 + 0 * normA Q x 4 + (-1) * normA Q x 3) at hp3
    change fA4.eval 0 = eval x (allDegA Q) ∧ fB4.eval 0 = -x4Val Q x * eval x (allDegA Q) ∧
      fA4.derivative.eval 0 * (-fB4.eval 0) - fA4.eval 0 * (-fB4.derivative.eval 0) =
        -(eval x (allDegA Q)) ^ 2 * (0 * normA Q x 5 + 0 * normA Q x 4 + 1 * normA Q x 3) at hp4
    have hpt3 := hR1.2.2 x hαx hAx 3
    have hpt4 := hR1.2.2 x hαx hAx 4
    have hr1_3 : r1Sign (K := K) 3 = 1 := by simp [r1Sign]
    have hr1_4 : r1Sign (K := K) 4 = -1 := by simp [r1Sign]
    rw [hr1_3, one_mul] at hpt3
    rw [hr1_4, neg_one_mul] at hpt4
    let Z : K := p.eval (x 2) / q.eval (x 2)
    -- Show `fA2, fA4, fB2 + C Z * fA2, fB4 + C Z * fA4` are all nonzero, and `W(fA3, -fB3)(0) ≠ 0`!
    have hfA2_ne : fA2 ≠ 0 := fun h0 ↦ hAx (by rw [← hp2.1, h0, Polynomial.eval_zero])
    have hfA4_ne : fA4 ≠ 0 := fun h0 ↦ hAx (by rw [← hp4.1, h0, Polynomial.eval_zero])
    have hfA3_0 : fA3.eval 0 ≠ 0 := hp3.1 ▸ hAx
    have hW3_ne : fA3.derivative.eval 0 * (-fB3).eval 0 ≠ fA3.eval 0 * (-fB3).derivative.eval 0 := by
      rw [Polynomial.eval_neg, Polynomial.derivative_neg, Polynomial.eval_neg]
      intro heq
      have h0 := sub_eq_zero.mpr heq
      rw [hp3.2.2, hpt3] at h0
      have h1 : (eval x (allDegA Q)) ^ 2 * normA Q x 5 = 0 := by linear_combination h0
      exact hP5_ne ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hAx))
    have hdiff2_ne : fB2 + Polynomial.C Z * fA2 ≠ 0 := by
      intro h0
      have hd0 := congrArg (fun P ↦ P.derivative.eval 0) h0
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.derivative_zero, Polynomial.eval_zero] at hd0
      dsimp only [Z] at hd0
      have hW0 : fA2.derivative.eval 0 * (-fB2.eval 0) - fA2.eval 0 * (-fB2.derivative.eval 0) = 0 := by
        rw [hp2.1, hp2.2.1, hx4]; change _ = 0
        linear_combination eval x (allDegA Q) * hd0
      rw [hp2.2.2, hpt3, hpt4] at hW0
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have h1 : (eval x (allDegA Q)) ^ 2 * (2 * normA Q x 5) = 0 := by linear_combination hW0
      exact hP5_ne ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hAx))).resolve_left h2)
    have hdiff4_ne : fB4 + Polynomial.C Z * fA4 ≠ 0 := by
      intro h0
      have hd0 := congrArg (fun P ↦ P.derivative.eval 0) h0
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.derivative_zero, Polynomial.eval_zero] at hd0
      dsimp only [Z] at hd0
      have hW0 : fA4.derivative.eval 0 * (-fB4.eval 0) - fA4.eval 0 * (-fB4.derivative.eval 0) = 0 := by
        rw [hp4.1, hp4.2.1, hx4]; change _ = 0
        linear_combination eval x (allDegA Q) * hd0
      rw [hp4.2.2, hpt3] at hW0
      have h1 : -(eval x (allDegA Q)) ^ 2 * normA Q x 5 = 0 := by linear_combination hW0
      exact hP5_ne ((mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hAx)))
    let h5v := eval (evalS1H (x 1) (x 2) (x 2) (x 3) 0 0 0) (hSCoeffPoly hS 5)
    let h7v := eval (evalS1H (x 1) (x 2) (x 2) (x 3) 0 0 0) (hSCoeffPoly hS 7)
    let Rlin : Polynomial K := Polynomial.C h5v + Polynomial.C h7v * Polynomial.X
    let Gpoly : Polynomial K := fA2 * fA4 * (fB2 + Polynomial.C Z * fA2) * (fB4 + Polynomial.C Z * fA4)
    have hGpoly_ne : Gpoly ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hfA2_ne hfA4_ne) hdiff2_ne) hdiff4_ne
    have hRlin0 : Rlin = 0 := by
      refine poly_eq_zero_of_eval_rat_zero (R := Rlin) (f := fA3) (g := -fB3) 0 hfA3_0 hW3_ne
        hGpoly_ne fun δ hGδ hA3δ ↦ ?_
      simp only [Gpoly, Polynomial.eval_mul, mul_ne_zero_iff] at hGδ
      obtain ⟨⟨⟨hA2δ, hA4δ⟩, hd2δ⟩, hd4δ⟩ := hGδ
      let a1 : Fin 14 → K :=
        ![x 0, x 1, x 2, x 3, x 2, x 2, x 2 + δ, x 2 - δ, x 3, x 3, x 3, x 3, x 3, x 3]
      have hL2 : (a1 ∘ yParamMap) ∘ lowerInitSub 2 = fun u ↦ (mkσ 0 1 (-1) u).eval δ :=
        comp_yParam_lowerInit_eq_lin 2 (by simp) (by simp) (by simp [sub_eq_add_neg])
      have hL3 : (a1 ∘ yParamMap) ∘ lowerInitSub 3 = fun u ↦ (mkσ 0 0 (-1) u).eval δ :=
        comp_yParam_lowerInit_eq_lin 3 (by simp) (by simp) (by simp [sub_eq_add_neg])
      have hL4 : (a1 ∘ yParamMap) ∘ lowerInitSub 4 = fun u ↦ (mkσ 0 0 1 u).eval δ :=
        comp_yParam_lowerInit_eq_lin 4 (by simp) (by simp) (by simp)
      have hLA1 (m : Fin 5) (hm : m ≠ 1) :
          eval (a1 ∘ yParamMap) (lowerA4 (polyFn Q) m) ≠ 0 := by
        rw [eval_lowerA4_eq_eval_topASub hMA]
        fin_cases m
        · change eval ((a1 ∘ yParamMap) ∘ lowerInitSub 0) (topASub Q) ≠ 0
          have hL0 : (a1 ∘ yParamMap) ∘ lowerInitSub 0 = wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
            funext u; dsimp only [Function.comp_apply, a1]
            have hidx : ∀ v : NonTop4, yParamMap (lowerInitSub 0 v) =
                (![(0 : Fin 14), 1, 2, 3] : Fin 4 → Fin 14) (wLowCollapse v) := by decide
            rw [hidx u]; unfold wLowNonTop; generalize wLowCollapse u = c; fin_cases c <;> rfl
          rw [hL0, eval_topASub_eq_eval_pderiv]
          have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
            funext u; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse
            fin_cases u <;> rfl
          have hnt : top4V ∉ (pderiv top4V Q).vars := by
            rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
            exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
          rw [show eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (pderiv top4V Q) =
              eval (splitProfX Q x) (pderiv top4V Q) from by
            rw [hprof]; refine eval_eq_of_eq_on_vars_r1 fun u hu ↦ ?_
            have hne : u ≠ top4V := fun h0 ↦ hnt (by subst h0; exact hu)
            unfold extTop4; simp [hne]]
          rw [eval_splitProfX_pderiv_top_r1 hMA]; exact hAx
        · exact False.elim (hm rfl)
        · change eval ((a1 ∘ yParamMap) ∘ lowerInitSub 2) (topASub Q) ≠ 0
          rw [hL2, eval_poly_sub_r1]; exact hA2δ
        · change eval ((a1 ∘ yParamMap) ∘ lowerInitSub 3) (topASub Q) ≠ 0
          rw [hL3, eval_poly_sub_r1]; exact hA3δ
        · change eval ((a1 ∘ yParamMap) ∘ lowerInitSub 4) (topASub Q) ≠ 0
          rw [hL4, eval_poly_sub_r1]; exact hA4δ
      have hev1 := congrArg (eval a1) hU1_0
      rw [map_zero, eval_rename, eval_clearedUpperEval_of_w3_le_one 1 hhS_deg (a1 ∘ yParamMap) hLA1] at hev1
      have hhS1 := (mul_eq_zero.mp hev1).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦
        hLA1 m (Finset.mem_erase.mp hm).1)
      rw [eval_hS_eq_evalS1H hhS_s1 hhS_not0 hhS_a1 hhS_a2 hhS_a3] at hhS1
      have hb : upperProf Q (a1 ∘ yParamMap) 1 bSub = x 1 := by
        rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
      have hu0 : upperProf Q (a1 ∘ yParamMap) 1 (w1Sub 0) = x 2 := by
        rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
      have hu1 : upperProf Q (a1 ∘ yParamMap) 1 (w1Sub 1) = x 2 := by
        rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
      have ht : upperProf Q (a1 ∘ yParamMap) 1 (w2Sub 1 2 (by decide)) = x 3 := by
        rw [upperProf_of_lt _ _ _ _ (by decide)]; rfl
      have hl1 : upperProf Q (a1 ∘ yParamMap) 1 (w3Sub 1) = -fB2.eval δ / fA2.eval δ := by
        rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot _ _ (by decide)]
        unfold lowerZ; simp only [Function.comp_id]
        rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL2,
          eval_poly_sub_r1, eval_poly_sub_r1]
      have hl2 : upperProf Q (a1 ∘ yParamMap) 1 (w3Sub 2) = -fB3.eval δ / fA3.eval δ := by
        rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot _ _ (by decide)]
        unfold lowerZ; simp only [Function.comp_id]
        rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL3,
          eval_poly_sub_r1, eval_poly_sub_r1]
      have hl3 : upperProf Q (a1 ∘ yParamMap) 1 (w3Sub 3) = -fB4.eval δ / fA4.eval δ := by
        rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot _ _ (by decide)]
        unfold lowerZ; simp only [Function.comp_id]
        rw [eval_lowerA4_eq_eval_topASub hMA, eval_lowerB4_eq_eval_topBSub hMA, hL4,
          eval_poly_sub_r1, eval_poly_sub_r1]
      rw [hb, hu0, hu1, ht, hl1, hl2, hl3,
        hS_normal_form_u_eq_s hcore hα_Q hΔ hR1 hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub
          hhS_not0 hhS_deg hwLow_hS hwLow_α (x 1) (x 2) (x 3) _ _ _ hqx] at hhS1
      rw [hnu0 (x 1) (x 2) (x 3) hqx, zero_mul, add_zero] at hhS1
      have hz2_ne : -fB2.eval δ / fA2.eval δ - Z ≠ 0 := by
        intro h0; apply hd2δ
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        field_simp [hA2δ] at h0; linear_combination -h0
      have hz4_ne : -fB4.eval δ / fA4.eval δ - Z ≠ 0 := by
        intro h0; apply hd4δ
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        field_simp [hA4δ] at h0; linear_combination -h0
      have hfac := (mul_eq_zero.mp hhS1).resolve_left (mul_ne_zero hz2_ne hz4_ne)
      simp only [Rlin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_neg]
      exact hfac
    have h0 := congrArg (fun P ↦ P.coeff 0) hRlin0
    have h1 := congrArg (fun P ↦ P.coeff 1) hRlin0
    simp only [Rlin, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_zero] at h0 h1
    exact ⟨by simpa using h0, by simpa [Polynomial.coeff_C_succ] using h1⟩
  -- Deduce `aeval sub3 (hSCoeffPoly hS 5) = 0` and `aeval sub3 (hSCoeffPoly hS 7) = 0`!
  have h5_poly0 : aeval sub3 (hSCoeffPoly hS 5) = 0 := by
    have h4 : rename (Fin.succ : Fin 3 → Fin 4) (aeval sub3 (hSCoeffPoly hS 5)) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hOpen4_ne fun x hx ↦ ?_
      rw [eval_rename]
      have hcomp : x ∘ (Fin.succ : Fin 3 → Fin 4) = ![x 1, x 2, x 3] := by
        funext i; fin_cases i <;> rfl
      rw [hcomp, hsub3_ev]
      exact (hkill_57 x hx).1
    exact rename_injective Fin.succ (Fin.succ_injective 3) (h4.trans (map_zero _).symm)
  have h7_poly0 : aeval sub3 (hSCoeffPoly hS 7) = 0 := by
    have h4 : rename (Fin.succ : Fin 3 → Fin 4) (aeval sub3 (hSCoeffPoly hS 7)) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hOpen4_ne fun x hx ↦ ?_
      rw [eval_rename]
      have hcomp : x ∘ (Fin.succ : Fin 3 → Fin 4) = ![x 1, x 2, x 3] := by
        funext i; fin_cases i <;> rfl
      rw [hcomp, hsub3_ev]
      exact (hkill_57 x hx).2
    exact rename_injective Fin.succ (Fin.succ_injective 3) (h4.trans (map_zero _).symm)
  -- Finally, `rename wLowCollapse hS = 0` on `{y | q(y 1) ≠ 0}`, contradicting `hwLow_hS`!
  have hq1_ne : liftVarR1 (1 : Fin 4) q ≠ 0 := liftVarR1_ne_zero (1 : Fin 4) hcore.hq_ne
  apply hwLow_hS
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hq1_ne fun y hy ↦ ?_
  rw [eval_liftVarR1] at hy
  have hyvec : y = ![y 0, y 1, y 2, y 3] := by funext i; fin_cases i <;> rfl
  rw [hyvec, eval_rename_wLowCollapse, eval_hS_eq_evalS1H hhS_s1 hhS_not0 hhS_a1 hhS_a2 hhS_a3]
  have hw0 : wLowNonTop (y 0) (y 1) (y 2) (y 3) bSub = y 0 := rfl
  have hw10 : wLowNonTop (y 0) (y 1) (y 2) (y 3) (w1Sub 0) = y 1 := rfl
  have hw11 : wLowNonTop (y 0) (y 1) (y 2) (y 3) (w1Sub 1) = y 1 := rfl
  have hw2 : wLowNonTop (y 0) (y 1) (y 2) (y 3) (w2Sub 1 2 (by decide)) = y 2 := rfl
  have hw31 : wLowNonTop (y 0) (y 1) (y 2) (y 3) (w3Sub 1) = y 3 := rfl
  have hw32 : wLowNonTop (y 0) (y 1) (y 2) (y 3) (w3Sub 2) = y 3 := rfl
  have hw33 : wLowNonTop (y 0) (y 1) (y 2) (y 3) (w3Sub 3) = y 3 := rfl
  rw [hw0, hw10, hw11, hw2, hw31, hw32, hw33,
    hS_normal_form_u_eq_s hcore hα_Q hΔ hR1 hWy0 hAeq hBeq hcop_ab hα_sub hβ_sub
      hhS_not0 hhS_deg hwLow_hS hwLow_α (y 0) (y 1) (y 2) (y 3) (y 3) (y 3) hy]
  have h5_0 : eval (evalS1H (y 0) (y 1) (y 1) (y 2) 0 0 0) (hSCoeffPoly hS 5) = 0 := by
    rw [← hsub3_ev, h5_poly0, map_zero]
  have h7_0 : eval (evalS1H (y 0) (y 1) (y 1) (y 2) 0 0 0) (hSCoeffPoly hS 7) = 0 := by
    rw [← hsub3_ev, h7_poly0, map_zero]
  rw [hnu0 (y 0) (y 1) (y 2) hy, h5_0, h7_0]; ring

#print axioms liftVarR1
#print axioms eval_liftVarR1
#print axioms pderiv_liftVarR1_self
#print axioms poly_proportional_of_wronskian_zero
#print axioms poly_eq_zero_of_eval_rat_zero
#print axioms r1_phi_deriv_eq_two_P
#print axioms r1_masterCore_setup
#print axioms hS_notMem_a123
#print axioms coprime_not_both_vanish_on_phi
#print axioms eval_clearedUpperEval_of_w3_le_one
#print axioms yParamMap_comp_bL0Collapse
#print axioms r1_bL0_hS_zero
#print axioms eval_evalS1H_eq_lagForm
#print axioms eval_hS_eq_evalS1H
#print axioms hS_normal_form_u_eq_s
#print axioms hS_vanish_diag_phi
#print axioms false_of_r1_nu_zero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
