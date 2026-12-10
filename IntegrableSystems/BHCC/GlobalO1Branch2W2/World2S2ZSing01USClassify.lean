/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01US

/-!
# Translation propagation and the multiaffine pivot section

Source-only proof drafts: Lean and Lake have deliberately not been run.
This module supplies the general algebra preceding the finite coefficient calculation.
It does not yet supply `Sing01ClassificationAvailable`.
-/

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Matrix
open IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.RegCascade
open UnitLinks

local notation "act" => IntegrableSystems.BHCC.RegCascade.act
local notation "pull" => IntegrableSystems.BHCC.RegCascade.pull

variable {K : Type*} [Field K] [Infinite K]

section Translation

variable {σ τ ι : Type*} [Fintype σ] [Fintype τ]

/-- A fixed pull identity transports translations to an onto target.
Only the coefficient of the target pull needs to be nonzero. -/
theorem sing01_shift_step {A B : σ → τ → K} {P : MvPolynomial σ K}
    {a b : K} (ha : a ≠ 0) (honto : Surjective (act A))
    (hpair : C a * pull A P = C b * pull B P) {n : τ → K}
    (hn : shift (act B n) P = P) : shift (act A n) P = P := by
  have he (z : τ → K) : a * eval (act A z) P = b * eval (act B z) P := by
    have h := congrArg (MvPolynomial.eval z) hpair
    simpa only [map_mul, eval_C, eval_pull] using h
  apply MvPolynomial.funext
  intro y
  obtain ⟨z, rfl⟩ := honto y
  rw [eval_shift, ← act_add]
  apply mul_left_cancel₀ ha
  rw [he, he]
  have h := congrArg (MvPolynomial.eval (act B z)) hn
  rw [eval_shift, ← act_add] at h
  rw [h]

/-- The orientation in which the source has a fixed nonzero eigenvalue. -/
theorem sing01_shift_step_eigenvalue {A B : σ → τ → K} {P : MvPolynomial σ K}
    {e : K} (he : e ≠ 0) (honto : Surjective (act A))
    (hpair : pull B P = C e * pull A P) {n : τ → K}
    (hn : shift (act B n) P = P) : shift (act A n) P = P := by
  apply sing01_shift_step he honto (b := 1) ?_ hn
  simpa only [map_one, one_mul] using hpair.symm

/-- Propagation in the reverse direction needs the source map to be onto.
Its target coefficient is one, so no cancellation of the eigenvalue is needed. -/
theorem sing01_shift_step_reverse {A B : σ → τ → K} {P : MvPolynomial σ K}
    {e : K} (honto : Surjective (act B))
    (hpair : pull B P = C e * pull A P) {n : τ → K}
    (hn : shift (act A n) P = P) : shift (act B n) P = P := by
  apply sing01_shift_step (a := 1) one_ne_zero honto (b := e) ?_ hn
  simpa only [map_one, one_mul] using hpair

/-- Directions all of whose scalar multiples fix the polynomial form a submodule. -/
def sing01TranslationSpace (P : MvPolynomial σ K) : Submodule K (σ → K) where
  carrier := {e | ∀ c : K, shift (c • e) P = P}
  zero_mem' := fun c ↦ by rw [smul_zero, shift_zero]
  add_mem' := by
    intro u v hu hv c
    rw [smul_add, ← shift_add, hv c, hu c]
  smul_mem' := by
    intro c u hu t
    rw [smul_smul]
    exact hu (t * c)

/-- Fixed eigenvalues make the translation submodule closed under every allowed face step. -/
theorem sing01TranslationSpace_closed {M : ι → σ → τ → K}
    {P : MvPolynomial σ K} (Dom : Set ι) (anchor : ι) (weight : ι → K)
    (hw : ∀ i ∈ Dom, weight i ≠ 0)
    (honto : ∀ i ∈ Dom, Surjective (act (M i)))
    (hpull : ∀ i, C (weight i) * pull (M i) P = pull (M anchor) P) :
    ∀ i ∈ Dom, ∀ j, ∀ n : τ → K,
      act (M j) n ∈ sing01TranslationSpace P →
      act (M i) n ∈ sing01TranslationSpace P := by
  intro i hi j n hn c
  rw [← act_smul]
  apply sing01_shift_step (hw i hi) (honto i hi)
    ((hpull i).trans (hpull j).symm)
  rw [act_smul]
  exact hn c

/-- The least closure of a seed set under the linear operations and face steps.
Here `M j ⁻¹ N` means a preimage, and does not require an inverse matrix. -/
inductive Sing01GeneratedDirection (M : ι → σ → τ → K) (Dom : Set ι)
    (N : Set (σ → K)) : (σ → K) → Prop where
  | seed {e} : e ∈ N → Sing01GeneratedDirection M Dom N e
  | zero : Sing01GeneratedDirection M Dom N 0
  | add {e f} : Sing01GeneratedDirection M Dom N e →
      Sing01GeneratedDirection M Dom N f → Sing01GeneratedDirection M Dom N (e + f)
  | smul (c : K) {e} : Sing01GeneratedDirection M Dom N e →
      Sing01GeneratedDirection M Dom N (c • e)
  | step (i : ι) : i ∈ Dom → ∀ (j : ι) (n : τ → K),
      Sing01GeneratedDirection M Dom N (act (M j) n) →
      Sing01GeneratedDirection M Dom N (act (M i) n)

/-- Invariance holds on the entire generated closure, including every scalar multiple. -/
theorem sing01_generated_invariant {M : ι → σ → τ → K}
    {P : MvPolynomial σ K} {Dom : Set ι} {N : Set (σ → K)}
    (hclosed : ∀ i ∈ Dom, ∀ j, ∀ n : τ → K,
      act (M j) n ∈ sing01TranslationSpace P →
      act (M i) n ∈ sing01TranslationSpace P)
    (hN : ∀ e ∈ N, e ∈ sing01TranslationSpace P) {e : σ → K}
    (he : Sing01GeneratedDirection M Dom N e) :
    ∀ c : K, shift (c • e) P = P := by
  change e ∈ sing01TranslationSpace P
  induction he with
  | @seed e he => exact hN e he
  | zero => exact (sing01TranslationSpace P).zero_mem
  | @add e f he hf ih₁ ih₂ => exact (sing01TranslationSpace P).add_mem ih₁ ih₂
  | @smul c e he ih => exact (sing01TranslationSpace P).smul_mem c ih
  | step i hi j n _ ih => exact hclosed i hi j n ih

end Translation

section PivotSection

variable {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]

/-- Substitute the pivot variables and set all the other coordinates to zero. -/
def sing01SectionVar (pivot : κ → σ) (r : σ) : MvPolynomial κ K :=
  ∑ i : κ, if pivot i = r then X i else 0

/-- The corresponding coordinate section on points. -/
def sing01Section (pivot : κ → σ) (z : κ → K) : σ → K :=
  fun r ↦ ∑ i : κ, if pivot i = r then z i else 0

/-- The quotient polynomial is obtained by restricting to the pivot section. -/
def sing01PivotRestriction (pivot : κ → σ) (P : MvPolynomial σ K) :
    MvPolynomial κ K := aeval (sing01SectionVar pivot) P

theorem sing01SectionVar_pivot {pivot : κ → σ} (hp : Injective pivot) (i : κ) :
    sing01SectionVar (K := K) pivot (pivot i) = X i := by
  simp [sing01SectionVar, hp.eq_iff]

theorem sing01SectionVar_off {pivot : κ → σ} {r : σ} (hr : ¬ ∃ i, pivot i = r) :
    sing01SectionVar (K := K) pivot r = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (fun h ↦ hr ⟨i, h⟩)

theorem sing01SectionVar_homogeneous {pivot : κ → σ} (hp : Injective pivot) (r : σ) :
    (sing01SectionVar (K := K) pivot r).IsHomogeneous 1 := by
  by_cases hr : ∃ i, pivot i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [sing01SectionVar_pivot hp]
    exact isHomogeneous_X K i
  · rw [sing01SectionVar_off hr]
    exact isHomogeneous_zero κ K 1

theorem sing01SectionVar_degree {pivot : κ → σ} (hp : Injective pivot) (r : σ) (i : κ) :
    (sing01SectionVar (K := K) pivot r).degreeOf i ≤ if pivot i = r then 1 else 0 := by
  by_cases hr : ∃ j, pivot j = r
  · obtain ⟨j, rfl⟩ := hr
    rw [sing01SectionVar_pivot hp, degreeOf_X]
    simp only [hp.eq_iff]
    exact le_rfl
  · rw [sing01SectionVar_off hr, degreeOf_zero]
    exact Nat.zero_le _

theorem sing01_eval_section (pivot : κ → σ) (z : κ → K) (P : MvPolynomial σ K) :
    eval z (sing01PivotRestriction pivot P) = eval (sing01Section pivot z) P := by
  rw [sing01PivotRestriction, eval_aeval_rc]
  have he : (fun r ↦ eval z (sing01SectionVar pivot r)) = sing01Section pivot z := by
    funext r
    simp [sing01SectionVar, sing01Section, apply_ite]
  rw [he]

/-- RREF pivot columns make the coordinate section a right inverse to the linear forms. -/
theorem sing01Section_rightInv (w : κ → σ → K) (pivot : κ → σ)
    (hw : ∀ i j, w i (pivot j) = if i = j then 1 else 0) (z : κ → K) :
    act w (sing01Section pivot z) = z := by
  funext i
  simp only [IntegrableSystems.BHCC.RegCascade.act, sing01Section, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (j : κ) :
      (∑ r : σ, w i r * (if pivot j = r then z j else 0)) = w i (pivot j) * z j := by
    simp only [mul_ite, mul_zero]
    simp
  simp only [hs, hw, ite_mul, one_mul, zero_mul]
  simp

/-- Invariance on the common kernel gives an explicit polynomial factorization. -/
theorem sing01_pivot_factorization (w : κ → σ → K) (pivot : κ → σ)
    (hw : ∀ i j, w i (pivot j) = if i = j then 1 else 0)
    (P : MvPolynomial σ K)
    (hInv : ∀ e : σ → K, act w e = 0 → shift e P = P) :
    P = pull w (sing01PivotRestriction pivot P) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_pull, sing01_eval_section]
  let y := sing01Section pivot (act w x)
  have hker : act w (x - y) = 0 := by
    have hsum := act_add w (x - y) y
    have hxy : x - y + y = x := sub_add_cancel x y
    rw [hxy, sing01Section_rightInv w pivot hw] at hsum
    exact add_right_cancel (hsum.symm.trans (zero_add (act w x)).symm)
  have he := congrArg (MvPolynomial.eval y) (hInv (x - y) hker)
  rw [eval_shift] at he
  have hxy : y + (x - y) = x := by abel
  rwa [hxy] at he

theorem sing01PivotRestriction_homogeneous {pivot : κ → σ} (hp : Injective pivot)
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (sing01PivotRestriction pivot P).IsHomogeneous d := by
  simpa only [one_mul, sing01PivotRestriction] using hP.aeval (sing01SectionVar pivot)
    (sing01SectionVar_homogeneous hp)

/-- Restriction to distinct coordinate pivots preserves multiaffinity. -/
theorem sing01PivotRestriction_multiaffine {pivot : κ → σ} (hp : Injective pivot)
    {P : MvPolynomial σ K} (hP : ∀ r, P.degreeOf r ≤ 1) :
    ∀ i, (sing01PivotRestriction pivot P).degreeOf i ≤ 1 := by
  intro i
  unfold sing01PivotRestriction
  rw [P.as_sum, map_sum]
  apply (degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  intro e he
  rw [aeval_monomial]
  change (C (P.coeff e) * ∏ r ∈ e.support,
    sing01SectionVar pivot r ^ e r).degreeOf i ≤ 1
  apply (degreeOf_C_mul_le _ i _).trans
  apply (degreeOf_prod_le i _ _).trans
  calc
    (∑ r ∈ e.support, (sing01SectionVar pivot r ^ e r).degreeOf i)
        ≤ ∑ r ∈ e.support, e r * (if pivot i = r then 1 else 0) := by
      apply Finset.sum_le_sum
      intro r _
      exact (degreeOf_pow_le _ _ _).trans
        (Nat.mul_le_mul_left _ (sing01SectionVar_degree hp r i))
    _ = e (pivot i) := by
      rw [Finset.sum_eq_single (pivot i)]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hr
        simp [Finsupp.notMem_support_iff.mp hr]
    _ ≤ 1 := (monomial_le_degreeOf (pivot i) he).trans (hP (pivot i))

/-- A homogeneous multiaffine polynomial has degree at most the number of its variables. -/
theorem sing01_multiaffine_degree_bound {Q : MvPolynomial κ K} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (hma : ∀ i, Q.degreeOf i ≤ 1) (hne : Q ≠ 0) :
    d ≤ Fintype.card κ := by
  obtain ⟨e, he⟩ := support_nonempty.mpr hne
  rw [hQ.degree_eq_sum_deg_support he]
  calc
    (∑ i ∈ e.support, e i) ≤ ∑ _i ∈ e.support, 1 :=
      Finset.sum_le_sum fun i _ ↦ (monomial_le_degreeOf i he).trans (hma i)
    _ = e.support.card := by simp
    _ ≤ Fintype.card κ := Finset.card_le_univ _

/-- Every support exponent of the section is squarefree. -/
theorem sing01_multiaffine_support {Q : MvPolynomial κ K}
    (hma : ∀ i, Q.degreeOf i ≤ 1) {e : κ →₀ ℕ} (he : e ∈ Q.support) :
    ∀ i ∈ e.support, e i = 1 := by
  intro i hi
  have hle := (monomial_le_degreeOf i he).trans (hma i)
  have hne : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
  omega

/-- Squarefree expansion, with precisely `d` factors in each nonzero summand. -/
theorem sing01_squarefree_expansion (w : κ → σ → K) (pivot : κ → σ)
    (hp : Injective pivot) (hw : ∀ i j, w i (pivot j) = if i = j then 1 else 0)
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hma : ∀ r, P.degreeOf r ≤ 1)
    (hInv : ∀ e : σ → K, act w e = 0 → shift e P = P) :
    let Q := sing01PivotRestriction pivot P
    P = ∑ e ∈ Q.support, C (Q.coeff e) * ∏ i ∈ e.support, linForm (w i) ∧
      (∀ e ∈ Q.support, e.support.card = d) := by
  dsimp only
  let Q := sing01PivotRestriction pivot P
  have hQma := sing01PivotRestriction_multiaffine hp hma
  have hQhom := sing01PivotRestriction_homogeneous hp hP
  constructor
  · conv_lhs => rw [sing01_pivot_factorization w pivot hw P hInv]
    change pull w Q = _
    rw [Q.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e he
    change aeval (fun i ↦ linForm (w i)) (monomial e (Q.coeff e)) = _
    rw [aeval_monomial]
    change C (Q.coeff e) * (∏ i ∈ e.support, linForm (w i) ^ e i) = _
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [sing01_multiaffine_support hQma he i hi, pow_one]
  · intro e he
    have hs : (∑ i ∈ e.support, e i) = e.support.card := by
      calc
        (∑ i ∈ e.support, e i) = ∑ _i ∈ e.support, 1 :=
          Finset.sum_congr rfl fun i hi ↦ sing01_multiaffine_support hQma he i hi
        _ = e.support.card := by simp
    exact hs.symm.trans (hQhom.degree_eq_sum_deg_support he).symm

end PivotSection

section ProjectClosure

variable [CharZero K] [IsAlgClosed K]
variable {κ : Type*} [Fintype κ]

/-- A generated coordinate reconstruction certificate makes every common-kernel direction
an actual translation symmetry of an admissible polynomial on the project tangent maps. -/
theorem sing01US_invariant_of_closure {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} {ν : Fin 15 → K} {P : MvPolynomial (Fin 15) K}
    {q : K} (hq : q ≠ 0) (hP : Sing01Admissible (regM Q (baseInit x)) q P)
    (Dom : Finset (Fin 5)) (w : κ → Fin 15 → K) (pivot : κ → Fin 15)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (hon : ∀ i ∈ Dom, S03Onto ν i)
    (hc : ∀ W : Set (Fin 15 → K), RLDualInv Dom Finset.univ ν W →
      ∀ U ∈ W, ∀ r, U r = ∑ j : κ, U (pivot j) * w j r) :
    ∀ e : Fin 15 → K, act w e = 0 → shift e P = P := by
  classical
  let weight : Fin 5 → K := fun i ↦ if i = 0 then 1 else q
  have hweight (i : Fin 5) : weight i ≠ 0 := by
    by_cases hi : i = 0
    · simp [weight, hi]
    · simpa only [weight, if_neg hi] using hq
  have hpull (i : Fin 5) :
      C (weight i) * pull (regM Q (baseInit x) i) P =
        pull (regM Q (baseInit x) 0) P := by
    by_cases hi : i = 0
    · subst i
      simp [weight]
    · simpa only [weight, if_neg hi] using hP i hi
  let T := sing01TranslationSpace P
  have hclosed : ∀ i ∈ Dom, ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      ∀ n : Vertex 5 → K, act (regM Q (baseInit x) j) n ∈ T →
        act (regM Q (baseInit x) i) n ∈ T := by
    intro i hi j _ n hn
    exact sing01TranslationSpace_closed (P := P) (Dom : Set (Fin 5)) 0 weight
      (fun i _ ↦ hweight i) (fun i hi ↦ regM_onto hG (hon i hi)) hpull i hi j n hn
  obtain ⟨W, hW, hmem⟩ := reg_closure_dual hG Dom Finset.univ T hclosed
  intro e he
  have hT : e ∈ T := by
    apply hmem e
    intro U hU
    calc
      (∑ r : Fin 15, U r * e r)
          = ∑ r : Fin 15, (∑ j : κ, U (pivot j) * w j r) * e r := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hc W hW U hU r]
      _ = ∑ j : κ, U (pivot j) * (∑ r : Fin 15, w j r * e r) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, Finset.mul_sum]
      _ = 0 := by
        have he' (j : κ) : (∑ r : Fin 15, w j r * e r) = 0 := congrFun he j
        simp only [he', mul_zero, Finset.sum_const_zero]
  have ht := hT 1
  simpa only [one_smul] using ht

end ProjectClosure

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

-- Keep generated chart groups in separate modules to bound compiler memory.
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open MvPolynomial Function Matrix
open IntegrableSystems.Cube IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open UnitLinks
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- A point contradiction for a prescribed normalized gradient and the actual tangent maps. -/
def Sing01ChartClosed (ν : Fin 15 → K) : Prop :=
  ∀ (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {0, 1})
    (x : Fin 4 → K) (hx : NondegOnW3 Q {0, 1} x) (data : Sing01Geometry Q x),
    (∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η) → False

/-- Separate handlers for the 163 disjoint charts. Every field requires a proof. -/
structure Sing01ChartHandlers (F : (Fin 15 → K) → Prop) : Prop where
  Z11_b0 : ∀ (a0 c1 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (c1 + c2) ≠ 0) (hn3 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) ≠ 0) (hn4 : c2 ≠ 0) (hn5 : g0 ≠ 0) (hn6 : (g0 + g1) ≠ 0) (hn7 : g1 ≠ 0), F (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1)
  Z11_b1 : ∀ (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1)
  Z11_b2 : ∀ (a0 c1 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (c1 + c2) ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b3 : ∀ (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1)
  Z11_b4 : ∀ (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b5 : ∀ (a0 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1)
  Z11_b6 : ∀ (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b7 : ∀ (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1)
  Z11_b8 : ∀ (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b9 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z11_b10 : ∀ (c1 c2 g0 g1 : K) (hn0 : c1 ≠ 0) (hn1 : (c1 + c2) ≠ 0) (hn2 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g0 ≠ 0) (hn5 : (g0 + g1) ≠ 0) (hn6 : g1 ≠ 0), F (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1)
  Z11_b11 : ∀ (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1)
  Z11_b12 : ∀ (c1 c2 g1 : K) (hn0 : c1 ≠ 0) (hn1 : (c1 + c2) ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b13 : ∀ (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1)
  Z11_b14 : ∀ (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b15 : ∀ (c1 g0 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1)
  Z11_b16 : ∀ (c1 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b17 : ∀ (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1)
  Z11_b18 : ∀ (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z11_b19 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z12_b0 : ∀ (a0 a2 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a2) ≠ 0) (hn2 : a2 ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g0 ≠ 0) (hn5 : (g0 + g1) ≠ 0) (hn6 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 a2 0 0 0 g0 g1)
  Z12_b1 : ∀ (a0 a2 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a2) ≠ 0) (hn2 : a2 ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 a2 0 0 0 ((-1) * g1) g1)
  Z12_b2 : ∀ (a2 c2 g0 g1 : K) (hn0 : a2 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 ((-1) * a2) 0 a2 0 0 0 g0 g1)
  Z12_b3 : ∀ (a2 c2 g1 : K) (hn0 : a2 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 ((-1) * a2) 0 a2 0 0 0 ((-1) * g1) g1)
  Z12_b4 : ∀ (a0 a2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 a2 0 0 0 g0 g1)
  Z12_b5 : ∀ (a0 a2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 a2 0 0 0 ((-1) * g1) g1)
  Z12_b6 : ∀ (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1)
  Z12_b7 : ∀ (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z12_b8 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z12_b9 : ∀ (a2 c2 g0 g1 : K) (hn0 : a2 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 a2 0 0 0 g0 g1)
  Z12_b10 : ∀ (a2 c2 g1 : K) (hn0 : a2 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 a2 0 0 0 ((-1) * g1) g1)
  Z12_b11 : ∀ (a2 g0 g1 : K) (hn0 : a2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : (g0 + ((-1) * g1)) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 a2 0 0 0 g0 g1)
  Z12_b12 : ∀ (a2 g1 : K) (hn0 : a2 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 a2 0 0 0 g1 g1)
  Z12_b13 : ∀ (a2 g1 : K) (hn0 : a2 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 a2 0 0 0 ((-1) * g1) g1)
  Z12_b14 : ∀ (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1)
  Z12_b15 : ∀ (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z12_b16 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z13_b0 : ∀ (a0 a4 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : (g0 + g1) ≠ 0) (hn5 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 g0 g1)
  Z13_b1 : ∀ (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z13_b2 : ∀ (a0 a4 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 g0 g1)
  Z13_b3 : ∀ (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z13_b4 : ∀ (a0 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1)
  Z13_b5 : ∀ (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z13_b6 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z13_b7 : ∀ (a4 c1 g0 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 g0 g1)
  Z13_b8 : ∀ (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z13_b9 : ∀ (a4 g0 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 g0 g1)
  Z13_b10 : ∀ (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z13_b11 : ∀ (c1 g0 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1)
  Z13_b12 : ∀ (c1 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z13_b13 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z14_b0 : ∀ (a0 a4 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : (g0 + g1) ≠ 0) (hn5 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 a4 0 g0 g1)
  Z14_b1 : ∀ (a0 a4 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 a4 0 ((-1) * g1) g1)
  Z14_b2 : ∀ (a0 a4 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 a4 0 g0 g1)
  Z14_b3 : ∀ (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 a4 0 ((-1) * g1) g1)
  Z14_b4 : ∀ (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1)
  Z14_b5 : ∀ (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z14_b6 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z14_b7 : ∀ (a4 c2 g0 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 a4 0 g0 g1)
  Z14_b8 : ∀ (a4 c2 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 a4 0 ((-1) * g1) g1)
  Z14_b9 : ∀ (a4 g0 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : (g0 + ((-1) * g1)) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 a4 0 g0 g1)
  Z14_b10 : ∀ (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 a4 0 g1 g1)
  Z14_b11 : ∀ (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 a4 0 ((-1) * g1) g1)
  Z14_b12 : ∀ (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1)
  Z14_b13 : ∀ (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z14_b14 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z16_b0 : ∀ (a0 a5 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : (g0 + g1) ≠ 0) (hn5 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 ((-1) * a5) a5 g0 g1)
  Z16_b1 : ∀ (a0 a5 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z16_b2 : ∀ (a0 a5 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 ((-1) * a5) a5 g0 g1)
  Z16_b3 : ∀ (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z16_b4 : ∀ (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1)
  Z16_b5 : ∀ (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z16_b6 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z16_b7 : ∀ (a5 c2 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 ((-1) * a5) a5 g0 g1)
  Z16_b8 : ∀ (a5 c2 g1 : K) (hn0 : a5 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z16_b9 : ∀ (a5 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : (g0 + ((-1) * g1)) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 g0 g1)
  Z16_b10 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 g1 g1)
  Z16_b11 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z16_b12 : ∀ (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1)
  Z16_b13 : ∀ (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z16_b14 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z17_b0 : ∀ (a0 a5 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a5) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : (g0 + g1) ≠ 0) (hn5 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 g0 g1)
  Z17_b1 : ∀ (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a5) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z17_b2 : ∀ (a5 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 g0 g1)
  Z17_b3 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z17_b4 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z17_b5 : ∀ (a5 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 g0 g1)
  Z17_b6 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z17_b7 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z18_b0 : ∀ (a0 a5 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : (g0 + g1) ≠ 0) (hn5 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1)
  Z18_b1 : ∀ (a0 a5 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1)
  Z18_b2 : ∀ (a0 a5 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 a5 g0 g1)
  Z18_b3 : ∀ (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1)
  Z18_b4 : ∀ (a0 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1)
  Z18_b5 : ∀ (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z18_b6 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z18_b7 : ∀ (a5 c1 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1)
  Z18_b8 : ∀ (a5 c1 g1 : K) (hn0 : a5 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1)
  Z18_b9 : ∀ (a5 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : (g0 + ((-1) * g1)) ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 a5 g0 g1)
  Z18_b10 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 a5 g1 g1)
  Z18_b11 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1)
  Z18_b12 : ∀ (c1 g0 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1)
  Z18_b13 : ∀ (c1 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z18_b14 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z32_b0 : ∀ (a0 a3 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : (a3 + a4) ≠ 0) (hn4 : a4 ≠ 0) (hn5 : c1 ≠ 0) (hn6 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1)
  Z32_b1 : ∀ (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1)
  Z32_b2 : ∀ (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1)
  Z32_b3 : ∀ (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1)
  Z32_b4 : ∀ (a0 a3 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : (a3 + a4) ≠ 0) (hn4 : a4 ≠ 0) (hn5 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1)
  Z32_b5 : ∀ (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1)
  Z32_b6 : ∀ (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1)
  Z32_b7 : ∀ (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1)
  Z32_b8 : ∀ (a0 a3 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z32_b9 : ∀ (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z32_b10 : ∀ (a0 a3 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z32_b11 : ∀ (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z32_b12 : ∀ (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z32_b13 : ∀ (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z32_b14 : ∀ (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z32_b15 : ∀ (a0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z32_b16 : ∀ (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1)
  Z32_b17 : ∀ (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1)
  Z32_b18 : ∀ (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1)
  Z32_b19 : ∀ (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1)
  Z32_b20 : ∀ (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z32_b21 : ∀ (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z32_b22 : ∀ (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z32_b23 : ∀ (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1)
  Z32_b24 : ∀ (c1 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z32_b25 : ∀ (g1 : K) (hn0 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z35_b0 : ∀ (a0 a3 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : (a3 + ((-1) * a5)) ≠ 0) (hn4 : a5 ≠ 0) (hn5 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b1 : ∀ (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a5)) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b2 : ∀ (a3 a5 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + ((-1) * a5)) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b3 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b4 : ∀ (a0 a3 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z35_b5 : ∀ (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z35_b6 : ∀ (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a5) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b7 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b8 : ∀ (a0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1)
  Z35_b9 : ∀ (a3 a5 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + ((-1) * a5)) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b10 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b11 : ∀ (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1)
  Z35_b12 : ∀ (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1)
  Z35_b13 : ∀ (g1 : K) (hn0 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1)
  Z311_b0 : ∀ (a0 c3 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c3 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0), F (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1)
  Z311_b1 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z311_b2 : ∀ (c3 g0 g1 : K) (hn0 : c3 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1)
  Z311_b3 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)
  Z344_b0 : ∀ (a0 g0 g1 t : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + (g0 * t)) ≠ 0) (hn2 : (a0 + (g0 * t) + (g1 * t)) ≠ 0) (hn3 : (a0 + ((-1) * g0 * t)) ≠ 0) (hn4 : ((a0 * g1) + ((-1) * t * (g0 ^ 2))) ≠ 0) (hn5 : ((a0 * g1) + ((-1) * t * (g0 ^ 2)) + ((-1) * g0 * g1 * t)) ≠ 0) (hn6 : g0 ≠ 0) (hn7 : (g0 + g1) ≠ 0) (hn8 : g1 ≠ 0) (hn9 : t ≠ 0), F (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1)
  Z344_b1 : ∀ (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + (2 * g1)) ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0), F (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1)
  Z344_b2 : ∀ (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((-1) * g1)) ≠ 0) (hn3 : ((g0 ^ 2) + (g1 ^ 2) + (g0 * g1)) ≠ 0) (hn4 : g1 ≠ 0) (hn5 : t ≠ 0), F (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1)
  Z344_b3 : ∀ (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((1 / 2) * g1)) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0), F (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1)
  Z344_b4 : ∀ (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((1 / 2) * g1)) ≠ 0) (hn3 : (g0 + ((-1) * g1)) ≠ 0) (hn4 : g1 ≠ 0) (hn5 : t ≠ 0), F (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1)
  Z344_b5 : ∀ (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0), F (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1)
  Z344_b6 : ∀ (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0), F (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1)
  Z344_b7 : ∀ (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + (2 * g1)) ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0), F (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1)
  Z344_b8 : ∀ (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0), F (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1)
  Z344_b9 : ∀ (a0 g1 t : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * g1 * t)) ≠ 0) (hn2 : g1 ≠ 0) (hn3 : t ≠ 0), F (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1)
  Z344_b10 : ∀ (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0), F (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1)
  Z344_b11 : ∀ (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0), F (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1)
  Z344_b12 : ∀ (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : g1 ≠ 0) (hn3 : t ≠ 0), F (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1)
  Z344_b13 : ∀ (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0), F (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1)
  Z344_b14 : ∀ (g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0), F (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1)


private theorem s01US_dispatch_Z11_b19 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b19 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z11_b18 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b18 c2 g1 hn0 hn1

private theorem s01US_dispatch_Z11_b17 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z11_b19 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z11_b18 F H ν c2 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z11_b17 c2 g0 g1 hz0 hn0 hz1 hn1

private theorem s01US_dispatch_Z11_b16 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b16 c1 g1 hn0 hn1

private theorem s01US_dispatch_Z11_b15 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : c1 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z11_b16 F H ν c1 g1
      hnormChild hn0 hn2
  ·
    rw [hnorm]
    exact H.Z11_b15 c1 g0 g1 hn0 hn1 hz0 hn2

private theorem s01US_dispatch_Z11_b14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b14 c2 g1 hn0 hn1

private theorem s01US_dispatch_Z11_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1))
    (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z11_b14 F H ν c2 g1
      hnormChild hn0 hn2
  ·
    rw [hnorm]
    exact H.Z11_b13 c2 g0 g1 hn0 hn1 hz0 hn2

private theorem s01US_dispatch_Z11_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 c2 g1 : K) (hnorm : ν = (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c1 ≠ 0) (hn1 : (c1 + c2) ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b12 c1 c2 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z11_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1))
    (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b11 c2 g0 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z11_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 c2 g0 g1 : K) (hnorm : ν = (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z11_b17 F H ν c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c2 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c2 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c2 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z11_b15 F H ν c1 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (c1 + c2) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c1 = ((-1) * c2) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c1 = ((-1) * c2) := by
              linear_combination hz2
            _ = 1 * ((-1) * c2) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z11_b13 F H ν c2 g0 g1
          hnormChild hz1 hn0 hn1
      ·
        by_cases hz3 : (g0 + g1) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : g0 = ((-1) * g1) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * g0 = ((-1) * g1) := by
                linear_combination hz3
              _ = 1 * ((-1) * g1) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z11_b12 F H ν c1 c2 g1
            hnormChild hz0 hz2 hz1 hn1
        ·
          by_cases hz4 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) = 0
          · have hlead : ((g0 + g1) : K) ≠ 0 := (by
                have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
                  field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                  <;> ring
                rw [heq]
                exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hz3))
            have hp : c1 = ((-1) * c2 * g0 * (1 / (g0 + g1))) := by
              apply mul_left_cancel₀ hlead
              calc
                (g0 + g1) * c1 = ((-1) * c2 * g0) := by
                  linear_combination hz4
                _ = (g0 + g1) * ((-1) * c2 * g0 * (1 / (g0 + g1))) := by
                  field_simp [hlead]
                  <;> ring
            have hnormChild : ν = (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) := by
              rw [hnorm]
              funext r
              fin_cases r <;> dsimp [s01Nu]
                <;> simp only [hp]
                <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                <;> ring
            exact s01US_dispatch_Z11_b11 F H ν c2 g0 g1
              hnormChild hz1 hn0 hz3 hn1
          ·
            rw [hnorm]
            exact H.Z11_b10 c1 c2 g0 g1 hz0 hz2 hz4 hz1 hn0 hz3 hn1

private theorem s01US_dispatch_Z11_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b9 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z11_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b8 a0 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z11_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z11_b9 F H ν a0 g0 g1
      hnormChild hn0 hn1 hn2
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z11_b8 F H ν a0 c2 g1
        hnormChild hn0 hz0 hn2
    ·
      rw [hnorm]
      exact H.Z11_b7 a0 c2 g0 g1 hn0 hz0 hn1 hz1 hn2

private theorem s01US_dispatch_Z11_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b6 a0 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z11_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z11_b6 F H ν a0 c1 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z11_b5 a0 c1 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z11_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b4 a0 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z11_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z11_b4 F H ν a0 c2 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z11_b3 a0 c2 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z11_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 c2 g1 : K) (hnorm : ν = (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (c1 + c2) ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b2 a0 c1 c2 g1 hn0 hn1 hn2 hn3 hn4

private theorem s01US_dispatch_Z11_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z11_b1 a0 c2 g0 g1 hn0 hn1 hn2 hn3 hn4

private theorem s01US_dispatch_Z11_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 c2 g0 g1 : K) (hnorm : ν = (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z11_b10 F H ν c1 c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c1 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c1 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c1 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z11_b7 F H ν a0 c2 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : c2 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c2 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c2 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z11_b5 F H ν a0 c1 g0 g1
          hnormChild hz0 hz1 hn0 hn1
      ·
        by_cases hz3 : (c1 + c2) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : c1 = ((-1) * c2) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * c1 = ((-1) * c2) := by
                linear_combination hz3
              _ = 1 * ((-1) * c2) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z11_b3 F H ν a0 c2 g0 g1
            hnormChild hz0 hz2 hn0 hn1
        ·
          by_cases hz4 : (g0 + g1) = 0
          · have hlead : (1 : K) ≠ 0 := (by
                have heq : (1 : K) = 1 := by
                  field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                  <;> ring
                rw [heq]
                exact (by norm_num : (1 : K) ≠ 0))
            have hp : g0 = ((-1) * g1) := by
              apply mul_left_cancel₀ hlead
              calc
                1 * g0 = ((-1) * g1) := by
                  linear_combination hz4
                _ = 1 * ((-1) * g1) := by
                  field_simp [hlead]
                  <;> ring
            have hnormChild : ν = (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
              rw [hnorm]
              funext r
              fin_cases r <;> dsimp [s01Nu]
                <;> simp only [hp]
                <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                <;> ring
            exact s01US_dispatch_Z11_b2 F H ν a0 c1 c2 g1
              hnormChild hz0 hz1 hz3 hz2 hn1
          ·
            by_cases hz5 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) = 0
            · have hlead : ((g0 + g1) : K) ≠ 0 := (by
                  have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
                    field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4]
                    <;> ring
                  rw [heq]
                  exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hz4))
              have hp : c1 = ((-1) * c2 * g0 * (1 / (g0 + g1))) := by
                apply mul_left_cancel₀ hlead
                calc
                  (g0 + g1) * c1 = ((-1) * c2 * g0) := by
                    linear_combination hz5
                  _ = (g0 + g1) * ((-1) * c2 * g0 * (1 / (g0 + g1))) := by
                    field_simp [hlead]
                    <;> ring
              have hnormChild : ν = (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) := by
                rw [hnorm]
                funext r
                fin_cases r <;> dsimp [s01Nu]
                  <;> simp only [hp]
                  <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4]
                  <;> ring
              exact s01US_dispatch_Z11_b1 F H ν a0 c2 g0 g1
                hnormChild hz0 hz2 hn0 hz4 hn1
            ·
              rw [hnorm]
              exact H.Z11_b0 a0 c1 c2 g0 g1 hz0 hz1 hz3 hz5 hz2 hn0 hz4 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z11. -/
theorem s01US_dispatch_Z11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 c1 c2 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) :=
  s01US_dispatch_Z11_b0 F H _ a0 c1 c2 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z12_b16 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b16 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z12_b15 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b15 c2 g1 hn0 hn1

private theorem s01US_dispatch_Z12_b14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z12_b16 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z12_b15 F H ν c2 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z12_b14 c2 g0 g1 hz0 hn0 hz1 hn1

private theorem s01US_dispatch_Z12_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a2 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 a2 0 0 0 ((-1) * g1) g1))
    (hn0 : a2 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b13 a2 g1 hn0 hn1

private theorem s01US_dispatch_Z12_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a2 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 a2 0 0 0 g1 g1))
    (hn0 : a2 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b12 a2 g1 hn0 hn1

private theorem s01US_dispatch_Z12_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a2 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 a2 0 0 0 g0 g1))
    (hn0 : a2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 a2 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z12_b13 F H ν a2 g1
      hnormChild hn0 hn2
  ·
    by_cases hz1 : (g0 + ((-1) * g1)) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = g1 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = g1 := by
            linear_combination hz1
          _ = 1 * g1 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 a2 0 0 0 g1 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z12_b12 F H ν a2 g1
        hnormChild hn0 hn2
    ·
      rw [hnorm]
      exact H.Z12_b11 a2 g0 g1 hn0 hn1 hz0 hz1 hn2

private theorem s01US_dispatch_Z12_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a2 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 a2 0 0 0 ((-1) * g1) g1))
    (hn0 : a2 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b10 a2 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z12_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a2 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 a2 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z12_b14 F H ν c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c2 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c2 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c2 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 a2 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z12_b11 F H ν a2 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (g0 + g1) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : g0 = ((-1) * g1) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * g0 = ((-1) * g1) := by
              linear_combination hz2
            _ = 1 * ((-1) * g1) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 a2 0 0 0 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z12_b10 F H ν a2 c2 g1
          hnormChild hz0 hz1 hn1
      ·
        rw [hnorm]
        exact H.Z12_b9 a2 c2 g0 g1 hz0 hz1 hn0 hz2 hn1

private theorem s01US_dispatch_Z12_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b8 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z12_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b7 a0 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z12_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z12_b8 F H ν a0 g0 g1
      hnormChild hn0 hn1 hn2
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z12_b7 F H ν a0 c2 g1
        hnormChild hn0 hz0 hn2
    ·
      rw [hnorm]
      exact H.Z12_b6 a0 c2 g0 g1 hn0 hz0 hn1 hz1 hn2

private theorem s01US_dispatch_Z12_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a2 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 a2 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b5 a0 a2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z12_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a2 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 a2 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : a2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 a2 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z12_b5 F H ν a0 a2 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z12_b4 a0 a2 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z12_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a2 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 ((-1) * a2) 0 a2 0 0 0 ((-1) * g1) g1))
    (hn0 : a2 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b3 a2 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z12_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a2 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 ((-1) * a2) 0 a2 0 0 0 g0 g1))
    (hn0 : a2 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 ((-1) * a2) 0 a2 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z12_b3 F H ν a2 c2 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z12_b2 a2 c2 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z12_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a2 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 a2 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : (a0 + a2) ≠ 0) (hn2 : a2 ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z12_b1 a0 a2 c2 g1 hn0 hn1 hn2 hn3 hn4

private theorem s01US_dispatch_Z12_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a2 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 a2 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 a2 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z12_b9 F H ν a2 c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : a2 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a2 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a2 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z12_b6 F H ν a0 c2 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : c2 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c2 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c2 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 a2 0 0 0 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z12_b4 F H ν a0 a2 g0 g1
          hnormChild hz0 hz1 hn0 hn1
      ·
        by_cases hz3 : (a0 + a2) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : a0 = ((-1) * a2) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * a0 = ((-1) * a2) := by
                linear_combination hz3
              _ = 1 * ((-1) * a2) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 ((-1) * a2) 0 a2 0 0 0 g0 g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z12_b2 F H ν a2 c2 g0 g1
            hnormChild hz1 hz2 hn0 hn1
        ·
          by_cases hz4 : (g0 + g1) = 0
          · have hlead : (1 : K) ≠ 0 := (by
                have heq : (1 : K) = 1 := by
                  field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                  <;> ring
                rw [heq]
                exact (by norm_num : (1 : K) ≠ 0))
            have hp : g0 = ((-1) * g1) := by
              apply mul_left_cancel₀ hlead
              calc
                1 * g0 = ((-1) * g1) := by
                  linear_combination hz4
                _ = 1 * ((-1) * g1) := by
                  field_simp [hlead]
                  <;> ring
            have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 a2 0 0 0 ((-1) * g1) g1) := by
              rw [hnorm]
              funext r
              fin_cases r <;> dsimp [s01Nu]
                <;> simp only [hp]
                <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                <;> ring
            exact s01US_dispatch_Z12_b1 F H ν a0 a2 c2 g1
              hnormChild hz0 hz3 hz1 hz2 hn1
          ·
            rw [hnorm]
            exact H.Z12_b0 a0 a2 c2 g0 g1 hz0 hz3 hz1 hz2 hn0 hz4 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z12. -/
theorem s01US_dispatch_Z12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a2 c2 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu 0 ((-1) * c2) c2 0 a0 0 a2 0 0 0 g0 g1) :=
  s01US_dispatch_Z12_b0 F H _ a0 a2 c2 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z13_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b13 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z13_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b12 c1 g1 hn0 hn1

private theorem s01US_dispatch_Z13_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z13_b13 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z13_b12 F H ν c1 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z13_b11 c1 g0 g1 hz0 hn0 hz1 hn1

private theorem s01US_dispatch_Z13_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b10 a4 g1 hn0 hn1

private theorem s01US_dispatch_Z13_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 g0 g1))
    (hn0 : a4 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z13_b10 F H ν a4 g1
      hnormChild hn0 hn2
  ·
    rw [hnorm]
    exact H.Z13_b9 a4 g0 g1 hn0 hn1 hz0 hn2

private theorem s01US_dispatch_Z13_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b8 a4 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z13_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a4 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a4 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a4 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z13_b11 F H ν c1 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c1 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c1 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c1 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z13_b9 F H ν a4 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (g0 + g1) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : g0 = ((-1) * g1) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * g0 = ((-1) * g1) := by
              linear_combination hz2
            _ = 1 * ((-1) * g1) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z13_b8 F H ν a4 c1 g1
          hnormChild hz0 hz1 hn1
      ·
        rw [hnorm]
        exact H.Z13_b7 a4 c1 g0 g1 hz0 hz1 hn0 hz2 hn1

private theorem s01US_dispatch_Z13_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b6 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z13_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b5 a0 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z13_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z13_b6 F H ν a0 g0 g1
      hnormChild hn0 hn1 hn2
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z13_b5 F H ν a0 c1 g1
        hnormChild hn0 hz0 hn2
    ·
      rw [hnorm]
      exact H.Z13_b4 a0 c1 g0 g1 hn0 hz0 hn1 hz1 hn2

private theorem s01US_dispatch_Z13_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b3 a0 a4 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z13_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z13_b3 F H ν a0 a4 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z13_b2 a0 a4 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z13_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z13_b1 a0 a4 c1 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z13_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z13_b7 F H ν a4 c1 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : a4 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a4 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a4 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z13_b4 F H ν a0 c1 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : c1 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c1 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c1 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z13_b2 F H ν a0 a4 g0 g1
          hnormChild hz0 hz1 hn0 hn1
      ·
        by_cases hz3 : (g0 + g1) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : g0 = ((-1) * g1) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * g0 = ((-1) * g1) := by
                linear_combination hz3
              _ = 1 * ((-1) * g1) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z13_b1 F H ν a0 a4 c1 g1
            hnormChild hz0 hz1 hz2 hn1
        ·
          rw [hnorm]
          exact H.Z13_b0 a0 a4 c1 g0 g1 hz0 hz1 hz2 hn0 hz3 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z13. -/
theorem s01US_dispatch_Z13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a4 c1 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 g0 g1) :=
  s01US_dispatch_Z13_b0 F H _ a0 a4 c1 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z14_b14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b14 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z14_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b13 c2 g1 hn0 hn1

private theorem s01US_dispatch_Z14_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z14_b14 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z14_b13 F H ν c2 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z14_b12 c2 g0 g1 hz0 hn0 hz1 hn1

private theorem s01US_dispatch_Z14_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b11 a4 g1 hn0 hn1

private theorem s01US_dispatch_Z14_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 a4 0 g1 g1))
    (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b10 a4 g1 hn0 hn1

private theorem s01US_dispatch_Z14_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 a4 0 g0 g1))
    (hn0 : a4 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z14_b11 F H ν a4 g1
      hnormChild hn0 hn2
  ·
    by_cases hz1 : (g0 + ((-1) * g1)) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = g1 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = g1 := by
            linear_combination hz1
          _ = 1 * g1 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 a4 0 g1 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z14_b10 F H ν a4 g1
        hnormChild hn0 hn2
    ·
      rw [hnorm]
      exact H.Z14_b9 a4 g0 g1 hn0 hn1 hz0 hz1 hn2

private theorem s01US_dispatch_Z14_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 c2 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b8 a4 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z14_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 a4 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a4 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a4 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a4 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z14_b12 F H ν c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c2 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c2 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c2 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 a4 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z14_b9 F H ν a4 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (g0 + g1) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : g0 = ((-1) * g1) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * g0 = ((-1) * g1) := by
              linear_combination hz2
            _ = 1 * ((-1) * g1) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 a4 0 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z14_b8 F H ν a4 c2 g1
          hnormChild hz0 hz1 hn1
      ·
        rw [hnorm]
        exact H.Z14_b7 a4 c2 g0 g1 hz0 hz1 hn0 hz2 hn1

private theorem s01US_dispatch_Z14_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b6 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z14_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b5 a0 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z14_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z14_b6 F H ν a0 g0 g1
      hnormChild hn0 hn1 hn2
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z14_b5 F H ν a0 c2 g1
        hnormChild hn0 hz0 hn2
    ·
      rw [hnorm]
      exact H.Z14_b4 a0 c2 g0 g1 hn0 hz0 hn1 hz1 hn2

private theorem s01US_dispatch_Z14_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b3 a0 a4 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z14_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 a4 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z14_b3 F H ν a0 a4 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z14_b2 a0 a4 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z14_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 c2 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z14_b1 a0 a4 c2 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z14_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 c2 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 a4 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 a4 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z14_b7 F H ν a4 c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : a4 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a4 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a4 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z14_b4 F H ν a0 c2 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : c2 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c2 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c2 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 a4 0 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z14_b2 F H ν a0 a4 g0 g1
          hnormChild hz0 hz1 hn0 hn1
      ·
        by_cases hz3 : (g0 + g1) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : g0 = ((-1) * g1) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * g0 = ((-1) * g1) := by
                linear_combination hz3
              _ = 1 * ((-1) * g1) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 a4 0 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z14_b1 F H ν a0 a4 c2 g1
            hnormChild hz0 hz1 hz2 hn1
        ·
          rw [hnorm]
          exact H.Z14_b0 a0 a4 c2 g0 g1 hz0 hz1 hz2 hn0 hz3 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z14. -/
theorem s01US_dispatch_Z14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a4 c2 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 a4 0 g0 g1) :=
  s01US_dispatch_Z14_b0 F H _ a0 a4 c2 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z16_b14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b14 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z16_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b13 c2 g1 hn0 hn1

private theorem s01US_dispatch_Z16_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z16_b14 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z16_b13 F H ν c2 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z16_b12 c2 g0 g1 hz0 hn0 hz1 hn1

private theorem s01US_dispatch_Z16_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b11 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z16_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 g1 g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b10 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z16_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 g0 g1))
    (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z16_b11 F H ν a5 g1
      hnormChild hn0 hn2
  ·
    by_cases hz1 : (g0 + ((-1) * g1)) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = g1 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = g1 := by
            linear_combination hz1
          _ = 1 * g1 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 g1 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z16_b10 F H ν a5 g1
        hnormChild hn0 hn2
    ·
      rw [hnorm]
      exact H.Z16_b9 a5 g0 g1 hn0 hn1 hz0 hz1 hn2

private theorem s01US_dispatch_Z16_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b8 a5 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z16_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 ((-1) * a5) a5 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a5 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a5 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a5 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z16_b12 F H ν c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c2 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c2 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c2 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 ((-1) * a5) a5 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z16_b9 F H ν a5 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (g0 + g1) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : g0 = ((-1) * g1) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * g0 = ((-1) * g1) := by
              linear_combination hz2
            _ = 1 * ((-1) * g1) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z16_b8 F H ν a5 c2 g1
          hnormChild hz0 hz1 hn1
      ·
        rw [hnorm]
        exact H.Z16_b7 a5 c2 g0 g1 hz0 hz1 hn0 hz2 hn1

private theorem s01US_dispatch_Z16_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b6 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z16_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b5 a0 c2 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z16_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c2 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c2 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c2 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z16_b6 F H ν a0 g0 g1
      hnormChild hn0 hn1 hn2
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z16_b5 F H ν a0 c2 g1
        hnormChild hn0 hz0 hn2
    ·
      rw [hnorm]
      exact H.Z16_b4 a0 c2 g0 g1 hn0 hz0 hn1 hz1 hn2

private theorem s01US_dispatch_Z16_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b3 a0 a5 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z16_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 ((-1) * a5) a5 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z16_b3 F H ν a0 a5 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z16_b2 a0 a5 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z16_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 c2 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z16_b1 a0 a5 c2 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z16_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 c2 g0 g1 : K) (hnorm : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 ((-1) * a5) a5 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 ((-1) * a5) a5 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z16_b7 F H ν a5 c2 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : a5 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a5 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a5 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z16_b4 F H ν a0 c2 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : c2 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c2 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c2 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 ((-1) * a5) a5 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z16_b2 F H ν a0 a5 g0 g1
          hnormChild hz0 hz1 hn0 hn1
      ·
        by_cases hz3 : (g0 + g1) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : g0 = ((-1) * g1) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * g0 = ((-1) * g1) := by
                linear_combination hz3
              _ = 1 * ((-1) * g1) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z16_b1 F H ν a0 a5 c2 g1
            hnormChild hz0 hz1 hz2 hn1
        ·
          rw [hnorm]
          exact H.Z16_b0 a0 a5 c2 g0 g1 hz0 hz1 hz2 hn0 hz3 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z16. -/
theorem s01US_dispatch_Z16 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a5 c2 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 ((-1) * a5) a5 g0 g1) :=
  s01US_dispatch_Z16_b0 F H _ a0 a5 c2 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z17_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z17_b7 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z17_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z17_b6 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z17_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a5 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a5 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a5 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z17_b7 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z17_b6 F H ν a5 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z17_b5 a5 g0 g1 hz0 hn0 hz1 hn1

private theorem s01US_dispatch_Z17_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z17_b4 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z17_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z17_b3 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z17_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 g0 g1))
    (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z17_b3 F H ν a5 g1
      hnormChild hn0 hn2
  ·
    rw [hnorm]
    exact H.Z17_b2 a5 g0 g1 hn0 hn1 hz0 hn2

private theorem s01US_dispatch_Z17_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : (a0 + a5) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z17_b1 a0 a5 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z17_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z17_b5 F H ν a5 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : a5 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a5 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a5 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z17_b4 F H ν a0 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (a0 + a5) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : a0 = ((-1) * a5) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * a0 = ((-1) * a5) := by
              linear_combination hz2
            _ = 1 * ((-1) * a5) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z17_b2 F H ν a5 g0 g1
          hnormChild hz1 hn0 hn1
      ·
        by_cases hz3 : (g0 + g1) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : g0 = ((-1) * g1) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * g0 = ((-1) * g1) := by
                linear_combination hz3
              _ = 1 * ((-1) * g1) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z17_b1 F H ν a0 a5 g1
            hnormChild hz0 hz2 hz1 hn1
        ·
          rw [hnorm]
          exact H.Z17_b0 a0 a5 g0 g1 hz0 hz2 hz1 hn0 hz3 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z17. -/
theorem s01US_dispatch_Z17 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a5 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 g0 g1) :=
  s01US_dispatch_Z17_b0 F H _ a0 a5 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z18_b14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b14 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z18_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b13 c1 g1 hn0 hn1

private theorem s01US_dispatch_Z18_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z18_b14 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z18_b13 F H ν c1 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z18_b12 c1 g0 g1 hz0 hn0 hz1 hn1

private theorem s01US_dispatch_Z18_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b11 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z18_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 a5 g1 g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b10 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z18_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 a5 g0 g1))
    (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z18_b11 F H ν a5 g1
      hnormChild hn0 hn2
  ·
    by_cases hz1 : (g0 + ((-1) * g1)) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = g1 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = g1 := by
            linear_combination hz1
          _ = 1 * g1 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 a5 g1 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z18_b10 F H ν a5 g1
        hnormChild hn0 hn2
    ·
      rw [hnorm]
      exact H.Z18_b9 a5 g0 g1 hn0 hn1 hz0 hz1 hn2

private theorem s01US_dispatch_Z18_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b8 a5 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z18_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a5 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a5 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a5 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z18_b12 F H ν c1 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c1 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c1 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c1 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 a5 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z18_b9 F H ν a5 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (g0 + g1) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : g0 = ((-1) * g1) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * g0 = ((-1) * g1) := by
              linear_combination hz2
            _ = 1 * ((-1) * g1) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z18_b8 F H ν a5 c1 g1
          hnormChild hz0 hz1 hn1
      ·
        rw [hnorm]
        exact H.Z18_b7 a5 c1 g0 g1 hz0 hz1 hn0 hz2 hn1

private theorem s01US_dispatch_Z18_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b6 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z18_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b5 a0 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z18_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z18_b6 F H ν a0 g0 g1
      hnormChild hn0 hn1 hn2
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z18_b5 F H ν a0 c1 g1
        hnormChild hn0 hz0 hn2
    ·
      rw [hnorm]
      exact H.Z18_b4 a0 c1 g0 g1 hn0 hz0 hn1 hz1 hn2

private theorem s01US_dispatch_Z18_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b3 a0 a5 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z18_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 a5 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + g1) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-1) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-1) * g1) := by
          linear_combination hz0
        _ = 1 * ((-1) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z18_b3 F H ν a0 a5 g1
      hnormChild hn0 hn1 hn3
  ·
    rw [hnorm]
    exact H.Z18_b2 a0 a5 g0 g1 hn0 hn1 hn2 hz0 hn3

private theorem s01US_dispatch_Z18_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z18_b1 a0 a5 c1 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z18_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 c1 g0 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z18_b7 F H ν a5 c1 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : a5 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a5 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a5 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z18_b4 F H ν a0 c1 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : c1 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c1 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c1 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 a5 g0 g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z18_b2 F H ν a0 a5 g0 g1
          hnormChild hz0 hz1 hn0 hn1
      ·
        by_cases hz3 : (g0 + g1) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : g0 = ((-1) * g1) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * g0 = ((-1) * g1) := by
                linear_combination hz3
              _ = 1 * ((-1) * g1) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z18_b1 F H ν a0 a5 c1 g1
            hnormChild hz0 hz1 hz2 hn1
        ·
          rw [hnorm]
          exact H.Z18_b0 a0 a5 c1 g0 g1 hz0 hz1 hz2 hn0 hz3 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z18. -/
theorem s01US_dispatch_Z18 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a5 c1 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1) :=
  s01US_dispatch_Z18_b0 F H _ a0 a5 c1 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z32_b25 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b25 g1 hn0

private theorem s01US_dispatch_Z32_b24 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0]
        <;> ring
    exact s01US_dispatch_Z32_b25 F H ν g1
      hnormChild hn0
  ·
    rw [hnorm]
    exact H.Z32_b24 c1 g1 hz0 hn0

private theorem s01US_dispatch_Z32_b23 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b23 a4 g1 hn0 hn1

private theorem s01US_dispatch_Z32_b22 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a4 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a4 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a4 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0]
        <;> ring
    exact s01US_dispatch_Z32_b24 F H ν c1 g1
      hnormChild hn0
  ·
    by_cases hz1 : c1 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c1 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c1 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hz0]
          <;> ring
      exact s01US_dispatch_Z32_b23 F H ν a4 g1
        hnormChild hz0 hn0
    ·
      rw [hnorm]
      exact H.Z32_b22 a4 c1 g1 hz0 hz1 hn0

private theorem s01US_dispatch_Z32_b21 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b21 a3 g1 hn0 hn1

private theorem s01US_dispatch_Z32_b20 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z32_b21 F H ν a3 g1
      hnormChild hn0 hn1
  ·
    rw [hnorm]
    exact H.Z32_b20 a3 c1 g1 hn0 hz0 hn1

private theorem s01US_dispatch_Z32_b19 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b19 a4 g1 hn0 hn1

private theorem s01US_dispatch_Z32_b18 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a3 + a4) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a3 = ((-1) * a4) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a3 = ((-1) * a4) := by
          linear_combination hz0
        _ = 1 * ((-1) * a4) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z32_b19 F H ν a4 g1
      hnormChild hn1 hn2
  ·
    rw [hnorm]
    exact H.Z32_b18 a3 a4 g1 hn0 hz0 hn1 hn2

private theorem s01US_dispatch_Z32_b17 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b17 a4 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z32_b16 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a3 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a3 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a3 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0]
        <;> ring
    exact s01US_dispatch_Z32_b22 F H ν a4 c1 g1
      hnormChild hn0
  ·
    by_cases hz1 : a4 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a4 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a4 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hz0]
          <;> ring
      exact s01US_dispatch_Z32_b20 F H ν a3 c1 g1
        hnormChild hz0 hn0
    ·
      by_cases hz2 : c1 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : c1 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * c1 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z32_b18 F H ν a3 a4 g1
          hnormChild hz0 hz1 hn0
      ·
        by_cases hz3 : (a3 + a4) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : a3 = ((-1) * a4) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * a3 = ((-1) * a4) := by
                linear_combination hz3
              _ = 1 * ((-1) * a4) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z32_b17 F H ν a4 c1 g1
            hnormChild hz1 hz2 hn0
        ·
          rw [hnorm]
          exact H.Z32_b16 a3 a4 c1 g1 hz0 hz3 hz1 hz2 hn0

private theorem s01US_dispatch_Z32_b15 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b15 a0 g1 hn0 hn1

private theorem s01US_dispatch_Z32_b14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z32_b15 F H ν a0 g1
      hnormChild hn0 hn1
  ·
    rw [hnorm]
    exact H.Z32_b14 a0 c1 g1 hn0 hz0 hn1

private theorem s01US_dispatch_Z32_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b13 a0 a4 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z32_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a4 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a4 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a4 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z32_b14 F H ν a0 c1 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c1 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c1 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c1 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z32_b13 F H ν a0 a4 g1
        hnormChild hn0 hz0 hn1
    ·
      rw [hnorm]
      exact H.Z32_b12 a0 a4 c1 g1 hn0 hz0 hz1 hn1

private theorem s01US_dispatch_Z32_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b11 a3 g1 hn0 hn1

private theorem s01US_dispatch_Z32_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a3 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a0 + ((-1) * a3)) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = a3 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = a3 := by
          linear_combination hz0
        _ = 1 * a3 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z32_b11 F H ν a3 g1
      hnormChild hn1 hn2
  ·
    rw [hnorm]
    exact H.Z32_b10 a0 a3 g1 hn0 hz0 hn1 hn2

private theorem s01US_dispatch_Z32_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b9 a3 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z32_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a3 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c1 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c1 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c1 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z32_b10 F H ν a0 a3 g1
      hnormChild hn0 hn1 hn2
  ·
    by_cases hz1 : (a0 + ((-1) * a3)) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a0 = a3 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a0 = a3 := by
            linear_combination hz1
          _ = 1 * a3 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hz0]
          <;> ring
      exact s01US_dispatch_Z32_b9 F H ν a3 c1 g1
        hnormChild hn1 hz0 hn2
    ·
      rw [hnorm]
      exact H.Z32_b8 a0 a3 c1 g1 hn0 hz1 hn1 hz0 hn2

private theorem s01US_dispatch_Z32_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b7 a4 g1 hn0 hn1

private theorem s01US_dispatch_Z32_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a3 + a4) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a3 = ((-1) * a4) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a3 = ((-1) * a4) := by
          linear_combination hz0
        _ = 1 * ((-1) * a4) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z32_b7 F H ν a4 g1
      hnormChild hn1 hn2
  ·
    rw [hnorm]
    exact H.Z32_b6 a3 a4 g1 hn0 hz0 hn1 hn2

private theorem s01US_dispatch_Z32_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b5 a0 a4 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z32_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a3 a4 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a0 + ((-1) * a3)) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = a3 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = a3 := by
          linear_combination hz0
        _ = 1 * a3 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z32_b6 F H ν a3 a4 g1
      hnormChild hn1 hn2 hn3
  ·
    by_cases hz1 : (a3 + a4) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hn3, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a3 = ((-1) * a4) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a3 = ((-1) * a4) := by
            linear_combination hz1
          _ = 1 * ((-1) * a4) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hn3, hz0]
          <;> ring
      have hc1 : ((a0 + a4) : K) ≠ 0 := by
        intro hu
        apply hz0
        calc
          (a0 + ((-1) * a3)) = (a0 + a4) * 1 := by
            simp only [hp]
            field_simp [hn0, hn1, hn2, hn3, hz0]
            <;> ring
          _ = 0 := by rw [hu, zero_mul]
      exact s01US_dispatch_Z32_b5 F H ν a0 a4 g1
        hnormChild hn0 hc1 hn2 hn3
    ·
      rw [hnorm]
      exact H.Z32_b4 a0 a3 a4 g1 hn0 hz0 hn1 hz1 hn2 hn3

private theorem s01US_dispatch_Z32_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1))
    (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b3 a4 c1 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z32_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a3 + a4) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a3 = ((-1) * a4) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a3 = ((-1) * a4) := by
          linear_combination hz0
        _ = 1 * ((-1) * a4) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z32_b3 F H ν a4 c1 g1
      hnormChild hn1 hn2 hn3
  ·
    rw [hnorm]
    exact H.Z32_b2 a3 a4 c1 g1 hn0 hz0 hn1 hn2 hn3

private theorem s01US_dispatch_Z32_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z32_b1 a0 a4 c1 g1 hn0 hn1 hn2 hn3 hn4

private theorem s01US_dispatch_Z32_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a3 a4 c1 g1 : K) (hnorm : ν = (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0]
        <;> ring
    exact s01US_dispatch_Z32_b16 F H ν a3 a4 c1 g1
      hnormChild hn0
  ·
    by_cases hz1 : a3 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a3 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a3 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hz0]
          <;> ring
      exact s01US_dispatch_Z32_b12 F H ν a0 a4 c1 g1
        hnormChild hz0 hn0
    ·
      by_cases hz2 : a4 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : a4 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * a4 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z32_b8 F H ν a0 a3 c1 g1
          hnormChild hz0 hz1 hn0
      ·
        by_cases hz3 : c1 = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : c1 = 0 := by
            apply mul_left_cancel₀ hlead
            calc
              1 * c1 = 0 := by
                linear_combination hz3
              _ = 1 * 0 := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z32_b4 F H ν a0 a3 a4 g1
            hnormChild hz0 hz1 hz2 hn0
        ·
          by_cases hz4 : (a0 + ((-1) * a3)) = 0
          · have hlead : (1 : K) ≠ 0 := (by
                have heq : (1 : K) = 1 := by
                  field_simp [hn0, hz0, hz1, hz2, hz3]
                  <;> ring
                rw [heq]
                exact (by norm_num : (1 : K) ≠ 0))
            have hp : a0 = a3 := by
              apply mul_left_cancel₀ hlead
              calc
                1 * a0 = a3 := by
                  linear_combination hz4
                _ = 1 * a3 := by
                  field_simp [hlead]
                  <;> ring
            have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
              rw [hnorm]
              funext r
              fin_cases r <;> dsimp [s01Nu]
                <;> simp only [hp]
                <;> field_simp [hn0, hz0, hz1, hz2, hz3]
                <;> ring
            exact s01US_dispatch_Z32_b2 F H ν a3 a4 c1 g1
              hnormChild hz1 hz2 hz3 hn0
          ·
            by_cases hz5 : (a3 + a4) = 0
            · have hlead : (1 : K) ≠ 0 := (by
                  have heq : (1 : K) = 1 := by
                    field_simp [hn0, hz0, hz1, hz2, hz3, hz4]
                    <;> ring
                  rw [heq]
                  exact (by norm_num : (1 : K) ≠ 0))
              have hp : a3 = ((-1) * a4) := by
                apply mul_left_cancel₀ hlead
                calc
                  1 * a3 = ((-1) * a4) := by
                    linear_combination hz5
                  _ = 1 * ((-1) * a4) := by
                    field_simp [hlead]
                    <;> ring
              have hnormChild : ν = (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
                rw [hnorm]
                funext r
                fin_cases r <;> dsimp [s01Nu]
                  <;> simp only [hp]
                  <;> field_simp [hn0, hz0, hz1, hz2, hz3, hz4]
                  <;> ring
              have hc1 : ((a0 + a4) : K) ≠ 0 := by
                intro hu
                apply hz4
                calc
                  (a0 + ((-1) * a3)) = (a0 + a4) * 1 := by
                    simp only [hp]
                    field_simp [hn0, hz0, hz1, hz2, hz3, hz4]
                    <;> ring
                  _ = 0 := by rw [hu, zero_mul]
              exact s01US_dispatch_Z32_b1 F H ν a0 a4 c1 g1
                hnormChild hz0 hc1 hz2 hz3 hn0
            ·
              rw [hnorm]
              exact H.Z32_b0 a0 a3 a4 c1 g1 hz0 hz4 hz1 hz5 hz2 hz3 hn0

/-- Exhaustive eliminator for the root parametrization of leaf Z32. -/
theorem s01US_dispatch_Z32 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a3 a4 c1 g1 : K) (hn0 : g1 ≠ 0) :
    F (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) :=
  s01US_dispatch_Z32_b0 F H _ a0 a3 a4 c1 g1 rfl hn0

private theorem s01US_dispatch_Z35_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b13 g1 hn0

private theorem s01US_dispatch_Z35_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a5 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a5 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a5 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0]
        <;> ring
    exact s01US_dispatch_Z35_b13 F H ν g1
      hnormChild hn0
  ·
    rw [hnorm]
    exact H.Z35_b12 a5 g1 hz0 hn0

private theorem s01US_dispatch_Z35_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b11 a3 g1 hn0 hn1

private theorem s01US_dispatch_Z35_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b10 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z35_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a3 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a3 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a3 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0]
        <;> ring
    exact s01US_dispatch_Z35_b12 F H ν a5 g1
      hnormChild hn0
  ·
    by_cases hz1 : a5 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a5 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a5 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hz0]
          <;> ring
      exact s01US_dispatch_Z35_b11 F H ν a3 g1
        hnormChild hz0 hn0
    ·
      by_cases hz2 : (a3 + ((-1) * a5)) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : a3 = a5 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * a3 = a5 := by
              linear_combination hz2
            _ = 1 * a5 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z35_b10 F H ν a5 g1
          hnormChild hz1 hn0
      ·
        rw [hnorm]
        exact H.Z35_b9 a3 a5 g1 hz0 hz2 hz1 hn0

private theorem s01US_dispatch_Z35_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b8 a0 g1 hn0 hn1

private theorem s01US_dispatch_Z35_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b7 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z35_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a5 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a5 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a5 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z35_b8 F H ν a0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (a0 + a5) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a0 = ((-1) * a5) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a0 = ((-1) * a5) := by
            linear_combination hz1
          _ = 1 * ((-1) * a5) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z35_b7 F H ν a5 g1
        hnormChild hz0 hn1
    ·
      rw [hnorm]
      exact H.Z35_b6 a0 a5 g1 hn0 hz1 hz0 hn1

private theorem s01US_dispatch_Z35_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b5 a3 g1 hn0 hn1

private theorem s01US_dispatch_Z35_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a3 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a0 + ((-1) * a3)) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = a3 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = a3 := by
          linear_combination hz0
        _ = 1 * a3 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z35_b5 F H ν a3 g1
      hnormChild hn1 hn2
  ·
    rw [hnorm]
    exact H.Z35_b4 a0 a3 g1 hn0 hz0 hn1 hn2

private theorem s01US_dispatch_Z35_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b3 a5 g1 hn0 hn1

private theorem s01US_dispatch_Z35_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a3 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a3 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a3 + ((-1) * a5)) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a3 = a5 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a3 = a5 := by
          linear_combination hz0
        _ = 1 * a5 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z35_b3 F H ν a5 g1
      hnormChild hn1 hn2
  ·
    rw [hnorm]
    exact H.Z35_b2 a3 a5 g1 hn0 hz0 hn1 hn2

private theorem s01US_dispatch_Z35_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a5)) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z35_b1 a0 a5 g1 hn0 hn1 hn2 hn3

private theorem s01US_dispatch_Z35_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 a3 a5 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0]
        <;> ring
    exact s01US_dispatch_Z35_b9 F H ν a3 a5 g1
      hnormChild hn0
  ·
    by_cases hz1 : a3 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : a3 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * a3 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hz0]
          <;> ring
      exact s01US_dispatch_Z35_b6 F H ν a0 a5 g1
        hnormChild hz0 hn0
    ·
      by_cases hz2 : a5 = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : a5 = 0 := by
          apply mul_left_cancel₀ hlead
          calc
            1 * a5 = 0 := by
              linear_combination hz2
            _ = 1 * 0 := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z35_b4 F H ν a0 a3 g1
          hnormChild hz0 hz1 hn0
      ·
        by_cases hz3 : (a0 + ((-1) * a3)) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : a0 = a3 := by
            apply mul_left_cancel₀ hlead
            calc
              1 * a0 = a3 := by
                linear_combination hz3
              _ = 1 * a3 := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z35_b2 F H ν a3 a5 g1
            hnormChild hz1 hz2 hn0
        ·
          by_cases hz4 : (a3 + ((-1) * a5)) = 0
          · have hlead : (1 : K) ≠ 0 := (by
                have heq : (1 : K) = 1 := by
                  field_simp [hn0, hz0, hz1, hz2, hz3]
                  <;> ring
                rw [heq]
                exact (by norm_num : (1 : K) ≠ 0))
            have hp : a3 = a5 := by
              apply mul_left_cancel₀ hlead
              calc
                1 * a3 = a5 := by
                  linear_combination hz4
                _ = 1 * a5 := by
                  field_simp [hlead]
                  <;> ring
            have hnormChild : ν = (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) := by
              rw [hnorm]
              funext r
              fin_cases r <;> dsimp [s01Nu]
                <;> simp only [hp]
                <;> field_simp [hn0, hz0, hz1, hz2, hz3]
                <;> ring
            have hc1 : ((a0 + ((-1) * a5)) : K) ≠ 0 := by
              intro hu
              apply hz3
              calc
                (a0 + ((-1) * a3)) = (a0 + ((-1) * a5)) * 1 := by
                  simp only [hp]
                  field_simp [hn0, hz0, hz1, hz2, hz3]
                  <;> ring
                _ = 0 := by rw [hu, zero_mul]
            exact s01US_dispatch_Z35_b1 F H ν a0 a5 g1
              hnormChild hz0 hc1 hz2 hn0
          ·
            rw [hnorm]
            exact H.Z35_b0 a0 a3 a5 g1 hz0 hz3 hz1 hz4 hz2 hn0

/-- Exhaustive eliminator for the root parametrization of leaf Z35. -/
theorem s01US_dispatch_Z35 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 a3 a5 g1 : K) (hn0 : g1 ≠ 0) :
    F (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) :=
  s01US_dispatch_Z35_b0 F H _ a0 a3 a5 g1 rfl hn0

private theorem s01US_dispatch_Z311_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z311_b3 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z311_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (c3 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : c3 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : c3 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * c3 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z311_b3 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    rw [hnorm]
    exact H.Z311_b2 c3 g0 g1 hz0 hn0 hn1

private theorem s01US_dispatch_Z311_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z311_b1 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z311_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 c3 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z311_b2 F H ν c3 g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : c3 = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : c3 = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * c3 = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z311_b1 F H ν a0 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      rw [hnorm]
      exact H.Z311_b0 a0 c3 g0 g1 hz0 hz1 hn0 hn1

/-- Exhaustive eliminator for the root parametrization of leaf Z311. -/
theorem s01US_dispatch_Z311 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 c3 g0 g1 : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) :=
  s01US_dispatch_Z311_b0 F H _ a0 c3 g0 g1 rfl hn0 hn1

private theorem s01US_dispatch_Z344_b14 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b14 g0 g1 hn0 hn1

private theorem s01US_dispatch_Z344_b13 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b13 g1 t hn0 hn1

private theorem s01US_dispatch_Z344_b12 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : t = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : t = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * t = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z344_b14 F H ν g0 g1
      hnormChild hn0 hn1
  ·
    by_cases hz1 : (g0 + g1) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z344_b13 F H ν g1 t
        hnormChild hn1 hz0
    ·
      rw [hnorm]
      exact H.Z344_b12 g0 g1 t hn0 hz1 hn1 hz0

private theorem s01US_dispatch_Z344_b11 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1))
    (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b11 a0 g0 g1 hn0 hn1 hn2

private theorem s01US_dispatch_Z344_b10 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1))
    (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b10 g1 t hn0 hn1

private theorem s01US_dispatch_Z344_b9 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1))
    (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : t ≠ 0) : F ν := by
  classical
  by_cases hz0 : (a0 + ((-1) * g1 * t)) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = (g1 * t) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = (g1 * t) := by
          linear_combination hz0
        _ = 1 * (g1 * t) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2]
        <;> ring
    exact s01US_dispatch_Z344_b10 F H ν g1 t
      hnormChild hn1 hn2
  ·
    rw [hnorm]
    exact H.Z344_b9 a0 g1 t hn0 hz0 hn1 hn2

private theorem s01US_dispatch_Z344_b8 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1))
    (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b8 g1 t hn0 hn1

private theorem s01US_dispatch_Z344_b7 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : g1 ≠ 0) (hn3 : t ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + (2 * g1)) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = ((-2) * g1) := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = ((-2) * g1) := by
          linear_combination hz0
        _ = 1 * ((-2) * g1) := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z344_b8 F H ν g1 t
      hnormChild hn2 hn3
  ·
    rw [hnorm]
    exact H.Z344_b7 g0 g1 t hn0 hz0 hn1 hn2 hn3

private theorem s01US_dispatch_Z344_b6 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1))
    (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b6 g1 t hn0 hn1

private theorem s01US_dispatch_Z344_b5 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1))
    (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b5 g1 t hn0 hn1

private theorem s01US_dispatch_Z344_b4 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : g1 ≠ 0) (hn3 : t ≠ 0) : F ν := by
  classical
  by_cases hz0 : (g0 + ((-1) * g1)) = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1, hn2, hn3]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : g0 = g1 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * g0 = g1 := by
          linear_combination hz0
        _ = 1 * g1 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1, hn2, hn3]
        <;> ring
    exact s01US_dispatch_Z344_b6 F H ν g1 t
      hnormChild hn2 hn3
  ·
    by_cases hz1 : (g0 + ((1 / 2) * g1)) = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hn2, hn3, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : g0 = ((-1 / 2) * g1) := by
        apply mul_left_cancel₀ hlead
        calc
          1 * g0 = ((-1 / 2) * g1) := by
            linear_combination hz1
          _ = 1 * ((-1 / 2) * g1) := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hn2, hn3, hz0]
          <;> ring
      exact s01US_dispatch_Z344_b5 F H ν g1 t
        hnormChild hn2 hn3
    ·
      rw [hnorm]
      exact H.Z344_b4 g0 g1 t hn0 hn1 hz1 hz0 hn2 hn3

private theorem s01US_dispatch_Z344_b3 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((1 / 2) * g1)) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b3 g0 g1 t hn0 hn1 hn2 hn3 hn4

private theorem s01US_dispatch_Z344_b2 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((-1) * g1)) ≠ 0) (hn3 : ((g0 ^ 2) + (g1 ^ 2) + (g0 * g1)) ≠ 0) (hn4 : g1 ≠ 0) (hn5 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b2 g0 g1 t hn0 hn1 hn2 hn3 hn4 hn5

private theorem s01US_dispatch_Z344_b1 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (g0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : (g0 + (2 * g1)) ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0) : F ν := by
  classical
  rw [hnorm]
  exact H.Z344_b1 g0 g1 t hn0 hn1 hn2 hn3 hn4

private theorem s01US_dispatch_Z344_b0 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (ν : Fin 15 → K)
    (a0 g0 g1 t : K) (hnorm : ν = (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1))
    (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) : F ν := by
  classical
  by_cases hz0 : a0 = 0
  · have hlead : (1 : K) ≠ 0 := (by
        have heq : (1 : K) = 1 := by
          field_simp [hn0, hn1]
          <;> ring
        rw [heq]
        exact (by norm_num : (1 : K) ≠ 0))
    have hp : a0 = 0 := by
      apply mul_left_cancel₀ hlead
      calc
        1 * a0 = 0 := by
          linear_combination hz0
        _ = 1 * 0 := by
          field_simp [hlead]
          <;> ring
    have hnormChild : ν = (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
      rw [hnorm]
      funext r
      fin_cases r <;> dsimp [s01Nu]
        <;> simp only [hp]
        <;> field_simp [hn0, hn1]
        <;> ring
    exact s01US_dispatch_Z344_b12 F H ν g0 g1 t
      hnormChild hn0 hn1
  ·
    by_cases hz1 : t = 0
    · have hlead : (1 : K) ≠ 0 := (by
          have heq : (1 : K) = 1 := by
            field_simp [hn0, hn1, hz0]
            <;> ring
          rw [heq]
          exact (by norm_num : (1 : K) ≠ 0))
      have hp : t = 0 := by
        apply mul_left_cancel₀ hlead
        calc
          1 * t = 0 := by
            linear_combination hz1
          _ = 1 * 0 := by
            field_simp [hlead]
            <;> ring
      have hnormChild : ν = (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
        rw [hnorm]
        funext r
        fin_cases r <;> dsimp [s01Nu]
          <;> simp only [hp]
          <;> field_simp [hn0, hn1, hz0]
          <;> ring
      exact s01US_dispatch_Z344_b11 F H ν a0 g0 g1
        hnormChild hz0 hn0 hn1
    ·
      by_cases hz2 : (g0 + g1) = 0
      · have hlead : (1 : K) ≠ 0 := (by
            have heq : (1 : K) = 1 := by
              field_simp [hn0, hn1, hz0, hz1]
              <;> ring
            rw [heq]
            exact (by norm_num : (1 : K) ≠ 0))
        have hp : g0 = ((-1) * g1) := by
          apply mul_left_cancel₀ hlead
          calc
            1 * g0 = ((-1) * g1) := by
              linear_combination hz2
            _ = 1 * ((-1) * g1) := by
              field_simp [hlead]
              <;> ring
        have hnormChild : ν = (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) := by
          rw [hnorm]
          funext r
          fin_cases r <;> dsimp [s01Nu]
            <;> simp only [hp]
            <;> field_simp [hn0, hn1, hz0, hz1]
            <;> ring
        exact s01US_dispatch_Z344_b9 F H ν a0 g1 t
          hnormChild hz0 hn1 hz1
      ·
        by_cases hz3 : (a0 + (g0 * t)) = 0
        · have hlead : (1 : K) ≠ 0 := (by
              have heq : (1 : K) = 1 := by
                field_simp [hn0, hn1, hz0, hz1, hz2]
                <;> ring
              rw [heq]
              exact (by norm_num : (1 : K) ≠ 0))
          have hp : a0 = ((-1) * g0 * t) := by
            apply mul_left_cancel₀ hlead
            calc
              1 * a0 = ((-1) * g0 * t) := by
                linear_combination hz3
              _ = 1 * ((-1) * g0 * t) := by
                field_simp [hlead]
                <;> ring
          have hnormChild : ν = (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
            rw [hnorm]
            funext r
            fin_cases r <;> dsimp [s01Nu]
              <;> simp only [hp]
              <;> field_simp [hn0, hn1, hz0, hz1, hz2]
              <;> ring
          exact s01US_dispatch_Z344_b7 F H ν g0 g1 t
            hnormChild hn0 hz2 hn1 hz1
        ·
          by_cases hz4 : (a0 + ((-1) * g0 * t)) = 0
          · have hlead : (1 : K) ≠ 0 := (by
                have heq : (1 : K) = 1 := by
                  field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                  <;> ring
                rw [heq]
                exact (by norm_num : (1 : K) ≠ 0))
            have hp : a0 = (g0 * t) := by
              apply mul_left_cancel₀ hlead
              calc
                1 * a0 = (g0 * t) := by
                  linear_combination hz4
                _ = 1 * (g0 * t) := by
                  field_simp [hlead]
                  <;> ring
            have hnormChild : ν = (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
              rw [hnorm]
              funext r
              fin_cases r <;> dsimp [s01Nu]
                <;> simp only [hp]
                <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3]
                <;> ring
            exact s01US_dispatch_Z344_b4 F H ν g0 g1 t
              hnormChild hn0 hz2 hn1 hz1
          ·
            by_cases hz5 : (a0 + (g0 * t) + (g1 * t)) = 0
            · have hlead : (1 : K) ≠ 0 := (by
                  have heq : (1 : K) = 1 := by
                    field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4]
                    <;> ring
                  rw [heq]
                  exact (by norm_num : (1 : K) ≠ 0))
              have hp : a0 = (((-1) * g0 * t) + ((-1) * g1 * t)) := by
                apply mul_left_cancel₀ hlead
                calc
                  1 * a0 = (((-1) * g0 * t) + ((-1) * g1 * t)) := by
                    linear_combination hz5
                  _ = 1 * (((-1) * g0 * t) + ((-1) * g1 * t)) := by
                    field_simp [hlead]
                    <;> ring
              have hnormChild : ν = (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
                rw [hnorm]
                funext r
                fin_cases r <;> dsimp [s01Nu]
                  <;> simp only [hp]
                  <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4]
                  <;> ring
              have hc2 : ((g0 + ((1 / 2) * g1)) : K) ≠ 0 := by
                intro hu
                apply hz4
                calc
                  (a0 + ((-1) * g0 * t)) = (g0 + ((1 / 2) * g1)) * ((-2) * t) := by
                    simp only [hp]
                    field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4]
                    <;> ring
                  _ = 0 := by rw [hu, zero_mul]
              exact s01US_dispatch_Z344_b3 F H ν g0 g1 t
                hnormChild hn0 hz2 hc2 hn1 hz1
            ·
              by_cases hz6 : ((a0 * g1) + ((-1) * t * (g0 ^ 2))) = 0
              · have hlead : (g1 : K) ≠ 0 := (by
                    have heq : (g1 : K) = (1 * g1) := by
                      field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4, hz5]
                      <;> ring
                    rw [heq]
                    exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
                have hp : a0 = (t * (g0 ^ 2) * (1 / g1)) := by
                  apply mul_left_cancel₀ hlead
                  calc
                    g1 * a0 = (t * (g0 ^ 2)) := by
                      linear_combination hz6
                    _ = g1 * (t * (g0 ^ 2) * (1 / g1)) := by
                      field_simp [hlead]
                      <;> ring
                have hnormChild : ν = (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
                  rw [hnorm]
                  funext r
                  fin_cases r <;> dsimp [s01Nu]
                    <;> simp only [hp]
                    <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4, hz5]
                    <;> ring
                have hc2 : ((g0 + ((-1) * g1)) : K) ≠ 0 := by
                  intro hu
                  apply hz4
                  calc
                    (a0 + ((-1) * g0 * t)) = (g0 + ((-1) * g1)) * (g0 * t * (1 / g1)) := by
                      simp only [hp]
                      field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4, hz5]
                      <;> ring
                    _ = 0 := by rw [hu, zero_mul]
                have hc3 : (((g0 ^ 2) + (g1 ^ 2) + (g0 * g1)) : K) ≠ 0 := by
                  intro hu
                  apply hz5
                  calc
                    (a0 + (g0 * t) + (g1 * t)) = ((g0 ^ 2) + (g1 ^ 2) + (g0 * g1)) * (t * (1 / g1)) := by
                      simp only [hp]
                      field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4, hz5]
                      <;> ring
                    _ = 0 := by rw [hu, zero_mul]
                exact s01US_dispatch_Z344_b2 F H ν g0 g1 t
                  hnormChild hn0 hz2 hc2 hc3 hn1 hz1
              ·
                by_cases hz7 : ((a0 * g1) + ((-1) * t * (g0 ^ 2)) + ((-1) * g0 * g1 * t)) = 0
                · have hlead : (g1 : K) ≠ 0 := (by
                      have heq : (g1 : K) = (1 * g1) := by
                        field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4, hz5, hz6]
                        <;> ring
                      rw [heq]
                      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
                  have hp : a0 = ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) := by
                    apply mul_left_cancel₀ hlead
                    calc
                      g1 * a0 = ((t * (g0 ^ 2)) + (g0 * g1 * t)) := by
                        linear_combination hz7
                      _ = g1 * ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) := by
                        field_simp [hlead]
                        <;> ring
                  have hnormChild : ν = (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
                    rw [hnorm]
                    funext r
                    fin_cases r <;> dsimp [s01Nu]
                      <;> simp only [hp]
                      <;> field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4, hz5, hz6]
                      <;> ring
                  have hc1 : ((g0 + (2 * g1)) : K) ≠ 0 := by
                    intro hu
                    apply hz3
                    calc
                      (a0 + (g0 * t)) = (g0 + (2 * g1)) * (g0 * t * (1 / g1)) := by
                        simp only [hp]
                        field_simp [hn0, hn1, hz0, hz1, hz2, hz3, hz4, hz5, hz6]
                        <;> ring
                      _ = 0 := by rw [hu, zero_mul]
                  exact s01US_dispatch_Z344_b1 F H ν g0 g1 t
                    hnormChild hn0 hc1 hz2 hn1 hz1
                ·
                  rw [hnorm]
                  exact H.Z344_b0 a0 g0 g1 t hz0 hz3 hz5 hz4 hz6 hz7 hn0 hz2 hn1 hz1

/-- Exhaustive eliminator for the root parametrization of leaf Z344. -/
theorem s01US_dispatch_Z344 (F : (Fin 15 → K) → Prop)
    (H : Sing01ChartHandlers F) (a0 g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) :
    F (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) :=
  s01US_dispatch_Z344_b0 F H _ a0 g0 g1 t rfl hn0 hn1


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

-- Independent remaining R handlers share the upstream chart interface.
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open MvPolynomial Function Matrix
open IntegrableSystems.Cube IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open UnitLinks
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- R closes chart Z18_b0 without any finite classification input. -/
theorem s01US_R_Z18_b0 (a0 a5 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : (g0 + g1) ≠ 0) (hn5 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b0_line a0 a5 c1 g0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5)))

/-- R closes chart Z18_b1 without any finite classification input. -/
theorem s01US_R_Z18_b1 (a0 a5 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b1_line a0 a5 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z18_b2 without any finite classification input. -/
theorem s01US_R_Z18_b2 (a0 a5 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 0 0 0 a5 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 a5 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 a5 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 a5 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b2_line a0 a5 g0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z18_b3 without any finite classification input. -/
theorem s01US_R_Z18_b3 (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a5 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b3_line a0 a5 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z18_b4 without any finite classification input. -/
theorem s01US_R_Z18_b4 (a0 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b4_line a0 c1 g0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z18_b5 without any finite classification input. -/
theorem s01US_R_Z18_b5 (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b5_line a0 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z18_b6 without any finite classification input. -/
theorem s01US_R_Z18_b6 (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b6_line a0 g0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z18_b7 without any finite classification input. -/
theorem s01US_R_Z18_b7 (a5 c1 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b7_line a5 c1 g0 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z18_b8 without any finite classification input. -/
theorem s01US_R_Z18_b8 (a5 c1 g1 : K) (hn0 : a5 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b8_line a5 c1 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z18_b9 without any finite classification input. -/
theorem s01US_R_Z18_b9 (a5 g0 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : (g0 + ((-1) * g1)) ≠ 0) (hn4 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 0 0 0 0 0 a5 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 0 0 0 0 0 a5 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b9_line a5 g0 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)))

/-- R closes chart Z18_b10 without any finite classification input. -/
theorem s01US_R_Z18_b10 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 0 0 0 0 0 a5 g1 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 g1 g1) 0 :=
    s01US_onto0 0 0 0 0 0 0 0 0 0 a5 g1 g1 (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 g1 g1) 1 :=
    s01US_onto1 0 0 0 0 0 0 0 0 0 a5 g1 g1 (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 g1 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b10_line a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z18_b11 without any finite classification input. -/
theorem s01US_R_Z18_b11 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 0 0 0 0 0 a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b11_line a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z18_b12 without any finite classification input. -/
theorem s01US_R_Z18_b12 (c1 g0 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z18_b12_line c1 g0 g1 (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z32_b0 without any finite classification input. -/
theorem s01US_R_Z32_b0 (a0 a3 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : (a3 + a4) ≠ 0) (hn4 : a4 ≠ 0) (hn5 : c1 ≠ 0) (hn6 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn6)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn6))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn6)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn6))
  have hon2 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b0_onto2 a0 a3 a4 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn6))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b0_line a0 a3 a4 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5)))

/-- R closes chart Z32_b1 without any finite classification input. -/
theorem s01US_R_Z32_b1 (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon2 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b1_onto2 a0 a4 c1 g1 (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b1_line a0 a4 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z32_b2 without any finite classification input. -/
theorem s01US_R_Z32_b2 (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon2 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b2_onto2 a3 a4 c1 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b2_line a3 a4 c1 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z32_b3 without any finite classification input. -/
theorem s01US_R_Z32_b3 (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon2 : S03Onto (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b3_onto2 a4 c1 g1 (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b3_line a4 c1 g1 (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z32_b4 without any finite classification input. -/
theorem s01US_R_Z32_b4 (a0 a3 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : (a3 + a4) ≠ 0) (hn4 : a4 ≠ 0) (hn5 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn5)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn5)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b4_onto2 a0 a3 a4 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b4_line a0 a3 a4 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : ((a3 + a4) : K) = (1 * (a3 + a4)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5)))

/-- R closes chart Z32_b5 without any finite classification input. -/
theorem s01US_R_Z32_b5 (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b5_onto2 a0 a4 g1 (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b5_line a0 a4 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + a4) : K) = (1 * (a0 + a4)) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z32_b6 without any finite classification input. -/
theorem s01US_R_Z32_b6 (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b6_onto2 a3 a4 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b6_line a3 a4 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a3 + a4) : K) = (1 * (a3 + a4)) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z32_b7 without any finite classification input. -/
theorem s01US_R_Z32_b7 (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon2 : S03Onto (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b7_onto2 a4 g1 (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b7_line a4 g1 (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z32_b8 without any finite classification input. -/
theorem s01US_R_Z32_b8 (a0 a3 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : c1 ≠ 0) (hn4 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon2 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b8_onto2 a0 a3 c1 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b8_line a0 a3 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z32_b9 without any finite classification input. -/
theorem s01US_R_Z32_b9 (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon2 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b9_onto2 a3 c1 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b9_line a3 c1 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z32_b10 without any finite classification input. -/
theorem s01US_R_Z32_b10 (a0 a3 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b10_onto2 a0 a3 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b10_line a0 a3 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + ((-1) * a3)) : K) = (1 * (a0 + ((-1) * a3))) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z32_b11 without any finite classification input. -/
theorem s01US_R_Z32_b11 (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z32_b11_onto2 a3 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b11_line a3 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z32_b12 without any finite classification input. -/
theorem s01US_R_Z32_b12 (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b12_line a0 a4 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z32_b13 without any finite classification input. -/
theorem s01US_R_Z32_b13 (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b13_line a0 a4 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (a4 : K) = (1 * a4) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z32_b14 without any finite classification input. -/
theorem s01US_R_Z32_b14 (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b14_line a0 c1 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c1 : K) = (1 * c1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z32_b15 without any finite classification input. -/
theorem s01US_R_Z32_b15 (a0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z32_b15_line a0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z35_b0 without any finite classification input. -/
theorem s01US_R_Z35_b0 (a0 a3 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : (a3 + ((-1) * a5)) ≠ 0) (hn4 : a5 ≠ 0) (hn5 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn5)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn5)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 :=
    s01US_Z35_b0_onto2 a0 a3 a5 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b0_line a0 a3 a5 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + ((-1) * a3)) : K) = (1 * (a0 + ((-1) * a3))) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : ((a3 + ((-1) * a5)) : K) = (1 * (a3 + ((-1) * a5))) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5)))

/-- R closes chart Z35_b1 without any finite classification input. -/
theorem s01US_R_Z35_b1 (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a5)) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 :=
    s01US_Z35_b1_onto2 a0 a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b1_line a0 a5 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + ((-1) * a5)) : K) = (1 * (a0 + ((-1) * a5))) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z35_b2 without any finite classification input. -/
theorem s01US_R_Z35_b2 (a3 a5 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + ((-1) * a5)) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 :=
    s01US_Z35_b2_onto2 a3 a5 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b2_line a3 a5 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a3 + ((-1) * a5)) : K) = (1 * (a3 + ((-1) * a5))) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z35_b3 without any finite classification input. -/
theorem s01US_R_Z35_b3 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 :=
    s01US_Z35_b3_onto2 a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b3_line a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z35_b4 without any finite classification input. -/
theorem s01US_R_Z35_b4 (a0 a3 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z35_b4_onto2 a0 a3 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b4_line a0 a3 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + ((-1) * a3)) : K) = (1 * (a0 + ((-1) * a3))) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z35_b5 without any finite classification input. -/
theorem s01US_R_Z35_b5 (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z35_b5_onto2 a3 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b5_line a3 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z35_b6 without any finite classification input. -/
theorem s01US_R_Z35_b6 (a0 a5 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a5) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b6_line a0 a5 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + a5) : K) = (1 * (a0 + a5)) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z35_b7 without any finite classification input. -/
theorem s01US_R_Z35_b7 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 ((-1) * a5) 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b7_line a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z35_b8 without any finite classification input. -/
theorem s01US_R_Z35_b8 (a0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b8_line a0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z35_b9 without any finite classification input. -/
theorem s01US_R_Z35_b9 (a3 a5 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + ((-1) * a5)) ≠ 0) (hn2 : a5 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn3)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 :=
    s01US_Z35_b9_onto2 a3 a5 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b9_line a3 a5 g1 (by
      have heq : (a3 : K) = (1 * a3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a3 + ((-1) * a5)) : K) = (1 * (a3 + ((-1) * a5))) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z35_b10 without any finite classification input. -/
theorem s01US_R_Z35_b10 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon2 : S03Onto (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 :=
    s01US_Z35_b10_onto2 a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b10_line a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z35_b12 without any finite classification input. -/
theorem s01US_R_Z35_b12 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon1 : S03Onto (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 0 0 a5 0 ((-1) * a5) a5 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z35_b12_line a5 g1 (by
      have heq : (a5 : K) = (1 * a5) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z311_b0 without any finite classification input. -/
theorem s01US_R_Z311_b0 (a0 c3 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c3 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 :=
    s01US_Z311_b0_onto2 a0 c3 g0 g1 (by
      have heq : (c3 : K) = (1 * c3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z311_b0_line a0 c3 g0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (c3 : K) = (1 * c3) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z311_b1 without any finite classification input. -/
theorem s01US_R_Z311_b1 (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z311_b1_line a0 g0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z311_b2 without any finite classification input. -/
theorem s01US_R_Z311_b2 (c3 g0 g1 : K) (hn0 : c3 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon2 : S03Onto (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 :=
    s01US_Z311_b2_onto2 c3 g0 g1 (by
      have heq : (c3 : K) = (1 * c3) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z311_b2_line c3 g0 g1 (by
      have heq : (c3 : K) = (1 * c3) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z344_b0 without any finite classification input. -/
theorem s01US_R_Z344_b0 (a0 g0 g1 t : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + (g0 * t)) ≠ 0) (hn2 : (a0 + (g0 * t) + (g1 * t)) ≠ 0) (hn3 : (a0 + ((-1) * g0 * t)) ≠ 0) (hn4 : ((a0 * g1) + ((-1) * t * (g0 ^ 2))) ≠ 0) (hn5 : ((a0 * g1) + ((-1) * t * (g0 ^ 2)) + ((-1) * g0 * g1 * t)) ≠ 0) (hn6 : g0 ≠ 0) (hn7 : (g0 + g1) ≠ 0) (hn8 : g1 ≠ 0) (hn9 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn6)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn8))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn6)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn8))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 :=
    s01US_Z344_b0_onto2 a0 g0 g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn8)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn9))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b0_line a0 g0 g1 t (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + (g0 * t)) : K) = (1 * (a0 + (g0 * t))) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn6)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn8)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn9)))

/-- R closes chart Z344_b1 without any finite classification input. -/
theorem s01US_R_Z344_b1 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + (2 * g1)) ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 :=
    s01US_Z344_b1_onto2 g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b1_line g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((g0 + (2 * g1)) : K) = (1 * (g0 + (2 * g1))) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)))

/-- R closes chart Z344_b2 without any finite classification input. -/
theorem s01US_R_Z344_b2 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((-1) * g1)) ≠ 0) (hn3 : ((g0 ^ 2) + (g1 ^ 2) + (g0 * g1)) ≠ 0) (hn4 : g1 ≠ 0) (hn5 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon2 : S03Onto (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 :=
    s01US_Z344_b2_onto2 g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b2_line g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5)))

/-- R closes chart Z344_b3 without any finite classification input. -/
theorem s01US_R_Z344_b3 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((1 / 2) * g1)) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 :=
    s01US_Z344_b3_onto2 g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b3_line g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)))

/-- R closes chart Z344_b4 without any finite classification input. -/
theorem s01US_R_Z344_b4 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : (g0 + ((1 / 2) * g1)) ≠ 0) (hn3 : (g0 + ((-1) * g1)) ≠ 0) (hn4 : g1 ≠ 0) (hn5 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon1 : S03Onto (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon2 : S03Onto (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 :=
    s01US_Z344_b4_onto2 g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b4_line g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn5)))

/-- R closes chart Z344_b5 without any finite classification input. -/
theorem s01US_R_Z344_b5 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1 (by
      have heq : (((-1 / 2) * g1) : K) = (((-1) * g1) / 2) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (div_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) (by norm_num : (2 : K) ≠ 0))) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon1 : S03Onto (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1 (by
      have heq : (((-1 / 2) * g1) : K) = (((-1) * g1) / 2) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (div_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) (by norm_num : (2 : K) ≠ 0))) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon2 : S03Onto (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 :=
    s01US_Z344_b5_onto2 g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b5_line g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z344_b6 without any finite classification input. -/
theorem s01US_R_Z344_b6 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 0 :=
    s01US_onto0 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1 (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon1 : S03Onto (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 1 :=
    s01US_onto1 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1 (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon2 : S03Onto (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 :=
    s01US_Z344_b6_onto2 g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b6_line g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z344_b7 without any finite classification input. -/
theorem s01US_R_Z344_b7 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + (2 * g1)) ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) (hn4 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon1 : S03Onto (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon2 : S03Onto (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 :=
    s01US_Z344_b7_onto2 g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b7_line g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3, hn4]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn4)))

/-- R closes chart Z344_b8 without any finite classification input. -/
theorem s01US_R_Z344_b8 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1 (by
      have heq : (((-2) * g1) : K) = ((-2) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-2) : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon1 : S03Onto (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1 (by
      have heq : (((-2) * g1) : K) = ((-2) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-2) : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon2 : S03Onto (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 :=
    s01US_Z344_b8_onto2 g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b8_line g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z344_b9 without any finite classification input. -/
theorem s01US_R_Z344_b9 (a0 g1 t : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * g1 * t)) ≠ 0) (hn2 : g1 ≠ 0) (hn3 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn2)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon2 : S03Onto (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z344_b9_onto2 a0 g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b9_line a0 g1 t (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((a0 + ((-1) * g1 * t)) : K) = ((-1) * ((-1) * (a0 + ((-1) * g1 * t)))) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn1))) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))

/-- R closes chart Z344_b10 without any finite classification input. -/
theorem s01US_R_Z344_b10 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 0 :=
    s01US_onto0 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon1 : S03Onto (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 1 :=
    s01US_onto1 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1 (by
      have heq : (((-1) * g1) : K) = ((-1) * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0))
  have hon2 : S03Onto (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 :=
    s01US_Z344_b10_onto2 g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b10_line g1 t (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)))

/-- R closes chart Z344_b11 without any finite classification input. -/
theorem s01US_R_Z344_b11 (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 a0 0 0 0 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon : ∀ i ∈ ({0, 1} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · simp at hi
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b11_line a0 g0 g1 (by
      have heq : (a0 : K) = (1 * a0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)))

/-- R closes chart Z344_b12 without any finite classification input. -/
theorem s01US_R_Z344_b12 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : (g0 + g1) ≠ 0) (hn2 : g1 ≠ 0) (hn3 : t ≠ 0) :
    Sing01ChartClosed (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) := by
  intro Q h hT x hx data hG
  have hon0 : S03Onto (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 0 :=
    s01US_onto0 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon1 : S03Onto (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 1 :=
    s01US_onto1 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1 (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2))
  have hon2 : S03Onto (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 :=
    s01US_Z344_b12_onto2 g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3))
  have hon : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) i := by
    intro i hi
    fin_cases i
    · exact hon0
    · exact hon1
    · exact hon2
    · simp at hi
    · simp at hi
  exact sing01US_R_point h hT hx data ({0, 1, 2} : Finset (Fin 5)) (by decide) hG hon
    (s01US_Z344_b12_line g0 g1 t (by
      have heq : (g0 : K) = (1 * g0) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn0)) (by
      have heq : ((g0 + g1) : K) = (1 * (g0 + g1)) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn1)) (by
      have heq : (g1 : K) = (1 * g1) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn2)) (by
      have heq : (t : K) = (1 * t) := by
        field_simp [hn0, hn1, hn2, hn3]
        <;> ring
      rw [heq]
      exact (mul_ne_zero (by norm_num : (1 : K) ≠ 0) hn3)))


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
