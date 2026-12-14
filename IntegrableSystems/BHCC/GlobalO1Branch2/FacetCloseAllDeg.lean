module

public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetVanishAllDeg

/-!
# All-Degree Closure of Strict 3D-Facet Collapse for `|N| = 3` (`d ≤ 16`)

This module closes **ALL FOUR** `|N| = 3` strict 3D-facet collapse strata (`m₀ ∈ {0, 1, 2, 3}`)
to `False` for every `AllDegCandidate P` of arbitrary degree `d ≤ 16` over an infinite field `K`:

1. **All-Monomial Pullback & Degree-`≤ k` Cancellation (`AllMonomialPullback`)**:
   - `coeff_aeval_partial_X_any`: exact coefficient pullback of `aeval (Option.elim (emb v) 0 X) Q`
     for arbitrary monomials `m : ι →₀ ℕ` (no squarefree restriction).
   - `coeff_eq_zero_of_mul_coeff_eq_zero_degLe`: if `q.coeff 0 ≠ 0` and `(p * q).coeff m = 0` for
     all `m` of total degree `≤ k`, then `p.coeff m = 0` for all `m` of total degree `≤ k`.
2. **Pure-Polynomial On-Facet Truncated Solve Engine (`TruncSolveEngine`)**:
   - `truncSolveGen`, `truncSolve`, `truncRem`: purely polynomial degree-`k` truncation of the
     on-facet rational solve `z = -B_on / A_on`, requiring ZERO `PowerSeries`.
   - `truncRem_coeff_stable_of_le`: `(truncRem P m₀ x k).coeff (μ + α)` is independent of `k`
     whenever `mDeg α ≤ k`.
   - `not_all_truncRem_zero_of_irreducible`: if `(truncRem P m₀ x k).coeff (μ + α) = 0` for all
     `k`, `μ ≠ 0` off-facet, and `α` on-facet of degree `≤ k`, then `D_x = 0` identically,
     contradicting `not_solve_indep_of_off_facet`.
3. **3-Line `(singV m₀)^r` Seed (`SingVSeed`)**:
   - From global off-facet vanishing (`eval_off_arbitrary_eq_zero` in direction `m₀`), every
     `(truncRem P m₀ x k).coeff (μ + Finsupp.single (singV m₀) r)` vanishes for all `r ≤ k`
     and all off-facet `μ`.
4. **General `crossPoly4` Truncated-Solve Extractor (`CrossPolyTruncEngine`)**:
   - `crossPoly4_subZero_Z_eq`: minimal-order `crossPoly4` extraction with arbitrary polynomial
     `Z` (`Z.coeff 0 = x5Val P x`).
   - Exact nonlinear substitution lemma showing `aeval f_i P` vanishes at all `μ' + α' ≤ μ + α`
     when off-facet direct inputs strictly decrease binary weight and `lagW3 m₀` is constant.
5. **Unconditional Closure of ALL FOUR `|N| = 3` Cases (`d ≤ 16`)**:
   - `not_hFacet_m0_zero_N123` & `not_hFacet_m0_three_N012` (via `revDirPoly`);
   - `not_hFacet_m0_one_N023` & `not_hFacet_m0_two_N013` (via `revDirPoly`);
   - `not_hFacet_of_card_N_eq_three`: unified unconditional `False` for EVERY `m₀ : Fin 4` with
     `∀ n ≠ m₀, clearedGradY P (lagW3 n) ≠ 0`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Total Monomial Degree, Degree-`≤ k` Cancellation & All-Monomial Pullback -/

section AllMonomialPullback

variable {K : Type*} [Field K]

private theorem coeff_zero_eq_eval_zero {σ : Type*} (p : MvPolynomial σ K) :
    p.coeff 0 = MvPolynomial.eval 0 p := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]

private theorem coeff_zero_poly {σ : Type*} (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ K).coeff m = 0 := rfl

private theorem support_sub_subset {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ K} {m : σ →₀ ℕ}
    (hm : m ∈ (p - q).support) : m ∈ p.support ∪ q.support := by
  rw [sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (by simpa using h)

/-- Total degree of a monomial `m : σ →₀ ℕ`. -/
def mDeg {σ : Type*} (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e ↦ e

@[simp] theorem mDeg_zero {σ : Type*} : mDeg (0 : σ →₀ ℕ) = 0 := by
  simp [mDeg]

theorem mDeg_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) : mDeg (m₁ + m₂) = mDeg m₁ + mDeg m₂ := by
  simp [mDeg, Finsupp.sum_add_index']

theorem mDeg_single {σ : Type*} (v : σ) (c : ℕ) : mDeg (Finsupp.single v c) = c := by
  simp [mDeg]

theorem mDeg_eq_zero_iff {σ : Type*} {m : σ →₀ ℕ} : mDeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext v
    by_contra hne
    have hv : v ∈ m.support := Finsupp.mem_support_iff.mpr hne
    have hpos : 0 < m v := Nat.pos_of_ne_zero hne
    have hle : m v ≤ mDeg m :=
      Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hv
    omega
  · rintro rfl; simp

theorem mDeg_le_of_le {σ : Type*} {m₁ m₂ : σ →₀ ℕ} (h : m₁ ≤ m₂) : mDeg m₁ ≤ mDeg m₂ := by
  have hsub : m₁ + (m₂ - m₁) = m₂ := add_tsub_cancel_of_le h
  rw [← hsub, mDeg_add]
  omega

theorem mDeg_lt_of_lt {σ : Type*} {m₁ m₂ : σ →₀ ℕ} (h : m₁ ≤ m₂) (hne : m₁ ≠ m₂) :
    mDeg m₁ < mDeg m₂ := by
  have hsub : m₁ + (m₂ - m₁) = m₂ := add_tsub_cancel_of_le h
  have hd_ne : m₂ - m₁ ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hsub)
  have hd_pos : 0 < mDeg (m₂ - m₁) := Nat.pos_of_ne_zero (fun h0 ↦ hd_ne (mDeg_eq_zero_iff.mp h0))
  rw [← hsub, mDeg_add]
  omega

/-- **Degree-`≤ k` Cancellation:** if `q.coeff 0 ≠ 0` and `(p * q).coeff m = 0` for all `m` of
total degree `≤ k`, then `p.coeff m = 0` for all `m` of total degree `≤ k`. -/
theorem coeff_eq_zero_of_mul_coeff_eq_zero_degLe {σ : Type*} [DecidableEq σ]
    {p q : MvPolynomial σ K} (hq0 : q.coeff 0 ≠ 0) (k : ℕ)
    (hpq : ∀ m : σ →₀ ℕ, mDeg m ≤ k → (p * q).coeff m = 0) :
    ∀ m : σ →₀ ℕ, mDeg m ≤ k → p.coeff m = 0 := by
  have hind : ∀ d : ℕ, d ≤ k → ∀ m : σ →₀ ℕ, mDeg m = d → p.coeff m = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdk m hmd
      have h0 : (p * q).coeff m = 0 := hpq m (hmd ▸ hdk)
      rw [coeff_mul] at h0
      have hmem : (m, (0 : σ →₀ ℕ)) ∈ Finset.antidiagonal m := by
        simp [Finset.mem_antidiagonal]
      rw [← Finset.add_sum_erase _ _ hmem] at h0
      have hrest : ∑ x ∈ (Finset.antidiagonal m).erase (m, 0), p.coeff x.1 * q.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne_pair : x ≠ (m, 0) := (Finset.mem_erase.mp hx).1
        have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hle : x.1 ≤ m := by rw [← hsum]; exact le_self_add
        have hne1 : x.1 ≠ m := by
          intro h1
          apply hne_pair
          have h2 : x.2 = 0 := add_left_cancel (by rw [hsum, ← h1, add_zero] : x.1 + x.2 = x.1 + 0)
          exact Prod.ext h1 h2
        have hlt : mDeg x.1 < d := hmd ▸ mDeg_lt_of_lt hle hne1
        rw [ih (mDeg x.1) hlt (by omega) x.1 rfl, zero_mul]
      rw [hrest, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hq0
  intro m hmk
  exact hind (mDeg m) hmk m rfl

/-- Pullback of a monomial `m : ι →₀ ℕ` along a partial map `emb : Vertex 4 → Option ι`. -/
def pullMonom {ι : Type*} (emb : Vertex 4 → Option ι) (m : ι →₀ ℕ) : Vertex 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v ↦ Option.elim (emb v) 0 (fun w ↦ m w)

@[simp] theorem pullMonom_apply {ι : Type*} (emb : Vertex 4 → Option ι) (m : ι →₀ ℕ) (v : Vertex 4) :
    pullMonom emb m v = Option.elim (emb v) 0 (fun w ↦ m w) := rfl

/-- **All-Monomial Partial-Variable Pullback (`m : ι →₀ ℕ` arbitrary, no squarefree restriction):**
for any injective partial map `emb : Vertex 4 → Option ι` and any polynomial
`Q : MvPolynomial (Vertex 4) K`, the `m`-coefficient of `aeval (fun v ↦ Option.elim (emb v) 0 X) Q`
is `Q.coeff (pullMonom emb m)` when every `w ∈ m.support` lies in the range of `emb`, and `0`
otherwise! -/
theorem coeff_aeval_partial_X_any {ι : Type*} [DecidableEq ι]
    (emb : Vertex 4 → Option ι)
    (hinj : ∀ v₁ v₂ w, emb v₁ = some w → emb v₂ = some w → v₁ = v₂)
    (Q : MvPolynomial (Vertex 4) K) (m : ι →₀ ℕ) :
    (aeval (fun v ↦ Option.elim (emb v) (0 : MvPolynomial ι K) X) Q).coeff m =
      if ∀ w ∈ m.support, ∃ v, emb v = some w then
        Q.coeff (pullMonom emb m)
      else 0 := by
  classical
  let φ : Vertex 4 → MvPolynomial ι K := fun v ↦ Option.elim (emb v) 0 X
  have hpush (d : Vertex 4 →₀ ℕ) :
      (aeval φ (monomial d (Q.coeff d))).coeff m =
        if (∀ v ∈ d.support, ∃ w, emb v = some w) ∧
           (∑ v ∈ d.support, Option.elim (emb v) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d v))) = m
        then Q.coeff d else 0 := by
    rw [aeval_monomial, algebraMap_eq]
    by_cases hall : ∀ v ∈ d.support, ∃ w, emb v = some w
    · let e : ι →₀ ℕ :=
        ∑ v ∈ d.support, Option.elim (emb v) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d v))
      have hprod : (d.prod fun v n ↦ φ v ^ n) = monomial e (1 : K) := by
        rw [Finsupp.prod]
        have hstep : ∀ s : Finset (Vertex 4), (∀ v ∈ s, ∃ w, emb v = some w) →
            ∏ v ∈ s, φ v ^ d v =
              monomial (∑ v ∈ s, Option.elim (emb v) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d v)))
                (1 : K) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [monomial_zero']
          | @insert v s hv ih =>
            intro hs
            obtain ⟨w, hw⟩ := hs v (Finset.mem_insert_self v s)
            rw [Finset.prod_insert hv, Finset.sum_insert hv,
              ih (fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))]
            simp only [φ, hw, Option.elim_some, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        exact hstep d.support hall
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
      dsimp only [e]
      split_ifs <;> simp_all
    · push Not at hall
      obtain ⟨v, hv, hnone⟩ := hall
      have hnv : emb v = none := by cases h : emb v with | none => rfl | some w => exact absurd h (hnone w)
      have hzero : (d.prod fun u n ↦ φ u ^ n) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hv ?_
        simp only [φ, hnv, Option.elim_none]
        exact zero_pow (Finsupp.mem_support_iff.mp hv)
      have hnot : ¬ ((∀ u ∈ d.support, ∃ w, emb u = some w) ∧
          (∑ u ∈ d.support, Option.elim (emb u) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d u))) = m) := by
        rintro ⟨h, _⟩
        obtain ⟨w, hw⟩ := h v hv
        simp [hnv] at hw
      rw [hzero, mul_zero, coeff_zero_poly, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_congr rfl fun d _ ↦ hpush d]
  -- Equivalence between `(hall ∧ push d = m)` and `(hm_rng ∧ d = pullMonom emb m)`
  have hequiv (d : Vertex 4 →₀ ℕ) :
      ((∀ v ∈ d.support, ∃ w, emb v = some w) ∧
        (∑ v ∈ d.support, Option.elim (emb v) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d v))) = m) ↔
      ((∀ w ∈ m.support, ∃ v, emb v = some w) ∧ d = pullMonom emb m) := by
    constructor
    · rintro ⟨hall, hsum⟩
      have hcoeff_at (w : ι) :
          m w = ∑ v ∈ d.support, Option.elim (emb v) 0 (fun w' ↦ if w' = w then d v else 0) := by
        rw [← hsum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        obtain ⟨w', hw'⟩ := hall v hv
        simp only [hw', Option.elim_some, Finsupp.single_apply]
      have hmw : ∀ w ∈ m.support, ∃ v, emb v = some w := by
        intro w hw
        have hne : m w ≠ 0 := Finsupp.mem_support_iff.mp hw
        rw [hcoeff_at w] at hne
        obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨w', hw'⟩ := hall v hv
        simp only [hw', Option.elim_some] at hvne
        by_cases heq : w' = w
        · exact ⟨v, heq ▸ hw'⟩
        · simp [heq] at hvne
      refine ⟨hmw, ?_⟩
      ext v
      rw [pullMonom_apply]
      cases hv : emb v with
      | none =>
        simp only [Option.elim_none]
        by_contra hne
        obtain ⟨w, hw⟩ := hall v (Finsupp.mem_support_iff.mpr hne)
        simp [hv] at hw
      | some w =>
        simp only [Option.elim_some]
        rw [hcoeff_at w]
        by_cases hdv : v ∈ d.support
        · rw [Finset.sum_eq_single v]
          · simp [hv]
          · intro u hu huv
            obtain ⟨w', hw'⟩ := hall u hu
            simp only [hw', Option.elim_some]
            have hne : w' ≠ w := fun heq ↦ huv (hinj u v w (heq ▸ hw') hv)
            simp [hne]
          · intro h; exact absurd hdv h
        · have hd0 : d v = 0 := Finsupp.notMem_support_iff.mp hdv
          rw [hd0]
          symm
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          obtain ⟨w', hw'⟩ := hall u hu
          simp only [hw', Option.elim_some]
          have huv : u ≠ v := fun heq ↦ hdv (heq ▸ hu)
          have hne : w' ≠ w := fun heq ↦ huv (hinj u v w (heq ▸ hw') hv)
          simp [hne]
    · rintro ⟨hmw, rfl⟩
      refine ⟨fun v hv ↦ ?_, ?_⟩
      · have hne : pullMonom emb m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        cases h : emb v with
        | none => simp [pullMonom_apply, h] at hne
        | some w => exact ⟨w, rfl⟩
      · ext w
        rw [Finsupp.finsetSum_apply]
        by_cases hw : w ∈ m.support
        · obtain ⟨v, hv⟩ := hmw w hw
          have hv_supp : v ∈ (pullMonom emb m).support := by
            rw [Finsupp.mem_support_iff, pullMonom_apply, hv, Option.elim_some]
            exact Finsupp.mem_support_iff.mp hw
          rw [Finset.sum_eq_single v]
          · simp [hv, pullMonom_apply]
          · intro u hu huv
            cases hu_e : emb u with
            | none => simp
            | some w' =>
              have hne : w' ≠ w := fun heq ↦ huv (hinj u v w (heq ▸ hu_e) hv)
              simp [hne]
          · intro h; exact absurd hv_supp h
        · have hm0 : m w = 0 := Finsupp.notMem_support_iff.mp hw
          rw [hm0]
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          cases hu_e : emb u with
          | none => simp
          | some w' =>
            simp only [Option.elim_some, Finsupp.single_apply, pullMonom_apply, hu_e]
            split_ifs with heq
            · subst heq; exact hm0
            · rfl
  split_ifs with hmw
  · by_cases hmem : pullMonom emb m ∈ Q.support
    · rw [Finset.sum_eq_single (pullMonom emb m)]
      · have hcond := (hequiv (pullMonom emb m)).mpr ⟨hmw, rfl⟩
        split_ifs
        rfl
      · intro d _ hd
        have hnot : ¬ ((∀ v ∈ d.support, ∃ w, emb v = some w) ∧
            (∑ v ∈ d.support, Option.elim (emb v) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d v))) = m) :=
          fun h ↦ hd ((hequiv d).mp h).2
        split_ifs
        rfl
      · intro h; exact absurd hmem h
    · have h0 : Q.coeff (pullMonom emb m) = 0 := notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hne : d ≠ pullMonom emb m := fun heq ↦ hmem (heq ▸ hd)
      have hnot : ¬ ((∀ v ∈ d.support, ∃ w, emb v = some w) ∧
          (∑ v ∈ d.support, Option.elim (emb v) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d v))) = m) :=
        fun h ↦ hne ((hequiv d).mp h).2
      split_ifs
      rfl
  · refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hnot : ¬ ((∀ v ∈ d.support, ∃ w, emb v = some w) ∧
        (∑ v ∈ d.support, Option.elim (emb v) (0 : ι →₀ ℕ) (fun w ↦ Finsupp.single w (d v))) = m) :=
      fun h ↦ hmw ((hequiv d).mp h).1
    split_ifs
    rfl

end AllMonomialPullback

/-! ## 2. Pure-Polynomial Truncated On-Facet Solve Engine (`truncSolve`, `truncRem`) -/

section TruncSolveEngine

variable {K : Type*} [Field K]

/-- Shifted top-vertex slope `A(splitProfX P x + X)` (independent of `X top4V`). -/
def shiftA (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  aeval (fun v ↦ C (splitProfX P x v) + X v) (pderiv top4V P)

/-- Shifted constant-in-`top4V` part `P(splitProfX P x + X|_{≠ top4V})` (independent of `X top4V`). -/
def shiftB (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  aeval (fun v ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + X v) P

theorem coeff_zero_shiftA {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (x : Fin 4 → K) :
    (shiftA P x).coeff 0 = eval x (allDegA P) := by
  rw [coeff_zero_eq_eval_zero, shiftA, aeval_def, eval_eval₂]
  have hcomp : (MvPolynomial.eval (0 : Vertex 4 → K)).comp (algebraMap K (MvPolynomial (Vertex 4) K)) =
      RingHom.id K := by ext c; simp
  rw [hcomp]
  have hf : (fun v : Vertex 4 ↦ MvPolynomial.eval 0 (C (splitProfX P x v) + X v)) = splitProfX P x := by
    funext v; simp
  change eval₂ (RingHom.id K) _ (pderiv top4V P) = _
  rw [hf]
  exact eval_pderiv_top4V_splitProfX hMA x

theorem coeff_zero_shiftB {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    (shiftB P x).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, shiftB, aeval_def, eval_eval₂]
  have hcomp : (MvPolynomial.eval (0 : Vertex 4 → K)).comp (algebraMap K (MvPolynomial (Vertex 4) K)) =
      RingHom.id K := by ext c; simp
  rw [hcomp]
  have hf : (fun v : Vertex 4 ↦
      MvPolynomial.eval 0 (if v = top4V then C (x4Val P x) else C (splitProfX P x v) + X v)) =
      splitProfX P x := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp only [↓reduceIte, eval_C]; rw [splitProfX_eq_weightFin5]; rfl
    · simp [hv]
  change eval₂ (RingHom.id K) _ P = 0
  rw [hf]
  exact eval_splitProfX_eq_zero hMA hΔ hα

private theorem aeval_eq_of_degreeOf_zero {σ τ : Type*} {Q : MvPolynomial σ K} {v : σ}
    (hQ : Q.degreeOf v = 0) (f g : σ → MvPolynomial τ K) (hfg : ∀ w, w ≠ v → f w = g w) :
    aeval f Q = aeval g Q := by
  rw [Q.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [aeval_monomial, aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun w hw ↦ ?_
  have hne : w ≠ v := by
    intro h; subst h
    have hle := (monomial_le_degreeOf w hm).trans (le_of_eq hQ)
    exact (Finsupp.mem_support_iff.mp hw) (Nat.eq_zero_of_le_zero hle)
  rw [hfg w hne]

private theorem degreeOf_pderiv_top4V_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    (pderiv top4V P).degreeOf top4V = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hmP : m + Finsupp.single top4V 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := (monomial_le_degreeOf top4V hmP).trans (hMA top4V)
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hle
  omega

theorem shiftA_support_top4V_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) {m : Vertex 4 →₀ ℕ} (hm : m ∈ (shiftA P x).support) :
    m top4V = 0 := by
  have hdeg0 := degreeOf_pderiv_top4V_zero hMA
  have heq : shiftA P x =
      aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
        else C (splitProfX P x v) + X v) (pderiv top4V P) :=
    aeval_eq_of_degreeOf_zero hdeg0 _ _ fun w hw ↦ by simp [hw]
  rw [heq] at hm
  have hgen : ∀ Q : MvPolynomial (Vertex 4) K, ∀ e ∈ (aeval (fun v ↦
      if v = top4V then (0 : MvPolynomial (Vertex 4) K)
      else C (splitProfX P x v) + X v) Q).support, e top4V = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      intro e he
      have hne := mem_support_iff.mp he
      rw [aeval_C, algebraMap_eq, coeff_C] at hne
      have he0 : e = 0 := by
        by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
      simp [he0]
    | add p q hp hq =>
      intro e he; rw [map_add] at he
      rcases Finset.mem_union.mp (support_add he) with h | h
      · exact hp e h
      · exact hq e h
    | mul_X p w ih =>
      intro e he; rw [map_mul, aeval_X] at he
      by_cases hw : w = top4V
      · subst hw; simp at he
      · simp only [hw, ↓reduceIte] at he
        rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
        have h1 := ih e1 he1
        rcases Finset.mem_union.mp (support_add he2) with hC | hX
        · have hne := mem_support_iff.mp hC
          rw [coeff_C] at hne
          have h2 : e2 = 0 := by
            by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
          simp [h1, h2]
        · have h2 : e2 = Finsupp.single w 1 := Finset.mem_singleton.mp (by rwa [support_X] at hX)
          simp [h1, h2, Ne.symm hw]
  exact hgen _ m hm

theorem shiftB_support_top4V_zero (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    {m : Vertex 4 →₀ ℕ} (hm : m ∈ (shiftB P x).support) :
    m top4V = 0 := by
  have hgen : ∀ Q : MvPolynomial (Vertex 4) K, ∀ e ∈ (aeval (fun v ↦
      if v = top4V then C (x4Val P x) else C (splitProfX P x v) + X v) Q).support, e top4V = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      intro e he
      have hne := mem_support_iff.mp he
      rw [aeval_C, algebraMap_eq, coeff_C] at hne
      have he0 : e = 0 := by
        by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
      simp [he0]
    | add p q hp hq =>
      intro e he; rw [map_add] at he
      rcases Finset.mem_union.mp (support_add he) with h | h
      · exact hp e h
      · exact hq e h
    | mul_X p w ih =>
      intro e he; rw [map_mul, aeval_X] at he
      rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
      have h1 := ih e1 he1
      by_cases hw : w = top4V
      · subst hw; simp only [↓reduceIte] at he2
        have hne := mem_support_iff.mp he2
        rw [coeff_C] at hne
        have h2 : e2 = 0 := by
          by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
        simp [h1, h2]
      · simp only [hw, ↓reduceIte] at he2
        rcases Finset.mem_union.mp (support_add he2) with hC | hX
        · have hne := mem_support_iff.mp hC
          rw [coeff_C] at hne
          have h2 : e2 = 0 := by
            by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
          simp [h1, h2]
        · have h2 : e2 = Finsupp.single w 1 := Finset.mem_singleton.mp (by rwa [support_X] at hX)
          simp [h1, h2, Ne.symm hw]
  exact hgen P m hm

/-- Exact decomposition `shiftEval (splitProfX P x) P = shiftB P x + X top4V * shiftA P x`
for any multiaffine `P`. -/
theorem shiftEval_eq_shiftB_add_X_mul_shiftA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 4 → K) :
    shiftEval (splitProfX P x) P = shiftB P x + X top4V * shiftA P x := by
  have hP : P = aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P +
      X top4V * pderiv top4V P := by
    refine MvPolynomial.funext fun f ↦ ?_
    have hev : eval f (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P) =
        eval (update f top4V 0) P := by
      rw [aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval f).comp (algebraMap K (MvPolynomial (Vertex 4) K)) = RingHom.id K := by
        ext c; simp
      rw [hid]
      change eval₂ (RingHom.id K) _ P = eval₂ (RingHom.id K) _ P
      congr 1; funext v
      by_cases hv : v = top4V <;> simp [hv]
    rw [map_add, map_mul, eval_X, hev]
    have hlin := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
    rw [update_eq_self] at hlin
    linear_combination hlin
  have hsub (t : MvPolynomial (Vertex 4) K) :
      aeval (fun v ↦ if v = top4V then t else C (splitProfX P x v) + X v) P =
        aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
          else C (splitProfX P x v) + X v) P + t * shiftA P x := by
    conv_lhs => arg 2; rw [hP]
    rw [map_add, map_mul, aeval_X, ite_eq_left rfl]
    have h1 : aeval (fun v ↦ if v = top4V then t else C (splitProfX P x v) + X v)
        (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P) =
      aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
        else C (splitProfX P x v) + X v) P := by
      have hcomp :
          (aeval (R := K) (fun v ↦ if v = top4V then t else C (splitProfX P x v) + X v)).toRingHom.comp
            (aeval (R := K) (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0)).toRingHom =
          (aeval (R := K) (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
            else C (splitProfX P x v) + X v)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; by_cases hv : v = top4V <;> simp [hv]
      exact RingHom.congr_fun hcomp P
    have h2 : aeval (fun v ↦ if v = top4V then t else C (splitProfX P x v) + X v) (pderiv top4V P) =
        shiftA P x :=
      aeval_eq_of_degreeOf_zero (degreeOf_pderiv_top4V_zero hMA) _ _ fun w hw ↦ by simp [hw]
    rw [h1, h2]
  have hfull : shiftEval (splitProfX P x) P =
      aeval (fun v ↦ if v = top4V then C (x4Val P x) + X top4V else C (splitProfX P x v) + X v) P := by
    unfold shiftEval
    refine congrArg (fun g ↦ aeval g P) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp only [↓reduceIte]; rw [splitProfX_eq_weightFin5]; rfl
    · simp [hv]
  rw [hfull, hsub (C (x4Val P x) + X top4V), shiftB, hsub (C (x4Val P x))]
  ring

/-- Predicate: `β` is supported strictly on the non-top on-facet vertices
`{v : Vertex 4 | v m₀ = true ∧ v ≠ top4V}`. -/
def isOnNt (m₀ : Fin 4) (β : Vertex 4 →₀ ℕ) : Prop :=
  ∀ v ∈ β.support, v m₀ = true ∧ v ≠ top4V

/-- Predicate: `μ` is supported strictly on the off-facet vertices `{v : Vertex 4 | v m₀ = false}`. -/
def isOff (m₀ : Fin 4) (μ : Vertex 4 →₀ ℕ) : Prop :=
  ∀ v ∈ μ.support, v m₀ = false

theorem isOnNt_zero (m₀ : Fin 4) : isOnNt m₀ 0 := fun _ h ↦ by simp at h
theorem isOff_zero (m₀ : Fin 4) : isOff m₀ 0 := fun _ h ↦ by simp at h

theorem isOnNt_add {m₀ : Fin 4} {α₁ α₂ : Vertex 4 →₀ ℕ}
    (h1 : isOnNt m₀ α₁) (h2 : isOnNt m₀ α₂) : isOnNt m₀ (α₁ + α₂) := fun v hv ↦ by
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
  · exact h1 v h
  · exact h2 v h

theorem isOff_add {m₀ : Fin 4} {μ₁ μ₂ : Vertex 4 →₀ ℕ}
    (h1 : isOff m₀ μ₁) (h2 : isOff m₀ μ₂) : isOff m₀ (μ₁ + μ₂) := fun v hv ↦ by
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
  · exact h1 v h
  · exact h2 v h

theorem isOnNt_le {m₀ : Fin 4} {α₁ α₂ : Vertex 4 →₀ ℕ}
    (hle : α₁ ≤ α₂) (h2 : isOnNt m₀ α₂) : isOnNt m₀ α₁ := fun v hv ↦
  h2 v (Finsupp.support_mono hle hv)

theorem isOff_le {m₀ : Fin 4} {μ₁ μ₂ : Vertex 4 →₀ ℕ}
    (hle : μ₁ ≤ μ₂) (h2 : isOff m₀ μ₂) : isOff m₀ μ₁ := fun v hv ↦
  h2 v (Finsupp.support_mono hle hv)

/-- Generic pure-polynomial truncated solve `Z_k` satisfying
`(B + Z_k * A).coeff β = 0` for all `β` with `pred β ∧ mDeg β ≤ k`. -/
def truncSolveGen {σ : Type*} [DecidableEq σ] (pred : (σ →₀ ℕ) → Prop) [DecidablePred pred]
    (A B : MvPolynomial σ K) : ℕ → MvPolynomial σ K
  | 0 => 0
  | k + 1 =>
    let Z := truncSolveGen pred A B k
    let R := B + Z * A
    Z - C (A.coeff 0)⁻¹ *
      ∑ β ∈ R.support.filter (fun β ↦ pred β ∧ mDeg β = k + 1),
        monomial β (R.coeff β)

theorem truncSolveGen_support {σ : Type*} [DecidableEq σ]
    (pred : (σ →₀ ℕ) → Prop) [DecidablePred pred]
    (A B : MvPolynomial σ K) :
    ∀ k : ℕ, ∀ β ∈ (truncSolveGen pred A B k).support,
      pred β ∧ 1 ≤ mDeg β ∧ mDeg β ≤ k := by
  intro k
  induction k with
  | zero => intro β hβ; simp [truncSolveGen] at hβ
  | succ k ih =>
    intro β hβ
    simp only [truncSolveGen] at hβ
    rcases Finset.mem_union.mp (support_sub_subset hβ) with hZ | hΔ
    · obtain ⟨hp, h1, hle⟩ := ih β hZ
      exact ⟨hp, h1, by omega⟩
    · rcases Finset.mem_add.mp (support_mul _ _ hΔ) with ⟨e1, he1, e2, he2, rfl⟩
      have he1z : e1 = 0 := by
        have hne := mem_support_iff.mp he1
        rw [coeff_C] at hne
        by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
      subst he1z; rw [zero_add]
      obtain ⟨γ, hγ, hγe⟩ := Finset.mem_biUnion.mp (support_sum he2)
      have hγf := (Finset.mem_filter.mp hγ).2
      have heq : e2 = γ := by
        have hne := mem_support_iff.mp hγe
        rw [coeff_monomial] at hne
        by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
      subst heq
      exact ⟨hγf.1, by omega, by omega⟩

theorem truncSolveGen_coeff_zero {σ : Type*} [DecidableEq σ]
    (pred : (σ →₀ ℕ) → Prop) [DecidablePred pred]
    (A B : MvPolynomial σ K) (k : ℕ) :
    (truncSolveGen pred A B k).coeff 0 = 0 := by
  by_contra hne
  have h1 := (truncSolveGen_support pred A B k 0 (mem_support_iff.mpr hne)).2.1
  simp at h1

private theorem coeff_homog_sum_eq {σ : Type*} [DecidableEq σ]
    (R : MvPolynomial σ K) (pred : (σ →₀ ℕ) → Prop) [DecidablePred pred] (d : ℕ) (β : σ →₀ ℕ) :
    (∑ γ ∈ R.support.filter (fun γ ↦ pred γ ∧ mDeg γ = d), monomial γ (R.coeff γ)).coeff β =
      if pred β ∧ mDeg β = d then R.coeff β else 0 := by
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hβ : pred β ∧ mDeg β = d
  · simp only [hβ]
    by_cases hmem : β ∈ R.support
    · rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hβ⟩) h
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hne : γ ≠ β := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp hγ).1)
      simp [hne]
  · simp only [hβ]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hne : γ ≠ β := fun h ↦ hβ (h ▸ (Finset.mem_filter.mp hγ).2)
    simp [hne]

theorem truncSolveGen_rem_coeff_eq_zero {σ : Type*} [DecidableEq σ]
    (pred : (σ →₀ ℕ) → Prop) [DecidablePred pred]
    {A B : MvPolynomial σ K} (hA0 : A.coeff 0 ≠ 0) (hB0 : B.coeff 0 = 0) :
    ∀ k : ℕ, ∀ β : σ →₀ ℕ, pred β → mDeg β ≤ k →
      (B + truncSolveGen pred A B k * A).coeff β = 0 := by
  intro k
  induction k with
  | zero =>
    intro β _ hle
    have hβ0 : β = 0 := mDeg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    subst hβ0
    simp [truncSolveGen, hB0]
  | succ k ih =>
    intro β hpred hle
    let Z := truncSolveGen pred A B k
    let R := B + Z * A
    let S := ∑ γ ∈ R.support.filter (fun γ ↦ pred γ ∧ mDeg γ = k + 1), monomial γ (R.coeff γ)
    have hstep : B + truncSolveGen pred A B (k + 1) * A = R - C (A.coeff 0)⁻¹ * (S * A) := by
      simp only [truncSolveGen, Z, R, S]; ring
    rw [hstep, coeff_sub, coeff_C_mul, coeff_mul]
    by_cases hlek : mDeg β ≤ k
    · have hSA : ∑ x ∈ Finset.antidiagonal β, S.coeff x.1 * A.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hx
        have h1 : mDeg x.1 ≤ mDeg β := mDeg_le_of_le (by rw [← hsum]; exact le_self_add)
        rw [coeff_homog_sum_eq]
        have hnot : ¬ (pred x.1 ∧ mDeg x.1 = k + 1) := fun h ↦ by omega
        simp [hnot]
      rw [hSA, mul_zero, sub_zero]
      exact ih β hpred hlek
    · have hdeg : mDeg β = k + 1 := by omega
      have hmem : (β, (0 : σ →₀ ℕ)) ∈ Finset.antidiagonal β := by simp [Finset.mem_antidiagonal]
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ x ∈ (Finset.antidiagonal β).erase (β, 0), S.coeff x.1 * A.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne_pair := (Finset.mem_erase.mp hx).1
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hle1 : x.1 ≤ β := by rw [← hsum]; exact le_self_add
        have hne1 : x.1 ≠ β := fun h1 ↦
          hne_pair (Prod.ext h1 (add_left_cancel (by rw [hsum, ← h1, add_zero] : x.1 + x.2 = x.1 + 0)))
        have hlt : mDeg x.1 < k + 1 := hdeg ▸ mDeg_lt_of_lt hle1 hne1
        rw [coeff_homog_sum_eq]
        have hnot : ¬ (pred x.1 ∧ mDeg x.1 = k + 1) := fun h ↦ by omega
        simp [hnot]
      rw [hrest, add_zero, coeff_homog_sum_eq, ite_eq_left ⟨hpred, hdeg⟩]
      field_simp [hA0]; ring

/-- Truncated on-facet solve `Z_x^{(k+1)}` (polynomial of degree `≤ k` supported on `onNt m₀`). -/
def truncSolve (P : MvPolynomial (Vertex 4) K) (m₀ : Fin 4) (x : Fin 4 → K) (k : ℕ) :
    MvPolynomial (Vertex 4) K :=
  by classical exact truncSolveGen (isOnNt m₀) (shiftA P x) (shiftB P x) k

/-- Truncated remainder `R_x^{(k+1)} = shiftB P x + truncSolve P m₀ x k * shiftA P x`. -/
def truncRem (P : MvPolynomial (Vertex 4) K) (m₀ : Fin 4) (x : Fin 4 → K) (k : ℕ) :
    MvPolynomial (Vertex 4) K :=
  shiftB P x + truncSolve P m₀ x k * shiftA P x

theorem truncSolve_support {P : MvPolynomial (Vertex 4) K} {m₀ : Fin 4} {x : Fin 4 → K}
    (k : ℕ) {β : Vertex 4 →₀ ℕ} (hβ : β ∈ (truncSolve P m₀ x k).support) :
    isOnNt m₀ β ∧ 1 ≤ mDeg β ∧ mDeg β ≤ k := by
  classical
  exact truncSolveGen_support (isOnNt m₀) (shiftA P x) (shiftB P x) k β hβ

theorem truncSolve_coeff_zero (P : MvPolynomial (Vertex 4) K) (m₀ : Fin 4) (x : Fin 4 → K) (k : ℕ) :
    (truncSolve P m₀ x k).coeff 0 = 0 := by
  classical
  exact truncSolveGen_coeff_zero (isOnNt m₀) (shiftA P x) (shiftB P x) k

theorem truncRem_coeff_onNt_eq_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) (m₀ : Fin 4) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA0 : eval x (allDegA P) ≠ 0)
    (k : ℕ) {β : Vertex 4 →₀ ℕ} (hβ : isOnNt m₀ β) (hle : mDeg β ≤ k) :
    (truncRem P m₀ x k).coeff β = 0 := by
  classical
  exact truncSolveGen_rem_coeff_eq_zero (isOnNt m₀)
    (by rw [coeff_zero_shiftA hMA]; exact hA0) (coeff_zero_shiftB hMA hΔ hα) k β hβ hle

/-- **Stability of `truncRem`:** for `k₁ ≤ k₂`, `(truncRem P m₀ x k₂).coeff (μ + α)` equals
`(truncRem P m₀ x k₁).coeff (μ + α)` whenever `isOff m₀ μ`, `isOnNt m₀ α`, and `mDeg α ≤ k₁`! -/
theorem truncRem_coeff_stable_of_le (P : MvPolynomial (Vertex 4) K) (m₀ : Fin 4) (x : Fin 4 → K)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {μ α : Vertex 4 →₀ ℕ}
    (hμ : isOff m₀ μ) (_hα : isOnNt m₀ α) (hdeg : mDeg α ≤ k₁) :
    (truncRem P m₀ x k₂).coeff (μ + α) = (truncRem P m₀ x k₁).coeff (μ + α) := by
  classical
  have hstep : ∀ k : ℕ, k₁ ≤ k →
      (truncRem P m₀ x (k + 1)).coeff (μ + α) = (truncRem P m₀ x k).coeff (μ + α) := by
    intro k hkk
    let R := truncRem P m₀ x k
    let S := ∑ γ ∈ R.support.filter (fun γ ↦ isOnNt m₀ γ ∧ mDeg γ = k + 1), monomial γ (R.coeff γ)
    have hdiff : truncRem P m₀ x (k + 1) = R - C ((shiftA P x).coeff 0)⁻¹ * (S * shiftA P x) := by
      simp only [truncRem, truncSolve, truncSolveGen, R, S]; ring
    rw [hdiff, coeff_sub, coeff_C_mul, coeff_mul]
    have hSA : ∑ p ∈ Finset.antidiagonal (μ + α), S.coeff p.1 * (shiftA P x).coeff p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [coeff_homog_sum_eq]
      split_ifs with hp1
      · exfalso
        have hsum := Finset.mem_antidiagonal.mp hp
        have hle1 : p.1 ≤ μ + α := by rw [← hsum]; exact le_self_add
        have hleα : p.1 ≤ α := by
          intro v
          by_cases hv : v ∈ p.1.support
          · have hvm : v m₀ = true := (hp1.1 v hv).1
            have hμv : μ v = 0 := by
              by_contra hne
              have := hμ v (Finsupp.mem_support_iff.mpr hne)
              rw [hvm] at this; exact Bool.noConfusion this
            have := hle1 v
            simp [hμv] at this; exact this
          · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
        have := mDeg_le_of_le hleα
        omega
      · rw [zero_mul]
    rw [hSA, mul_zero, sub_zero]
  induction k₂, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [hstep k hk, ih]

/-- **All-Order Contradiction Bridge:** if for a single `x` with `α(x) ≠ 0 ∧ A(x) ≠ 0`,
`(truncRem P m₀ x k).coeff (μ + α) = 0` holds for ALL `k`, ALL off-facet `μ ≠ 0`, and ALL
on-facet `α` with `mDeg α ≤ k`, then `P` cannot be irreducible, full-support, and multiaffine! -/
theorem not_all_truncRem_zero_of_irreducible [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) (m₀ : Fin 4) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA0 : eval x (allDegA P) ≠ 0)
    (hall : ∀ (k : ℕ) (μ α : Vertex 4 →₀ ℕ),
      isOff m₀ μ → μ ≠ 0 → isOnNt m₀ α → mDeg α ≤ k →
      (truncRem P m₀ x k).coeff (μ + α) = 0) :
    False := by
  classical
  let projOn : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun v ↦ if v m₀ = true then X v else 0)
  let A_on := projOn (shiftA P x)
  let B_on := projOn (shiftB P x)
  let D := shiftA P x * B_on - A_on * shiftB P x
  let k := D.totalDegree
  let Z := truncSolve P m₀ x k
  have hZ_on : projOn Z = Z := by
    rw [Z.as_sum, map_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [aeval_monomial, algebraMap_eq]
    have hβ_on := (truncSolve_support k hβ).1
    have hprod : (β.prod fun v n ↦ (if v m₀ = true then (X v : MvPolynomial (Vertex 4) K) else 0) ^ n) =
        monomial β (1 : K) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ by simp [(hβ_on v hv).1]
    rw [hprod, C_mul_monomial, mul_one]
  have hR_vanish (m : Vertex 4 →₀ ℕ) (hm : mDeg m ≤ k) : (truncRem P m₀ x k).coeff m = 0 := by
    by_cases htop : m top4V ≠ 0
    · by_contra hne
      have hmem : m ∈ (truncRem P m₀ x k).support := mem_support_iff.mpr hne
      rcases Finset.mem_union.mp (support_add hmem) with hB | hZA
      · exact htop (shiftB_support_top4V_zero P x hB)
      · rcases Finset.mem_add.mp (support_mul _ _ hZA) with ⟨e1, he1, e2, he2, rfl⟩
        have h1 : e1 top4V = 0 := by
          by_contra h1ne
          exact ((truncSolve_support k he1).1 top4V (Finsupp.mem_support_iff.mpr h1ne)).2 rfl
        have h2 := shiftA_support_top4V_zero hMA x he2
        simp [h1, h2] at htop
    · push Not at htop
      let μ : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v m₀ = false then m v else 0
      let α : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v m₀ = true then m v else 0
      have hμ_off : isOff m₀ μ := fun v hv ↦ by
        have hne := Finsupp.mem_support_iff.mp hv
        change (if v m₀ = false then m v else 0) ≠ 0 at hne
        cases h : v m₀ <;> simp [h] at hne ⊢
      have hα_on : isOnNt m₀ α := fun v hv ↦ by
        have hne := Finsupp.mem_support_iff.mp hv
        change (if v m₀ = true then m v else 0) ≠ 0 at hne
        cases h : v m₀
        · simp [h] at hne
        · refine ⟨rfl, fun hvt ↦ ?_⟩
          subst hvt; simp [htop] at hne
      have hsplit : m = μ + α := by
        ext v; change m v = (if v m₀ = false then m v else 0) + (if v m₀ = true then m v else 0)
        cases v m₀ <;> simp
      have hα_deg : mDeg α ≤ k := by
        have hle : α ≤ m := by rw [hsplit]; exact le_add_self
        exact (mDeg_le_of_le hle).trans hm
      rw [hsplit]
      by_cases hμ0 : μ = 0
      · rw [hμ0, zero_add]
        exact truncRem_coeff_onNt_eq_zero hMA hΔ m₀ hα hA0 k hα_on hα_deg
      · exact hall k μ α hμ_off hμ0 hα_on hα_deg
  have hRon_vanish (m : Vertex 4 →₀ ℕ) (hm : mDeg m ≤ k) :
      (B_on + Z * A_on).coeff m = 0 := by
    have hproj : B_on + Z * A_on = projOn (truncRem P m₀ x k) := by
      simp only [truncRem, map_add, map_mul, hZ_on, A_on, B_on, Z]
    rw [hproj]
    have hcoeff := coeff_aeval_partial_X_any (fun v ↦ if v m₀ = true then some v else none)
      (fun v₁ v₂ w h1 h2 ↦ by
        by_cases hv1 : v₁ m₀ = true <;> by_cases hv2 : v₂ m₀ = true <;> simp [hv1, hv2] at h1 h2
        exact h1.trans h2.symm)
      (truncRem P m₀ x k) m
    have hfun : (fun v : Vertex 4 ↦ Option.elim (if v m₀ = true then some v else none)
        (0 : MvPolynomial (Vertex 4) K) X) = (fun v ↦ if v m₀ = true then X v else 0) := by
      funext v; split_ifs <;> rfl
    rw [hfun] at hcoeff
    change (aeval (fun v ↦ if v m₀ = true then X v else 0) (truncRem P m₀ x k)).coeff m = 0
    rw [hcoeff]
    split_ifs with h1
    · have hpull : pullMonom (fun v ↦ if v m₀ = true then some v else none) m = m := by
        ext v; rw [pullMonom_apply]
        by_cases hv : v m₀ = true
        · simp [hv]
        · simp only [hv]
          by_contra hne
          obtain ⟨u, hu⟩ := h1 v (Finsupp.mem_support_iff.mpr (Ne.symm hne))
          by_cases hu1 : u m₀ = true
          · simp only [hu1, ↓reduceIte, Option.some.injEq] at hu
            exact hv (hu ▸ hu1)
          · simp [hu1] at hu
      rw [hpull]
      exact hR_vanish m hm
    · rfl
  have hD_zero : D = 0 := by
    ext m
    rw [coeff_zero_poly]
    by_cases hmk : mDeg m ≤ k
    · have hDid : D = shiftA P x * (B_on + Z * A_on) - A_on * truncRem P m₀ x k := by
        simp only [D, truncRem]; ring
      rw [hDid, coeff_sub, coeff_mul, coeff_mul]
      have h1 : ∑ p ∈ Finset.antidiagonal m, (shiftA P x).coeff p.1 * (B_on + Z * A_on).coeff p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hle : p.2 ≤ m := by rw [← Finset.mem_antidiagonal.mp hp]; exact le_add_self
        rw [hRon_vanish p.2 ((mDeg_le_of_le hle).trans hmk), mul_zero]
      have h2 : ∑ p ∈ Finset.antidiagonal m, A_on.coeff p.1 * (truncRem P m₀ x k).coeff p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hle : p.2 ≤ m := by rw [← Finset.mem_antidiagonal.mp hp]; exact le_add_self
        rw [hR_vanish p.2 ((mDeg_le_of_le hle).trans hmk), mul_zero]
      rw [h1, h2, sub_zero]
    · by_contra hne
      have hle := Finset.le_sup (f := fun e : Vertex 4 →₀ ℕ ↦ e.sum fun _ n ↦ n) (mem_support_iff.mpr hne)
      exact hmk hle
  -- Now `D = 0` gives `eval f (pderiv top4V P) * eval u_x P = eval u_x (pderiv top4V P) * eval f P`
  -- for all `f`, hence for all `f, u₀` agreeing on `on` by domain cancellation!
  have hEval_D (f : Vertex 4 → K) :
      let u_x : Vertex 4 → K := fun v ↦ if v m₀ = true then f v else splitProfX P x v
      eval f (pderiv top4V P) * eval u_x P = eval u_x (pderiv top4V P) * eval f P := by
    intro u_x
    let δ : Vertex 4 → K := fun v ↦ f v - splitProfX P x v
    let δ_on : Vertex 4 → K := fun v ↦ if v m₀ = true then δ v else 0
    have h0 := congrArg (MvPolynomial.eval δ) hD_zero
    simp only [D, map_sub, map_mul, map_zero, sub_eq_zero] at h0
    have hevA (g : Vertex 4 → K) :
        eval g (shiftA P x) = eval (fun v ↦ splitProfX P x v + g v) (pderiv top4V P) := by
      rw [shiftA, aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval g).comp (algebraMap K (MvPolynomial (Vertex 4) K)) = RingHom.id K := by
        ext c; simp
      rw [hid]; change eval₂ (RingHom.id K) _ _ = eval₂ (RingHom.id K) _ _
      congr 1; funext v; simp
    have hevB (g : Vertex 4 → K) :
        eval g (shiftB P x) =
          eval (update (fun v ↦ splitProfX P x v + g v) top4V (x4Val P x)) P := by
      rw [shiftB, aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval g).comp (algebraMap K (MvPolynomial (Vertex 4) K)) = RingHom.id K := by
        ext c; simp
      rw [hid]; change eval₂ (RingHom.id K) _ _ = eval₂ (RingHom.id K) _ _
      congr 1; funext v; by_cases hv : v = top4V <;> simp [hv]
    have hevProj (Q : MvPolynomial (Vertex 4) K) : eval δ (projOn Q) = eval δ_on Q := by
      simp only [projOn]
      rw [aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval δ).comp (algebraMap K (MvPolynomial (Vertex 4) K)) = RingHom.id K := by
        ext c; simp
      rw [hid]; change eval₂ (RingHom.id K) _ _ = eval₂ (RingHom.id K) _ _
      congr 1; funext v; by_cases hv : v m₀ = true <;> simp [hv, δ_on]
    have hf_eq : (fun v ↦ splitProfX P x v + δ v) = f := by funext v; simp [δ]
    have hux_eq : (fun v ↦ splitProfX P x v + δ_on v) = u_x := by
      funext v; by_cases hv : v m₀ = true <;> simp [hv, δ_on, δ, u_x]
    rw [hevProj, hevProj, hevA, hevA, hevB, hevB, hf_eq, hux_eq] at h0
    have htop_m0 : (top4V : Vertex 4) m₀ = true := rfl
    have hux_top : u_x top4V = f top4V := by simp [u_x, htop_m0]
    have hPf := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
    have hPf0 := eval_update_of_degreeOf_le_one (hMA top4V) f (x4Val P x)
    have hPu := eval_update_of_degreeOf_le_one (hMA top4V) u_x (f top4V)
    have hPu0 := eval_update_of_degreeOf_le_one (hMA top4V) u_x (x4Val P x)
    rw [update_eq_self] at hPf
    have hPu_lhs : update u_x top4V (f top4V) = u_x := by rw [← hux_top, update_eq_self]
    rw [hPu_lhs] at hPu
    linear_combination h0 + eval f (pderiv top4V P) * (hPu - hPu0) -
      eval u_x (pderiv top4V P) * (hPf - hPf0)
  -- Upgrade to ALL `f, u₀` agreeing on `{v : v m₀ = true}` via polynomial cancellation!
  refine not_solve_indep_of_off_facet hIrr hFS hMA m₀ fun f u₀ hfu ↦ ?_
  let A_on_raw : MvPolynomial (Vertex 4) K :=
    aeval (fun v ↦ if v m₀ = true then X v else C (splitProfX P x v)) (pderiv top4V P)
  have hAon_ne : A_on_raw ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (splitProfX P x)) h0
    simp only [A_on_raw] at hev
    rw [aeval_def, eval_eval₂, map_zero] at hev
    have hid : (MvPolynomial.eval (splitProfX P x)).comp (algebraMap K (MvPolynomial (Vertex 4) K)) =
        RingHom.id K := by ext c; simp
    rw [hid] at hev
    have hf1 : (fun v : Vertex 4 ↦ MvPolynomial.eval (splitProfX P x)
        (if v m₀ = true then X v else C (splitProfX P x v))) = splitProfX P x := by
      funext v; split_ifs <;> simp
    change eval₂ (RingHom.id K) _ (pderiv top4V P) = 0 at hev
    rw [hf1] at hev
    change eval (splitProfX P x) (pderiv top4V P) = 0 at hev
    exact hA0 (by rwa [eval_pderiv_top4V_splitProfX hMA] at hev)
  -- Polynomial identity on `Vertex 4 ⊕ Vertex 4`: left copy `f`, right copy `u₀` (using `f` on `on`)
  let embL : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K := fun v ↦ X (Sum.inl v)
  let embR : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K :=
    fun v ↦ if v m₀ = true then X (Sum.inl v) else X (Sum.inr v)
  let embX : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Vertex 4) K :=
    fun v ↦ if v m₀ = true then X (Sum.inl v) else C (splitProfX P x v)
  have hprod0 : aeval embX (pderiv top4V P) *
      (aeval embL (pderiv top4V P) * aeval embR P - aeval embR (pderiv top4V P) * aeval embL P) = 0 := by
    refine MvPolynomial.funext fun g ↦ ?_
    let f' : Vertex 4 → K := fun v ↦ g (Sum.inl v)
    let u' : Vertex 4 → K := fun v ↦ if v m₀ = true then f' v else g (Sum.inr v)
    let ux' : Vertex 4 → K := fun v ↦ if v m₀ = true then f' v else splitProfX P x v
    have hevL (Q : MvPolynomial (Vertex 4) K) : eval g (aeval embL Q) = eval f' Q := by
      rw [aeval_def, eval_eval₂]; have hid : (MvPolynomial.eval g).comp (algebraMap K _) = RingHom.id K := by ext c; simp
      rw [hid]; change eval₂ (RingHom.id K) _ Q = eval₂ (RingHom.id K) _ Q
      congr 1; funext v; simp [embL, f']
    have hevR (Q : MvPolynomial (Vertex 4) K) : eval g (aeval embR Q) = eval u' Q := by
      rw [aeval_def, eval_eval₂]; have hid : (MvPolynomial.eval g).comp (algebraMap K _) = RingHom.id K := by ext c; simp
      rw [hid]; change eval₂ (RingHom.id K) _ Q = eval₂ (RingHom.id K) _ Q
      congr 1; funext v; by_cases hv : v m₀ = true <;> simp [hv, embR, u', f']
    have hevX (Q : MvPolynomial (Vertex 4) K) : eval g (aeval embX Q) = eval ux' Q := by
      rw [aeval_def, eval_eval₂]; have hid : (MvPolynomial.eval g).comp (algebraMap K _) = RingHom.id K := by ext c; simp
      rw [hid]; change eval₂ (RingHom.id K) _ Q = eval₂ (RingHom.id K) _ Q
      congr 1; funext v; by_cases hv : v m₀ = true <;> simp [hv, embX, ux', f']
    simp only [map_mul, map_sub, map_zero, hevL, hevR, hevX]
    have h1 := hEval_D f'
    have h2 := hEval_D u'
    have hux_u : (fun v ↦ if v m₀ = true then u' v else splitProfX P x v) = ux' := by
      funext v; by_cases hv : v m₀ = true <;> simp [hv, u', ux']
    dsimp only at h1 h2
    rw [hux_u] at h2
    linear_combination eval u' (pderiv top4V P) * h1 - eval f' (pderiv top4V P) * h2
  have hXne : aeval embX (pderiv top4V P) ≠ 0 := by
    intro h0
    apply hAon_ne
    have hcomp : (aeval (R := K) (Sum.elim (X : Vertex 4 → MvPolynomial (Vertex 4) K) 0)).toRingHom.comp
        (aeval (R := K) embX).toRingHom =
        (aeval (R := K) (fun v ↦ if v m₀ = true then X v else C (splitProfX P x v))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v; by_cases hv : v m₀ = true <;> simp [hv, embX]
    have h1 := congrArg (aeval (R := K) (Sum.elim (X : Vertex 4 → MvPolynomial (Vertex 4) K) 0)) h0
    rw [map_zero] at h1
    exact (RingHom.congr_fun hcomp (pderiv top4V P)).symm.trans h1
  have hdiff0 : aeval embL (pderiv top4V P) * aeval embR P -
      aeval embR (pderiv top4V P) * aeval embL P = 0 :=
    (mul_eq_zero.mp hprod0).resolve_left hXne
  have hev_final := congrArg (MvPolynomial.eval (Sum.elim f u₀)) hdiff0
  have hevL' (Q : MvPolynomial (Vertex 4) K) : eval (Sum.elim f u₀) (aeval embL Q) = eval f Q := by
    rw [aeval_def, eval_eval₂]; have hid : (MvPolynomial.eval (Sum.elim f u₀)).comp (algebraMap K _) = RingHom.id K := by ext c; simp
    rw [hid]; change eval₂ (RingHom.id K) _ Q = eval₂ (RingHom.id K) _ Q
    congr 1; funext v; simp [embL]
  have hevR' (Q : MvPolynomial (Vertex 4) K) : eval (Sum.elim f u₀) (aeval embR Q) = eval u₀ Q := by
    rw [aeval_def, eval_eval₂]; have hid : (MvPolynomial.eval (Sum.elim f u₀)).comp (algebraMap K _) = RingHom.id K := by ext c; simp
    rw [hid]; change eval₂ (RingHom.id K) _ Q = eval₂ (RingHom.id K) _ Q
    congr 1; funext v; by_cases hv : v m₀ = true <;> simp [hv, embR, hfu]
  simp only [map_sub, map_mul, map_zero, hevL', hevR', sub_eq_zero] at hev_final
  exact hev_final

end TruncSolveEngine

/-! ## 3. The 3-Line `(singV m₀)^r` Seed from Global Off-Facet Vanishing -/

section SingVSeed

variable {K : Type*} [Field K]

/-- Weight-1 vertex `singV m₀` lies in `onNt m₀`. -/
theorem singV_mem_onNt (m₀ : Fin 4) : (singV m₀) m₀ = true ∧ singV m₀ ≠ top4V := by
  revert m₀; decide

private theorem weightFin5_singV (m₀ : Fin 4) : weightFin5 (singV m₀) = 1 := by
  revert m₀; decide

private theorem weightFin5_onNt_cases (m₀ : Fin 4) (v : Vertex 4)
    (hv : v m₀ = true) (ht : v ≠ top4V) (hs : v ≠ singV m₀) :
    weightFin5 v = 2 ∨ weightFin5 v = 3 := by
  revert m₀ v; decide

/-- **All-Degree `(singV m₀)^r` Seed:** if global off-facet vanishing holds in direction `m₀`
(`∀ x', α(x') ≠ 0 → ∀ u agreeing with splitProfX P x' on {v : v m₀ = true}, eval u P = 0`),
then for every `x` with `α(x) ≠ 0 ∧ A(x) ≠ 0`, every `k : ℕ`, every off-facet `μ`, and every
`r ≤ k`, `(truncRem P m₀ x k).coeff (μ + Finsupp.single (singV m₀) r) = 0`! -/
theorem truncRem_coeff_singV_eq_zero_of_eval_off [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (m₀ : Fin 4)
    (hoff : ∀ x' : Fin 4 → K, eval (midTriple x') (allDegAlpha P) ≠ 0 →
      ∀ u : Vertex 4 → K, (∀ v : Vertex 4, v m₀ = true → u v = splitProfX P x' v) → eval u P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA0 : eval x (allDegA P) ≠ 0)
    (k : ℕ) (μ : Vertex 4 →₀ ℕ) (hμ : isOff m₀ μ) (r : ℕ) (hr : r ≤ k) :
    (truncRem P m₀ x k).coeff (μ + Finsupp.single (singV m₀) r) = 0 := by
  classical
  let s0 : Vertex 4 := singV m₀
  let ρ : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun v ↦ if v m₀ = false ∨ v = s0 then X v else 0)
  let ρ1 : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun v ↦ if v = s0 then X v else 0)
  let lineMid : Fin 3 → MvPolynomial (Vertex 4) K :=
    fun i ↦ if i = 0 then C (x 1) + X s0 else C (midTriple x i)
  let Qα : MvPolynomial (Vertex 4) K := aeval lineMid (allDegAlpha P)
  let Qβ : MvPolynomial (Vertex 4) K := aeval lineMid (allDegBeta P)
  let Qnum : MvPolynomial (Vertex 4) K := -Qβ - C (x4Val P x) * Qα
  have hQα_supp : ∀ m ∈ Qα.support, ∀ v ∈ m.support, v = s0 := by
    have hgen (G : MvPolynomial (Fin 3) K) : ∀ m ∈ (aeval lineMid G).support, ∀ v ∈ m.support, v = s0 := by
      induction G using MvPolynomial.induction_on with
      | C a =>
        intro m hm v hv
        have hne := mem_support_iff.mp hm
        rw [aeval_C, algebraMap_eq, coeff_C] at hne
        have hm0 : m = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
        subst hm0; simp at hv
      | add p q hp hq =>
        intro m hm v hv; rw [map_add] at hm
        rcases Finset.mem_union.mp (support_add hm) with h | h
        · exact hp m h v hv
        · exact hq m h v hv
      | mul_X p i ih =>
        intro m hm v hv; rw [map_mul, aeval_X] at hm
        rcases Finset.mem_add.mp (support_mul _ _ hm) with ⟨m1, hm1, m2, hm2, rfl⟩
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
        · exact ih m1 hm1 v hv1
        · by_cases hi : i = 0
          · simp only [lineMid, hi, ↓reduceIte] at hm2
            rcases Finset.mem_union.mp (support_add hm2) with hC | hX
            · have hne := mem_support_iff.mp hC
              rw [coeff_C] at hne
              have hm20 : m2 = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
              subst hm20; simp at hv2
            · have hm2s : m2 = Finsupp.single s0 1 := Finset.mem_singleton.mp (by rwa [support_X] at hX)
              subst hm2s; exact Finset.mem_singleton.mp (by simpa using hv2)
          · simp only [lineMid, hi, ↓reduceIte] at hm2
            have hne := mem_support_iff.mp hm2
            rw [coeff_C] at hne
            have hm20 : m2 = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
            subst hm20; simp at hv2
    exact hgen (allDegAlpha P)
  have hQα0 : Qα.coeff 0 = eval (midTriple x) (allDegAlpha P) := by
    simp only [Qα]
    rw [coeff_zero_eq_eval_zero, aeval_def, eval_eval₂]
    have hid : (MvPolynomial.eval (0 : Vertex 4 → K)).comp (algebraMap K _) = RingHom.id K := by ext c; simp
    rw [hid]; change eval₂ (RingHom.id K) _ _ = eval₂ (RingHom.id K) _ _
    congr 1; funext i; fin_cases i <;> simp [lineMid, midTriple]
  -- Exact polynomial identity: `Qα * ρ(shiftB) + Qnum * ρ(shiftA) = 0`!
  have hid_full : Qα * ρ (shiftB P x) + Qnum * ρ (shiftA P x) = 0 := by
    have hmul0 : Qα * (Qα * ρ (shiftB P x) + Qnum * ρ (shiftA P x)) = 0 := by
      refine MvPolynomial.funext fun δ ↦ ?_
      rw [map_mul, map_zero]
      by_cases hαt : eval δ Qα = 0
      · rw [hαt, zero_mul]
      · refine mul_eq_zero_of_right (eval δ Qα) ?_
        let t : K := δ s0
        let x' : Fin 4 → K := update x 1 (x 1 + t)
        have hmid_x' : midTriple x' = (fun i ↦ eval δ (lineMid i)) := by
          funext i; fin_cases i <;> simp [midTriple, x', lineMid, t]
        have hevQ (G : MvPolynomial (Fin 3) K) : eval δ (aeval lineMid G) = eval (midTriple x') G := by
          rw [aeval_def, eval_eval₂]
          have hid : (MvPolynomial.eval δ).comp (algebraMap K _) = RingHom.id K := by ext c; simp
          rw [hid, hmid_x']; rfl
        have hα' : eval (midTriple x') (allDegAlpha P) ≠ 0 := by rwa [← hevQ]
        let δ' : Vertex 4 → K := fun v ↦ if v m₀ = false ∨ v = s0 then δ v else 0
        let u : Vertex 4 → K := update (fun v ↦ splitProfX P x v + δ' v) top4V (x4Val P x')
        have hu_on : ∀ v : Vertex 4, v m₀ = true → u v = splitProfX P x' v := by
          intro v hvm
          by_cases htop : v = top4V
          · subst htop; simp only [u, update_self]; rw [splitProfX_eq_weightFin5]; rfl
          · rw [show u v = splitProfX P x v + δ' v by simp [u, htop]]
            by_cases hvs : v = s0
            · subst hvs
              have hδs : δ' s0 = t := by simp [δ', t]
              rw [hδs, splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
              simp only [s0, weightFin5_singV]
              simp [x']
            · have hδ'0 : δ' v = 0 := by
                have hnot : ¬ (v m₀ = false ∨ v = s0) := by
                  rintro (hf | hs)
                  · rw [hvm] at hf; exact Bool.noConfusion hf
                  · exact hvs hs
                simp [δ', hnot]
              rw [hδ'0, add_zero, splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
              rcases weightFin5_onNt_cases m₀ v hvm htop hvs with h2 | h3
              · simp [h2, x']
              · simp [h3, x']
        have hu0 : eval u P = 0 := hoff x' hα' u hu_on
        have hevρ (Q : MvPolynomial (Vertex 4) K) : eval δ (ρ Q) = eval δ' Q := by
          simp only [ρ]
          rw [aeval_def, eval_eval₂]
          have hid : (MvPolynomial.eval δ).comp (algebraMap K _) = RingHom.id K := by ext c; simp
          rw [hid]; change eval₂ (RingHom.id K) _ Q = eval₂ (RingHom.id K) _ Q
          congr 1; funext v; by_cases hv : v m₀ = false ∨ v = s0 <;> simp [hv, δ']
        have hevB' : eval δ' (shiftB P x) =
            eval (update (fun v ↦ splitProfX P x v + δ' v) top4V (x4Val P x)) P := by
          rw [shiftB, aeval_def, eval_eval₂]
          have hid : (MvPolynomial.eval δ').comp (algebraMap K _) = RingHom.id K := by ext c; simp
          rw [hid]; change eval₂ (RingHom.id K) _ P = eval₂ (RingHom.id K) _ P
          congr 1; funext v; by_cases hv : v = top4V <;> simp [hv]
        have hevA' : eval δ' (shiftA P x) =
            eval (fun v ↦ splitProfX P x v + δ' v) (pderiv top4V P) := by
          rw [shiftA, aeval_def, eval_eval₂]
          have hid : (MvPolynomial.eval δ').comp (algebraMap K _) = RingHom.id K := by ext c; simp
          rw [hid]; change eval₂ (RingHom.id K) _ _ = eval₂ (RingHom.id K) _ _
          congr 1; funext v; simp
        have hlin1 := eval_update_of_degreeOf_le_one (hMA top4V) (fun v ↦ splitProfX P x v + δ' v) (x4Val P x')
        have hlin0 := eval_update_of_degreeOf_le_one (hMA top4V) (fun v ↦ splitProfX P x v + δ' v) (x4Val P x)
        have hdiff_eval : eval δ' (shiftB P x) + (x4Val P x' - x4Val P x) * eval δ' (shiftA P x) = 0 := by
          rw [hevB', hevA']; linear_combination hu0 - hlin1 + hlin0
        simp only [map_add, map_mul, map_sub, map_neg, eval_C, hevρ, Qα, Qβ, Qnum, hevQ]
        have hrel : eval (midTriple x') (allDegAlpha P) * (x4Val P x' - x4Val P x) =
            -eval (midTriple x') (allDegBeta P) - x4Val P x * eval (midTriple x') (allDegAlpha P) := by
          unfold x4Val; field_simp [hα']
        linear_combination eval (midTriple x') (allDegAlpha P) * hdiff_eval -
          eval δ' (shiftA P x) * hrel
    have hQα_ne : Qα ≠ 0 := fun h0 ↦ hα (by rw [← hQα0, h0, coeff_zero_poly])
    exact (mul_eq_zero.mp hmul0).resolve_left hQα_ne
  -- Project `hid_full` to `ρ1` (`s0` only) to show `Qα * ρ1(Z) - Qnum` vanishes to degree `≤ k`!
  have hρ1_comp (Q : MvPolynomial (Vertex 4) K) : ρ1 (ρ Q) = ρ1 Q := by
    have hcomp : ρ1.toRingHom.comp ρ.toRingHom = ρ1.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ρ, ρ1, aeval_X]
        by_cases hvs : v = s0
        · simp [hvs]
        · by_cases hvm : v m₀ = false <;> simp [hvs, hvm]
    exact RingHom.congr_fun hcomp Q
  have hρ1_Q (Q : MvPolynomial (Vertex 4) K) (hsupp : ∀ m ∈ Q.support, ∀ v ∈ m.support, v = s0) :
      ρ1 Q = Q := by
    rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [aeval_monomial, algebraMap_eq]
    have hprod : (m.prod fun v n ↦ (if v = s0 then (X v : MvPolynomial (Vertex 4) K) else 0) ^ n) =
        monomial m (1 : K) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ by simp [hsupp m hm v hv]
    rw [hprod, C_mul_monomial, mul_one]
  have hρ_Q (Q : MvPolynomial (Vertex 4) K) (hsupp : ∀ m ∈ Q.support, ∀ v ∈ m.support, v = s0) :
      ρ Q = Q := by
    rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [aeval_monomial, algebraMap_eq]
    have hprod : (m.prod fun v n ↦ (if v m₀ = false ∨ v = s0 then (X v : MvPolynomial (Vertex 4) K) else 0) ^ n) =
        monomial m (1 : K) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ by simp [hsupp m hm v hv]
    rw [hprod, C_mul_monomial, mul_one]
  have hρ1_Z : ρ (truncSolve P m₀ x k) = ρ1 (truncSolve P m₀ x k) := by
    rw [(truncSolve P m₀ x k).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [aeval_monomial, aeval_monomial]
    congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hvm : v m₀ = true := ((truncSolve_support k hβ).1 v hv).1
    have hnot : v m₀ ≠ false := by rw [hvm]; decide
    by_cases hvs : v = s0 <;> simp [hvs, hnot]
  -- `ρ1 (truncRem P m₀ x k)` vanishes on all monomials of degree `≤ k`!
  have hρ1_rem0 (m : Vertex 4 →₀ ℕ) (hmk : mDeg m ≤ k) :
      (ρ1 (truncRem P m₀ x k)).coeff m = 0 := by
    have hcoeff := coeff_aeval_partial_X_any (fun v ↦ if v = s0 then some v else none)
      (fun v₁ v₂ w h1 h2 ↦ by split_ifs at h1 h2; exact (Option.some.inj h1).trans (Option.some.inj h2).symm)
      (truncRem P m₀ x k) m
    have hfun : (fun v : Vertex 4 ↦ Option.elim (if v = s0 then some v else none)
        (0 : MvPolynomial (Vertex 4) K) X) = (fun v ↦ if v = s0 then X v else 0) := by
      funext v; split_ifs <;> rfl
    rw [hfun] at hcoeff
    change (aeval (fun v ↦ if v = s0 then X v else 0) (truncRem P m₀ x k)).coeff m = 0
    rw [hcoeff]
    split_ifs with h1
    · have hpull : pullMonom (fun v ↦ if v = s0 then some v else none) m = m := by
        ext v; rw [pullMonom_apply]
        by_cases hv : v = s0
        · simp [hv]
        · simp only [hv, ↓reduceIte, Option.elim_none]
          by_contra hne
          obtain ⟨u, hu⟩ := h1 v (Finsupp.mem_support_iff.mpr (Ne.symm hne))
          by_cases hu1 : u = s0
          · subst hu1
            simp only [↓reduceIte, Option.some.injEq] at hu
            exact hv hu.symm
          · simp [hu1] at hu
      rw [hpull]
      have hon : isOnNt m₀ m := fun v hv ↦ by
        obtain ⟨u, hu⟩ := h1 v hv
        split_ifs at hu with hu1
        have hvs : v = s0 := (Option.some.inj hu).symm.trans hu1
        rw [hvs]; exact singV_mem_onNt m₀
      exact truncRem_coeff_onNt_eq_zero hMA hΔ m₀ hα hA0 k hon hmk
    · rfl
  -- `(Qα * ρ1(Z) - Qnum) * ρ1(shiftA)` vanishes to degree `≤ k`!
  have hQnum_supp : ∀ m ∈ Qnum.support, ∀ v ∈ m.support, v = s0 := by
    have hQβ_supp : ∀ m ∈ Qβ.support, ∀ v ∈ m.support, v = s0 := by
      have hgen (G : MvPolynomial (Fin 3) K) : ∀ m ∈ (aeval lineMid G).support, ∀ v ∈ m.support, v = s0 := by
        induction G using MvPolynomial.induction_on with
        | C a =>
          intro m hm v hv
          have hne := mem_support_iff.mp hm
          rw [aeval_C, algebraMap_eq, coeff_C] at hne
          have hm0 : m = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
          subst hm0; simp at hv
        | add p q hp hq =>
          intro m hm v hv; rw [map_add] at hm
          rcases Finset.mem_union.mp (support_add hm) with h | h
          · exact hp m h v hv
          · exact hq m h v hv
        | mul_X p i ih =>
          intro m hm v hv; rw [map_mul, aeval_X] at hm
          rcases Finset.mem_add.mp (support_mul _ _ hm) with ⟨m1, hm1, m2, hm2, rfl⟩
          rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
          · exact ih m1 hm1 v hv1
          · by_cases hi : i = 0
            · simp only [lineMid, hi, ↓reduceIte] at hm2
              rcases Finset.mem_union.mp (support_add hm2) with hC | hX
              · have hne := mem_support_iff.mp hC
                rw [coeff_C] at hne
                have hm20 : m2 = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
                subst hm20; simp at hv2
              · have hm2s : m2 = Finsupp.single s0 1 := Finset.mem_singleton.mp (by rwa [support_X] at hX)
                subst hm2s; exact Finset.mem_singleton.mp (by simpa using hv2)
            · simp only [lineMid, hi, ↓reduceIte] at hm2
              have hne := mem_support_iff.mp hm2
              rw [coeff_C] at hne
              have hm20 : m2 = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
              subst hm20; simp at hv2
      exact hgen (allDegBeta P)
    intro m hm v hv
    rcases Finset.mem_union.mp (support_sub_subset hm) with h1 | h2
    · exact hQβ_supp m (by simpa using h1) v hv
    · rcases Finset.mem_add.mp (support_mul _ _ h2) with ⟨m1, hm1, m2, hm2, rfl⟩
      have hne := mem_support_iff.mp hm1
      rw [coeff_C] at hne
      have hm10 : m1 = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
      subst hm10; rw [zero_add] at hv
      exact hQα_supp m2 hm2 v hv
  have hid_on : Qα * ρ1 (shiftB P x) + Qnum * ρ1 (shiftA P x) = 0 := by
    have h1 := congrArg ρ1 hid_full
    simp only [map_add, map_mul, map_zero, hρ1_comp, hρ1_Q Qα hQα_supp, hρ1_Q Qnum hQnum_supp] at h1
    exact h1
  have hdiff_degLe : ∀ m : Vertex 4 →₀ ℕ, mDeg m ≤ k →
      (Qα * ρ1 (truncSolve P m₀ x k) - Qnum).coeff m = 0 := by
    have hA1_0 : (ρ1 (shiftA P x)).coeff 0 ≠ 0 := by
      have h0 : (ρ1 (shiftA P x)).coeff 0 = (shiftA P x).coeff 0 := by
        simp only [ρ1]
        rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, aeval_def, eval_eval₂]
        have hid : (MvPolynomial.eval (0 : Vertex 4 → K)).comp (algebraMap K _) = RingHom.id K := by ext c; simp
        rw [hid]; change eval₂ (RingHom.id K) _ _ = eval₂ (RingHom.id K) _ _
        congr 1; funext v; split_ifs <;> simp
      rw [h0, coeff_zero_shiftA hMA]; exact hA0
    refine coeff_eq_zero_of_mul_coeff_eq_zero_degLe hA1_0 k fun m hmk ↦ ?_
    have heq : (Qα * ρ1 (truncSolve P m₀ x k) - Qnum) * ρ1 (shiftA P x) =
        Qα * ρ1 (truncRem P m₀ x k) := by
      simp only [truncRem, map_add, map_mul]
      linear_combination -hid_on
    rw [heq, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hle : p.2 ≤ m := by rw [← Finset.mem_antidiagonal.mp hp]; exact le_add_self
    rw [hρ1_rem0 p.2 ((mDeg_le_of_le hle).trans hmk), mul_zero]
  -- Support of `E := Qα * ρ1(Z) - Qnum` is purely in `s0` AND every monomial in `E.support` has `e s0 > k`!
  let E := Qα * ρ1 (truncSolve P m₀ x k) - Qnum
  have hE_supp : ∀ e ∈ E.support, (∀ v ∈ e.support, v = s0) ∧ k < e s0 := by
    have hρ1Z_supp : ∀ e ∈ (ρ1 (truncSolve P m₀ x k)).support, ∀ v ∈ e.support, v = s0 := by
      intro e he v hv
      have hcoeff := coeff_aeval_partial_X_any (fun u ↦ if u = s0 then some u else none)
        (fun v₁ v₂ w h1 h2 ↦ by split_ifs at h1 h2; exact (Option.some.inj h1).trans (Option.some.inj h2).symm)
        (truncSolve P m₀ x k) e
      have hfun : (fun u : Vertex 4 ↦ Option.elim (if u = s0 then some u else none)
          (0 : MvPolynomial (Vertex 4) K) X) = (fun u ↦ if u = s0 then X u else 0) := by
        funext u; split_ifs <;> rfl
      rw [hfun] at hcoeff
      have hne := mem_support_iff.mp he
      change (aeval (fun u ↦ if u = s0 then X u else 0) (truncSolve P m₀ x k)).coeff e ≠ 0 at hne
      rw [hcoeff] at hne
      split_ifs at hne with h1
      · obtain ⟨u, hu⟩ := h1 v hv
        split_ifs at hu with hu1
        exact (Option.some.inj hu).symm.trans hu1
      · exact absurd rfl hne
    intro e he
    have hs0 : ∀ v ∈ e.support, v = s0 := by
      rcases Finset.mem_union.mp (support_sub_subset he) with h1 | h2
      · rcases Finset.mem_add.mp (support_mul _ _ h1) with ⟨e1, he1, e2, he2, rfl⟩
        intro v hv
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
        · exact hQα_supp e1 he1 v hv1
        · exact hρ1Z_supp e2 he2 v hv2
      · exact hQnum_supp e h2
    refine ⟨hs0, ?_⟩
    have hdeg_e : mDeg e = e s0 := by
      unfold mDeg; rw [Finsupp.sum]
      by_cases hmem : s0 ∈ e.support
      · rw [Finset.sum_eq_single s0]
        · intro v hv hne; exact absurd (hs0 v hv) hne
        · intro h; exact absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem]
        exact Finset.sum_eq_zero fun v hv ↦ absurd (hs0 v hv) (fun h ↦ hmem (h ▸ hv))
    by_contra hle
    exact (mem_support_iff.mp he) (hdiff_degLe e (by omega))
  -- Therefore `Qα * ρ(truncRem) = E * ρ(shiftA)` vanishes at `μ + single s0 r'` for ALL `r' ≤ k`!
  have hQα_ρR_zero (r' : ℕ) (hr' : r' ≤ k) :
      (Qα * ρ (truncRem P m₀ x k)).coeff (μ + Finsupp.single s0 r') = 0 := by
    have heq : Qα * ρ (truncRem P m₀ x k) = E * ρ (shiftA P x) := by
      simp only [E, truncRem, map_add, map_mul, hρ1_Z]
      linear_combination hid_full
    rw [heq, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases hp1 : p.1 ∈ E.support
    · exfalso
      have hsum := Finset.mem_antidiagonal.mp hp
      have hgt := (hE_supp p.1 hp1).2
      have hle : p.1 s0 ≤ (μ + Finsupp.single s0 r') s0 := by
        rw [← hsum]; simp
      have hμs0 : μ s0 = 0 := by
        by_contra hne
        have h1 := hμ s0 (Finsupp.mem_support_iff.mpr hne)
        have h2 : s0 m₀ = true := (singV_mem_onNt m₀).1
        rw [h2] at h1; exact Bool.noConfusion h1
      simp [hμs0] at hle
      omega
    · rw [notMem_support_iff.mp hp1, zero_mul]
  -- Cancel `Qα` by strong induction on `r' ≤ k`!
  have hind : ∀ r' : ℕ, r' ≤ k →
      (ρ (truncRem P m₀ x k)).coeff (μ + Finsupp.single s0 r') = 0 := by
    intro r'
    induction r' using Nat.strong_induction_on with
    | ind r' ih =>
      intro hr'
      have h0 := hQα_ρR_zero r' hr'
      rw [coeff_mul] at h0
      have hmem : ((0 : Vertex 4 →₀ ℕ), μ + Finsupp.single s0 r') ∈
          Finset.antidiagonal (μ + Finsupp.single s0 r') := by
        simp [Finset.mem_antidiagonal]
      rw [← Finset.add_sum_erase _ _ hmem] at h0
      have hrest : ∑ p ∈ (Finset.antidiagonal (μ + Finsupp.single s0 r')).erase
          (0, μ + Finsupp.single s0 r'), Qα.coeff p.1 * (ρ (truncRem P m₀ x k)).coeff p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        by_cases hp1 : p.1 ∈ Qα.support
        · have hne_pair := (Finset.mem_erase.mp hp).1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
          have hp1_ne : p.1 ≠ 0 := fun h1 ↦ hne_pair (Prod.ext h1 (by simpa [h1] using hsum))
          have hp1_s : p.1 = Finsupp.single s0 (p.1 s0) := by
            ext v; by_cases hv : v = s0
            · subst hv; rw [Finsupp.single_eq_same]
            · rw [Finsupp.single_eq_of_ne hv]
              by_contra hne
              exact hv (hQα_supp p.1 hp1 v (Finsupp.mem_support_iff.mpr hne))
          have hp1_pos : 0 < p.1 s0 := by
            by_contra hle0
            have h0s : p.1 s0 = 0 := Nat.eq_zero_of_le_zero (by omega)
            exact hp1_ne (by rw [hp1_s, h0s, Finsupp.single_zero])
          have hμs0 : μ s0 = 0 := by
            by_contra hne
            have h1 := hμ s0 (Finsupp.mem_support_iff.mpr hne)
            have h2 : s0 m₀ = true := (singV_mem_onNt m₀).1
            rw [h2] at h1; exact Bool.noConfusion h1
          have hle_r : p.1 s0 ≤ r' := by
            have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f s0) hsum
            simp [hμs0] at this; omega
          have hp2_eq : p.2 = μ + Finsupp.single s0 (r' - p.1 s0) := by
            ext v
            have hv := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) hsum
            by_cases hvs : v = s0
            · subst hvs; simp [hμs0] at hv ⊢; omega
            · have hp1v : p.1 v = 0 := by rw [hp1_s, Finsupp.single_eq_of_ne hvs]
              simp [hp1v, Finsupp.single_eq_of_ne hvs] at hv ⊢; exact hv
          rw [hp2_eq, ih (r' - p.1 s0) (by omega) (by omega), mul_zero]
        · rw [notMem_support_iff.mp hp1, zero_mul]
      rw [hrest, add_zero, hQα0] at h0
      exact (mul_eq_zero.mp h0).resolve_left hα
  -- Finally, `(ρ Q).coeff (μ + single s0 r) = Q.coeff (μ + single s0 r)`!
  have hfinal := hind r hr
  have hcoeff := coeff_aeval_partial_X_any (fun v ↦ if v m₀ = false ∨ v = s0 then some v else none)
    (fun v₁ v₂ w h1 h2 ↦ by
      by_cases hv1 : v₁ m₀ = false ∨ v₁ = s0 <;> by_cases hv2 : v₂ m₀ = false ∨ v₂ = s0 <;>
        simp [hv1, hv2] at h1 h2
      exact h1.trans h2.symm)
    (truncRem P m₀ x k) (μ + Finsupp.single s0 r)
  have hfun : (fun v : Vertex 4 ↦ Option.elim (if v m₀ = false ∨ v = s0 then some v else none)
      (0 : MvPolynomial (Vertex 4) K) X) = (fun v ↦ if v m₀ = false ∨ v = s0 then X v else 0) := by
    funext v; split_ifs <;> rfl
  rw [hfun] at hcoeff
  change (aeval (fun v ↦ if v m₀ = false ∨ v = s0 then X v else 0) (truncRem P m₀ x k)).coeff
      (μ + Finsupp.single s0 r) = 0 at hfinal
  rw [hcoeff] at hfinal
  have hcond : ∀ w ∈ (μ + Finsupp.single s0 r).support,
      ∃ v, (if v m₀ = false ∨ v = s0 then some v else none) = some w := by
    intro w hw
    refine ⟨w, ?_⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
    · simp [hμ w h1]
    · have hws : w = s0 := by
        by_contra hne
        have hne2 := Finsupp.mem_support_iff.mp h2
        rw [Finsupp.single_eq_of_ne hne] at hne2
        exact hne2 rfl
      simp [hws]
  have hpull : pullMonom (fun v ↦ if v m₀ = false ∨ v = s0 then some v else none)
      (μ + Finsupp.single s0 r) = μ + Finsupp.single s0 r := by
    ext v; rw [pullMonom_apply]
    by_cases hv : v m₀ = false ∨ v = s0
    · simp [hv]
    · simp only [hv, ↓reduceIte, Option.elim_none]
      push Not at hv
      have hμv : μ v = 0 := by
        by_contra hne; exact hv.1 (hμ v (Finsupp.mem_support_iff.mpr hne))
      rw [Finsupp.add_apply, hμv, zero_add, Finsupp.single_eq_of_ne hv.2]
  split_ifs at hfinal
  rw [hpull] at hfinal; exact hfinal

end SingVSeed

/-! ## 4. General `crossPoly4` Truncated-Solve Extractor (`CrossPolyTruncEngine`) -/

section CrossPolyTruncEngine

variable {K : Type*} [Field K]

/-- Binary weight of a 4-cube vertex (`8 v₀ + 4 v₁ + 2 v₂ + v₃`). -/
def vBinWt (v : Vertex 4) : ℕ :=
  (if v 0 then 8 else 0) + (if v 1 then 4 else 0) + (if v 2 then 2 else 0) + (if v 3 then 1 else 0)

/-- Total binary weight of a monomial `μ : Vertex 4 →₀ ℕ`. -/
def monomBinWt (μ : Vertex 4 →₀ ℕ) : ℕ :=
  μ.sum fun v c ↦ c * vBinWt v

theorem monomBinWt_add (μ₁ μ₂ : Vertex 4 →₀ ℕ) :
    monomBinWt (μ₁ + μ₂) = monomBinWt μ₁ + monomBinWt μ₂ := by
  simp [monomBinWt, Finsupp.sum_add_index', add_mul]

/-- Cleared upper face polynomial evaluated at an arbitrary polynomial `Z` at `top4V`:
`Φ (upperB4 i) + Z * Φ (upperA4 i)`. -/
def upperUZ4 {σ : Type*} (P : MvPolynomial (Vertex 4) K)
    (Φ : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial σ K)
    (Z : MvPolynomial σ K) (i : Fin 5) : MvPolynomial σ K :=
  Φ (upperB4 (polyFn P) i) + Z * Φ (upperA4 (polyFn P) i)

private theorem homog4_update_top' {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → A) (c : A) :
    homog4 Q (update n top4V c) (update d top4V 1) =
      c * homog4 Q (update n top4V 1) (update d top4V 1) +
        (1 - c) * homog4 Q (update n top4V 0) (update d top4V 1) := by
  simp only [homog4, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have key (a : A) :
      (∏ v ∈ S, update n top4V a v) * ∏ v ∈ Sᶜ, (update d top4V 1 v - update n top4V a v) =
        (if top4V ∈ S then a else 1 - a) *
          ((∏ v ∈ S.erase top4V, n v) * ∏ v ∈ Sᶜ.erase top4V, (d v - n v)) := by
    have hsub : (fun v ↦ update d top4V 1 v - update n top4V a v) =
        update (fun v ↦ d v - n v) top4V (1 - a) := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp
      · simp [update_of_ne hv]
    rw [show (∏ v ∈ Sᶜ, (update d top4V 1 v - update n top4V a v)) =
        ∏ v ∈ Sᶜ, update (fun v ↦ d v - n v) top4V (1 - a) v from by rw [hsub]]
    by_cases ht : top4V ∈ S
    · have ht' : top4V ∉ Sᶜ := by simpa using ht
      rw [Finset.prod_update_of_mem ht, Finset.prod_update_of_notMem ht',
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ht']
      simp only [ht, ↓reduceIte]; ring
    · have ht' : top4V ∈ Sᶜ := by simpa using ht
      rw [Finset.prod_update_of_notMem ht, Finset.prod_update_of_mem ht',
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ht]
      simp only [ht, ↓reduceIte]; ring
  rw [key c, key 1, key 0]
  split_ifs <;> ring

private theorem weight_le_four_v4 (v : Vertex 4) : weight v ≤ 4 := by revert v; decide
private theorem eq_top4V_of_weight_eq_four_v4 (v : Vertex 4) (h : weight v = 4) : v = top4V := by revert v h; decide
private theorem weight_insertNth_true_v4 (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) = weight v + 1 := by revert i v; decide
private theorem weight_insertNth_false_v4 (r : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth (α := fun _ ↦ Bool) r false v) = weight v := by revert r v; decide
private theorem weight_lt_four_of_ne_top4V (v : Vertex 4) (hv : v ≠ top4V) : weight v < 4 := by
  revert v hv; decide

private theorem ring_upperUZ4 {R : Type*} [CommRing R] {b a u a0 a1 z : R}
    (hB : b = a0) (hA : a = a1 - a0) (hU : u = z * a1 + (1 - z) * a0) :
    b + z * a = u := by
  rw [hB, hA, hU]; ring

theorem upperUZ4_eq_homog4 {σ : Type*} (P : MvPolynomial (Vertex 4) K)
    (Φ : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial σ K)
    (Z : MvPolynomial σ K) (i : Fin 5) :
    upperUZ4 P Φ Z i =
      homog4 (polyFn P)
        (update (fun v ↦ Φ (upperN4 (polyFn P) 0 i v)) top4V Z)
        (fun v ↦ Φ (upperD4 (polyFn P) 1 i v)) := by
  have hn (c : MvPolynomial (InitialVertex 4) K) :
      upperN4 (polyFn P) c i = update (upperN4 (polyFn P) 0 i) top4V c := by
    ext v; by_cases hv : v = top4V
    · subst hv; simp [upperN4, insertNth_true_top4, weight_top5]
    · rw [update_of_ne hv]
      have hlt : weight v < 4 := weight_lt_four_of_ne_top4V v hv
      have hw : weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) = weight v + 1 :=
        weight_insertNth_true_v4 i v
      by_cases h4 : weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) = 4
      · simp [upperN4, h4]
      · have hlt4 : weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) < 4 := by omega
        simp [upperN4, hlt4]
  have hd (c : MvPolynomial (InitialVertex 4) K) :
      upperD4 (polyFn P) c i = update (upperD4 (polyFn P) 1 i) top4V c := by
    ext v; by_cases hv : v = top4V
    · subst hv; simp [upperD4, insertNth_true_top4, weight_top5]
    · rw [update_of_ne hv]
      have hlt : weight v < 4 := weight_lt_four_of_ne_top4V v hv
      have hw : weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) = weight v + 1 :=
        weight_insertNth_true_v4 i v
      by_cases h4 : weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) = 4
      · simp [upperD4, h4]
      · have hlt4 : weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) < 4 := by omega
        simp [upperD4, hlt4]
  let n0 : Vertex 4 → MvPolynomial σ K := fun v ↦ Φ (upperN4 (polyFn P) 0 i v)
  let d1 : Vertex 4 → MvPolynomial σ K := fun v ↦ Φ (upperD4 (polyFn P) 1 i v)
  have hd1_top : update d1 top4V 1 = d1 := by
    ext v; by_cases hv : v = top4V
    · subst hv; simp [d1, upperD4, insertNth_true_top4, weight_top5]
    · simp [hv]
  have hB : Φ (upperB4 (polyFn P) i) = homog4 (polyFn P) (update n0 top4V 0) (update d1 top4V 1) := by
    rw [upperB4, map_homog4, hd1_top]
    congr 1; funext v; by_cases hv : v = top4V
    · subst hv; simp [n0, upperN4, insertNth_true_top4, weight_top5]
    · simp [n0, hv]
  have hA : Φ (upperA4 (polyFn P) i) =
      homog4 (polyFn P) (update n0 top4V 1) (update d1 top4V 1) -
        homog4 (polyFn P) (update n0 top4V 0) (update d1 top4V 1) := by
    have hA_raw : upperA4 (polyFn P) i =
        homog4 (polyFn P) (update (upperN4 (polyFn P) 0 i) top4V 1)
          (update (upperD4 (polyFn P) 1 i) top4V 1) -
        homog4 (polyFn P) (update (upperN4 (polyFn P) 0 i) top4V 0)
          (update (upperD4 (polyFn P) 1 i) top4V 1) := by
      rw [upperA4, hn 1, hd 0]
      simp only [homog4, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have key (p q : MvPolynomial (InitialVertex 4) K) :
          (∏ v ∈ S, update (upperN4 (polyFn P) 0 i) top4V q v) *
            ∏ v ∈ Sᶜ, (update (upperD4 (polyFn P) 1 i) top4V p v -
              update (upperN4 (polyFn P) 0 i) top4V q v) =
            (if top4V ∈ S then q else p - q) *
              ((∏ v ∈ S.erase top4V, upperN4 (polyFn P) 0 i v) *
                ∏ v ∈ Sᶜ.erase top4V, (upperD4 (polyFn P) 1 i v - upperN4 (polyFn P) 0 i v)) := by
        have hsub : (fun v ↦ update (upperD4 (polyFn P) 1 i) top4V p v -
            update (upperN4 (polyFn P) 0 i) top4V q v) =
            update (fun v ↦ upperD4 (polyFn P) 1 i v - upperN4 (polyFn P) 0 i v) top4V (p - q) := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp
          · simp [update_of_ne hv]
        rw [show (∏ v ∈ Sᶜ, (update (upperD4 (polyFn P) 1 i) top4V p v -
            update (upperN4 (polyFn P) 0 i) top4V q v)) =
            ∏ v ∈ Sᶜ, update (fun v ↦ upperD4 (polyFn P) 1 i v - upperN4 (polyFn P) 0 i v) top4V (p - q) v from by rw [hsub]]
        by_cases ht : top4V ∈ S
        · have ht' : top4V ∉ Sᶜ := by simpa using ht
          rw [Finset.prod_update_of_mem ht, Finset.prod_update_of_notMem ht',
            Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ht']
          simp only [ht, ↓reduceIte]; ring
        · have ht' : top4V ∈ Sᶜ := by simpa using ht
          rw [Finset.prod_update_of_notMem ht, Finset.prod_update_of_mem ht',
            Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ht]
          simp only [ht, ↓reduceIte]; ring
      rw [key 0 1, key 1 1, key 1 0]; split_ifs <;> ring
    rw [hA_raw, map_sub, map_homog4, map_homog4]
    have h1 : (fun v ↦ Φ (update (upperN4 (polyFn P) 0 i) top4V 1 v)) = update n0 top4V 1 := by
      funext v; by_cases hv : v = top4V <;> simp [n0, hv]
    have h0 : (fun v ↦ Φ (update (upperN4 (polyFn P) 0 i) top4V 0 v)) = update n0 top4V 0 := by
      funext v; by_cases hv : v = top4V <;> simp [n0, hv]
    have hd' : (fun v ↦ Φ (update (upperD4 (polyFn P) 1 i) top4V 1 v)) = update d1 top4V 1 := by
      funext v; by_cases hv : v = top4V <;> simp [d1, hv]
    rw [h1, h0, hd']
  have hU : homog4 (polyFn P) (update n0 top4V Z) d1 =
      Z * homog4 (polyFn P) (update n0 top4V 1) (update d1 top4V 1) +
        (1 - Z) * homog4 (polyFn P) (update n0 top4V 0) (update d1 top4V 1) := by
    conv_lhs => rw [← hd1_top]
    exact homog4_update_top' (polyFn P) n0 d1 Z
  exact ring_upperUZ4 hB hA hU

private theorem coeff_zero_Φ_eq_eval {σ : Type*} {x : Fin 4 → K}
    (Φ : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial σ K)
    (hΦ0 : ∀ w : InitialVertex 4, eval 0 (Φ (X w)) = splitBg5 x w)
    (p : MvPolynomial (InitialVertex 4) K) :
    (Φ p).coeff 0 = eval (splitBg5 x) p := by
  rw [coeff_zero_eq_eval_zero]
  have hcomp : (MvPolynomial.eval (0 : σ → K)).comp Φ.toRingHom = MvPolynomial.eval (splitBg5 x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro w
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_X]
      exact hΦ0 w
  exact RingHom.congr_fun hcomp p

/-- **Minimal-Order `crossPoly4` Extraction with Polynomial `Z`:**
for any polynomial `Z : MvPolynomial σ K` and `Φ` specializing to `splitBg5 x` at `0`,
if both `upperUZ4 P Φ Z i` and `upperUZ4 P Φ Z l` are `SubZero m₀`, their `m₀`-coefficients are EQUAL! -/
theorem crossPoly4_subZero_Z_eq [Infinite K] {σ : Type*} {m₀ : σ →₀ ℕ}
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (Φ : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial σ K)
    (hΦ0 : ∀ w : InitialVertex 4, eval 0 (Φ (X w)) = splitBg5 x w)
    (Z : MvPolynomial σ K) (i l : Fin 5)
    (hi : SubZero m₀ (upperUZ4 P Φ Z i))
    (hl : SubZero m₀ (upperUZ4 P Φ Z l)) :
    (upperUZ4 P Φ Z i).coeff m₀ = (upperUZ4 P Φ Z l).coeff m₀ := by
  have hcr : Φ (crossPoly4 (polyFn P) i l) = 0 := by
    rw [crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hc i l, map_zero]
  have hΦeq : upperUZ4 P Φ Z i * Φ (upperA4 (polyFn P) l) =
      upperUZ4 P Φ Z l * Φ (upperA4 (polyFn P) i) := by
    have hdiff : upperUZ4 P Φ Z i * Φ (upperA4 (polyFn P) l) -
        upperUZ4 P Φ Z l * Φ (upperA4 (polyFn P) i) = Φ (crossPoly4 (polyFn P) i l) := by
      simp only [upperUZ4, crossPoly4, map_sub, map_mul]; ring
    exact sub_eq_zero.mp (hdiff.trans hcr)
  have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m₀) hΦeq
  rw [coeff_mul_of_subZero hi, coeff_mul_of_subZero hl,
    coeff_zero_Φ_eq_eval Φ hΦ0, coeff_zero_Φ_eq_eval Φ hΦ0,
    eval_upperA4_splitBg5 hMA hΔ hreg l, eval_upperA4_splitBg5 hMA hΔ hreg i] at hcoeff
  have hne : eval x (allDegA P) ^ 4 * eval (shift4Val P x) (allDegA P) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hreg.2.2.1) hreg.2.2.2
  exact mul_right_cancel₀ hne hcoeff

/-- **Degree-`≤ k` Transport of `Z` across `crossPoly4 = 0`:**
if `upperUZ4 P Φ₀ Z l` vanishes on all monomials of total degree `≤ k`, then `upperUZ4 P Φ₀ Z i`
ALSO vanishes on all monomials of total degree `≤ k`! -/
theorem crossPoly4_degLe_Z_transport [Infinite K] {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (Φ₀ : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial σ K)
    (hΦ0 : ∀ w : InitialVertex 4, eval 0 (Φ₀ (X w)) = splitBg5 x w)
    (Z : MvPolynomial σ K) (k : ℕ) (i l : Fin 5)
    (hl : ∀ m : σ →₀ ℕ, mDeg m ≤ k → (upperUZ4 P Φ₀ Z l).coeff m = 0) :
    ∀ m : σ →₀ ℕ, mDeg m ≤ k → (upperUZ4 P Φ₀ Z i).coeff m = 0 := by
  have hcr : Φ₀ (crossPoly4 (polyFn P) i l) = 0 := by
    rw [crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hc i l, map_zero]
  have hΦeq : upperUZ4 P Φ₀ Z i * Φ₀ (upperA4 (polyFn P) l) =
      upperUZ4 P Φ₀ Z l * Φ₀ (upperA4 (polyFn P) i) := by
    have hdiff : upperUZ4 P Φ₀ Z i * Φ₀ (upperA4 (polyFn P) l) -
        upperUZ4 P Φ₀ Z l * Φ₀ (upperA4 (polyFn P) i) = Φ₀ (crossPoly4 (polyFn P) i l) := by
      simp only [upperUZ4, crossPoly4, map_sub, map_mul]; ring
    exact sub_eq_zero.mp (hdiff.trans hcr)
  have hAl0 : (Φ₀ (upperA4 (polyFn P) l)).coeff 0 ≠ 0 := by
    rw [coeff_zero_Φ_eq_eval Φ₀ hΦ0, eval_upperA4_splitBg5 hMA hΔ hreg l]
    exact mul_ne_zero (pow_ne_zero 4 hreg.2.2.1) hreg.2.2.2
  refine coeff_eq_zero_of_mul_coeff_eq_zero_degLe hAl0 k fun m hmk ↦ ?_
  rw [hΦeq, coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hle : p.1 ≤ m := by rw [← Finset.mem_antidiagonal.mp hp]; exact le_self_add
  rw [hl p.1 ((mDeg_le_of_le hle).trans hmk), zero_mul]

/-- Perturbation hom lifting every non-top `u : Vertex 4` into `InitialVertex 4` via `Fin.insertNth j false u`. -/
def liftJHom (bg : InitialData 4 K) (j : Fin 5) :
    MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  aeval fun w : InitialVertex 4 ↦
    if w.1 j = false then C (bg w) + X (Fin.removeNth j w.1) else C (bg w)

theorem liftJHom_eval_zero (bg : InitialData 4 K) (j : Fin 5) (w : InitialVertex 4) :
    eval 0 (liftJHom bg j (X w)) = bg w := by
  simp only [liftJHom, aeval_X]; split_ifs <;> simp

/-- Partial variable map induced by `liftJHom` on lower face `lower_r`. -/
def dropMap (j r : Fin 5) (v : Vertex 4) : Option (Vertex 4) :=
  if v ≠ top4V ∧ (Fin.insertNth (α := fun _ ↦ Bool) r false v) j = false then
    some (Fin.removeNth j (Fin.insertNth (α := fun _ ↦ Bool) r false v))
  else none

/-- Partial variable map induced by `liftJHom` on direct inputs of upper face `upper_i`. -/
def directMap (j i : Fin 5) (v : Vertex 4) : Option (Vertex 4) :=
  if weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) < 4 ∧
      (Fin.insertNth (α := fun _ ↦ Bool) i true v) j = false then
    some (Fin.removeNth j (Fin.insertNth (α := fun _ ↦ Bool) i true v))
  else none

theorem dropMap_injective (j r : Fin 5) :
    ∀ v₁ v₂ u : Vertex 4, dropMap j r v₁ = some u → dropMap j r v₂ = some u → v₁ = v₂ := by
  intro v₁ v₂ u h1 h2
  simp only [dropMap] at h1 h2
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  have hu1 : Fin.removeNth j (Fin.insertNth (α := fun _ ↦ Bool) r false v₁) = u := Option.some.inj h1
  have hu2 : Fin.removeNth j (Fin.insertNth (α := fun _ ↦ Bool) r false v₂) = u := Option.some.inj h2
  have hw1 : Fin.insertNth (α := fun _ ↦ Bool) j false u = Fin.insertNth (α := fun _ ↦ Bool) r false v₁ := by
    have h := Fin.insertNth_self_removeNth j (Fin.insertNth (α := fun _ ↦ Bool) r false v₁)
    rwa [hc1.2, hu1] at h
  have hw2 : Fin.insertNth (α := fun _ ↦ Bool) j false u = Fin.insertNth (α := fun _ ↦ Bool) r false v₂ := by
    have h := Fin.insertNth_self_removeNth j (Fin.insertNth (α := fun _ ↦ Bool) r false v₂)
    rwa [hc2.2, hu2] at h
  have hrem := congrArg (Fin.removeNth r) (hw1.symm.trans hw2)
  simpa [Fin.removeNth_insertNth] using hrem

theorem directMap_injective (j i : Fin 5) :
    ∀ v₁ v₂ u : Vertex 4, directMap j i v₁ = some u → directMap j i v₂ = some u → v₁ = v₂ := by
  intro v₁ v₂ u h1 h2
  simp only [directMap] at h1 h2
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  have hu1 : Fin.removeNth j (Fin.insertNth (α := fun _ ↦ Bool) i true v₁) = u := Option.some.inj h1
  have hu2 : Fin.removeNth j (Fin.insertNth (α := fun _ ↦ Bool) i true v₂) = u := Option.some.inj h2
  have hw1 : Fin.insertNth (α := fun _ ↦ Bool) j false u = Fin.insertNth (α := fun _ ↦ Bool) i true v₁ := by
    have h := Fin.insertNth_self_removeNth j (Fin.insertNth (α := fun _ ↦ Bool) i true v₁)
    rwa [hc1.2, hu1] at h
  have hw2 : Fin.insertNth (α := fun _ ↦ Bool) j false u = Fin.insertNth (α := fun _ ↦ Bool) i true v₂ := by
    have h := Fin.insertNth_self_removeNth j (Fin.insertNth (α := fun _ ↦ Bool) i true v₂)
    rwa [hc2.2, hu2] at h
  have hrem := congrArg (Fin.removeNth i) (hw1.symm.trans hw2)
  simpa [Fin.removeNth_insertNth] using hrem

theorem dropMap_self (j : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    dropMap j j v = some v := by
  simp [dropMap, hv, Fin.removeNth_insertNth]

theorem dropMap_some_iff (j r : Fin 5) (v u : Vertex 4) :
    dropMap j r v = some u ↔
      u ≠ top4V ∧ (Fin.insertNth (α := fun _ ↦ Bool) j false u) r = false ∧
      v = Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u) := by
  constructor
  · intro h
    simp only [dropMap] at h
    split_ifs at h with hc
    have hu : Fin.removeNth j (Fin.insertNth (α := fun _ ↦ Bool) r false v) = u := Option.some.inj h
    have hw : Fin.insertNth (α := fun _ ↦ Bool) j false u = Fin.insertNth (α := fun _ ↦ Bool) r false v := by
      have h' := Fin.insertNth_self_removeNth j (Fin.insertNth (α := fun _ ↦ Bool) r false v)
      rwa [hc.2, hu] at h'
    refine ⟨fun hut ↦ hc.1 ?_, ?_, ?_⟩
    · have hwu : weight (Fin.insertNth (α := fun _ ↦ Bool) j false u) = 4 := by
        rw [hut, weight_insertNth_false_v4]; decide
      have hwv : weight v = 4 := by rw [← weight_insertNth_false_v4 r v, ← hw, hwu]
      exact eq_top4V_of_weight_eq_four_v4 v hwv
    · rw [hw]; simp
    · rw [hw, Fin.removeNth_insertNth]
  · rintro ⟨hu_nt, hr, rfl⟩
    have hw : Fin.insertNth (α := fun _ ↦ Bool) r false
        (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u)) =
        Fin.insertNth (α := fun _ ↦ Bool) j false u := by
      have h' := Fin.insertNth_self_removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u)
      rwa [hr] at h'
    have hv_nt : Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u) ≠ top4V := by
      intro hvt
      have hwu : weight u = 4 := by
        rw [← weight_insertNth_false_v4 j u, ← hw, hvt, weight_insertNth_false_v4]; decide
      exact hu_nt (eq_top4V_of_weight_eq_four_v4 u hwu)
    simp only [dropMap, hw, Fin.insertNth_apply_same, Fin.removeNth_insertNth, hv_nt,
      ne_eq, not_false_eq_true, and_self, ↓reduceIte]

/-- Truncated on-facet solve pulled back along `dropMap j r` for lower face `r`. -/
def zLower (P : MvPolynomial (Vertex 4) K) (m₀ : Fin 4) (x : Fin 4 → K) (k : ℕ) (j r : Fin 5) :
    MvPolynomial (Vertex 4) K :=
  aeval (fun v ↦ Option.elim (dropMap j r v) (0 : MvPolynomial (Vertex 4) K) X)
    (truncSolve P m₀ x k)

private theorem splitBg5_eq_splitProfX_v4 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (r : Fin 5) (v : Vertex 4) (hv : v ≠ top4V)
    (hlt : weight (Fin.insertNth (α := fun _ ↦ Bool) r false v) < 4) :
    splitBg5 x ⟨Fin.insertNth (α := fun _ ↦ Bool) r false v, hlt⟩ = splitProfX P x v := by
  have hwt : weight (Fin.insertNth (α := fun _ ↦ Bool) r false v) = weight v := weight_insertNth_false_v4 r v
  have hlt4 : weight v < 4 := weight_lt_four_of_ne_top4V v hv
  simp only [splitBg5, splitProfX_eq_weightFin5]
  have hidx : (⟨weight (Fin.insertNth (α := fun _ ↦ Bool) r false v), hlt⟩ : Fin 4) =
      ⟨weight v, hlt4⟩ := Fin.ext hwt
  rw [hidx]
  have hwf : weightFin5 v = (⟨weight v, by omega⟩ : Fin 5) := rfl
  rw [hwf]
  have hmatch : ∀ (n : ℕ) (h4 : n < 4) (h5 : n < 5),
      x ⟨n, h4⟩ = ![x 0, x 1, x 2, x 3, x4Val P x] ⟨n, h5⟩ := by
    intro n h4 h5; interval_cases n <;> rfl
  exact hmatch (weight v) hlt4 (by omega)

/-- Exact lower-face remainder under `liftJHom`:
`Φ (lowerB4 r) + (C x₄ + zLower r) * Φ (lowerA4 r) = aeval (dropMap j r) (truncRem P m₀ x k)`! -/
theorem lowerRem_liftJHom [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m₀ : Fin 4) (x : Fin 4 → K) (k : ℕ) (j r : Fin 5) :
    liftJHom (splitBg5 x) j (lowerB4 (polyFn P) r) +
      (C (x4Val P x) + zLower P m₀ x k j r) * liftJHom (splitBg5 x) j (lowerA4 (polyFn P) r) =
    aeval (fun v ↦ Option.elim (dropMap j r v) (0 : MvPolynomial (Vertex 4) K) X)
      (truncRem P m₀ x k) := by
  let Φ := liftJHom (splitBg5 x) j
  let φ : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ Option.elim (dropMap j r v) 0 X
  have hwt_lt (v : Vertex 4) (hv : v ≠ top4V) : weight (Fin.insertNth (α := fun _ ↦ Bool) r false v) < 4 := by
    rw [weight_insertNth_false_v4]; exact weight_lt_four_of_ne_top4V v hv
  have hvec_eval (c : MvPolynomial (InitialVertex 4) K) :
      Φ (homog4 (polyFn P) (lowerVec4 c r) 1) =
        aeval (fun v ↦ if v = top4V then Φ c else C (splitProfX P x v) + φ v) P := by
    rw [map_homog4]
    have h1 : (fun v : Vertex 4 ↦ Φ ((1 : Vertex 4 → MvPolynomial (InitialVertex 4) K) v)) = 1 := by
      funext v; simp only [Pi.one_apply, map_one]
    have hhom : homog4 (polyFn P) (fun v ↦ Φ (lowerVec4 c r v))
        (fun v ↦ Φ ((1 : Vertex 4 → MvPolynomial (InitialVertex 4) K) v)) =
        homog4 (polyFn P) (fun v ↦ Φ (lowerVec4 c r v)) 1 :=
      congrArg (homog4 (polyFn P) (fun v ↦ Φ (lowerVec4 c r v))) h1
    rw [hhom, homog4_polyFn_one hMA]
    refine congrArg (fun f ↦ aeval f P) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [lowerVec4, weight_insertNth_false_top]
    · have hlt := hwt_lt v hv
      simp only [lowerVec4, hlt, ↓reduceDIte, hv, ↓reduceIte, Φ, liftJHom, aeval_X,
        splitBg5_eq_splitProfX_v4 P x r v hv hlt, φ, dropMap, ne_eq, not_false_eq_true, true_and]
      by_cases hj : (Fin.insertNth (α := fun _ ↦ Bool) r false v) j = false <;> simp [hj]
  have hB : Φ (lowerB4 (polyFn P) r) =
      aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
        else C (splitProfX P x v) + φ v) P := by
    rw [lowerB4, hvec_eval 0]; simp
  have hA : Φ (lowerA4 (polyFn P) r) = aeval φ (shiftA P x) := by
    rw [lowerA4, lowerB4, map_sub, hvec_eval 1, hvec_eval 0]
    simp only [map_one, map_zero]
    have hP : P = aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P +
        X top4V * pderiv top4V P := by
      refine MvPolynomial.funext fun f ↦ ?_
      have hev : eval f (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P) =
          eval (update f top4V 0) P := by
        rw [aeval_def, eval_eval₂]
        have hid : (MvPolynomial.eval f).comp (algebraMap K _) = RingHom.id K := by ext c; simp
        rw [hid]; change eval₂ (RingHom.id K) _ P = eval₂ (RingHom.id K) _ P
        congr 1; funext v; by_cases hv : v = top4V <;> simp [hv]
      rw [map_add, map_mul, eval_X, hev]
      have hlin := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
      rw [update_eq_self] at hlin; linear_combination hlin
    have hev_t (t : MvPolynomial (Vertex 4) K) :
        aeval (fun v ↦ if v = top4V then t else C (splitProfX P x v) + φ v) P =
          aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
            else C (splitProfX P x v) + φ v) P + t * aeval φ (shiftA P x) := by
      conv_lhs => arg 2; rw [hP]
      rw [map_add, map_mul, aeval_X, ite_eq_left rfl]
      have h1 : aeval (fun v ↦ if v = top4V then t else C (splitProfX P x v) + φ v)
          (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P) =
        aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
          else C (splitProfX P x v) + φ v) P := by
        have hcomp :
            (aeval (R := K) (fun v ↦ if v = top4V then t else C (splitProfX P x v) + φ v)).toRingHom.comp
              (aeval (R := K) (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0)).toRingHom =
            (aeval (R := K) (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
              else C (splitProfX P x v) + φ v)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro v; by_cases hv : v = top4V <;> simp [hv]
        exact RingHom.congr_fun hcomp P
      have h2 : aeval (fun v ↦ if v = top4V then t else C (splitProfX P x v) + φ v) (pderiv top4V P) =
          aeval φ (shiftA P x) := by
        have hcomp : (aeval (R := K) φ).toRingHom.comp
            (aeval (R := K) (fun v ↦ C (splitProfX P x v) + X v)).toRingHom =
            (aeval (R := K) (fun v ↦ C (splitProfX P x v) + φ v)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro v; simp
        have h2a : aeval φ (shiftA P x) = aeval (fun v ↦ C (splitProfX P x v) + φ v) (pderiv top4V P) :=
          RingHom.congr_fun hcomp (pderiv top4V P)
        rw [h2a]
        exact aeval_eq_of_degreeOf_zero (degreeOf_pderiv_top4V_zero hMA) _ _ fun w hw ↦ by simp [hw]
      rw [h1, h2]
    rw [hev_t 1]; ring
  have hB_add : Φ (lowerB4 (polyFn P) r) + C (x4Val P x) * Φ (lowerA4 (polyFn P) r) =
      aeval φ (shiftB P x) := by
    have hcomp : (aeval (R := K) φ).toRingHom.comp
        (aeval (R := K) (fun v ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + X v)).toRingHom =
        (aeval (R := K) (fun v ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + φ v)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v; by_cases hv : v = top4V <;> simp [hv]
    have hshB : aeval φ (shiftB P x) =
        aeval (fun v ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + φ v) P :=
      RingHom.congr_fun hcomp P
    rw [hshB, hB, hA]
    have hP : P = aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P +
        X top4V * pderiv top4V P := by
      refine MvPolynomial.funext fun f ↦ ?_
      have hev : eval f (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P) =
          eval (update f top4V 0) P := by
        rw [aeval_def, eval_eval₂]
        have hid : (MvPolynomial.eval f).comp (algebraMap K _) = RingHom.id K := by ext c; simp
        rw [hid]; change eval₂ (RingHom.id K) _ P = eval₂ (RingHom.id K) _ P
        congr 1; funext v; by_cases hv : v = top4V <;> simp [hv]
      rw [map_add, map_mul, eval_X, hev]
      have hlin := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
      rw [update_eq_self] at hlin; linear_combination hlin
    conv_rhs => arg 2; rw [hP]
    rw [map_add, map_mul, aeval_X, ite_eq_left rfl]
    have h1 : aeval (fun v ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + φ v)
        (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P) =
      aeval (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
        else C (splitProfX P x v) + φ v) P := by
      have hcomp2 :
          (aeval (R := K) (fun v ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + φ v)).toRingHom.comp
            (aeval (R := K) (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0)).toRingHom =
          (aeval (R := K) (fun v ↦ if v = top4V then (0 : MvPolynomial (Vertex 4) K)
            else C (splitProfX P x v) + φ v)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; by_cases hv : v = top4V <;> simp [hv]
      exact RingHom.congr_fun hcomp2 P
    have h2 : aeval (fun v ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + φ v) (pderiv top4V P) =
        aeval φ (shiftA P x) := by
      have hcomp2 : (aeval (R := K) φ).toRingHom.comp
          (aeval (R := K) (fun v ↦ C (splitProfX P x v) + X v)).toRingHom =
          (aeval (R := K) (fun v ↦ C (splitProfX P x v) + φ v)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; simp
      have h2a : aeval φ (shiftA P x) = aeval (fun v ↦ C (splitProfX P x v) + φ v) (pderiv top4V P) :=
        RingHom.congr_fun hcomp2 (pderiv top4V P)
      rw [h2a]
      exact aeval_eq_of_degreeOf_zero (degreeOf_pderiv_top4V_zero hMA) _ _ fun w hw ↦ by simp [hw]
    rw [h1, h2]
  simp only [truncRem, map_add, map_mul]
  change Φ (lowerB4 (polyFn P) r) + (C (x4Val P x) + zLower P m₀ x k j r) * Φ (lowerA4 (polyFn P) r) =
    aeval φ (shiftB P x) + zLower P m₀ x k j r * aeval φ (shiftA P x)
  linear_combination hB_add + zLower P m₀ x k j r * hA

/-- Exact coefficient of the `lower_r` remainder under `liftJHom` at ANY monomial `m` with `m top4V = 0`! -/
theorem coeff_lowerRem_liftJHom [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m₀ : Fin 4) (x : Fin 4 → K) (k : ℕ) (j r : Fin 5)
    (m : Vertex 4 →₀ ℕ) (hmtop : m top4V = 0) :
    (liftJHom (splitBg5 x) j (lowerB4 (polyFn P) r) +
      (C (x4Val P x) + zLower P m₀ x k j r) * liftJHom (splitBg5 x) j (lowerA4 (polyFn P) r)).coeff m =
    if ∀ u ∈ m.support, (Fin.insertNth (α := fun _ ↦ Bool) j false u) r = false then
      (truncRem P m₀ x k).coeff (pullMonom (dropMap j r) m)
    else 0 := by
  rw [lowerRem_liftJHom hMA m₀ x k j r, coeff_aeval_partial_X_any (dropMap j r) (dropMap_injective j r)]
  have hiff : (∀ u ∈ m.support, ∃ v, dropMap j r v = some u) ↔
      (∀ u ∈ m.support, (Fin.insertNth (α := fun _ ↦ Bool) j false u) r = false) := by
    constructor
    · intro h u hu
      obtain ⟨v, hv⟩ := h u hu
      exact ((dropMap_some_iff j r v u).mp hv).2.1
    · intro h u hu
      have hu_nt : u ≠ top4V := fun heq ↦ (Finsupp.mem_support_iff.mp hu) (heq ▸ hmtop)
      exact ⟨Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u),
        (dropMap_some_iff j r _ u).mpr ⟨hu_nt, h u hu, rfl⟩⟩
  split_ifs
  · rfl
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · rfl

/-- **Nonlinear Substitution Vanishing Lemma (the heart of Step B):**
if `ψ : Vertex 4 → MvPolynomial (Vertex 4) K` acts linearly with strict binary-weight decrease on
`off m₀` (`v m₀ = false`), maps `onNt m₀` to zero-constant polynomials supported strictly on
`onNt m₀`, and kills `top4V`, then `aeval ψ Q` vanishes on EVERY `m' ≤ μ + α` whenever `Q` vanishes
on pure `onNt` monomials of degree `≤ k` AND on all `(γ_off + γ_on)` with smaller `(mDeg, monomBinWt)`! -/
theorem coeff_aeval_offLinear_onZeroConst (m₀ : Fin 4)
    (embOff : Vertex 4 → Option (Vertex 4))
    (hemb_off : ∀ v u, embOff v = some u → v m₀ = false → u m₀ = false ∧ vBinWt v < vBinWt u)
    (ψ : Vertex 4 → MvPolynomial (Vertex 4) K)
    (hψ_off : ∀ v : Vertex 4, v m₀ = false → ψ v = Option.elim (embOff v) 0 X)
    (hψ_on0 : ∀ v : Vertex 4, v m₀ = true → v ≠ top4V → (ψ v).coeff 0 = 0)
    (hψ_on_supp : ∀ v : Vertex 4, v m₀ = true → v ≠ top4V → ∀ e ∈ (ψ v).support, isOnNt m₀ e)
    (hψ_top : ψ top4V = 0)
    (Q : MvPolynomial (Vertex 4) K) (k : ℕ) (μ α : Vertex 4 →₀ ℕ)
    (hμ : isOff m₀ μ) (hα : isOnNt m₀ α) (hαk : mDeg α ≤ k)
    (hQ_on : ∀ β : Vertex 4 →₀ ℕ, isOnNt m₀ β → mDeg β ≤ k → Q.coeff β = 0)
    (hQ_ih : ∀ γ_off γ_on : Vertex 4 →₀ ℕ,
      isOff m₀ γ_off → γ_off ≠ 0 → isOnNt m₀ γ_on → mDeg γ_on ≤ k →
      (mDeg γ_off < mDeg μ ∨ (mDeg γ_off = mDeg μ ∧ monomBinWt γ_off < monomBinWt μ)) →
      Q.coeff (γ_off + γ_on) = 0)
    (m' : Vertex 4 →₀ ℕ) (hm' : m' ≤ μ + α) :
    (aeval ψ Q).coeff m' = 0 := by
  classical
  -- Helper: any power of a zero-constant `onNt` polynomial has `isOnNt` support and `mDeg ≥ n`!
  have hpow_on (v : Vertex 4) (hvm : v m₀ = true) (hvnt : v ≠ top4V) (n : ℕ) :
      ∀ e ∈ (ψ v ^ n).support, isOnNt m₀ e ∧ n ≤ mDeg e := by
    induction n with
    | zero =>
      intro e he; simp only [pow_zero] at he
      have hne := mem_support_iff.mp he
      rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, coeff_C] at hne
      have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
      subst he0; exact ⟨isOnNt_zero m₀, Nat.zero_le _⟩
    | succ n ih =>
      intro e he; rw [pow_succ] at he
      rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
      obtain ⟨h1_on, h1_deg⟩ := ih e1 he1
      have h2_on := hψ_on_supp v hvm hvnt e2 he2
      have h2_ne0 : e2 ≠ 0 := fun h0 ↦ (mem_support_iff.mp he2) (h0 ▸ hψ_on0 v hvm hvnt)
      have h2_pos : 1 ≤ mDeg e2 := Nat.pos_of_ne_zero (fun h0 ↦ h2_ne0 (mDeg_eq_zero_iff.mp h0))
      rw [mDeg_add]
      exact ⟨isOnNt_add h1_on h2_on, by omega⟩
  have hprod_on (γ_on : Vertex 4 →₀ ℕ) (hγ_on : isOnNt m₀ γ_on) :
      ∀ e ∈ (γ_on.prod fun v n ↦ ψ v ^ n).support, isOnNt m₀ e ∧ mDeg γ_on ≤ mDeg e := by
    have hfin : ∀ s : Finset (Vertex 4), (∀ v ∈ s, v m₀ = true ∧ v ≠ top4V) →
        ∀ e ∈ (∏ v ∈ s, ψ v ^ γ_on v).support, isOnNt m₀ e ∧ (∑ v ∈ s, γ_on v) ≤ mDeg e := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ e he; simp only [Finset.prod_empty] at he
        have hne := mem_support_iff.mp he
        rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, coeff_C] at hne
        have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
        subst he0; exact ⟨isOnNt_zero m₀, by simp⟩
      | @insert v s hv ih =>
        intro hs e he
        rw [Finset.prod_insert hv] at he
        rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
        have hvs := hs v (Finset.mem_insert_self v s)
        obtain ⟨h1_on, h1_deg⟩ := hpow_on v hvs.1 hvs.2 (γ_on v) e1 he1
        obtain ⟨h2_on, h2_deg⟩ := ih (fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)) e2 he2
        rw [Finset.sum_insert hv, mDeg_add]
        exact ⟨isOnNt_add h1_on h2_on, by omega⟩
    exact hfin γ_on.support hγ_on
  have hprod_off (γ_off : Vertex 4 →₀ ℕ) (hγ_off : isOff m₀ γ_off) :
      ∀ e ∈ (γ_off.prod fun v n ↦ ψ v ^ n).support,
        isOff m₀ e ∧ mDeg e = mDeg γ_off ∧ (γ_off ≠ 0 → monomBinWt γ_off < monomBinWt e) := by
    have hfin : ∀ s : Finset (Vertex 4), (∀ v ∈ s, v m₀ = false ∧ γ_off v ≠ 0) →
        ∀ e ∈ (∏ v ∈ s, ψ v ^ γ_off v).support,
          isOff m₀ e ∧ mDeg e = (∑ v ∈ s, γ_off v) ∧
          (s.Nonempty → (∑ v ∈ s, γ_off v * vBinWt v) < monomBinWt e) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ e he; simp only [Finset.prod_empty] at he
        have hne := mem_support_iff.mp he
        rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, coeff_C] at hne
        have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
        subst he0; exact ⟨isOff_zero m₀, by simp, fun h ↦ by simp at h⟩
      | @insert v s hv ih =>
        intro hs e he
        rw [Finset.prod_insert hv] at he
        rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
        have hvs := hs v (Finset.mem_insert_self v s)
        rw [hψ_off v hvs.1] at he1
        cases hembv : embOff v with
        | none =>
          rw [hembv, Option.elim_none, zero_pow hvs.2] at he1
          simp at he1
        | some u =>
          rw [hembv, Option.elim_some, X_pow_eq_monomial] at he1
          have he1_eq : e1 = Finsupp.single u (γ_off v) := by
            have hne := mem_support_iff.mp he1
            rw [coeff_monomial] at hne
            by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
          subst he1_eq
          obtain ⟨hu_off, hu_lt⟩ := hemb_off v u hembv hvs.1
          obtain ⟨h2_off, h2_deg, h2_bw⟩ := ih (fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)) e2 he2
          have h1_off : isOff m₀ (Finsupp.single u (γ_off v)) := fun w hw ↦ by
            have hwu : w = u := by
              by_contra hne; exact (Finsupp.mem_support_iff.mp hw) (by rw [Finsupp.single_eq_of_ne hne])
            exact hwu ▸ hu_off
          refine ⟨isOff_add h1_off h2_off, ?_, ?_⟩
          · rw [mDeg_add, mDeg_single, h2_deg, Finset.sum_insert hv]
          · intro _
            rw [Finset.sum_insert hv, monomBinWt_add]
            have h1_bw : monomBinWt (Finsupp.single u (γ_off v)) = γ_off v * vBinWt u := by
              simp [monomBinWt]
            rw [h1_bw]
            have h1_lt : γ_off v * vBinWt v < γ_off v * vBinWt u :=
              Nat.mul_lt_mul_of_pos_left hu_lt (Nat.pos_of_ne_zero hvs.2)
            by_cases hsne : s.Nonempty
            · have h2_lt := h2_bw hsne; omega
            · rw [Finset.not_nonempty_iff_eq_empty.mp hsne, Finset.sum_empty]
              omega
    intro e he
    obtain ⟨ho, hd, hbw⟩ := hfin γ_off.support (fun v hv ↦ ⟨hγ_off v hv, Finsupp.mem_support_iff.mp hv⟩) e he
    refine ⟨ho, hd, fun hne ↦ hbw ?_⟩
    exact Finset.nonempty_iff_ne_empty.mpr (fun h0 ↦ hne (Finsupp.support_eq_empty.mp h0))
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  by_cases htop : γ top4V ≠ 0
  · have hzero : (γ.prod fun v n ↦ ψ v ^ n) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr htop) ?_
      rw [hψ_top, zero_pow htop]
    rw [hzero, coeff_zero_poly, mul_zero]
  · push Not at htop
    let γ_off : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v m₀ = false then γ v else 0
    let γ_on : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v m₀ = true then γ v else 0
    have hγ_off : isOff m₀ γ_off := fun v hv ↦ by
      have hne := Finsupp.mem_support_iff.mp hv
      change (if v m₀ = false then γ v else 0) ≠ 0 at hne
      cases h : v m₀ <;> simp [h] at hne ⊢
    have hγ_on : isOnNt m₀ γ_on := fun v hv ↦ by
      have hne := Finsupp.mem_support_iff.mp hv
      change (if v m₀ = true then γ v else 0) ≠ 0 at hne
      cases h : v m₀
      · simp [h] at hne
      · refine ⟨rfl, fun hvt ↦ ?_⟩; subst hvt; simp [htop] at hne
    have hsplit : γ = γ_off + γ_on := by
      ext v; change γ v = (if v m₀ = false then γ v else 0) + (if v m₀ = true then γ v else 0)
      cases v m₀ <;> simp
    have hprod_split : (γ.prod fun v n ↦ ψ v ^ n) =
        (γ_off.prod fun v n ↦ ψ v ^ n) * (γ_on.prod fun v n ↦ ψ v ^ n) := by
      rw [hsplit]
      exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    by_cases hm'mem : m' ∈ (γ.prod fun v n ↦ ψ v ^ n).support
    · rw [hprod_split] at hm'mem
      rcases Finset.mem_add.mp (support_mul _ _ hm'mem) with ⟨e_off, he_off, e_on, he_on, hm'eq⟩
      obtain ⟨he_off_is, he_off_deg, he_off_bw⟩ := hprod_off γ_off hγ_off e_off he_off
      obtain ⟨he_on_is, he_on_deg⟩ := hprod_on γ_on hγ_on e_on he_on
      -- Since `e_off + e_on = m' ≤ μ + α`, we get `e_off ≤ μ` and `e_on ≤ α`!
      have he_off_le : e_off ≤ μ := by
        intro v
        by_cases hv : v ∈ e_off.support
        · have hvm : v m₀ = false := he_off_is v hv
          have hαv : α v = 0 := by
            by_contra hne
            have := (hα v (Finsupp.mem_support_iff.mpr hne)).1
            rw [hvm] at this; exact Bool.noConfusion this
          have h1 := hm' v
          rw [← hm'eq, Finsupp.add_apply, Finsupp.add_apply, hαv, add_zero] at h1
          omega
        · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
      have he_on_le : e_on ≤ α := by
        intro v
        by_cases hv : v ∈ e_on.support
        · have hvm : v m₀ = true := (he_on_is v hv).1
          have hμv : μ v = 0 := by
            by_contra hne
            have := hμ v (Finsupp.mem_support_iff.mpr hne)
            rw [hvm] at this; exact Bool.noConfusion this
          have h1 := hm' v
          rw [← hm'eq, Finsupp.add_apply, Finsupp.add_apply, hμv, zero_add] at h1
          omega
        · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
      have hγon_k : mDeg γ_on ≤ k := he_on_deg.trans ((mDeg_le_of_le he_on_le).trans hαk)
      have hQγ0 : Q.coeff γ = 0 := by
        rw [hsplit]
        by_cases h0 : γ_off = 0
        · rw [h0, zero_add]; exact hQ_on γ_on hγ_on hγon_k
        · refine hQ_ih γ_off γ_on hγ_off h0 hγ_on hγon_k ?_
          have hdeg_le : mDeg γ_off ≤ mDeg μ := he_off_deg ▸ mDeg_le_of_le he_off_le
          by_cases hlt : mDeg γ_off < mDeg μ
          · exact Or.inl hlt
          · right
            have heq_deg : mDeg e_off = mDeg μ := by omega
            have heq_μ : e_off = μ := by
              by_contra hne
              have := mDeg_lt_of_lt he_off_le hne
              omega
            exact ⟨by omega, heq_μ ▸ he_off_bw h0⟩
      rw [hQγ0, zero_mul]
    · rw [notMem_support_iff.mp hm'mem, mul_zero]

private theorem v4_weight_cases (v : Vertex 4) :
    v = top4V ∨ (∃ q : Fin 4, v = lagW3 q) ∨ weight v ≤ 2 := by revert v; decide

private theorem lagW3_ne_top4V (q : Fin 4) : lagW3 q ≠ top4V := by revert q; decide

private theorem weight_insertNth_true_lagW3 (i : Fin 5) (q : Fin 4) :
    weight (Fin.insertNth (α := fun _ ↦ Bool) i true (lagW3 q)) = 4 := by revert i q; decide

private theorem missCoord_insertNth_true_lagW3 (i : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth (α := fun _ ↦ Bool) i true (lagW3 q)) = i.succAbove q := by
  revert i q; decide

private theorem weightFin5_lagW3_v4 (q : Fin 4) : weightFin5 (lagW3 q) = 3 := by revert q; decide

private theorem ne_top4V_of_weight_le_two_v4 (v : Vertex 4) (h : weight v ≤ 2) : v ≠ top4V := by
  revert v h; decide

private theorem weight_insertNth_true_lt_four_v4 (i : Fin 5) (v : Vertex 4) (h : weight v ≤ 2) :
    weight (Fin.insertNth (α := fun _ ↦ Bool) i true v) < 4 := by revert i v h; decide

private theorem directMap_lagW3_none (j l : Fin 5) (q : Fin 4) :
    directMap j l (lagW3 q) = none := by
  have hw4 := weight_insertNth_true_lagW3 l q
  simp [directMap, hw4]

private theorem upperN4_lagW3_eq (P : MvPolynomial (Vertex 4) K)
    (c : MvPolynomial (InitialVertex 4) K) (i : Fin 5) (q : Fin 4) :
    upperN4 (polyFn P) c i (lagW3 q) = -lowerB4 (polyFn P) (i.succAbove q) := by
  have hw4 := weight_insertNth_true_lagW3 i q
  simp only [upperN4, hw4, show ¬ (4 < 4) by decide, ↓reduceDIte, ↓reduceIte,
    missCoord_insertNth_true_lagW3]

private theorem upperD4_lagW3_eq (P : MvPolynomial (Vertex 4) K)
    (c : MvPolynomial (InitialVertex 4) K) (i : Fin 5) (q : Fin 4) :
    upperD4 (polyFn P) c i (lagW3 q) = lowerA4 (polyFn P) (i.succAbove q) := by
  have hw4 := weight_insertNth_true_lagW3 i q
  simp only [upperD4, hw4, show ¬ (4 < 4) by decide, ↓reduceIte,
    missCoord_insertNth_true_lagW3]

private theorem splitBg5_insertNth_true_v4 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (i : Fin 5) (v : Vertex 4) (hle : weight v ≤ 2) :
    splitBg5 x ⟨Fin.insertNth (α := fun _ ↦ Bool) i true v, weight_insertNth_true_lt_four_v4 i v hle⟩ =
      splitProfY P x v := by
  have hwt := weight_insertNth_true_v4 i v
  simp only [splitBg5, splitProfY_eq_weightFin5]
  have hidx : (⟨weight (Fin.insertNth (α := fun _ ↦ Bool) i true v),
      weight_insertNth_true_lt_four_v4 i v hle⟩ : Fin 4) = ⟨weight v + 1, by omega⟩ := Fin.ext hwt
  rw [hidx]
  have hwf : weightFin5 v = (⟨weight v, by omega⟩ : Fin 5) := rfl
  rw [hwf]
  have hmatch : ∀ (n : ℕ) (h2 : n ≤ 2) (h4 : n + 1 < 4) (h5 : n < 5),
      x ⟨n + 1, h4⟩ = ![x 1, x 2, x 3, x4Val P x, x5Val P x] ⟨n, h5⟩ := by
    intro n h2 h4 h5; interval_cases n <;> rfl
  exact hmatch (weight v) hle (by omega) (by omega)

private theorem coeff_add_eq' {σ : Type*} (p q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  (MvPolynomial.lcoeff K m).map_add p q

private def degLeMaskVec {σ : Type*} (d f r : Vertex 4 → MvPolynomial σ K)
    (T : Finset (Vertex 4)) : Vertex 4 → MvPolynomial σ K :=
  fun v ↦ if v ∈ T then d v * f v + r v else d v * f v

private theorem degLe_finset_abstract {σ : Type*} [DecidableEq σ] (k : ℕ)
    (H : (Vertex 4 → MvPolynomial σ K) → (Vertex 4 → MvPolynomial σ K) → MvPolynomial σ K)
    (base : MvPolynomial σ K) (d f r : Vertex 4 → MvPolynomial σ K)
    (h0 : H (degLeMaskVec d f r ∅) d = base)
    (hstep : ∀ (S : Finset (Vertex 4)) (a : Vertex 4), a ∉ S →
      ∃ q : MvPolynomial σ K,
        H (degLeMaskVec d f r (insert a S)) d - H (degLeMaskVec d f r S) d = r a * q)
    (hr : ∀ v, ∀ m : σ →₀ ℕ, mDeg m ≤ k → (r v).coeff m = 0)
    (T : Finset (Vertex 4)) :
    ∀ m : σ →₀ ℕ, mDeg m ≤ k →
      (H (degLeMaskVec d f r T) d - base).coeff m = 0 := by
  induction T using Finset.induction_on with
  | empty => intro m _; rw [h0, sub_self, coeff_zero_poly]
  | @insert a S ha ih =>
    intro m hmk
    obtain ⟨q, hdiff⟩ := hstep S a ha
    have hR : H (degLeMaskVec d f r (insert a S)) d - base =
        (H (degLeMaskVec d f r S) d - base) + r a * q := by
      have : ∀ x y z w : MvPolynomial σ K, x - y = w → x - z = (y - z) + w := fun _ _ _ _ h ↦ by rw [← h]; abel
      exact this _ _ _ _ hdiff
    rw [hR, coeff_add_eq', ih m hmk, zero_add, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hle : p.1 ≤ m := by rw [← Finset.mem_antidiagonal.mp hp]; exact le_self_add
    rw [hr a p.1 ((mDeg_le_of_le hle).trans hmk), zero_mul]

private theorem homog4_degLe_of_r_degLe [Infinite K] {σ : Type*} [DecidableEq σ] (k : ℕ)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (n d f r : Vertex 4 → MvPolynomial σ K)
    (hn : ∀ v, n v = d v * f v + r v)
    (hr : ∀ v, ∀ m : σ →₀ ℕ, mDeg m ≤ k → (r v).coeff m = 0) :
    ∀ m : σ →₀ ℕ, mDeg m ≤ k →
      (homog4 (polyFn P) n d - (∏ v, d v) * aeval f P).coeff m = 0 := by
  have h0 : homog4 (polyFn P) (degLeMaskVec d f r ∅) d = (∏ v, d v) * aeval f P := by
    have hvec : degLeMaskVec d f r ∅ = fun v ↦ d v * f v := by ext v; simp [degLeMaskVec]
    rw [hvec]
    have hm := homog4_mul (polyFn P) d f 1
    have hdm : (fun v ↦ d v * (1 : Vertex 4 → MvPolynomial σ K) v) = d := by ext v; simp
    rw [hdm] at hm
    rw [hm, homog4_polyFn_one hMA]
  have hstep : ∀ (S : Finset (Vertex 4)) (a : Vertex 4), a ∉ S →
      ∃ q : MvPolynomial σ K,
        homog4 (polyFn P) (degLeMaskVec d f r (insert a S)) d -
          homog4 (polyFn P) (degLeMaskVec d f r S) d = r a * q := by
    intro S a ha
    have hupd : degLeMaskVec d f r (insert a S) =
        update (degLeMaskVec d f r S) a (degLeMaskVec d f r S a + r a) := by
      ext v; by_cases hv : v = a
      · subst hv; simp [degLeMaskVec, ha]
      · simp [degLeMaskVec, hv]
    have hadd := homog4_update_add (polyFn P) (degLeMaskVec d f r S) d a (r a)
    exact ⟨_, by rw [hupd]; exact hadd⟩
  have hU := degLe_finset_abstract k (homog4 (polyFn P)) ((∏ v, d v) * aeval f P) d f r h0 hstep hr Finset.univ
  have hneq : degLeMaskVec d f r Finset.univ = n := by ext v; simp [degLeMaskVec, hn v]
  have hhom : homog4 (polyFn P) (degLeMaskVec d f r Finset.univ) d = homog4 (polyFn P) n d :=
    congrArg (fun x ↦ homog4 (polyFn P) x d) hneq
  intro m hmk
  rw [← hhom]
  exact hU m hmk

/-- **Master Step-B `crossPoly4` Truncated-Solve Comparison Theorem:**
for any lift `j : Fin 5`, companion face `i₀ : Fin 5` (receiving ZERO off-facet direct inputs),
and active face `l : Fin 5` (whose off-facet direct inputs strictly decrease `vBinWt`, whose
`onNt` direct inputs stay in `onNt`, and whose `lagW3 m₀` comes from a lower face receiving
ZERO `onNt` inputs), if every lower remainder `L_r` is `SubZero (μ + α)` and `truncRem_Y`
satisfies the outer `(mDeg, monomBinWt)` IH below `μ`, then:
`∑ q : Fin 4, G_{lagW3 q}(Y) * L_{i₀.succAbove q}(μ + α) = ∑ q : Fin 4, G_{lagW3 q}(Y) * L_{l.succAbove q}(μ + α)`! -/
theorem crossPoly4_trunc_sum_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (m₀ : Fin 4) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (k : ℕ) (j i₀ l : Fin 5) (μ α : Vertex 4 →₀ ℕ)
    (hμ : isOff m₀ μ) (hμ_ne : μ ≠ 0) (hα : isOnNt m₀ α) (hαk : mDeg α ≤ k)
    -- `dropMap` sends `onNt` into `onNt`, and for each `r`, `u ∈ onNt` pulls back either all into `onNt` or all into `off`!
    (hdrop_on : ∀ r : Fin 5, ∀ v u : Vertex 4, v m₀ = true → v ≠ top4V →
      dropMap j r v = some u → u m₀ = true ∧ u ≠ top4V)
    (hdrop_dichot : ∀ r : Fin 5,
      (∀ v u : Vertex 4, dropMap j r v = some u → u m₀ = true → v m₀ = true) ∨
      (∀ v u : Vertex 4, dropMap j r v = some u → u m₀ = true → v m₀ = false))
    -- Pure off-facet vanishing of `truncRem P m₀ x k` (immediate from Step A at `r = 0`!)
    (hoff_pure : ∀ γ_off : Vertex 4 →₀ ℕ, isOff m₀ γ_off → (truncRem P m₀ x k).coeff γ_off = 0)
    -- `i₀` has ZERO off-facet direct inputs
    (hi₀_no_off : ∀ v u : Vertex 4, directMap j i₀ v = some u → u m₀ = true ∧ u ≠ top4V)
    -- `l` preserves `off` with strict `vBinWt` decrease, preserves `onNt`, and keeps `lagW3 m₀` constant
    (hl_off : ∀ v u : Vertex 4, directMap j l v = some u → v m₀ = false → u m₀ = false ∧ vBinWt v < vBinWt u)
    (hl_on : ∀ v u : Vertex 4, directMap j l v = some u → v m₀ = true → u m₀ = true ∧ u ≠ top4V)
    (hl_lag_const : ∀ q : Fin 4, (lagW3 q) m₀ = false →
      ∀ v u : Vertex 4, v m₀ = true → v ≠ top4V → dropMap j (l.succAbove q) v ≠ some u)
    -- Every `lower_r` remainder is `SubZero (μ + α)`
    (hLsub : ∀ r : Fin 5, SubZero (μ + α)
      (liftJHom (splitBg5 x) j (lowerB4 (polyFn P) r) +
        (C (x4Val P x) + zLower P m₀ x k j r) * liftJHom (splitBg5 x) j (lowerA4 (polyFn P) r)))
    -- Outer IH on `truncRem P m₀ (shift4Val P x) k` below `μ`
    (hY_ih : ∀ γ_off γ_on : Vertex 4 →₀ ℕ,
      isOff m₀ γ_off → γ_off ≠ 0 → isOnNt m₀ γ_on → mDeg γ_on ≤ k →
      (mDeg γ_off < mDeg μ ∨ (mDeg γ_off = mDeg μ ∧ monomBinWt γ_off < monomBinWt μ)) →
      (truncRem P m₀ (shift4Val P x) k).coeff (γ_off + γ_on) = 0) :
    (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) *
      (liftJHom (splitBg5 x) j (lowerB4 (polyFn P) (i₀.succAbove q)) +
        (C (x4Val P x) + zLower P m₀ x k j (i₀.succAbove q)) *
          liftJHom (splitBg5 x) j (lowerA4 (polyFn P) (i₀.succAbove q))).coeff (μ + α)) =
    (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) *
      (liftJHom (splitBg5 x) j (lowerB4 (polyFn P) (l.succAbove q)) +
        (C (x4Val P x) + zLower P m₀ x k j (l.succAbove q)) *
          liftJHom (splitBg5 x) j (lowerA4 (polyFn P) (l.succAbove q))).coeff (μ + α)) := by
  classical
  let Φ := liftJHom (splitBg5 x) j
  let m₀_mon : Vertex 4 →₀ ℕ := μ + α
  have hm₀_ne : m₀_mon ≠ 0 := by
    intro h0
    apply hμ_ne
    ext v
    have hv := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) h0
    simp [m₀_mon] at hv
    exact hv.1
  -- Properties of `zLower`: zero constant term AND supported strictly on `onNt m₀`!
  have hzL_supp (r : Fin 5) : ∀ e ∈ (zLower P m₀ x k j r).support, isOnNt m₀ e ∧ 1 ≤ mDeg e := by
    intro e he
    have hne := mem_support_iff.mp he
    rw [zLower, coeff_aeval_partial_X_any (dropMap j r) (dropMap_injective j r)] at hne
    split_ifs at hne with h1
    · have hpull_mem : pullMonom (dropMap j r) e ∈ (truncSolve P m₀ x k).support :=
        mem_support_iff.mpr hne
      have hts := truncSolve_support k hpull_mem
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · obtain ⟨v, hv⟩ := h1 u hu
        have hv_mem : v ∈ (pullMonom (dropMap j r) e).support := by
          rw [Finsupp.mem_support_iff, pullMonom_apply, hv, Option.elim_some]
          exact Finsupp.mem_support_iff.mp hu
        exact hdrop_on r v u (hts.1 v hv_mem).1 (hts.1 v hv_mem).2 hv
      · have hne0 : e ≠ 0 := by
          intro h0; subst h0
          have hp0 : pullMonom (dropMap j r) 0 = 0 := by
            ext v; simp only [pullMonom_apply, Finsupp.coe_zero, Pi.zero_apply]
            cases dropMap j r v <;> rfl
          rw [hp0] at hts; simp at hts
        exact Nat.pos_of_ne_zero (fun h0 ↦ hne0 (mDeg_eq_zero_iff.mp h0))
    · exact absurd rfl hne
  have hzL_0 (r : Fin 5) : (zLower P m₀ x k j r).coeff 0 = 0 := by
    by_contra hne
    have := (hzL_supp r 0 (mem_support_iff.mpr hne)).2
    simp at this
  -- Define `lagIdx` and `ψU` cleanly without `Classical.choose`!
  let lagIdx : Vertex 4 → Option (Fin 4) := fun v ↦
    if v = lagW3 0 then some 0
    else if v = lagW3 1 then some 1
    else if v = lagW3 2 then some 2
    else if v = lagW3 3 then some 3
    else none
  have hlagIdx_eq (q : Fin 4) : lagIdx (lagW3 q) = some q := by revert q; decide
  have hlagIdx_none_of_le2 (v : Vertex 4) (h : weight v ≤ 2) : lagIdx v = none := by
    revert v h; decide
  have hlagIdx_none_top : lagIdx top4V = none := by decide
  let ψU (i : Fin 5) : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦
    match lagIdx v with
    | some q => zLower P m₀ x k j (i.succAbove q)
    | none => if v = top4V then 0 else Option.elim (directMap j i v) 0 X
  have hψU_lag (i : Fin 5) (q : Fin 4) : ψU i (lagW3 q) = zLower P m₀ x k j (i.succAbove q) := by
    simp [ψU, hlagIdx_eq]
  have hψU_top (i : Fin 5) : ψU i top4V = 0 := by
    simp [ψU, hlagIdx_none_top]
  have hψU_le2 (i : Fin 5) (v : Vertex 4) (hle : weight v ≤ 2) :
      ψU i v = Option.elim (directMap j i v) 0 X := by
    have hnt : v ≠ top4V := by revert v hle; decide
    simp [ψU, hlagIdx_none_of_le2 v hle, hnt]
  -- Define `Z_top := aeval (ψU l) (truncSolve P m₀ (shift4Val P x) k)`!
  let Z_top : MvPolynomial (Vertex 4) K := aeval (ψU l) (truncSolve P m₀ (shift4Val P x) k)
  -- `ψU l` maps `onNt m₀` to zero-constant polynomials supported strictly on `onNt m₀`!
  have hψl_on0 (v : Vertex 4) (hvm : v m₀ = true) (hvnt : v ≠ top4V) : (ψU l v).coeff 0 = 0 := by
    cases h : lagIdx v with
    | some q => simp only [ψU, h]; exact hzL_0 (l.succAbove q)
    | none =>
      simp only [ψU, h, hvnt, ↓reduceIte]
      cases hd : directMap j l v with
      | none => rfl
      | some u => simp [Option.elim_some]
  have hψl_on_supp (v : Vertex 4) (hvm : v m₀ = true) (hvnt : v ≠ top4V) :
      ∀ e ∈ (ψU l v).support, isOnNt m₀ e := by
    cases h : lagIdx v with
    | some q =>
      simp only [ψU, h]
      intro e he; exact (hzL_supp (l.succAbove q) e he).1
    | none =>
      simp only [ψU, h, hvnt, ↓reduceIte]
      cases hd : directMap j l v with
      | none => intro e he; simp at he
      | some u =>
        simp only [Option.elim_some]
        intro e he
        have heq : e = Finsupp.single u 1 := Finset.mem_singleton.mp (by rwa [support_X] at he)
        subst heq
        intro w hw
        have hwu : w = u := by
          by_contra hne; exact (Finsupp.mem_support_iff.mp hw) (by rw [Finsupp.single_eq_of_ne hne])
        subst hwu
        exact hl_on v w hd hvm
  -- `Z_top` has ZERO constant term AND is supported strictly on `onNt m₀`!
  have hZtop_supp : ∀ e ∈ Z_top.support, isOnNt m₀ e ∧ 1 ≤ mDeg e := by
    have hpow_on (v : Vertex 4) (hvm : v m₀ = true) (hvnt : v ≠ top4V) (n : ℕ) :
        ∀ e ∈ (ψU l v ^ n).support, isOnNt m₀ e ∧ n ≤ mDeg e := by
      induction n with
      | zero =>
        intro e he; simp only [pow_zero] at he
        have hne := mem_support_iff.mp he
        rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, coeff_C] at hne
        have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
        subst he0; exact ⟨isOnNt_zero m₀, Nat.zero_le _⟩
      | succ n ih =>
        intro e he; rw [pow_succ] at he
        rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
        obtain ⟨h1_on, h1_deg⟩ := ih e1 he1
        have h2_on := hψl_on_supp v hvm hvnt e2 he2
        have h2_ne0 : e2 ≠ 0 := fun h0 ↦ (mem_support_iff.mp he2) (h0 ▸ hψl_on0 v hvm hvnt)
        have h2_pos : 1 ≤ mDeg e2 := Nat.pos_of_ne_zero (fun h0 ↦ h2_ne0 (mDeg_eq_zero_iff.mp h0))
        rw [mDeg_add]; exact ⟨isOnNt_add h1_on h2_on, by omega⟩
    intro e he
    simp only [Z_top] at he
    rw [(truncSolve P m₀ (shift4Val P x) k).as_sum, map_sum] at he
    obtain ⟨β, hβ, hβe⟩ := Finset.mem_biUnion.mp (support_sum he)
    rw [aeval_monomial, algebraMap_eq] at hβe
    rcases Finset.mem_add.mp (support_mul _ _ hβe) with ⟨e1, he1, e2, he2, rfl⟩
    have he1z : e1 = 0 := by
      have hne := mem_support_iff.mp he1
      rw [coeff_C] at hne
      by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
    subst he1z; rw [zero_add]
    have hts := truncSolve_support k hβ
    have hfin : ∀ s : Finset (Vertex 4), (∀ v ∈ s, v m₀ = true ∧ v ≠ top4V) →
        ∀ e ∈ (∏ v ∈ s, ψU l v ^ β v).support, isOnNt m₀ e ∧ (∑ v ∈ s, β v) ≤ mDeg e := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ e he; simp only [Finset.prod_empty] at he
        have hne := mem_support_iff.mp he
        rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, coeff_C] at hne
        have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
        subst he0; exact ⟨isOnNt_zero m₀, by simp⟩
      | @insert v s hv ih =>
        intro hs e he
        rw [Finset.prod_insert hv] at he
        rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨f1, hf1, f2, hf2, rfl⟩
        have hvs := hs v (Finset.mem_insert_self v s)
        obtain ⟨h1_on, h1_deg⟩ := hpow_on v hvs.1 hvs.2 (β v) f1 hf1
        obtain ⟨h2_on, h2_deg⟩ := ih (fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)) f2 hf2
        rw [Finset.sum_insert hv, mDeg_add]; exact ⟨isOnNt_add h1_on h2_on, by omega⟩
    obtain ⟨hon, hdeg⟩ := hfin β.support hts.1 e2 he2
    exact ⟨hon, hts.2.1.trans hdeg⟩
  have hZtop_0 : Z_top.coeff 0 = 0 := by
    by_contra hne; have := (hZtop_supp 0 (mem_support_iff.mpr hne)).2; simp at this
  -- Base vectors `f_i` for `homog4_subZero_linearize` on any upper face `i`:
  let fU (i : Fin 5) : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦
    if v = top4V then C (x5Val P x) + Z_top else C (splitProfY P x v) + ψU i v
  have hfU_coeff0 (i : Fin 5) (v : Vertex 4) : (fU i v).coeff 0 = splitProfY P x v := by
    by_cases hv : v = top4V
    · subst hv
      simp only [fU, ↓reduceIte]
      change (MvPolynomial.lcoeff K 0) (C (x5Val P x) + Z_top) = splitProfY P x top4V
      rw [map_add]
      change (C (x5Val P x) : MvPolynomial (Vertex 4) K).coeff 0 + Z_top.coeff 0 = splitProfY P x top4V
      rw [coeff_C, ite_eq_left rfl, hZtop_0, add_zero, splitProfY_eq_weightFin5]; rfl
    · simp only [fU, hv, ↓reduceIte]
      change (MvPolynomial.lcoeff K 0) (C (splitProfY P x v) + ψU i v) = splitProfY P x v
      rw [map_add]
      change (C (splitProfY P x v) : MvPolynomial (Vertex 4) K).coeff 0 + (ψU i v).coeff 0 = splitProfY P x v
      have hψ0 : (ψU i v).coeff 0 = 0 := by
        cases h : lagIdx v with
        | some q => simp only [ψU, h]; exact hzL_0 (i.succAbove q)
        | none =>
          simp only [ψU, h, hv, ↓reduceIte]
          cases directMap j i v with
          | none => rfl
          | some u => simp [Option.elim_some]
      rw [coeff_C, ite_eq_left rfl, hψ0, add_zero]
  -- Core linearization lemma for any upper face `i`!
  have hlin_face (i : Fin 5) :
      let di : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ Φ (upperD4 (polyFn P) 1 i v)
      SubZero m₀_mon (upperUZ4 P Φ (C (x5Val P x) + Z_top) i - (∏ v, di v) * aeval (fU i) P) ∧
      (upperUZ4 P Φ (C (x5Val P x) + Z_top) i - (∏ v, di v) * aeval (fU i) P).coeff m₀_mon =
        -(eval x (allDegA P) ^ 3) *
          ∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) *
            (Φ (lowerB4 (polyFn P) (i.succAbove q)) +
              (C (x4Val P x) + zLower P m₀ x k j (i.succAbove q)) *
                Φ (lowerA4 (polyFn P) (i.succAbove q))).coeff m₀_mon := by
    intro di
    let ni : Vertex 4 → MvPolynomial (Vertex 4) K :=
      update (fun v ↦ Φ (upperN4 (polyFn P) 0 i v)) top4V (C (x5Val P x) + Z_top)
    let ri : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ ni v - di v * fU i v
    have hni_eq : ∀ v, ni v = di v * fU i v + ri v := fun v ↦ by simp [ri]
    have hri_val (v : Vertex 4) :
        ri v = match lagIdx v with
          | some q => -(Φ (lowerB4 (polyFn P) (i.succAbove q)) +
              (C (x4Val P x) + zLower P m₀ x k j (i.succAbove q)) *
                Φ (lowerA4 (polyFn P) (i.succAbove q)))
          | none => 0 := by
      rcases v4_weight_cases v with rfl | ⟨q, rfl⟩ | hle2
      · simp [ri, ni, di, fU, upperD4, insertNth_true_top4, weight_top5, hlagIdx_none_top]
      · have hnt := lagW3_ne_top4V q
        have hN := upperN4_lagW3_eq P 0 i q
        have hD := upperD4_lagW3_eq P 1 i q
        have hY_lag : splitProfY P x (lagW3 q) = x4Val P x := by
          rw [splitProfY_eq_weightFin5]; dsimp only; rw [weightFin5_lagW3_v4]; rfl
        simp only [ri, ni, di, fU, update_of_ne hnt, hnt, ↓reduceIte, hN, hD, hlagIdx_eq,
          hψU_lag, hY_lag, map_neg]
        ring
      · have hnt := ne_top4V_of_weight_le_two_v4 v hle2
        have hlt4 := weight_insertNth_true_lt_four_v4 i v hle2
        have hN : Φ (upperN4 (polyFn P) 0 i v) = C (splitProfY P x v) + Option.elim (directMap j i v) 0 X := by
          simp only [upperN4, hlt4, ↓reduceDIte, Φ, liftJHom, aeval_X, directMap,
            splitBg5_insertNth_true_v4 P x i v hle2]
          by_cases hj : (Fin.insertNth (α := fun _ ↦ Bool) i true v) j = false <;> simp [hj]
        have hD : Φ (upperD4 (polyFn P) 1 i v) = 1 := by
          simp [upperD4, hlt4]
        simp only [ri, ni, di, fU, update_of_ne hnt, hnt, ↓reduceIte, hN, hD, one_mul,
          hlagIdx_none_of_le2 v hle2, hψU_le2 i v hle2, sub_self]
    have hri_sub : ∀ v, SubZero m₀_mon (ri v) := fun v ↦ by
      rw [hri_val v]
      cases lagIdx v with
      | none => exact subZero_zero m₀_mon
      | some q => exact subZero_neg (hLsub (i.succAbove q))
    have hlin := homog4_subZero_linearize hm₀_ne hMA ni di (fU i) ri hni_eq hri_sub
    have hUeq : upperUZ4 P Φ (C (x5Val P x) + Z_top) i = homog4 (polyFn P) ni di :=
      upperUZ4_eq_homog4 P Φ (C (x5Val P x) + Z_top) i
    rw [hUeq]
    refine ⟨hlin.1, ?_⟩
    rw [hlin.2]
    have hdi0 (w : Vertex 4) : (di w).coeff 0 =
        match lagIdx w with
        | some _ => eval x (allDegA P)
        | none => 1 := by
      rcases v4_weight_cases w with rfl | ⟨q, rfl⟩ | hle2
      · simp [di, upperD4, insertNth_true_top4, weight_top5, hlagIdx_none_top]
      · simp only [di, upperD4_lagW3_eq P 1 i q, hlagIdx_eq]
        rw [coeff_zero_Φ_eq_eval Φ (liftJHom_eval_zero (splitBg5 x) j),
          eval_lowerA4_splitBg5 hMA x]
      · have hlt4 := weight_insertNth_true_lt_four_v4 i w hle2
        simp [di, upperD4, hlt4, hlagIdx_none_of_le2 w hle2]
    have hprod_lag (q : Fin 4) :
        ∏ w ∈ Finset.univ.erase (lagW3 q), (di w).coeff 0 = eval x (allDegA P) ^ 3 := by
      have hcard : ((Finset.univ.erase (lagW3 q)).filter (fun w : Vertex 4 ↦ (lagIdx w).isSome)).card = 3 := by
        revert q; decide
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase (lagW3 q))
        (fun w : Vertex 4 ↦ (lagIdx w).isSome)]
      have h1 : ∏ w ∈ (Finset.univ.erase (lagW3 q)).filter (fun w : Vertex 4 ↦ (lagIdx w).isSome),
          (di w).coeff 0 = eval x (allDegA P) ^ 3 := by
        calc ∏ w ∈ (Finset.univ.erase (lagW3 q)).filter (fun w : Vertex 4 ↦ (lagIdx w).isSome),
              (di w).coeff 0
            = ∏ _w ∈ (Finset.univ.erase (lagW3 q)).filter (fun w : Vertex 4 ↦ (lagIdx w).isSome),
                eval x (allDegA P) := by
              refine Finset.prod_congr rfl fun w hw ↦ ?_
              rw [hdi0 w]
              have hsome := (Finset.mem_filter.mp hw).2
              cases h : lagIdx w with
              | none => simp [h] at hsome
              | some _ => rfl
          _ = eval x (allDegA P) ^ 3 := by rw [Finset.prod_const, hcard]
      have h2 : ∏ w ∈ (Finset.univ.erase (lagW3 q)).filter (fun w : Vertex 4 ↦ ¬ (lagIdx w).isSome),
          (di w).coeff 0 = 1 := by
        refine Finset.prod_eq_one fun w hw ↦ ?_
        rw [hdi0 w]
        have hnone := (Finset.mem_filter.mp hw).2
        cases h : lagIdx w with
        | none => rfl
        | some _ => simp [h] at hnone
      rw [h1, h2, mul_one]
    -- Restrict the `Vertex 4` sum to the 4 `lagW3 q` vertices!
    have hsum_lag :
        (∑ v : Vertex 4, (∏ w ∈ Finset.univ.erase v, (di w).coeff 0) *
          eval (fun w ↦ (fU i w).coeff 0) (pderiv v P) * (ri v).coeff m₀_mon) =
        ∑ q : Fin 4, (∏ w ∈ Finset.univ.erase (lagW3 q), (di w).coeff 0) *
          eval (fun w ↦ (fU i w).coeff 0) (pderiv (lagW3 q) P) * (ri (lagW3 q)).coeff m₀_mon := by
      have hinj : Function.Injective (lagW3 : Fin 4 → Vertex 4) := by decide
      rw [← Finset.sum_image (f := fun v ↦ (∏ w ∈ Finset.univ.erase v, (di w).coeff 0) *
        eval (fun w ↦ (fU i w).coeff 0) (pderiv v P) * (ri v).coeff m₀_mon) (fun a _ b _ h ↦ hinj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      have hnone : lagIdx v = none := by
        by_contra hne
        cases h : lagIdx v with
        | none => exact hne h
        | some q =>
          apply hv
          have hvq : v = lagW3 q := by
            have : ∀ u : Vertex 4, ∀ r : Fin 4, lagIdx u = some r → u = lagW3 r := by decide
            exact this v q h
          exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hvq.symm⟩
      rw [hri_val v, hnone, coeff_zero_poly, mul_zero]
    rw [hsum_lag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hf0_eq : (fun w ↦ (fU i w).coeff 0) = splitProfY P x := funext (hfU_coeff0 i)
    rw [hprod_lag q, hf0_eq, hri_val (lagW3 q), hlagIdx_eq, coeff_neg]
    ring
  -- Step 1: On the active face `l`, `aeval (fU l) P = aeval (ψU l) (truncRem P m₀ (shift4Val P x) k)`!
  have haeval_fl : aeval (fU l) P = aeval (ψU l) (truncRem P m₀ (shift4Val P x) k) := by
    have hcomp : (aeval (R := K) (update (ψU l) top4V Z_top)).toRingHom.comp
        (aeval (R := K) (fun v ↦ C (splitProfX P (shift4Val P x) v) + X v)).toRingHom =
        (aeval (R := K) (fU l)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_add,
          aeval_C, algebraMap_eq, fU]
        by_cases hv : v = top4V
        · subst hv
          simp only [↓reduceIte, update_self]
          rw [splitProfX_eq_weightFin5]
          change C (x4Val P (shift4Val P x)) + Z_top = C (x5Val P x) + Z_top
          rfl
        · simp only [hv, ↓reduceIte, update_of_ne hv, splitProfY_eq_splitProfX_shift]
    have h1 : aeval (update (ψU l) top4V Z_top) (shiftEval (splitProfX P (shift4Val P x)) P) =
        aeval (fU l) P := RingHom.congr_fun hcomp P
    rw [← h1]
    rw [shiftEval_eq_shiftB_add_X_mul_shiftA hMA (shift4Val P x), map_add, map_mul, aeval_X, update_self]
    have hB_eq : aeval (update (ψU l) top4V Z_top) (shiftB P (shift4Val P x)) =
        aeval (ψU l) (shiftB P (shift4Val P x)) := by
      have hdeg0 : (shiftB P (shift4Val P x)).degreeOf top4V = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [degreeOf_eq_sup]
        exact Finset.sup_le fun e he ↦ le_of_eq (shiftB_support_top4V_zero P (shift4Val P x) he)
      exact aeval_eq_of_degreeOf_zero hdeg0 _ _ fun w hw ↦ update_of_ne hw _ _
    have hA_eq : aeval (update (ψU l) top4V Z_top) (shiftA P (shift4Val P x)) =
        aeval (ψU l) (shiftA P (shift4Val P x)) := by
      have hdeg0 : (shiftA P (shift4Val P x)).degreeOf top4V = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [degreeOf_eq_sup]
        exact Finset.sup_le fun e he ↦ le_of_eq (shiftA_support_top4V_zero hMA (shift4Val P x) he)
      exact aeval_eq_of_degreeOf_zero hdeg0 _ _ fun w hw ↦ update_of_ne hw _ _
    rw [hB_eq, hA_eq]
    simp only [truncRem, map_add, map_mul, Z_top]
  -- By `coeff_aeval_offLinear_onZeroConst`, `(aeval (fU l) P).coeff m' = 0` for ALL `m' ≤ m₀_mon`!
  have hfl_vanish (m' : Vertex 4 →₀ ℕ) (hm' : m' ≤ m₀_mon) : (aeval (fU l) P).coeff m' = 0 := by
    rw [haeval_fl]
    refine coeff_aeval_offLinear_onZeroConst m₀ (directMap j l) hl_off (ψU l)
      (fun v hv0 ↦ ?_) hψl_on0 hψl_on_supp (hψU_top l)
      (truncRem P m₀ (shift4Val P x) k) k μ α hμ hα hαk
      (fun β hβ hβk ↦ truncRem_coeff_onNt_eq_zero hMA hΔ m₀ hreg.2.1 hreg.2.2.2 k hβ hβk)
      hY_ih m' hm'
    cases h : lagIdx v with
    | none =>
      have hvnt : v ≠ top4V := fun ht ↦ by rw [ht] at hv0; exact Bool.noConfusion hv0
      simp [ψU, h, hvnt]
    | some q =>
      have hvq : v = lagW3 q := by
        have : ∀ u : Vertex 4, ∀ r : Fin 4, lagIdx u = some r → u = lagW3 r := by decide
        exact this v q h
      have hdir_none : directMap j l v = none := by rw [hvq]; exact directMap_lagW3_none j l q
      simp only [ψU, h, hdir_none, Option.elim_none]
      -- `zLower P m₀ x k j (l.succAbove q) = 0` because `hl_lag_const`!
      ext e
      rw [coeff_zero_poly, zLower, coeff_aeval_partial_X_any (dropMap j (l.succAbove q))
        (dropMap_injective j (l.succAbove q))]
      split_ifs with h1
      · by_cases he0 : e = 0
        · subst he0
          have hp0 : pullMonom (dropMap j (l.succAbove q)) 0 = 0 := by
            ext w; simp only [pullMonom_apply, Finsupp.coe_zero, Pi.zero_apply]
            cases dropMap j (l.succAbove q) w <;> rfl
          rw [hp0]; exact truncSolve_coeff_zero P m₀ x k
        · obtain ⟨u, hu⟩ : ∃ u, u ∈ e.support :=
            Finset.nonempty_iff_ne_empty.mpr (fun h0 ↦ he0 (Finsupp.support_eq_empty.mp h0))
          obtain ⟨w, hw⟩ := h1 u hu
          by_contra hne
          have hts := truncSolve_support k (mem_support_iff.mpr hne)
          have hw_mem : w ∈ (pullMonom (dropMap j (l.succAbove q)) e).support := by
            rw [Finsupp.mem_support_iff, pullMonom_apply, hw, Option.elim_some]
            exact Finsupp.mem_support_iff.mp hu
          exact hl_lag_const q (hvq ▸ hv0) w u (hts.1 w hw_mem).1 (hts.1 w hw_mem).2 hw
      · rfl
  -- Step 2: On `i₀`, `(aeval (fU i₀) P).coeff m' = 0` for ALL `m' ≤ m₀_mon`!
  -- First, `fU i₀` is supported strictly on `onNt m₀` (ZERO off-facet variables!).
  have hfi0_supp : ∀ e ∈ (aeval (fU i₀) P).support, isOnNt m₀ e := by
    have hf_on (v : Vertex 4) : ∀ e ∈ (fU i₀ v).support, isOnNt m₀ e := by
      intro e he
      by_cases hvt : v = top4V
      · subst hvt; simp only [fU, ↓reduceIte] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hC | hZ
        · have hne := mem_support_iff.mp hC
          rw [coeff_C] at hne
          have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
          subst he0; exact isOnNt_zero m₀
        · exact (hZtop_supp e hZ).1
      · simp only [fU, hvt, ↓reduceIte] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hC | hψ
        · have hne := mem_support_iff.mp hC
          rw [coeff_C] at hne
          have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
          subst he0; exact isOnNt_zero m₀
        · cases h : lagIdx v with
          | some q => simp only [ψU, h] at hψ; exact (hzL_supp (i₀.succAbove q) e hψ).1
          | none =>
            simp only [ψU, h, hvt, ↓reduceIte] at hψ
            cases hd : directMap j i₀ v with
            | none => simp [hd] at hψ
            | some u =>
              simp only [hd, Option.elim_some] at hψ
              have heq : e = Finsupp.single u 1 := Finset.mem_singleton.mp (by rwa [support_X] at hψ)
              subst heq
              intro w hw
              have hwu : w = u := by
                by_contra hne; exact (Finsupp.mem_support_iff.mp hw) (by rw [Finsupp.single_eq_of_ne hne])
              exact hwu ▸ hi₀_no_off v u hd
    have hgen (Q : MvPolynomial (Vertex 4) K) : ∀ e ∈ (aeval (fU i₀) Q).support, isOnNt m₀ e := by
      induction Q using MvPolynomial.induction_on with
      | C a =>
        intro e he; rw [aeval_C, algebraMap_eq] at he
        have hne := mem_support_iff.mp he
        rw [coeff_C] at hne
        have he0 : e = 0 := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
        subst he0; exact isOnNt_zero m₀
      | add p q hp hq =>
        intro e he; rw [map_add] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
        · exact hp e h
        · exact hq e h
      | mul_X p v ih =>
        intro e he; rw [map_mul, aeval_X] at he
        rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
        exact isOnNt_add (ih e1 he1) (hf_on v e2 he2)
    exact hgen P
  -- Project `upperUZ4` to `projOn` (`X v ↦ if v m₀ = true then X v else 0`) to transport deg ≤ k vanishing from `l` to `i₀`!
  let projOn : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun v ↦ if v m₀ = true then X v else 0)
  have hprojOn_eq (Q : MvPolynomial (Vertex 4) K) (hQ : ∀ e ∈ Q.support, isOnNt m₀ e) :
      projOn Q = Q := by
    rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [aeval_monomial, algebraMap_eq]
    have hprod : (e.prod fun v n ↦ (if v m₀ = true then (X v : MvPolynomial (Vertex 4) K) else 0) ^ n) =
        monomial e (1 : K) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ by simp [(hQ e he v hv).1]
    rw [hprod, C_mul_monomial, mul_one]
  let Φ₀ : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K := projOn.comp Φ
  have hΦ₀_0 (w : InitialVertex 4) : eval 0 (Φ₀ (X w)) = splitBg5 x w := by
    by_cases h1 : w.1 j = false <;> by_cases h2 : (Fin.removeNth j w.1) m₀ = true <;>
      simp [Φ₀, Φ, liftJHom, projOn, h1, h2]
  have hprojOn_Ztop : projOn (C (x5Val P x) + Z_top) = C (x5Val P x) + Z_top := by
    rw [map_add, aeval_C, algebraMap_eq, hprojOn_eq Z_top (fun e he ↦ (hZtop_supp e he).1)]
  -- Under `projOn`, every `lower_r` remainder vanishes on ALL `m` with `mDeg m ≤ k`!
  have hprojOn_lower_degLe (r : Fin 5) (m : Vertex 4 →₀ ℕ) (hmk : mDeg m ≤ k) :
      (projOn (Φ (lowerB4 (polyFn P) r) +
        (C (x4Val P x) + zLower P m₀ x k j r) * Φ (lowerA4 (polyFn P) r))).coeff m = 0 := by
    have hcoeff := coeff_aeval_partial_X_any (fun v ↦ if v m₀ = true then some v else none)
      (fun v₁ v₂ w h1 h2 ↦ by
        by_cases hv1 : v₁ m₀ = true <;> by_cases hv2 : v₂ m₀ = true <;> simp [hv1, hv2] at h1 h2
        exact h1.trans h2.symm)
      (Φ (lowerB4 (polyFn P) r) + (C (x4Val P x) + zLower P m₀ x k j r) * Φ (lowerA4 (polyFn P) r)) m
    have hfun : (fun v : Vertex 4 ↦ Option.elim (if v m₀ = true then some v else none)
        (0 : MvPolynomial (Vertex 4) K) X) = (fun v ↦ if v m₀ = true then X v else 0) := by
      funext v; split_ifs <;> rfl
    rw [hfun] at hcoeff
    change (aeval (fun v ↦ if v m₀ = true then X v else 0) _).coeff m = 0
    rw [hcoeff]
    split_ifs with h1
    · have hpull : pullMonom (fun v ↦ if v m₀ = true then some v else none) m = m := by
        ext v; rw [pullMonom_apply]
        by_cases hv : v m₀ = true
        · simp [hv]
        · simp only [hv]
          by_contra hne
          obtain ⟨u, hu⟩ := h1 v (Finsupp.mem_support_iff.mpr (Ne.symm hne))
          by_cases hu1 : u m₀ = true
          · simp only [hu1, ↓reduceIte, Option.some.injEq] at hu; exact hv (hu ▸ hu1)
          · simp [hu1] at hu
      rw [hpull]
      by_cases hmtop : m top4V = 0
      · rw [coeff_lowerRem_liftJHom hMA m₀ x k j r m hmtop]
        split_ifs with hdrop
        · rcases hdrop_dichot r with hon_all | hoff_all
          · refine truncRem_coeff_onNt_eq_zero hMA hΔ m₀ hreg.1 hreg.2.2.1 k ?_ ?_
            · intro v hv
              have hv_ne := Finsupp.mem_support_iff.mp hv
              rw [pullMonom_apply] at hv_ne
              cases hd : dropMap j r v with
              | none => simp [hd] at hv_ne
              | some u =>
                simp only [hd, Option.elim_some] at hv_ne
                have hu_mem : u ∈ m.support := Finsupp.mem_support_iff.mpr hv_ne
                obtain ⟨w, hw⟩ := h1 u hu_mem
                have hum : u m₀ = true := by
                  by_cases hw1 : w m₀ = true
                  · simp only [hw1, ↓reduceIte, Option.some.injEq] at hw; exact hw ▸ hw1
                  · simp [hw1] at hw
                have hv_nt : v ≠ top4V := by
                  intro hvt; subst hvt; simp [dropMap] at hd
                exact ⟨hon_all v u hd hum, hv_nt⟩
            · -- `mDeg (pullMonom (dropMap j r) m) ≤ mDeg m ≤ k` by injectivity of `dropMap j r`!
              have hdeg_le : mDeg (pullMonom (dropMap j r) m) ≤ mDeg m := by
                have hinj := dropMap_injective j r
                unfold mDeg
                rw [Finsupp.sum, Finsupp.sum]
                let f : Vertex 4 → Vertex 4 := fun v ↦ Option.elim (dropMap j r v) top4V id
                have hf_inj : Set.InjOn f (pullMonom (dropMap j r) m).support := by
                  intro v₁ hv₁ v₂ hv₂ heq
                  have h1_ne := Finsupp.mem_support_iff.mp hv₁
                  have h2_ne := Finsupp.mem_support_iff.mp hv₂
                  rw [pullMonom_apply] at h1_ne h2_ne
                  cases hd1 : dropMap j r v₁ with
                  | none => simp [hd1] at h1_ne
                  | some u₁ =>
                    cases hd2 : dropMap j r v₂ with
                    | none => simp [hd2] at h2_ne
                    | some u₂ =>
                      simp only [f, hd1, hd2, Option.elim_some, id_eq] at heq
                      exact hinj v₁ v₂ u₁ hd1 (heq ▸ hd2)
                have hf_maps : ∀ v ∈ (pullMonom (dropMap j r) m).support, f v ∈ m.support := by
                  intro v hv
                  have hv_ne := Finsupp.mem_support_iff.mp hv
                  rw [pullMonom_apply] at hv_ne
                  cases hd : dropMap j r v with
                  | none => simp [hd] at hv_ne
                  | some u =>
                    simp only [hd, Option.elim_some] at hv_ne
                    simpa [f, hd] using Finsupp.mem_support_iff.mpr hv_ne
                have hsum_eq :
                    ∑ v ∈ (pullMonom (dropMap j r) m).support, (pullMonom (dropMap j r) m) v =
                    ∑ u ∈ (pullMonom (dropMap j r) m).support.image f, m u := by
                  rw [Finset.sum_image (fun v₁ hv₁ v₂ hv₂ h ↦ hf_inj hv₁ hv₂ h)]
                  refine Finset.sum_congr rfl fun v hv ↦ ?_
                  have hv_ne := Finsupp.mem_support_iff.mp hv
                  rw [pullMonom_apply] at hv_ne ⊢
                  cases hd : dropMap j r v with
                  | none => simp [hd] at hv_ne
                  | some u => simp [f, hd]
                rw [hsum_eq]
                exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hf_maps)
              exact hdeg_le.trans hmk
          · refine hoff_pure (pullMonom (dropMap j r) m) fun v hv ↦ ?_
            have hv_ne := Finsupp.mem_support_iff.mp hv
            rw [pullMonom_apply] at hv_ne
            cases hd : dropMap j r v with
            | none => simp [hd] at hv_ne
            | some u =>
              simp only [hd, Option.elim_some] at hv_ne
              have hu_mem : u ∈ m.support := Finsupp.mem_support_iff.mpr hv_ne
              obtain ⟨w, hw⟩ := h1 u hu_mem
              have hum : u m₀ = true := by
                by_cases hw1 : w m₀ = true
                · simp only [hw1, ↓reduceIte, Option.some.injEq] at hw; exact hw ▸ hw1
                · simp [hw1] at hw
              exact hoff_all v u hd hum
        · rfl
      · -- If `m top4V ≠ 0`, `lowerRem_liftJHom` has ZERO `top4V` variables because `dropMap` never returns `top4V`!
        rw [lowerRem_liftJHom hMA m₀ x k j r, coeff_aeval_partial_X_any (dropMap j r) (dropMap_injective j r)]
        split_ifs with h2
        · exfalso
          obtain ⟨v, hv⟩ := h2 top4V (Finsupp.mem_support_iff.mpr hmtop)
          have := ((dropMap_some_iff j r v top4V).mp hv).1
          exact this rfl
        · rfl
    · rfl
  -- Under `projOn`, `upperUZ4 P Φ₀ (C x₅ + Z_top) l` vanishes on all `mDeg m ≤ k`!
  have hUZ_l_degLe (m : Vertex 4 →₀ ℕ) (hmk : mDeg m ≤ k) :
      (upperUZ4 P Φ₀ (C (x5Val P x) + Z_top) l).coeff m = 0 := by
    let nl0 : Vertex 4 → MvPolynomial (Vertex 4) K :=
      update (fun v ↦ Φ₀ (upperN4 (polyFn P) 0 l v)) top4V (C (x5Val P x) + Z_top)
    let dl0 : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ Φ₀ (upperD4 (polyFn P) 1 l v)
    let fl0 : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ projOn (fU l v)
    let rl0 : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ nl0 v - dl0 v * fl0 v
    have hrl0_val (v : Vertex 4) :
        rl0 v = projOn (update (fun w ↦ Φ (upperN4 (polyFn P) 0 l w)) top4V (C (x5Val P x) + Z_top) v -
          Φ (upperD4 (polyFn P) 1 l v) * fU l v) := by
      simp only [rl0, nl0, dl0, fl0, Φ₀, AlgHom.comp_apply, map_sub, map_mul]
      by_cases hv : v = top4V
      · subst hv; simp [hprojOn_Ztop]
      · simp [hv]
    have hrl0_degLe (v : Vertex 4) (m' : Vertex 4 →₀ ℕ) (hm'k : mDeg m' ≤ k) : (rl0 v).coeff m' = 0 := by
      rw [hrl0_val v]
      rcases v4_weight_cases v with rfl | ⟨q, rfl⟩ | hle2
      · simp [fU, upperD4, insertNth_true_top4, weight_top5]
      · have hnt := lagW3_ne_top4V q
        have hN := upperN4_lagW3_eq P 0 l q
        have hD := upperD4_lagW3_eq P 1 l q
        have hY_lag : splitProfY P x (lagW3 q) = x4Val P x := by
          rw [splitProfY_eq_weightFin5]; dsimp only; rw [weightFin5_lagW3_v4]; rfl
        have heq_neg :
            update (fun w ↦ Φ (upperN4 (polyFn P) 0 l w)) top4V (C (x5Val P x) + Z_top) (lagW3 q) -
              Φ (upperD4 (polyFn P) 1 l (lagW3 q)) * fU l (lagW3 q) =
            -(Φ (lowerB4 (polyFn P) (l.succAbove q)) +
              (C (x4Val P x) + zLower P m₀ x k j (l.succAbove q)) *
                Φ (lowerA4 (polyFn P) (l.succAbove q))) := by
          simp only [update_of_ne hnt, fU, hnt, ↓reduceIte, hN, hD, hψU_lag, hY_lag, map_neg]; ring
        rw [heq_neg, map_neg, coeff_neg, hprojOn_lower_degLe (l.succAbove q) m' hm'k, neg_zero]
      · have hnt := ne_top4V_of_weight_le_two_v4 v hle2
        have hlt4 := weight_insertNth_true_lt_four_v4 l v hle2
        have hN : Φ (upperN4 (polyFn P) 0 l v) = C (splitProfY P x v) + Option.elim (directMap j l v) 0 X := by
          simp only [upperN4, hlt4, ↓reduceDIte, Φ, liftJHom, aeval_X, directMap,
            splitBg5_insertNth_true_v4 P x l v hle2]
          by_cases hj : (Fin.insertNth (α := fun _ ↦ Bool) l true v) j = false <;> simp [hj]
        have hD : Φ (upperD4 (polyFn P) 1 l v) = 1 := by simp [upperD4, hlt4]
        simp [fU, hnt, hN, hD, hψU_le2 l v hle2]
    have hdiff0 := homog4_degLe_of_r_degLe k hMA nl0 dl0 fl0 rl0 (fun v ↦ by simp [rl0]) hrl0_degLe m hmk
    have hUeq : upperUZ4 P Φ₀ (C (x5Val P x) + Z_top) l = homog4 (polyFn P) nl0 dl0 :=
      upperUZ4_eq_homog4 P Φ₀ (C (x5Val P x) + Z_top) l
    -- Also `aeval fl0 P = projOn (aeval (fU l) P)` vanishes on all `mDeg m' ≤ k`!
    have hfl0_degLe (m' : Vertex 4 →₀ ℕ) (hm'k : mDeg m' ≤ k) : (aeval fl0 P).coeff m' = 0 := by
      have hcomp : projOn.toRingHom.comp (aeval (R := K) (fU l)).toRingHom =
          (aeval (R := K) fl0).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; simp [fl0]
      have h1 : projOn (aeval (fU l) P) = aeval fl0 P := RingHom.congr_fun hcomp P
      rw [← h1, haeval_fl]
      have hcomp2 : projOn.toRingHom.comp (aeval (R := K) (ψU l)).toRingHom =
          (aeval (R := K) (fun v ↦ projOn (ψU l v))).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; simp
      have h2 : projOn (aeval (ψU l) (truncRem P m₀ (shift4Val P x) k)) =
          aeval (fun v ↦ projOn (ψU l v)) (truncRem P m₀ (shift4Val P x) k) :=
        RingHom.congr_fun hcomp2 _
      rw [h2]
      -- `projOn (ψU l v) = 0` for `v m₀ = false` and `= ψU l v` for `v ∈ onNt`!
      have hψl0_off (v : Vertex 4) (hv0 : v m₀ = false) : projOn (ψU l v) = 0 := by
        cases h : lagIdx v with
        | none =>
          have hvnt : v ≠ top4V := fun ht ↦ by rw [ht] at hv0; exact Bool.noConfusion hv0
          simp only [ψU, h, hvnt, ↓reduceIte]
          cases hd : directMap j l v with
          | none => simp
          | some u =>
            have hu_off : u m₀ = false := (hl_off v u hd hv0).1
            have hu_ne : u m₀ ≠ true := by rw [hu_off]; decide
            simp [projOn, hu_ne]
        | some q =>
          have hvq : v = lagW3 q := by
            have : ∀ u : Vertex 4, ∀ r : Fin 4, lagIdx u = some r → u = lagW3 r := by decide
            exact this v q h
          have hz0 : zLower P m₀ x k j (l.succAbove q) = 0 := by
            ext e; rw [coeff_zero_poly, zLower, coeff_aeval_partial_X_any (dropMap j (l.succAbove q))
              (dropMap_injective j (l.succAbove q))]
            split_ifs with h1
            · by_cases he0 : e = 0
              · subst he0
                have hp0 : pullMonom (dropMap j (l.succAbove q)) 0 = 0 := by
                  ext w; simp only [pullMonom_apply, Finsupp.coe_zero, Pi.zero_apply]
                  cases dropMap j (l.succAbove q) w <;> rfl
                rw [hp0]; exact truncSolve_coeff_zero P m₀ x k
              · obtain ⟨u, hu⟩ : ∃ u, u ∈ e.support :=
                  Finset.nonempty_iff_ne_empty.mpr (fun h0 ↦ he0 (Finsupp.support_eq_empty.mp h0))
                obtain ⟨w, hw⟩ := h1 u hu
                by_contra hne
                have hts := truncSolve_support k (mem_support_iff.mpr hne)
                have hw_mem : w ∈ (pullMonom (dropMap j (l.succAbove q)) e).support := by
                  rw [Finsupp.mem_support_iff, pullMonom_apply, hw, Option.elim_some]
                  exact Finsupp.mem_support_iff.mp hu
                exact hl_lag_const q (hvq ▸ hv0) w u (hts.1 w hw_mem).1 (hts.1 w hw_mem).2 hw
            · rfl
          simp [ψU, h, hz0]
      by_cases hm'on : isOnNt m₀ m'
      · refine coeff_aeval_offLinear_onZeroConst m₀ (fun _ ↦ none) (fun _ _ h _ ↦ by simp at h)
          (fun v ↦ projOn (ψU l v))
          (fun v hv0 ↦ by simp [hψl0_off v hv0])
          (fun v hvm hvnt ↦ by
            rw [hprojOn_eq (ψU l v) (hψl_on_supp v hvm hvnt)]; exact hψl_on0 v hvm hvnt)
          (fun v hvm hvnt ↦ by
            rw [hprojOn_eq (ψU l v) (hψl_on_supp v hvm hvnt)]; exact hψl_on_supp v hvm hvnt)
          (by rw [hψU_top l, map_zero])
          (truncRem P m₀ (shift4Val P x) k) k 0 m' (isOff_zero m₀) hm'on hm'k
          (fun β hβ hβk ↦ truncRem_coeff_onNt_eq_zero hMA hΔ m₀ hreg.2.1 hreg.2.2.2 k hβ hβk)
          (fun γ_off _ _ hne _ _ hlt ↦ by
            exfalso; rcases hlt with h1 | ⟨h1, _⟩
            · simp at h1
            · simp at h1; exact hne (mDeg_eq_zero_iff.mp h1))
          m' (by simp)
      · -- Every `projOn (ψU l v)` is supported strictly on `onNt m₀`, so `aeval (projOn ∘ ψU l)` has support on `onNt m₀`!
        by_contra hne
        have hmem : m' ∈ (aeval (fun v ↦ projOn (ψU l v)) (truncRem P m₀ (shift4Val P x) k)).support :=
          mem_support_iff.mpr hne
        have hsupp_all : ∀ Q : MvPolynomial (Vertex 4) K,
            ∀ e ∈ (aeval (fun v ↦ projOn (ψU l v)) Q).support, isOnNt m₀ e := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C a =>
            intro e he; rw [aeval_C, algebraMap_eq] at he
            have hne' := mem_support_iff.mp he
            rw [coeff_C] at hne'
            have he0 : e = 0 := by by_contra h; exact hne' (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
            subst he0; exact isOnNt_zero m₀
          | add p q hp hq =>
            intro e he; rw [map_add] at he
            rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
            · exact hp e h
            · exact hq e h
          | mul_X p v ih =>
            intro e he; rw [map_mul, aeval_X] at he
            rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
            refine isOnNt_add (ih e1 he1) ?_
            by_cases hvt : v = top4V
            · subst hvt; rw [hψU_top l, map_zero] at he2; simp at he2
            · cases hvm : v m₀
              · rw [hψl0_off v hvm] at he2; simp at he2
              · rw [hprojOn_eq (ψU l v) (hψl_on_supp v hvm hvt)] at he2
                exact hψl_on_supp v hvm hvt e2 he2
        exact hm'on (hsupp_all _ m' hmem)
    have hprod0 : ((∏ v, dl0 v) * aeval fl0 P).coeff m = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hle : p.2 ≤ m := by rw [← Finset.mem_antidiagonal.mp hp]; exact le_add_self
      rw [hfl0_degLe p.2 ((mDeg_le_of_le hle).trans hmk), mul_zero]
    rw [hUeq]
    rw [coeff_sub, hprod0, sub_zero] at hdiff0
    exact hdiff0
  -- Transport `hUZ_l_degLe` to `i₀` via `crossPoly4_degLe_Z_transport`!
  have hUZ_i0_degLe := crossPoly4_degLe_Z_transport hMA hc hΔ hreg Φ₀ hΦ₀_0
    (C (x5Val P x) + Z_top) k i₀ l hUZ_l_degLe
  -- Deduce `(aeval (fU i₀) P).coeff m' = 0` for ALL `m'` with `mDeg m' ≤ k`!
  have hfi0_degLe : ∀ m' : Vertex 4 →₀ ℕ, mDeg m' ≤ k → (aeval (fU i₀) P).coeff m' = 0 := by
    let ni0 : Vertex 4 → MvPolynomial (Vertex 4) K :=
      update (fun v ↦ Φ₀ (upperN4 (polyFn P) 0 i₀ v)) top4V (C (x5Val P x) + Z_top)
    let di0 : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ Φ₀ (upperD4 (polyFn P) 1 i₀ v)
    let fi0 : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ projOn (fU i₀ v)
    let ri0 : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ ni0 v - di0 v * fi0 v
    have hfi0_eq : aeval fi0 P = aeval (fU i₀) P := by
      have hcomp : projOn.toRingHom.comp (aeval (R := K) (fU i₀)).toRingHom =
          (aeval (R := K) fi0).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; simp [fi0]
      have h1 : projOn (aeval (fU i₀) P) = aeval fi0 P := RingHom.congr_fun hcomp P
      rw [← h1]
      exact hprojOn_eq (aeval (fU i₀) P) hfi0_supp
    have hri0_degLe (v : Vertex 4) (m' : Vertex 4 →₀ ℕ) (hm'k : mDeg m' ≤ k) : (ri0 v).coeff m' = 0 := by
      have hval : ri0 v = projOn (update (fun w ↦ Φ (upperN4 (polyFn P) 0 i₀ w)) top4V (C (x5Val P x) + Z_top) v -
          Φ (upperD4 (polyFn P) 1 i₀ v) * fU i₀ v) := by
        simp only [ri0, ni0, di0, fi0, Φ₀, AlgHom.comp_apply, map_sub, map_mul]
        by_cases hv : v = top4V
        · subst hv; simp [hprojOn_Ztop]
        · simp [hv]
      rw [hval]
      rcases v4_weight_cases v with rfl | ⟨q, rfl⟩ | hle2
      · simp [fU, upperD4, insertNth_true_top4, weight_top5]
      · have hnt := lagW3_ne_top4V q
        have hN := upperN4_lagW3_eq P 0 i₀ q
        have hD := upperD4_lagW3_eq P 1 i₀ q
        have hY_lag : splitProfY P x (lagW3 q) = x4Val P x := by
          rw [splitProfY_eq_weightFin5]; dsimp only; rw [weightFin5_lagW3_v4]; rfl
        have heq_neg :
            update (fun w ↦ Φ (upperN4 (polyFn P) 0 i₀ w)) top4V (C (x5Val P x) + Z_top) (lagW3 q) -
              Φ (upperD4 (polyFn P) 1 i₀ (lagW3 q)) * fU i₀ (lagW3 q) =
            -(Φ (lowerB4 (polyFn P) (i₀.succAbove q)) +
              (C (x4Val P x) + zLower P m₀ x k j (i₀.succAbove q)) *
                Φ (lowerA4 (polyFn P) (i₀.succAbove q))) := by
          simp only [update_of_ne hnt, fU, hnt, ↓reduceIte, hN, hD, hψU_lag, hY_lag, map_neg]; ring
        rw [heq_neg, map_neg, coeff_neg, hprojOn_lower_degLe (i₀.succAbove q) m' hm'k, neg_zero]
      · have hnt := ne_top4V_of_weight_le_two_v4 v hle2
        have hlt4 := weight_insertNth_true_lt_four_v4 i₀ v hle2
        have hN : Φ (upperN4 (polyFn P) 0 i₀ v) = C (splitProfY P x v) + Option.elim (directMap j i₀ v) 0 X := by
          simp only [upperN4, hlt4, ↓reduceDIte, Φ, liftJHom, aeval_X, directMap,
            splitBg5_insertNth_true_v4 P x i₀ v hle2]
          by_cases hj : (Fin.insertNth (α := fun _ ↦ Bool) i₀ true v) j = false <;> simp [hj]
        have hD : Φ (upperD4 (polyFn P) 1 i₀ v) = 1 := by simp [upperD4, hlt4]
        simp [fU, hnt, hN, hD, hψU_le2 i₀ v hle2]
    have hprod_degLe (m' : Vertex 4 →₀ ℕ) (hm'k : mDeg m' ≤ k) :
        (aeval (fU i₀) P * ∏ v, di0 v).coeff m' = 0 := by
      have hdiff0 := homog4_degLe_of_r_degLe k hMA ni0 di0 fi0 ri0 (fun v ↦ by simp [ri0]) hri0_degLe m' hm'k
      have hUeq : upperUZ4 P Φ₀ (C (x5Val P x) + Z_top) i₀ = homog4 (polyFn P) ni0 di0 :=
        upperUZ4_eq_homog4 P Φ₀ (C (x5Val P x) + Z_top) i₀
      have hU0 : (homog4 (polyFn P) ni0 di0).coeff m' = 0 := hUeq ▸ hUZ_i0_degLe m' hm'k
      rw [hfi0_eq, coeff_sub, hU0, zero_sub, neg_eq_zero, mul_comm] at hdiff0
      exact hdiff0
    have hdi0_prod_ne : (∏ v, di0 v).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
      rw [← coeff_zero_eq_eval_zero, coeff_zero_Φ_eq_eval Φ₀ hΦ₀_0]
      rcases v4_weight_cases v with rfl | ⟨q, rfl⟩ | hle2
      · simp [upperD4, insertNth_true_top4, weight_top5]
      · rw [upperD4_lagW3_eq P 1 i₀ q, eval_lowerA4_splitBg5 hMA x]; exact hreg.2.2.1
      · have hlt4 := weight_insertNth_true_lt_four_v4 i₀ v hle2
        simp [upperD4, hlt4]
    exact coeff_eq_zero_of_mul_coeff_eq_zero_degLe hdi0_prod_ne k hprod_degLe
  -- Therefore `(aeval (fU i₀) P).coeff m' = 0` for ALL `m' ≤ m₀_mon`!
  have hfi0_vanish (m' : Vertex 4 →₀ ℕ) (hm' : m' ≤ m₀_mon) : (aeval (fU i₀) P).coeff m' = 0 := by
    by_cases hon : isOnNt m₀ m'
    · have hm'_le_α : m' ≤ α := by
        intro v
        by_cases hv : v ∈ m'.support
        · have hvm : v m₀ = true := (hon v hv).1
          have hμv : μ v = 0 := by
            by_contra hne; have := hμ v (Finsupp.mem_support_iff.mpr hne)
            rw [hvm] at this; exact Bool.noConfusion this
          have h1 := hm' v
          simpa [m₀_mon, hμv] using h1
        · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
      exact hfi0_degLe m' ((mDeg_le_of_le hm'_le_α).trans hαk)
    · by_contra hne
      exact hon (hfi0_supp m' (mem_support_iff.mpr hne))
  -- Step 3: Combine `hlin_face i₀`, `hlin_face l`, `hfi0_vanish`, `hfl_vanish`, and `crossPoly4_subZero_Z_eq`!
  have hclean (i : Fin 5) (hvan : ∀ m' ≤ m₀_mon, (aeval (fU i) P).coeff m' = 0) :
      SubZero m₀_mon (upperUZ4 P Φ (C (x5Val P x) + Z_top) i) ∧
      (upperUZ4 P Φ (C (x5Val P x) + Z_top) i).coeff m₀_mon =
        -(eval x (allDegA P) ^ 3) *
          ∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) *
            (Φ (lowerB4 (polyFn P) (i.succAbove q)) +
              (C (x4Val P x) + zLower P m₀ x k j (i.succAbove q)) *
                Φ (lowerA4 (polyFn P) (i.succAbove q))).coeff m₀_mon := by
    obtain ⟨hsub, hcoeff⟩ := hlin_face i
    have hprod_van (m' : Vertex 4 →₀ ℕ) (hm' : m' ≤ m₀_mon) :
        ((∏ v, Φ (upperD4 (polyFn P) 1 i v)) * aeval (fU i) P).coeff m' = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hle : p.2 ≤ m' := by rw [← Finset.mem_antidiagonal.mp hp]; exact le_add_self
      rw [hvan p.2 (hle.trans hm'), mul_zero]
    refine ⟨fun m' hm' hne ↦ ?_, ?_⟩
    · have h0 := hsub m' hm' hne
      rw [coeff_sub, hprod_van m' hm', sub_zero] at h0
      exact h0
    · rw [coeff_sub, hprod_van m₀_mon le_rfl, sub_zero] at hcoeff
      exact hcoeff
  obtain ⟨hi₀_sub, hi₀_eq⟩ := hclean i₀ hfi0_vanish
  obtain ⟨hl_sub, hl_eq⟩ := hclean l hfl_vanish
  have heq_UZ := crossPoly4_subZero_Z_eq hMA hc hΔ hreg Φ (liftJHom_eval_zero (splitBg5 x) j)
    (C (x5Val P x) + Z_top) i₀ l hi₀_sub hl_sub
  rw [hi₀_eq, hl_eq] at heq_UZ
  have hne : -(eval x (allDegA P) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hreg.2.2.1)
  exact mul_left_cancel₀ hne heq_UZ

end CrossPolyTruncEngine

end IntegrableSystems.BHCC.GlobalO1Branch2
