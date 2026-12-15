module

public import IntegrableSystems.BHCC.GlobalO1.GlobalMain
public import IntegrableSystems.BHCC.Consistent5Cross

/-!
# All-degree common inversion (`invertPoly`) invariance & Branch II unification (`d ≤ 16`)

This module completes the arbitrary-degree (`d ≤ 16`) invariance theory of common multiaffine
inversion `invertPoly P = (∏_v X_v) * P(1/X_v)` on top of `GlobalO1.AllDegDiagRoot`, and
establishes the exact **Branch II Unification Theorems**:

1. **All-degree `invertPoly` invariance:**
   - `not_X_dvd_of_irreducible_fullSupport`, `fullSupport_invertPoly`, `irreducible_invertPoly`;
   - `consistent5_invertPoly`, `allDegCandidate_invertPoly`, `allDegCandidate_invertPoly_iff`;
   - `e1Edge_invertPoly_iff`, `isBHCCPoly_invertPoly_iff`.
2. **Exact layer & discriminant transport under `invertPoly` and common translation:**
   - `eval_layerPoly_invertPoly`, `allDegDisc_invertPoly_eq_zero_iff`;
   - `layerPoly_commonTranslate`, `allDegDisc_commonTranslate_eq_zero_iff`.
3. **Branch II (`allDegDisc P = 0`) Unification Theorems:**
   - `subcase_II3a_to_II2`: any `P` with `allDegDisc P = 0`, `allDegAlpha P = 0`, and
     `allDegGamma P ≠ 0` maps under corner reversal `REV` (`complementPoly P`) directly to
     Subcase II.2 (`allDegA (complementPoly P) = 0 ∧ allDegB (complementPoly P) ≠ 0`).
   - `exists_allDegAlpha_ne_zero_of_branch2_nonzeroLayer` (for both `AllDegCandidate` and
     `IsBHCCPoly`): EVERY candidate with `allDegDisc P = 0` and `layerPoly P ≠ 0` (covering
     BOTH Subcase II.2 and Subcase II.3a!) transforms via common translation + `invertPoly`
     to a candidate `Q` in Subcase II.3b (`allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function BilinearRank
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

section InvertHelpers

variable {K : Type*} [Field K]

/-- An irreducible full-support polynomial on `Vertex 4` is not divisible by any variable `X v`. -/
theorem not_X_dvd_of_irreducible_fullSupport {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (v : Vertex 4) :
    ¬ (X v : MvPolynomial (Vertex 4) K) ∣ P := by
  rintro ⟨Q, hQ⟩
  have hXnu : ¬ IsUnit (X v : MvPolynomial (Vertex 4) K) := by
    intro hu
    have h0 := hu.map (MvPolynomial.eval (0 : Vertex 4 → K))
    simp at h0
  have hQu : IsUnit Q := (hIrr.isUnit_or_isUnit hQ).resolve_left hXnu
  have hQdeg : Q.totalDegree = 0 := by
    obtain ⟨u, hu⟩ := hQu
    have hmul : Q * (u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have hQne : Q ≠ 0 := by rw [← hu]; exact Units.ne_zero u
    have hinvne : ((u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) : MvPolynomial (Vertex 4) K) ≠ 0 :=
      Units.ne_zero u⁻¹
    have h0 : (Q * (u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ)).totalDegree = 0 := by
      rw [hmul]; simp
    have hle : Q.totalDegree ≤ (Q * (u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ)).totalDegree := by
      by_contra hgt
      have hpos : 0 < Q.totalDegree := by omega
      rw [MvPolynomial.totalDegree] at hpos
      obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ Q.support, 0 < m.sum (fun _ e ↦ e) := by
        by_contra hall
        push Not at hall
        have hle0 : Q.support.sup (fun m ↦ m.sum (fun _ e ↦ e)) ≤ 0 :=
          Finset.sup_le fun m hm ↦ hall m hm
        omega
      obtain ⟨w, hwm⟩ : ∃ w, w ∈ m.support := by
        by_contra hempty
        have hm0 : m = 0 := Finsupp.support_eq_empty.mp
          (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hempty ⟨w, hw⟩)
        simp [hm0] at hmpos
      have hdeg_pos : 0 < Q.degreeOf w :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm))
          (monomial_le_degreeOf w hm)
      have hmul_deg := degreeOf_mul_eq hQne hinvne (n := w)
      rw [hmul, degreeOf_one] at hmul_deg
      omega
    omega
  have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hQdeg
  let w : Vertex 4 := vertexComplement v
  have hwv : w ≠ v := by
    intro h
    have h0 := congrFun h 0
    simp only [w, vertexComplement] at h0
    cases hvi : v 0 <;> simp [hvi] at h0
  have hnot : w ∉ P.vars := by
    rw [hQ, hQC]
    intro hw
    have h1 := vars_mul (X v) (C (Q.coeff 0)) hw
    simp [vars_X, vars_C, hwv] at h1
  exact hnot (hFS w)

/-- If `P` is multiaffine and `¬ X v ∣ P`, then some monomial of `P` does not contain `v`. -/
theorem exists_coeff_sqExp_ne_zero_of_not_X_dvd {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {v : Vertex 4} (hndvd : ¬ (X v : MvPolynomial (Vertex 4) K) ∣ P) :
    ∃ S : Finset (Vertex 4), v ∉ S ∧ P.coeff (sqExp S) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hndvd
  refine ⟨pderiv v P, MvPolynomial.ext _ _ fun m ↦ ?_⟩
  rw [coeff_X_mul']
  by_cases hmv : m v = 0
  · rw [ite_eq_right (by simp [Finsupp.mem_support_iff, hmv])]
    by_cases hm : m ∈ P.support
    · have hsq : m = sqExp m.support := by
        ext u; rw [sqExp_apply]
        by_cases hu : u ∈ m.support
        · have h1 := (monomial_le_degreeOf u hm).trans (hMA u)
          have h0 : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          simp [hu]; omega
        · simp [hu, Finsupp.notMem_support_iff.mp hu]
      rw [hsq]
      exact hall m.support (by simp [Finsupp.mem_support_iff, hmv])
    · exact notMem_support_iff.mp hm
  · rw [ite_eq_left (Finsupp.mem_support_iff.mpr hmv), coeff_pderiv]
    have hadd : (m - Finsupp.single v 1) + Finsupp.single v 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : v = u
      · subst hu; simp; omega
      · simp [hu]
    rw [hadd]
    by_cases h1 : m v = 1
    · simp [h1]
    · have hzero : P.coeff m = 0 := by
        by_contra hne
        have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hMA v)
        omega
      rw [hzero, zero_mul]

/-- Common inversion `invertPoly P` preserves `FullSupport` for irreducible full-support
multiaffine `P`. -/
theorem fullSupport_invertPoly {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) :
    FullSupport (invertPoly P) := by
  intro v
  obtain ⟨S, hvS, hcoeff⟩ :=
    exists_coeff_sqExp_ne_zero_of_not_X_dvd hMA (not_X_dvd_of_irreducible_fullSupport hIrr hFS v)
  rw [mem_vars_iff_degreeOf_ne_zero]
  have hmem : sqExp Sᶜ ∈ (invertPoly P).support := by
    rw [mem_support_iff, coeff_invertPoly_sqExp, compl_compl]
    exact hcoeff
  have hle := monomial_le_degreeOf v hmem
  have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
  rw [sqExp_apply, ite_eq_left hvSc] at hle
  omega

/-- No variable `X v` divides `invertPoly P` when `P` is multiaffine and full-support. -/
theorem not_X_dvd_invertPoly {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hFS : FullSupport P) (v : Vertex 4) :
    ¬ (X v : MvPolynomial (Vertex 4) K) ∣ invertPoly P := by
  rintro ⟨Q, hQ⟩
  have hdeg_pos : 0 < P.degreeOf v :=
    Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp (hFS v))
  have hdeg1 : P.degreeOf v = 1 := le_antisymm (hMA v) hdeg_pos
  obtain ⟨m, hm, hmv⟩ : ∃ m ∈ P.support, m v = 1 := by
    rw [MvPolynomial.degreeOf_eq_sup] at hdeg1
    have hne : P.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at hdeg1; simp at hdeg1
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P.support hne (fun d ↦ d v)
    exact ⟨m, hm, by omega⟩
  have hm_sq : m = sqExp m.support := by
    ext u
    rw [sqExp_apply]
    by_cases hu : u ∈ m.support
    · have hpos : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have hle : m u ≤ 1 := (monomial_le_degreeOf u hm).trans (hMA u)
      simp [hu]; omega
    · simp [hu, Finsupp.notMem_support_iff.mp hu]
  have hv_mem : v ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
  have hv_not : v ∉ m.supportᶜ := by simp [hv_mem]
  have hc_ne : (invertPoly P).coeff (sqExp m.supportᶜ) ≠ 0 := by
    rw [coeff_invertPoly_sqExp, compl_compl, ← hm_sq]
    exact mem_support_iff.mp hm
  have hc_zero : (X v * Q).coeff (sqExp m.supportᶜ) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_X]
    split_ifs with ha
    · exfalso
      have h1 := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) hab
      rw [Finsupp.add_apply, ← ha, Finsupp.single_eq_same, sqExp_apply, ite_eq_right hv_not] at h1
      omega
    · simp
  rw [hQ] at hc_ne
  exact hc_ne hc_zero

/-- Subset-restricted multiaffine inversion `(∏_{v ∈ T} X_v) * R(1/X_v)`. -/
private noncomputable def invertOn (T : Finset (Vertex 4)) (R : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Vertex 4) K :=
  ∑ S ∈ T.powerset, C (R.coeff (sqExp S)) * ∏ v ∈ T \ S, X v

private theorem eval_invertOn {T : Finset (Vertex 4)} {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hvars : R.vars ⊆ T) (f : Vertex 4 → K) (hf : ∀ v, f v ≠ 0) :
    eval f (invertOn T R) = (∏ v ∈ T, f v) * eval (fun v ↦ (f v)⁻¹) R := by
  classical
  have hRsum : R = ∑ S ∈ T.powerset, C (R.coeff (sqExp S)) * ∏ v ∈ S, X v := by
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    rw [coeff_sum]
    by_cases hsq : m = sqExp m.support ∧ m.support ⊆ T
    · rw [Finset.sum_eq_single m.support]
      · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left hsq.1.symm, mul_one, ← hsq.1]
      · intro S _ hne
        rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hne (sqExp_injective (h.trans hsq.1))), mul_zero]
      · intro hnot; exact absurd (Finset.mem_powerset.mpr hsq.2) hnot
    · have hc0 : R.coeff m = 0 := by
        by_contra hne
        have hm := mem_support_iff.mpr hne
        apply hsq
        refine ⟨?_, ?_⟩
        · ext u; rw [sqExp_apply]; by_cases hu : u ∈ m.support
          · have h1 := (monomial_le_degreeOf u hm).trans (hMA u)
            have h0 : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
            simp [hu]; omega
          · simp [hu, Finsupp.notMem_support_iff.mp hu]
        · intro v hv
          exact hvars ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
      rw [hc0]
      symm
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
      split_ifs with heq
      · exfalso; apply hsq
        have hsup : m.support = S := by
          ext u; rw [← heq, Finsupp.mem_support_iff, sqExp_apply]
          by_cases hu : u ∈ S <;> simp [hu]
        exact ⟨by rw [hsup, heq], hsup ▸ Finset.mem_powerset.mp hS⟩
      · exact mul_zero _
  conv_rhs => rw [hRsum]
  simp only [invertOn, map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hST : S ⊆ T := Finset.mem_powerset.mp hS
  have hsplit : (∏ v ∈ T, f v) = (∏ v ∈ S, f v) * (∏ v ∈ T \ S, f v) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hST]
  have hcancel : (∏ v ∈ S, f v) * (∏ v ∈ S, (f v)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (hf v)
  calc R.coeff (sqExp S) * ∏ v ∈ T \ S, f v
      = (∏ v ∈ S, f v) * (∏ v ∈ S, (f v)⁻¹) * (R.coeff (sqExp S) * ∏ v ∈ T \ S, f v) := by
        rw [hcancel, one_mul]
    _ = ((∏ v ∈ S, f v) * (∏ v ∈ T \ S, f v)) * (R.coeff (sqExp S) * ∏ v ∈ S, (f v)⁻¹) := by
        ring
    _ = (∏ v ∈ T, f v) * (R.coeff (sqExp S) * ∏ v ∈ S, (f v)⁻¹) := by rw [← hsplit]

private theorem coeff_invertOn_sqExp {T : Finset (Vertex 4)} (R : MvPolynomial (Vertex 4) K)
    {S : Finset (Vertex 4)} (hST : S ⊆ T) :
    (invertOn T R).coeff (sqExp (T \ S)) = R.coeff (sqExp S) := by
  classical
  unfold invertOn
  rw [coeff_sum, Finset.sum_eq_single S]
  · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
  · intro S' hS' hne
    have hS'T : S' ⊆ T := Finset.mem_powerset.mp hS'
    have hneq : sqExp (T \ S') ≠ sqExp (T \ S) := by
      intro heq
      have hset := sqExp_injective heq
      apply hne
      ext v
      by_cases hvT : v ∈ T
      · have := congrArg (fun A : Finset (Vertex 4) ↦ v ∈ A) hset
        simp only [Finset.mem_sdiff, hvT, true_and] at this
        tauto
      · exact ⟨fun h ↦ absurd (hS'T h) hvT, fun h ↦ absurd (hST h) hvT⟩
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right hneq, mul_zero]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr hST) hnot

private theorem eq_C_mul_prod_of_isUnit_invertOn {T : Finset (Vertex 4)}
    {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (hvars : R.vars ⊆ T)
    (hu : IsUnit (invertOn T R)) :
    ∃ c : K, c ≠ 0 ∧ R = C c * ∏ v ∈ T, X v := by
  classical
  obtain ⟨u, huEq⟩ := hu
  have hmul : invertOn T R * (u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) = 1 := by
    rw [← huEq]; exact Units.mul_inv u
  have hne1 : invertOn T R ≠ 0 := by rw [← huEq]; exact Units.ne_zero u
  have hne2 : ((u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) : MvPolynomial (Vertex 4) K) ≠ 0 :=
    Units.ne_zero u⁻¹
  have hdeg0 : ∀ v : Vertex 4, (invertOn T R).degreeOf v = 0 := fun v ↦ by
    have hm := degreeOf_mul_eq hne1 hne2 (n := v)
    rw [hmul, degreeOf_one] at hm
    omega
  have hzero_proper : ∀ S ∈ T.powerset, S ≠ T → R.coeff (sqExp S) = 0 := by
    intro S hS hne
    have hST : S ⊆ T := Finset.mem_powerset.mp hS
    have hnonempty : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr fun hTS ↦
      hne (Finset.Subset.antisymm hST hTS)
    obtain ⟨v, hv⟩ := hnonempty
    rw [← coeff_invertOn_sqExp R hST]
    by_contra hc
    have hle := monomial_le_degreeOf v (mem_support_iff.mpr hc)
    rw [hdeg0 v, sqExp_apply, ite_eq_left hv] at hle
    omega
  have hR_eq : R = C (R.coeff (sqExp T)) * ∏ v ∈ T, X v := by
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
    split_ifs with heq
    · rw [← heq, mul_one]
    · rw [mul_zero]
      by_contra hne
      have hm := mem_support_iff.mpr hne
      have hsq : m = sqExp m.support := by
        ext u; rw [sqExp_apply]; by_cases hu : u ∈ m.support
        · have h1 := (monomial_le_degreeOf u hm).trans (hMA u)
          have h0 : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          simp [hu]; omega
        · simp [hu, Finsupp.notMem_support_iff.mp hu]
      have hsub : m.support ⊆ T := fun v hv ↦
        hvars ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
      have hneT : m.support ≠ T := fun h ↦ heq (h ▸ hsq.symm)
      exact hne (hsq ▸ hzero_proper m.support (Finset.mem_powerset.mpr hsub) hneT)
  refine ⟨R.coeff (sqExp T), ?_, hR_eq⟩
  intro hc0
  rw [hc0, map_zero, zero_mul] at hR_eq
  apply hne1
  rw [hR_eq]
  simp [invertOn]

/-- **All-degree irreducibility of `invertPoly P`**: over an infinite field `K`, for any
irreducible, full-support, multiaffine `P`, `invertPoly P` is irreducible. -/
theorem irreducible_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) :
    Irreducible (invertPoly P) := by
  classical
  have hQMA : IsMultiAffine (invertPoly P) := isMultiAffine_invertPoly P
  have hQFS : FullSupport (invertPoly P) := fullSupport_invertPoly hIrr hFS hMA
  have hQne : invertPoly P ≠ 0 := by
    intro h0
    have h1 := invertPoly_involutive hMA
    rw [h0] at h1
    simp [invertPoly, invertPolyGen] at h1
    exact hIrr.ne_zero h1.symm
  refine ⟨?_, ?_⟩
  · -- Not a unit since `top4V ∈ (invertPoly P).vars`
    intro hu
    obtain ⟨u, huEq⟩ := hu
    have hmul : invertPoly P * (u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) = 1 := by
      rw [← huEq]; exact Units.mul_inv u
    have hm := degreeOf_mul_eq hQne (u⁻¹).isUnit.ne_zero (n := top4V)
    rw [hmul, degreeOf_one] at hm
    have hpos := mem_vars_iff_degreeOf_ne_zero.mp (hQFS top4V)
    omega
  · intro A B hAB
    have hAne : A ≠ 0 := fun h0 ↦ hQne (by rw [hAB, h0, zero_mul])
    have hBne : B ≠ 0 := fun h0 ↦ hQne (by rw [hAB, h0, mul_zero])
    have hdeg_sum : ∀ v : Vertex 4, A.degreeOf v + B.degreeOf v ≤ 1 := fun v ↦ by
      rw [← degreeOf_mul_eq hAne hBne, ← hAB]
      exact hQMA v
    have hAMA : IsMultiAffine A := fun v ↦ by have := hdeg_sum v; omega
    have hBMA : IsMultiAffine B := fun v ↦ by have := hdeg_sum v; omega
    let T₁ : Finset (Vertex 4) := A.vars
    let T₂ : Finset (Vertex 4) := T₁ᶜ
    have hBvars : B.vars ⊆ T₂ := by
      intro v hvB
      rw [Finset.mem_compl]
      intro hvA
      have h1 := mem_vars_iff_degreeOf_ne_zero.mp hvA
      have h2 := mem_vars_iff_degreeOf_ne_zero.mp hvB
      have h3 := hdeg_sum v
      omega
    -- Show `P = invertOn T₁ A * invertOn T₂ B` by evaluating on the all-nonzero locus!
    have hPfac : P = invertOn T₁ A * invertOn T₂ B := by
      have hprod_ne : (∏ v : Vertex 4, (X v : MvPolynomial (Vertex 4) K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_)
      rw [map_prod, Finset.prod_ne_zero_iff] at hf
      have hfnz : ∀ v : Vertex 4, f v ≠ 0 := fun v ↦ by simpa using hf v (Finset.mem_univ v)
      rw [map_sub, map_mul, eval_invertOn hAMA (Finset.Subset.refl _) f hfnz,
        eval_invertOn hBMA hBvars f hfnz]
      have hPinv : eval f P = (∏ v : Vertex 4, f v) * eval (fun v ↦ (f v)⁻¹) (invertPoly P) := by
        conv_lhs => rw [← invertPoly_involutive hMA]
        exact eval_invertPoly hQMA f hfnz
      rw [hPinv, hAB, map_mul]
      have hsplit : (∏ v : Vertex 4, f v) = (∏ v ∈ T₁, f v) * (∏ v ∈ T₂, f v) :=
        (Finset.prod_mul_prod_compl T₁ f).symm
      rw [hsplit]
      ring
    rcases hIrr.isUnit_or_isUnit hPfac with hu₁ | hu₂
    · left
      obtain ⟨c, hc0, hAeq⟩ := eq_C_mul_prod_of_isUnit_invertOn hAMA (Finset.Subset.refl _) hu₁
      change A = C c * ∏ v ∈ T₁, X v at hAeq
      by_cases hT1 : T₁ = ∅
      · rw [hT1, Finset.prod_empty, mul_one] at hAeq
        rw [hAeq]
        exact (isUnit_iff_ne_zero.mpr hc0).map C
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hT1
        exfalso
        apply not_X_dvd_invertPoly hMA hFS v
        refine ⟨C c * (∏ u ∈ T₁.erase v, X u) * B, ?_⟩
        rw [hAB, hAeq, ← Finset.mul_prod_erase T₁ (fun u ↦ (X u : MvPolynomial (Vertex 4) K)) hv]
        ring
    · right
      obtain ⟨c, hc0, hBeq⟩ := eq_C_mul_prod_of_isUnit_invertOn hBMA hBvars hu₂
      change B = C c * ∏ v ∈ T₂, X v at hBeq
      by_cases hT2 : T₂ = ∅
      · rw [hT2, Finset.prod_empty, mul_one] at hBeq
        rw [hBeq]
        exact (isUnit_iff_ne_zero.mpr hc0).map C
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hT2
        exfalso
        apply not_X_dvd_invertPoly hMA hFS v
        refine ⟨A * (C c * ∏ u ∈ T₂.erase v, X u), ?_⟩
        rw [hAB, hBeq, ← Finset.mul_prod_erase T₂ (fun u ↦ (X u : MvPolynomial (Vertex 4) K)) hv]
        ring

end InvertHelpers

/-! ## All-degree `Consistent5` and `E1Edge` invariance under `invertPoly` -/

section InvertConsistentAndE1

variable {K : Type*} [Field K]

/-- Denominator-cleared inversion of an arbitrary polynomial `f ∈ K[σ]` on a finite variable type `σ`:
`(∏ w, X w ^ N) * f(1/X)` where `N = f.totalDegree`. -/
private noncomputable def invClear {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ f.support, C (f.coeff m) * ∏ w : σ, X w ^ (f.totalDegree - m w)

private theorem eval_invClear {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ K) (a : σ → K) (ha : ∀ w, a w ≠ 0) :
    eval a (invClear f) = (∏ w : σ, a w ^ f.totalDegree) * eval (fun w ↦ (a w)⁻¹) f := by
  classical
  have hfas : eval (fun w ↦ (a w)⁻¹) f =
      ∑ m ∈ f.support, eval (fun w ↦ (a w)⁻¹) (monomial m (f.coeff m)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hfas]
  simp only [invClear, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial]
  have hprod_m : (m.prod fun w e ↦ (a w)⁻¹ ^ e) = ∏ w : σ, (a w)⁻¹ ^ m w :=
    Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _)
  rw [hprod_m]
  have hle : ∀ w : σ, m w ≤ f.totalDegree := fun w ↦ by
    calc m w ≤ m.sum (fun _ e ↦ e) := by
          by_cases hwm : w ∈ m.support
          · exact Finset.single_le_sum (f := fun u ↦ m u) (fun _ _ ↦ Nat.zero_le _) hwm
          · simp [Finsupp.notMem_support_iff.mp hwm]
      _ ≤ f.totalDegree := le_totalDegree hm
  have hpow : (∏ w : σ, a w ^ f.totalDegree) * (∏ w : σ, (a w)⁻¹ ^ m w) =
      ∏ w : σ, a w ^ (f.totalDegree - m w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [inv_pow]
    have hsplit : a w ^ f.totalDegree = a w ^ (f.totalDegree - m w) * a w ^ m w := by
      rw [← pow_add, Nat.sub_add_cancel (hle w)]
    rw [hsplit]
    have hmw : a w ^ m w ≠ 0 := pow_ne_zero _ (ha w)
    field_simp [hmw]
  rw [← hpow]; ring

private theorem invClear_ne_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ K} (hf : f ≠ 0) : invClear f ≠ 0 := by
  have hprod : f * ∏ w : σ, X w ≠ 0 :=
    mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w)
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hb
  have hbnz : ∀ w : σ, b w ≠ 0 := fun w ↦ by simpa using hb.2 w (Finset.mem_univ w)
  have hanz : ∀ w : σ, (b w)⁻¹ ≠ 0 := fun w ↦ inv_ne_zero (hbnz w)
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun w ↦ (b w)⁻¹)) h0
  rw [eval_invClear f _ hanz, map_zero] at hev
  have hinv_inv : (fun w ↦ ((b w)⁻¹)⁻¹) = b := funext fun w ↦ inv_inv (b w)
  rw [hinv_inv] at hev
  have hpow_ne : (∏ w : σ, (b w)⁻¹ ^ f.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ (hanz w)
  exact mul_ne_zero hpow_ne hb.1 hev

/-- Local `topFreeP P = P|_{X_{top4V} = 0}`. -/
private noncomputable def topFreeP (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0) P

private theorem eval_topFreeP (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    eval f (topFreeP P) = eval (update f top4V 0) P := by
  unfold topFreeP
  rw [aeval_def, eval_eval₂]
  have hid : (MvPolynomial.eval f).comp (algebraMap K (MvPolynomial (Vertex 4) K)) = RingHom.id K := by
    ext x; simp
  rw [hid]
  change eval₂ (RingHom.id K) _ P = eval₂ (RingHom.id K) _ P
  congr 1; funext v; by_cases hv : v = top4V <;> simp [hv]

private theorem top4V_notMem_vars_topFreeP (P : MvPolynomial (Vertex 4) K) :
    top4V ∉ (topFreeP P).vars := by
  intro hmem
  have hsub := CubeType.vars_aeval_update_subset top4V (0 : MvPolynomial (Vertex 4) K) P hmem
  simp only [vars_0, Finset.union_empty] at hsub
  exact (Finset.mem_erase.mp hsub).1 rfl

private theorem topFreeP_ne_zero_of_irreducible [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) :
    topFreeP P ≠ 0 := by
  intro h0
  apply not_X_dvd_of_irreducible_fullSupport hIrr hFS top4V
  have hsplit : P = X top4V * pderiv top4V P + topFreeP P := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_)
    rw [map_sub, map_add, map_mul, eval_X, eval_topFreeP]
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
    rw [update_eq_self] at h1
    linear_combination h1
  rw [h0, add_zero] at hsplit
  exact ⟨pderiv top4V P, hsplit⟩

/-- Helper: `lowerB4 (polyFn P) j ≠ 0` for any irreducible full-support multiaffine `P`. -/
private theorem lowerB4_ne_zero_of_irreducible [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) (j : Fin 5) :
    lowerB4 (polyFn P) j ≠ 0 := by
  obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (topFreeP_ne_zero_of_irreducible hIrr hFS hMA)
  let a : Cube.InitialData 4 K := fun w ↦
    if w.val j = false then f (Fin.removeNth j w.val) else 0
  have hlow_eq : lower4 a j = update f top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have h4 : ¬ weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
        have : weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
          simp [Cube.CountingCompletion.weight_insertNth]; decide
        omega
      simp [lower4, ext0, h4]
    · rw [update_of_ne hv]
      have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := lower4_of_ne_top j hv
      simp [lower4, ext0, hlt, a, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  intro h0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [eval_lowerB4 (multiAffine4_polyFn hMA), map_zero] at hev
  rw [polyFn, hlow_eq, ← eval_topFreeP] at hev
  exact hf hev

/-- Helper: `upperB4 (polyFn P) 0 ≠ 0` for any irreducible full-support multiaffine `P`. -/
private theorem upperB4_zero_ne_zero_of_irreducible [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) :
    upperB4 (polyFn P) 0 ≠ 0 := by
  have htf_ne := topFreeP_ne_zero_of_irreducible hIrr hFS hMA
  have hvars : (topFreeP P).vars ⊆ P.vars.erase top4V := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ top4V_notMem_vars_topFreeP P (h ▸ hv), hFS v⟩
  obtain ⟨a, _, hlow, hup⟩ := exists_lowerRegular_upper_eval_ne_zero_of_irreducible_anyDeg
    hMA hIrr (hFS top4V) 0 (topFreeP P) 1 htf_ne hvars one_ne_zero
  intro h0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [eval_upperB4 (multiAffine4_polyFn hMA) a hlow, map_zero] at hev
  have hup_top0 : update (upper4 (polyFn P) a 0) top4V 0 = upper4 (polyFn P) a 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have h5 : weight (Fin.cons true top4V : Vertex 5) = 5 := by decide
      simp [upper4, ext1, h5]
    · rw [update_of_ne hv]
  have htf_eval : eval (upper4 (polyFn P) a 0) (topFreeP P) =
      polyFn P (upper4 (polyFn P) a 0) := by
    rw [eval_topFreeP, hup_top0]; rfl
  rw [← htf_eval] at hev
  exact hup ((mul_eq_zero.mp hev).resolve_left (upperScale4_ne_zero (multiAffine4_polyFn hMA) a hlow 0))

/-- **All-degree `Consistent5` invariance under common inversion `invertPoly`**. -/
theorem consistent5_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    (hc : Consistent5 (polyFn P)) :
    Consistent5 (polyFn (invertPoly P)) := by
  classical
  set Q := invertPoly P with hQdef
  have hQMA : IsMultiAffine Q := isMultiAffine_invertPoly P
  have hQIrr : Irreducible Q := irreducible_invertPoly hIrr hFS hMA
  have hQFS : FullSupport Q := fullSupport_invertPoly hIrr hFS hMA
  have hQP := multiAffine4_polyFn hMA
  have hQQ := multiAffine4_polyFn hQMA
  have hregQ : regPoly4 (polyFn Q) ≠ 0 :=
    regPoly4_ne_zero_of_irreducible_top hQMA hQIrr (hQFS top4V)
  have hGA_P : GenericAgree4 (polyFn P) :=
    genericAgree4_of_consistent5_of_irreducible_any_support hMA hIrr hc
  obtain ⟨hregP, hcrossP⟩ := (genericAgree4_iff hQP).mp hGA_P
  suffices hcrossQ : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0 by
    exact consistent5_of_genericAgree4 hQQ ((genericAgree4_iff hQQ).mpr ⟨hregQ, hcrossQ⟩)
  -- Construct nonzero locus polynomial on `InitialVertex 4` ensuring `a w ≠ 0`,
  -- `lowerA4 Q j ≠ 0`, and on `b = a⁻¹`, `regPoly4 P ≠ 0`, `lowerB4 P j ≠ 0`, `upperB4 P 0 ≠ 0`.
  let H_P : MvPolynomial (Cube.InitialVertex 4) K :=
    regPoly4 (polyFn P) * (∏ j : Fin 5, lowerB4 (polyFn P) j) * upperB4 (polyFn P) 0
  have hHP_ne : H_P ≠ 0 :=
    mul_ne_zero (mul_ne_zero hregP (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      lowerB4_ne_zero_of_irreducible hIrr hFS hMA j))
      (upperB4_zero_ne_zero_of_irreducible hIrr hFS hMA)
  let G : MvPolynomial (Cube.InitialVertex 4) K :=
    (∏ w : Cube.InitialVertex 4, X w) * (∏ j : Fin 5, lowerA4 (polyFn Q) j) * invClear H_P
  have hlowQ_ne : (∏ j : Fin 5, lowerA4 (polyFn Q) j) ≠ 0 :=
    left_ne_zero_of_mul hregQ
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w) hlowQ_ne)
      (invClear_ne_zero hHP_ne)
  intro i
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
  rw [map_mul, map_mul, map_prod, map_prod] at ha
  have hanz : ∀ w : Cube.InitialVertex 4, a w ≠ 0 := fun w ↦ by
    have h1 := (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul ha))) w (Finset.mem_univ w)
    simpa using h1
  have hlowQ : ∀ j : Fin 5, slope4 (polyFn Q) (lower4 a j) ≠ 0 := fun j ↦ by
    rw [← eval_lowerA4 hQQ]
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul ha))) j (Finset.mem_univ j)
  let b : Cube.InitialData 4 K := fun w ↦ (a w)⁻¹
  have hb_HP : eval b H_P ≠ 0 := by
    have h1 := right_ne_zero_of_mul ha
    rw [eval_invClear H_P a hanz] at h1
    exact right_ne_zero_of_mul h1
  rw [map_mul, map_mul, map_prod] at hb_HP
  have hb_regP : eval b (regPoly4 (polyFn P)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hb_HP)
  have hb_lowB : ∀ j : Fin 5, eval b (lowerB4 (polyFn P) j) ≠ 0 := fun j ↦
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hb_HP))) j (Finset.mem_univ j)
  have hb_upB0 : eval b (upperB4 (polyFn P) 0) ≠ 0 := right_ne_zero_of_mul hb_HP
  -- `F_P = fill4 (polyFn P) b` satisfies all 10 faces of `P` and is nonzero at ALL 32 vertices!
  have hreg_b := (eval_regPoly4_ne_zero_iff hQP b).mp hb_regP
  have hup0_ne : eval b (upperA4 (polyFn P) 0) ≠ 0 := by
    rw [eval_upperA4 hQP b hreg_b.1]
    exact mul_ne_zero (upperScale4_ne_zero hQP b hreg_b.1 0) (hreg_b.2 0)
  obtain ⟨F_P, ⟨hFP_ext, hF_P_faces⟩, _⟩ :=
    existsUnique_of_pivot hQP hreg_b.1 hup0_ne
      (fun k ↦ by have hk := hcrossP k; rw [hk, map_zero]) (fun _ ↦ ())
  have hFP_eq : F_P = fill4 (polyFn P) b := by
    have hoff := eq_ext1_of_satisfiesFaces hQP hreg_b.1 hFP_ext hF_P_faces
    have htop : F_P top5V = top4 (polyFn P) b 0 := by
      have h := hF_P_faces 0 true
      change polyFn P (fun v ↦ F_P (Fin.insertNth 0 true v)) = 0 at h
      rw [upperFace_eq hoff 0] at h
      exact (solve4_spec hQP _ (hreg_b.2 0) _).1 h
    funext x
    by_cases hx : x = top5V
    · subst hx; simp [fill4, htop]
    · simp [fill4, update_of_ne hx, hoff x hx]
  have hF_P_ne : ∀ x : Vertex 5, F_P x ≠ 0 := by
    intro x
    rw [hFP_eq]
    rcases weight_cases x with h3 | h4 | h5
    · have h1 := fill4_extends (polyFn P) b ⟨x, h3⟩
      change fill4 (polyFn P) b x = b ⟨x, h3⟩ at h1
      rw [h1]
      exact inv_ne_zero (hanz ⟨x, h3⟩)
    · have hne : x ≠ top5V := fun h ↦ by rw [h, weight_top5] at h4; omega
      have hval : fill4 (polyFn P) b x = lowerVal4 (polyFn P) b (missCoord x) := by
        simp only [fill4, update_of_ne hne]
        conv_lhs => rw [eq_insertNth_missCoord x h4]
        exact ext1_lowerTop (polyFn P) b (missCoord x)
      have hlow_top0 : update (lower4 b (missCoord x)) top4V 0 = lower4 b (missCoord x) := by
        funext v
        by_cases hv : v = top4V
        · subst hv
          have h4' : ¬ weight (Fin.insertNth (missCoord x) false top4V : Vertex 5) < 4 := by
            have : weight (Fin.insertNth (missCoord x) false top4V : Vertex 5) = 4 := by
              simp [Cube.CountingCompletion.weight_insertNth]; decide
            omega
          simp [lower4, ext0, h4']
        · rw [update_of_ne hv]
      rw [hval, lowerVal4, solve4, hlow_top0]
      exact div_ne_zero (neg_ne_zero.mpr (by rw [← eval_lowerB4 hQP]; exact hb_lowB _))
        (hreg_b.1 _)
    · rw [h5]
      have hval : fill4 (polyFn P) b top5V = top4 (polyFn P) b 0 := by simp [fill4]
      rw [hval, top4_eq_cert hQP b hreg_b.1]
      exact div_ne_zero (neg_ne_zero.mpr hb_upB0) hup0_ne
  -- Now `F_Q = fun x ↦ (F_P x)⁻¹` extends `a` and satisfies all 10 faces of `Q`!
  let F_Q : Vertex 5 → K := fun x ↦ (F_P x)⁻¹
  have hFQ_ext : ∀ w : Cube.InitialVertex 4, F_Q w.val = a w := fun w ↦ by
    simp only [F_Q, hFP_ext w, b, inv_inv]
  have hFQ_faces : Cube.SatisfiesFaces (equation (polyFn Q)) (fun _ ↦ ()) F_Q := by
    intro k side
    change eval (fun v ↦ F_Q (Fin.insertNth k side v)) (invertPoly P) = 0
    rw [eval_invertPoly hMA _ (fun v ↦ inv_ne_zero (hF_P_ne _))]
    have hinv : (fun v ↦ (F_Q (Fin.insertNth k side v))⁻¹) =
        fun v ↦ F_P (Fin.insertNth k side v) := funext fun v ↦ inv_inv _
    rw [hinv]
    have hface : polyFn P (fun v ↦ F_P (Fin.insertNth k side v)) = 0 := hF_P_faces k side
    rw [polyFn] at hface
    rw [hface, mul_zero]
  exact cross4_eval_eq_zero_of_satisfiesFaces hQQ hlowQ hFQ_ext hFQ_faces i 0

/-- **All-degree `AllDegCandidate` invariance under common inversion `invertPoly`**. -/
theorem allDegCandidate_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : AllDegCandidate (invertPoly P) where
  irreducible := irreducible_invertPoly h.irreducible h.fullSupport h.multiAffine
  fullSupport := fullSupport_invertPoly h.irreducible h.fullSupport h.multiAffine
  multiAffine := isMultiAffine_invertPoly P
  consistent := consistent5_invertPoly h.irreducible h.fullSupport h.multiAffine h.consistent

theorem allDegCandidate_invertPoly_iff [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    AllDegCandidate (invertPoly P) ↔ AllDegCandidate P :=
  ⟨fun h ↦ invertPoly_involutive hMA ▸ allDegCandidate_invertPoly h, allDegCandidate_invertPoly⟩

/-- `EdgeSectionMinorsZero` is preserved under `invertPoly` over any infinite field `K`. -/
theorem edgeSectionMinorsZero_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (d : Fin 4) (w : Vertex 3)
    (hm : EdgeSectionMinorsZero P d w) :
    EdgeSectionMinorsZero (invertPoly P) d w := by
  classical
  -- Express each `edgeCoeffs d w (invertPoly P) f k` as a polynomial in `f : Vertex 4 → K`,
  -- then lift vanishing from the all-nonzero locus `(Kˣ)^16` to all `f : Fin 3 → Vertex 4 → K`!
  have hQMA := isMultiAffine_invertPoly P
  have hpoly_ec : ∀ k : Fin 4, ∃ p : MvPolynomial (Vertex 4) K,
      ∀ f : Vertex 4 → K, edgeCoeffs d w (invertPoly P) f k = eval f p := by
    intro k
    -- From `edgeBilinear_eval`, evaluating at `(x,y) ∈ {(0,0), (1,0), (0,1), (1,1)}` extracts `edgeCoeffs`!
    let ev00 : MvPolynomial (Vertex 4) K :=
      aeval (fun v ↦ if v = Fin.insertNth d true w then 0
        else if v = Fin.insertNth d false w then 0 else X v) (invertPoly P)
    let ev10 : MvPolynomial (Vertex 4) K :=
      aeval (fun v ↦ if v = Fin.insertNth d true w then 0
        else if v = Fin.insertNth d false w then 1 else X v) (invertPoly P)
    let ev01 : MvPolynomial (Vertex 4) K :=
      aeval (fun v ↦ if v = Fin.insertNth d true w then 1
        else if v = Fin.insertNth d false w then 0 else X v) (invertPoly P)
    let ev11 : MvPolynomial (Vertex 4) K :=
      aeval (fun v ↦ if v = Fin.insertNth d true w then 1
        else if v = Fin.insertNth d false w then 1 else X v) (invertPoly P)
    have hne : (Fin.insertNth d false w : Vertex 4) ≠ Fin.insertNth d true w := fun h ↦ by
      simpa using congrFun h d
    have hev_rep (x y : K) (f : Vertex 4 → K) :
        eval f (aeval (fun v ↦ if v = Fin.insertNth d true w then C y
          else if v = Fin.insertNth d false w then C x else X v) (invertPoly P)) =
        bil (edgeCoeffs d w (invertPoly P) f) x y := by
      have h1 := (edgeBilinear_eval d w (invertPoly P) (hQMA _) (hQMA _)).1 f ![x, y]
      change eval (replaceEdge d w f ![x, y]) (invertPoly P) =
        bil (edgeCoeffs d w (invertPoly P) f) x y at h1
      rw [← h1, aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval f).comp (algebraMap K (MvPolynomial (Vertex 4) K)) = RingHom.id K := by
        ext z; simp
      rw [hid]
      change eval₂ (RingHom.id K) _ (invertPoly P) = eval₂ (RingHom.id K) _ (invertPoly P)
      congr 1; funext v
      by_cases hv1 : v = Fin.insertNth d true w
      · subst hv1; simp [replaceEdge]
      · by_cases hv0 : v = Fin.insertNth d false w
        · subst hv0; simp [replaceEdge, hne]
        · simp [replaceEdge, hv0, hv1]
    have h00 (f : Vertex 4 → K) : eval f ev00 = edgeCoeffs d w (invertPoly P) f 3 := by
      simpa [ev00, bil] using hev_rep 0 0 f
    have h10 (f : Vertex 4 → K) : eval f ev10 =
        edgeCoeffs d w (invertPoly P) f 1 + edgeCoeffs d w (invertPoly P) f 3 := by
      simpa [ev10, bil] using hev_rep 1 0 f
    have h01 (f : Vertex 4 → K) : eval f ev01 =
        edgeCoeffs d w (invertPoly P) f 2 + edgeCoeffs d w (invertPoly P) f 3 := by
      simpa [ev01, bil] using hev_rep 0 1 f
    have h11 (f : Vertex 4 → K) : eval f ev11 =
        edgeCoeffs d w (invertPoly P) f 0 + edgeCoeffs d w (invertPoly P) f 1 +
        edgeCoeffs d w (invertPoly P) f 2 + edgeCoeffs d w (invertPoly P) f 3 := by
      simpa [ev11, bil] using hev_rep 1 1 f
    fin_cases k
    · exact ⟨ev11 - ev10 - ev01 + ev00, fun f ↦ by simp [h11, h10, h01, h00]; ring⟩
    · exact ⟨ev10 - ev00, fun f ↦ by simp [h10, h00]⟩
    · exact ⟨ev01 - ev00, fun f ↦ by simp [h01, h00]⟩
    · exact ⟨ev00, fun f ↦ (h00 f).symm⟩
  choose ecP hecP using hpoly_ec
  -- For any standard triple `(a, b, c)`, build the polynomial representing `coefficientMinor`!
  have hminor_zero : ∀ a b c : Fin 4,
      ((a, b, c) = (1, 2, 3) ∨ (a, b, c) = (0, 1, 3) ∨ (a, b, c) = (0, 2, 3) ∨ (a, b, c) = (0, 1, 2)) →
      ∀ f : Fin 3 → Vertex 4 → K,
      coefficientMinor (fun i ↦ edgeCoeffs d w (invertPoly P) (f i)) a b c = 0 := by
    intro a b c hstd
    let Mpoly : MvPolynomial (Fin 3 × Vertex 4) K :=
      let entry (i : Fin 3) (k : Fin 4) : MvPolynomial (Fin 3 × Vertex 4) K :=
        rename (fun v ↦ (i, v)) (ecP k)
      Matrix.det (Matrix.of fun i : Fin 3 ↦ ![entry i a, entry i b, entry i c])
    have hevM : ∀ f : Fin 3 → Vertex 4 → K,
        eval (fun p : Fin 3 × Vertex 4 ↦ f p.1 p.2) Mpoly =
          coefficientMinor (fun i ↦ edgeCoeffs d w (invertPoly P) (f i)) a b c := by
      intro f
      simp only [Mpoly, coefficientMinor, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_add, map_sub, map_mul, eval_rename]
      have hent (i : Fin 3) (k : Fin 4) :
          eval ((fun p : Fin 3 × Vertex 4 ↦ f p.1 p.2) ∘ fun v ↦ (i, v)) (ecP k) =
            edgeCoeffs d w (invertPoly P) (f i) k := by
        rw [hecP k (f i)]; rfl
      simp only [hent]
    have hM0 : Mpoly = 0 := by
      have hprod_ne : (∏ p : Fin 3 × Vertex 4, (X p : MvPolynomial (Fin 3 × Vertex 4) K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ ↦ X_ne_zero p
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun g hg ↦ ?_
      rw [map_prod, Finset.prod_ne_zero_iff] at hg
      let f : Fin 3 → Vertex 4 → K := fun i v ↦ g (i, v)
      have hfne : ∀ i v, f i v ≠ 0 := fun i v ↦ by simpa [f] using hg (i, v) (Finset.mem_univ _)
      have hgeq : g = fun p : Fin 3 × Vertex 4 ↦ f p.1 p.2 := funext fun p ↦ rfl
      rw [hgeq, hevM f]
      have hsc : ∀ i : Fin 3, edgeCoeffs d w (invertPoly P) (f i) =
          (∏ v ∈ ((Finset.univ.erase (Fin.insertNth d true w)).erase (Fin.insertNth d false w)), f i v) •
            invEdgeMap (edgeCoeffs d w P (fun v ↦ (f i v)⁻¹)) :=
        fun i ↦ edgeCoeffs_invertPoly_of_ne_zero hMA d w (f i) (hfne i)
      let s : Fin 3 → K := fun i ↦
        ∏ v ∈ ((Finset.univ.erase (Fin.insertNth d true w)).erase (Fin.insertNth d false w)), f i v
      let Cmat : Fin 3 → Fin 4 → K := fun i ↦ edgeCoeffs d w P (fun v ↦ (f i v)⁻¹)
      have hhm := hm (fun i v ↦ (f i v)⁻¹)
      dsimp only at hhm
      have hpull : coefficientMinor (fun i ↦ edgeCoeffs d w (invertPoly P) (f i)) a b c =
          s 0 * s 1 * s 2 * coefficientMinor (fun i ↦ invEdgeMap (Cmat i)) a b c := by
        simp only [hsc, coefficientMinor, Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, s, Cmat]
        ring
      rw [hpull]
      suffices hinv0 : coefficientMinor (fun i ↦ invEdgeMap (Cmat i)) a b c = 0 by
        rw [hinv0, mul_zero]
      have hmin123 : coefficientMinor Cmat 1 2 3 = 0 := hhm.1
      have hmin013 : coefficientMinor Cmat 0 1 3 = 0 := hhm.2.1
      have hmin023 : coefficientMinor Cmat 0 2 3 = 0 := hhm.2.2.1
      have hmin012 : coefficientMinor Cmat 0 1 2 = 0 := hhm.2.2.2
      rcases hstd with h | h | h | h <;>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
      · have e : coefficientMinor (fun i ↦ invEdgeMap (Cmat i)) 1 2 3 = -coefficientMinor Cmat 0 1 2 := by
          simp [coefficientMinor, invEdgeMap, Matrix.det_fin_three]; ring
        rw [e, hmin012, neg_zero]
      · have e : coefficientMinor (fun i ↦ invEdgeMap (Cmat i)) 0 1 3 = -coefficientMinor Cmat 0 2 3 := by
          simp [coefficientMinor, invEdgeMap, Matrix.det_fin_three]; ring
        rw [e, hmin023, neg_zero]
      · have e : coefficientMinor (fun i ↦ invEdgeMap (Cmat i)) 0 2 3 = -coefficientMinor Cmat 0 1 3 := by
          simp [coefficientMinor, invEdgeMap, Matrix.det_fin_three]; ring
        rw [e, hmin013, neg_zero]
      · have e : coefficientMinor (fun i ↦ invEdgeMap (Cmat i)) 0 1 2 = -coefficientMinor Cmat 1 2 3 := by
          simp [coefficientMinor, invEdgeMap, Matrix.det_fin_three]; ring
        rw [e, hmin123, neg_zero]
    intro f
    rw [← hevM f, hM0, map_zero]
  intro f
  exact ⟨hminor_zero 1 2 3 (Or.inl rfl) f,
    hminor_zero 0 1 3 (Or.inr (Or.inl rfl)) f,
    hminor_zero 0 2 3 (Or.inr (Or.inr (Or.inl rfl))) f,
    hminor_zero 0 1 2 (Or.inr (Or.inr (Or.inr rfl))) f⟩

/-- **All-degree `E1Edge` invariance under common inversion `invertPoly`**. -/
theorem e1Edge_invertPoly_iff [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hMA : IsMultiAffine P) (hFS : FullSupport P) :
    E1Edge (polyFn (invertPoly P)) ↔ E1Edge (polyFn P) := by
  have hQMA := isMultiAffine_invertPoly P
  have hQIrr := irreducible_invertPoly hIrr hFS hMA
  have hQFS := fullSupport_invertPoly hIrr hFS hMA
  rw [e1Edge_iff_sectionMinors hQIrr hQMA hQFS, e1Edge_iff_sectionMinors hIrr hMA hFS]
  refine forall_congr' fun d ↦ exists_congr fun w ↦ not_congr ?_
  constructor
  · intro hm
    have hback := edgeSectionMinorsZero_invertPoly hQMA d w hm
    rwa [invertPoly_involutive hMA] at hback
  · exact edgeSectionMinorsZero_invertPoly hMA d w

/-- **All-degree `IsBHCCPoly` invariance under common inversion `invertPoly`**. -/
theorem isBHCCPoly_invertPoly [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    IsBHCCPoly (invertPoly P) := by
  obtain ⟨hC, hE⟩ := allDegCandidate_of_isBHCCPoly h
  exact isBHCCPoly_of_allDegCandidate (allDegCandidate_invertPoly hC)
    ((e1Edge_invertPoly_iff hC.irreducible hC.multiAffine hC.fullSupport).mpr hE)

theorem isBHCCPoly_invertPoly_iff [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    IsBHCCPoly (invertPoly P) ↔ IsBHCCPoly P :=
  ⟨fun h ↦ invertPoly_involutive hMA ▸ isBHCCPoly_invertPoly h, isBHCCPoly_invertPoly⟩

end InvertConsistentAndE1

/-! ## Exact layer & discriminant transport and Branch II unification -/

section Branch2Unification

variable {K : Type*} [Field K]

/-- Common translation `X_v ↦ X_v + c` on `Vertex 4`. -/
noncomputable def commonTranslate (c : K) (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Vertex 4) K :=
  AffineCubeConjugacy.substitute (fun _ ↦ 1) (fun _ ↦ c) P

theorem allDegCandidate_commonTranslate (c : K) {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : AllDegCandidate (commonTranslate c P) :=
  allDegCandidate_of_face_affine h (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)
    (fun _ ↦ 1) (fun _ ↦ c) (fun _ _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun _ _ f ↦ by simp [polyFn, AffineCubeConjugacy.eval_substitute])

theorem isBHCCPoly_commonTranslate [IsAlgClosed K] [CharZero K] (c : K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    IsBHCCPoly (commonTranslate c P) :=
  isBHCCPoly_of_face_affine h (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)
    (fun _ ↦ 1) (fun _ ↦ c) (fun _ _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun _ _ f ↦ by simp [polyFn, AffineCubeConjugacy.eval_substitute])

theorem eval_layerPoly_commonTranslate (c : K) (P : MvPolynomial (Vertex 4) K) (x : Fin 5 → K) :
    eval x (layerPoly (commonTranslate c P)) =
      eval (fun i ↦ x i + c) (layerPoly P) := by
  rw [eval_layerPoly, eval_layerPoly, commonTranslate, AffineCubeConjugacy.eval_substitute]
  exact congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun v ↦ by simp)

theorem eval_allDegDisc_commonTranslate (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m : Fin 3 → K) :
    eval m (allDegDisc (commonTranslate c P)) = eval (fun i ↦ m i + c) (allDegDisc P) := by
  have hQMA : IsMultiAffine (commonTranslate c P) := fun v ↦ by
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
    exact hMA v
  -- Compute `(α, β, γ, δ)` of `commonTranslate c P` at `m` directly via `layerPoly_eq_allDegDecomp`!
  have hev_F (a b : K) :
      eval ![a, m 0, m 1, m 2, b] (layerPoly (commonTranslate c P)) =
        eval (fun i ↦ m i + c) (allDegAlpha P) * (a + c) * (b + c) +
        eval (fun i ↦ m i + c) (allDegBeta P) * (a + c) +
        eval (fun i ↦ m i + c) (allDegGamma P) * (b + c) +
        eval (fun i ↦ m i + c) (allDegDelta P) := by
    rw [eval_layerPoly_commonTranslate, layerPoly_eq_allDegDecomp hMA]
    have hvec : (fun i : Fin 5 ↦ (![a, m 0, m 1, m 2, b] : Fin 5 → K) i + c) =
        ![a + c, m 0 + c, m 1 + c, m 2 + c, b + c] := by
      funext i; fin_cases i <;> rfl
    rw [hvec]
    simp only [map_add, map_mul, eval_rename, eval_X]
    have hmid : (![a + c, m 0 + c, m 1 + c, m 2 + c, b + c] ∘ midToFin5) = fun i ↦ m i + c := by
      funext i; fin_cases i <;> rfl
    rw [hmid]
    rfl
  simp only [allDegDisc, map_sub, map_mul, eval_allDegAlpha, eval_allDegBeta, eval_allDegGamma,
    eval_allDegDelta, hev_F]
  ring

theorem allDegDisc_commonTranslate_eq_zero [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) :
    allDegDisc (commonTranslate c P) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
  rw [eval_allDegDisc_commonTranslate c hMA m, hΔ, map_zero]

/-- Evaluating `layerPoly (invertPoly P)` at any all-nonzero layered vector `x : Fin 5 → K`. -/
theorem eval_layerPoly_invertPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 5 → K) (hx : ∀ i, x i ≠ 0) :
    eval x (layerPoly (invertPoly P)) =
      (x 0 * x 1 ^ 4 * x 2 ^ 6 * x 3 ^ 4 * x 4) * eval (fun i ↦ (x i)⁻¹) (layerPoly P) := by
  rw [eval_layerPoly, eval_layerPoly, eval_invertPoly hMA _ (fun v ↦ hx _)]
  congr 1
  -- Product of `x (weightFin5 v)` over all 16 vertices of `Vertex 4` is `x 0 * x 1^4 * x 2^6 * x 3^4 * x 4`!
  have hcard : ∀ k : Fin 5, (Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k)).card =
      match k with | 0 => 1 | 1 => 4 | 2 => 6 | 3 => 4 | 4 => 1 := by
    intro k; fin_cases k <;> decide
  have hpart : (∏ v : Vertex 4, x (weightFin5 v)) =
      ∏ k : Fin 5, ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), x (weightFin5 v) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := weightFin5) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  have hinner (k : Fin 5) :
      ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), x (weightFin5 v) =
        x k ^ (Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  simp only [hinner, hcard, Fin.prod_univ_five]
  ring

/-- Exact evaluation formulas for `allDegAlpha, allDegBeta, allDegGamma, allDegDelta` of
`invertPoly P` at any all-nonzero middle triple `m : Fin 3 → K`:
`(α_inv, β_inv, γ_inv, δ_inv)(m) = (m₀⁴ m₁⁶ m₂⁴) • (δ, γ, β, α)(m⁻¹)`! -/
theorem eval_allDegCoeffs_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 3 → K) (hm : ∀ i, m i ≠ 0) :
    let w := m 0 ^ 4 * m 1 ^ 6 * m 2 ^ 4
    let mi : Fin 3 → K := fun i ↦ (m i)⁻¹
    eval m (allDegAlpha (invertPoly P)) = w * eval mi (allDegDelta P) ∧
    eval m (allDegBeta (invertPoly P)) = w * eval mi (allDegGamma P) ∧
    eval m (allDegGamma (invertPoly P)) = w * eval mi (allDegBeta P) ∧
    eval m (allDegDelta (invertPoly P)) = w * eval mi (allDegAlpha P) := by
  intro w mi
  have hQMA := isMultiAffine_invertPoly P
  have hbil (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
      bil ![eval m (allDegAlpha (invertPoly P)), eval m (allDegBeta (invertPoly P)),
        eval m (allDegGamma (invertPoly P)), eval m (allDegDelta (invertPoly P))] a b =
      bil ![w * eval mi (allDegDelta P), w * eval mi (allDegGamma P),
        w * eval mi (allDegBeta P), w * eval mi (allDegAlpha P)] a b := by
    have hx : ∀ i : Fin 5, (![a, m 0, m 1, m 2, b] : Fin 5 → K) i ≠ 0 := by
      intro i; fin_cases i <;> simp [ha, hb, hm]
    have hL : eval ![a, m 0, m 1, m 2, b] (layerPoly (invertPoly P)) =
        bil ![eval m (allDegAlpha (invertPoly P)), eval m (allDegBeta (invertPoly P)),
          eval m (allDegGamma (invertPoly P)), eval m (allDegDelta (invertPoly P))] a b := by
      rw [layerPoly_eq_allDegDecomp hQMA]
      simp only [map_add, map_mul, eval_rename, eval_X, bil, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      have hmid : (![a, m 0, m 1, m 2, b] ∘ midToFin5) = m := by funext i; fin_cases i <;> rfl
      rw [hmid]
    have hR : eval (fun i ↦ ((![a, m 0, m 1, m 2, b] : Fin 5 → K) i)⁻¹) (layerPoly P) =
        eval mi (allDegAlpha P) * a⁻¹ * b⁻¹ +
        eval mi (allDegBeta P) * a⁻¹ +
        eval mi (allDegGamma P) * b⁻¹ +
        eval mi (allDegDelta P) := by
      rw [layerPoly_eq_allDegDecomp hMA]
      simp only [map_add, map_mul, eval_rename, eval_X]
      have hmid : ((fun i ↦ ((![a, m 0, m 1, m 2, b] : Fin 5 → K) i)⁻¹) ∘ midToFin5) = mi := by
        funext i; fin_cases i <;> rfl
      rw [hmid]; rfl
    rw [← hL, eval_layerPoly_invertPoly hMA _ hx, hR]
    simp only [bil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, w]
    field_simp [ha, hb]
    ring
  have hvec := bil_eq_iff_vec_eq_of_ne_zero hbil
  exact ⟨congrFun hvec 0, congrFun hvec 1, congrFun hvec 2, congrFun hvec 3⟩

theorem allDegDisc_invertPoly_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) :
    allDegDisc (invertPoly P) = 0 := by
  have hprod_ne : (∏ i : Fin 3, (X i : MvPolynomial (Fin 3) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun m hm ↦ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hm
  have hmnz : ∀ i : Fin 3, m i ≠ 0 := fun i ↦ by simpa using hm i (Finset.mem_univ i)
  obtain ⟨hα, hβ, hγ, hδ⟩ := eval_allDegCoeffs_invertPoly hMA m hmnz
  simp only [allDegDisc, map_sub, map_mul, hα, hβ, hγ, hδ]
  have h0 : eval (fun i ↦ (m i)⁻¹) (allDegDisc P) = 0 := by rw [hΔ, map_zero]
  simp only [allDegDisc, map_sub, map_mul] at h0
  linear_combination (m 0 ^ 4 * m 1 ^ 6 * m 2 ^ 4) ^ 2 * h0

theorem allDegDisc_invertPoly_eq_zero_iff [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    allDegDisc (invertPoly P) = 0 ↔ allDegDisc P = 0 :=
  ⟨fun h ↦ invertPoly_involutive hMA ▸ allDegDisc_invertPoly_eq_zero (isMultiAffine_invertPoly P) h,
    allDegDisc_invertPoly_eq_zero hMA⟩

theorem allDegAlpha_invertPoly_ne_zero_of_delta_ne_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hδ : allDegDelta P ≠ 0) :
    allDegAlpha (invertPoly P) ≠ 0 := by
  have hprod : allDegDelta P * ∏ i : Fin 3, X i ≠ 0 :=
    mul_ne_zero hδ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i)
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hb
  have hbnz : ∀ i : Fin 3, b i ≠ 0 := fun i ↦ by simpa using hb.2 i (Finset.mem_univ i)
  let m : Fin 3 → K := fun i ↦ (b i)⁻¹
  have hmnz : ∀ i : Fin 3, m i ≠ 0 := fun i ↦ inv_ne_zero (hbnz i)
  intro h0
  have hev := congrArg (MvPolynomial.eval m) h0
  rw [(eval_allDegCoeffs_invertPoly hMA m hmnz).1, map_zero] at hev
  have hmi : (fun i ↦ (m i)⁻¹) = b := funext fun i ↦ inv_inv (b i)
  rw [hmi] at hev
  have hw : m 0 ^ 4 * m 1 ^ 6 * m 2 ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (hmnz 0)) (pow_ne_zero 6 (hmnz 1))) (pow_ne_zero 4 (hmnz 2))
  exact mul_ne_zero hw hb.1 hev

/-- **Subcase II.3a → Subcase II.2 exact `REV` reduction**:
if `allDegDisc P = 0`, `allDegAlpha P = 0`, and `allDegGamma P ≠ 0`, then `allDegBeta P = 0`,
and corner reversal `complementPoly P` lands directly in Subcase II.2
(`allDegA (complementPoly P) = 0 ∧ allDegB (complementPoly P) ≠ 0`). -/
theorem subcase_II3a_to_II2 {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) (hα : allDegAlpha P = 0) (hγ : allDegGamma P ≠ 0) :
    allDegBeta P = 0 ∧
    allDegA (complementPoly P) = 0 ∧
    allDegB (complementPoly P) ≠ 0 := by
  have hβ : allDegBeta P = 0 := by
    have h1 := hΔ
    rw [allDegDisc, hα, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hγ
  refine ⟨hβ, ?_, ?_⟩
  · simp [allDegA, allDegAlpha_complementPoly, allDegGamma_complementPoly, hα, hβ]
  · intro hB0
    have hpd := congrArg (pderiv (0 : Fin 4)) hB0
    have hnot0 (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ G) = 0 := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
        simp
    simp only [allDegB, allDegBeta_complementPoly, map_add, Derivation.leibniz, pderiv_X,
      smul_eq_mul, hnot0, Pi.single_eq_same, map_zero, mul_zero, mul_one, add_zero] at hpd
    have h1 : rename Fin.rev (allDegGamma P) = 0 :=
      (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using hpd)
    exact hγ ((MvPolynomial.rename_injective Fin.rev Fin.rev_injective) (by simpa using h1))

/-- If `allDegDisc P = 0`, `allDegAlpha P = 0`, and `layerPoly P ≠ 0`, then either
`allDegDelta P ≠ 0` or `allDegDelta (commonTranslate 1 P) ≠ 0`! -/
theorem exists_commonTranslate_delta_ne_zero_of_branch2 [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) (hα : allDegAlpha P = 0) (hF : layerPoly P ≠ 0) :
    ∃ c : K, allDegDelta (commonTranslate c P) ≠ 0 := by
  by_cases hδ : allDegDelta P ≠ 0
  · refine ⟨0, ?_⟩
    have h0 : commonTranslate (0 : K) P = P := by
      simp [commonTranslate, AffineCubeConjugacy.substitute]
    rwa [h0]
  · push Not at hδ
    have hβγ : allDegBeta P * allDegGamma P = 0 := by
      have h1 := hΔ
      rw [allDegDisc, hα, zero_mul, zero_sub, neg_eq_zero] at h1
      exact h1
    have hsum_ne : allDegBeta P + allDegGamma P ≠ 0 := by
      intro hsum0
      rcases mul_eq_zero.mp hβγ with hβ | hγ
      · rw [hβ, zero_add] at hsum0
        apply hF
        rw [layerPoly_eq_allDegDecomp hMA, hα, hβ, hsum0, hδ]
        simp
      · rw [hγ, add_zero] at hsum0
        apply hF
        rw [layerPoly_eq_allDegDecomp hMA, hα, hsum0, hγ, hδ]
        simp
    refine ⟨1, ?_⟩
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hsum_ne
    intro h0
    let m : Fin 3 → K := fun i ↦ y i - 1
    have hev := congrArg (MvPolynomial.eval m) h0
    rw [eval_allDegDelta, eval_layerPoly_commonTranslate, layerPoly_eq_allDegDecomp hMA,
      map_zero] at hev
    have hvec : (fun i : Fin 5 ↦ (![0, m 0, m 1, m 2, 0] : Fin 5 → K) i + 1) =
        ![1, y 0, y 1, y 2, 1] := by
      funext i; fin_cases i <;> simp [m]
    rw [hvec] at hev
    simp only [hα, hδ, map_zero, zero_mul, add_zero, zero_add, map_add, map_mul, eval_rename,
      eval_X] at hev
    have hmid : (![1, y 0, y 1, y 2, 1] ∘ midToFin5) = y := by funext i; fin_cases i <;> rfl
    have h0' : (![1, y 0, y 1, y 2, 1] : Fin 5 → K) 0 = 1 := rfl
    have h4' : (![1, y 0, y 1, y 2, 1] : Fin 5 → K) 4 = 1 := rfl
    rw [hmid, h0', h4', mul_one, mul_one] at hev
    rw [map_add] at hy
    exact hy hev

/-- **Branch II Nonzero-Layer Unification (`AllDegCandidate`, ALL degrees `d ≤ 16`)**:
every `AllDegCandidate P` with `allDegDisc P = 0` and `layerPoly P ≠ 0` (covering BOTH
Subcase II.2 `A = 0, B ≠ 0` and Subcase II.3a `α = 0, γ ≠ 0`) transforms via common translation
and common inversion to an `AllDegCandidate Q` with **`allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0`**! -/
theorem exists_allDegAlpha_ne_zero_of_branch2_nonzeroLayer [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hΔ : allDegDisc P = 0) (hF : layerPoly P ≠ 0) :
    ∃ Q : MvPolynomial (Vertex 4) K,
      AllDegCandidate Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 := by
  by_cases hα : allDegAlpha P ≠ 0
  · exact ⟨P, h, hα, hΔ⟩
  · push Not at hα
    obtain ⟨c, hc⟩ := exists_commonTranslate_delta_ne_zero_of_branch2 h.multiAffine hΔ hα hF
    let P₁ := commonTranslate c P
    have hP₁ : AllDegCandidate P₁ := allDegCandidate_commonTranslate c h
    have hΔ₁ : allDegDisc P₁ = 0 := allDegDisc_commonTranslate_eq_zero c h.multiAffine hΔ
    exact ⟨invertPoly P₁, allDegCandidate_invertPoly hP₁,
      allDegAlpha_invertPoly_ne_zero_of_delta_ne_zero hP₁.multiAffine hc,
      allDegDisc_invertPoly_eq_zero hP₁.multiAffine hΔ₁⟩

/-- **Branch II Nonzero-Layer Unification (`IsBHCCPoly`, ALL degrees `d ≤ 16`)**:
every `IsBHCCPoly P` with `allDegDisc P = 0` and `layerPoly P ≠ 0` transforms via common
translation and common inversion to an `IsBHCCPoly Q` with
**`allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0`**! -/
theorem exists_isBHCCPoly_allDegAlpha_ne_zero_of_branch2_nonzeroLayer [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P)
    (hΔ : allDegDisc P = 0) (hF : layerPoly P ≠ 0) :
    ∃ Q : MvPolynomial (Vertex 4) K,
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 := by
  by_cases hα : allDegAlpha P ≠ 0
  · exact ⟨P, h, hα, hΔ⟩
  · push Not at hα
    obtain ⟨hC, _⟩ := allDegCandidate_of_isBHCCPoly h
    obtain ⟨c, hc⟩ := exists_commonTranslate_delta_ne_zero_of_branch2 hC.multiAffine hΔ hα hF
    let P₁ := commonTranslate c P
    have hP₁ : IsBHCCPoly P₁ := isBHCCPoly_commonTranslate c h
    have hC₁ : AllDegCandidate P₁ := (allDegCandidate_of_isBHCCPoly hP₁).1
    have hΔ₁ : allDegDisc P₁ = 0 := allDegDisc_commonTranslate_eq_zero c hC.multiAffine hΔ
    exact ⟨invertPoly P₁, isBHCCPoly_invertPoly hP₁,
      allDegAlpha_invertPoly_ne_zero_of_delta_ne_zero hC₁.multiAffine hc,
      allDegDisc_invertPoly_eq_zero hC₁.multiAffine hΔ₁⟩

end Branch2Unification

end IntegrableSystems.BHCC.GlobalO1Branch2