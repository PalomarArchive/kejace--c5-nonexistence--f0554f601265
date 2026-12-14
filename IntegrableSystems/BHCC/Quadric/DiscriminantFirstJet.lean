module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Shared dominant-layer first-jet and exact Möbius identities

This module builds the common algebraic infrastructure for all nonzero layer-discriminant
branches (`layerDisc P ≠ 0`) of the quadratic O1 classification:

1. Elementary `MvPolynomial` algebra over a field (`totalDegree_mul_eq`, affine
   characterizations, non-association of shifted affine forms, degree-2 factorization).
2. Layer gradients `layerGrad P v`, the layer chain rule, and exact two-variable quadric
   Taylor expansion.
3. The centre chart `R4 K = MvPolynomial (Fin 4) K`, its fraction field `FF4 K`, the
   birational shift automorphism `layerShift : FF4 K ≃+* FF4 K`, and polynomial numerator
   maps `numN` and `numN'`.
4. Generic nonvanishing of all 32 layered gradients, all 32 bilinear first-jet identities,
   the cleared numerator identities `N'_v * N_n = -Δ^σ * N_{v+n}` and
   `N_n * N'_{T\n} = Δ * Δ^σ`, and the exact upper and lower two-face Möbius identities.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

/-! ## 1. Elementary `MvPolynomial` algebra over a field -/

section PolyAlgebra

variable {K : Type*} [Field K]

theorem eval₂_C_X {σ : Type*} (p : MvPolynomial σ K) : eval₂ C X p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [eval₂_add, hp, hq]
  | mul_X p i ih => rw [eval₂_mul, eval₂_X, ih]

theorem rename_eq_eval₂ {σ τ : Type*} (f : σ → τ) (p : MvPolynomial σ K) :
    rename f p = eval₂ C (X ∘ f) p := by
  rw [← eval₂_C_X (rename f p), eval₂_rename]

private theorem homogeneousComponent_mul_top {σ : Type*} (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hm : m.degree = p.totalDegree + q.totalDegree
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rcases ab with ⟨a, b⟩
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hsum : a.degree + b.degree = m.degree := by
      rw [← hab, map_add]
    by_cases ha : a ∈ p.support
    · by_cases hb : b ∈ q.support
      · have hle_a : a.degree ≤ p.totalDegree := le_totalDegree ha
        have hle_b : b.degree ≤ q.totalDegree := le_totalDegree hb
        have heq_a : a.degree = p.totalDegree := by omega
        have heq_b : b.degree = q.totalDegree := by omega
        simp [heq_a, heq_b]
      · have hb0 : q.coeff b = 0 := notMem_support_iff.mp hb
        simp [hb0]
    · have ha0 : p.coeff a = 0 := notMem_support_iff.mp ha
      simp [ha0]
  · simp only [hm, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro ab hab
    rcases ab with ⟨a, b⟩
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases ha : a.degree = p.totalDegree
    · by_cases hb : b.degree = q.totalDegree
      · exfalso
        apply hm
        rw [← hab, map_add, ha, hb]
      · simp [hb]
    · simp [ha]

/-- Over a field, total degree is additive on products of nonzero multivariate polynomials. -/
theorem totalDegree_mul_eq {σ : Type*} {p q : MvPolynomial σ K}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (totalDegree_mul p q)
  have htop_ne : ∀ r : MvPolynomial σ K, r ≠ 0 → homogeneousComponent r.totalDegree r ≠ 0 := by
    classical
    intro r hr
    have hne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup r.support hne (fun m ↦ m.sum fun _ e ↦ e)
    have hdeg' : m.degree = r.totalDegree := hdeg.symm
    intro h0
    have hcoeff := congrArg (fun f : MvPolynomial σ K ↦ f.coeff m) h0
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hcoeff
    simp only [hdeg', ↓reduceIte] at hcoeff
    exact mem_support_iff.mp hm hcoeff
  have hprod_ne :
      homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) ≠ 0 := by
    rw [homogeneousComponent_mul_top]
    exact mul_ne_zero (htop_ne p hp) (htop_ne q hq)
  by_contra hlt
  have hlt' : (p * q).totalDegree < p.totalDegree + q.totalDegree := Nat.lt_of_not_ge hlt
  exact hprod_ne (homogeneousComponent_eq_zero _ (p * q) hlt')

theorem totalDegree_rename_of_injective {σ τ : Type*} {f : σ → τ} (hf : Injective f)
    (p : MvPolynomial σ K) :
    (rename f p).totalDegree = p.totalDegree := by
  classical
  apply le_antisymm (totalDegree_rename_le f p)
  by_cases hp : p = 0
  · simp [hp]
  · have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support hne (fun m ↦ m.sum fun _ e ↦ e)
    have hdeg' : m.sum (fun _ e ↦ e) = p.totalDegree := hdeg.symm
    have hm' : Finsupp.mapDomain f m ∈ (rename f p).support := by
      rw [mem_support_iff, coeff_rename_mapDomain f hf]
      exact mem_support_iff.mp hm
    have hsum : (Finsupp.mapDomain f m).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rw [← hdeg', ← hsum]
    exact le_totalDegree hm'

theorem totalDegree_eq_zero_iff_exists_C {σ : Type*} {p : MvPolynomial σ K} :
    p.totalDegree = 0 ↔ ∃ c : K, p = C c := by
  constructor
  · intro h
    exact ⟨p.coeff 0, totalDegree_eq_zero_iff_eq_C.mp h⟩
  · rintro ⟨c, rfl⟩
    exact totalDegree_C c

theorem isUnit_mvPolynomial_iff {σ : Type*} {p : MvPolynomial σ K} :
    IsUnit p ↔ ∃ c : K, c ≠ 0 ∧ p = C c := by
  constructor
  · intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hp0 : p ≠ 0 := hu.ne_zero
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq
    have hd : (p * q).totalDegree = 0 := by rw [hq, totalDegree_one]
    rw [totalDegree_mul_eq hp0 hq0] at hd
    obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp (Nat.eq_zero_of_add_eq_zero_right hd)
    refine ⟨c, ?_, rfl⟩
    intro hc; subst hc; exact hp0 (map_zero C)
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map C

theorem associated_iff_exists_C_mul {σ : Type*} {p q : MvPolynomial σ K} :
    Associated p q ↔ ∃ c : K, c ≠ 0 ∧ q = C c * p := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, hc, hcu⟩ := isUnit_mvPolynomial_iff.mp u.isUnit
    exact ⟨c, hc, by rw [hcu, mul_comm]⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨((IsUnit.mk0 c hc).map C).unit, ?_⟩
    simp [mul_comm]

theorem irreducible_of_totalDegree_eq_one {σ : Type*} {p : MvPolynomial σ K}
    (h : p.totalDegree = 1) : Irreducible p := by
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at h
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c, _, rfl⟩ := isUnit_mvPolynomial_iff.mp hu
    simp at h
  · intro a b hab
    have ha0 : a ≠ 0 := fun h0 ↦ hp0 (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hp0 (by rw [hab, h0, mul_zero])
    have hd := congrArg MvPolynomial.totalDegree hab
    rw [totalDegree_mul_eq ha0 hb0, h] at hd
    have hcases : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
    rcases hcases with ha | hb
    · left
      obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp ha
      exact isUnit_mvPolynomial_iff.mpr ⟨c, fun hc ↦ ha0 (by simp [hc]), rfl⟩
    · right
      obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hb
      exact isUnit_mvPolynomial_iff.mpr ⟨c, fun hc ↦ hb0 (by simp [hc]), rfl⟩

theorem eq_affine_of_totalDegree_le_one {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ K} (h : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C]
  have hsum_coeff :
      (∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i).coeff d =
        ∑ i : σ, p.coeff (Finsupp.single i 1) * (if Finsupp.single i 1 = d then 1 else 0) := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
  rw [hsum_coeff]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [ite_true]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    have hne : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    simp [hne]
  · simp only [Ne.symm hd0, ite_false, zero_add]
    by_cases hle : d.sum (fun _ e ↦ e) ≤ 1
    · obtain ⟨v, hv⟩ : ∃ v : σ, d = Finsupp.single v 1 := by
        obtain ⟨v, hvm⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hvpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm)
        have hvle : d v ≤ d.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _) hvm
        have hveq : d v = 1 := by omega
        refine ⟨v, ?_⟩
        ext w
        by_cases hwv : w = v
        · subst hwv; simp [hveq]
        · rw [Finsupp.single_eq_of_ne hwv]
          by_contra hwnz
          have hwm : w ∈ d.support := Finsupp.mem_support_iff.mpr hwnz
          have hpair : d v + d w ≤ d.sum (fun _ e ↦ e) :=
            Finset.add_le_sum (s := d.support) (f := fun u ↦ d u)
              (fun _ _ ↦ Nat.zero_le _) hvm hwm (Ne.symm hwv)
          have hwpos : 0 < d w := Nat.pos_of_ne_zero hwnz
          omega
      subst hv
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv
        have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun heq ↦ by
          have h1 := congrArg (fun f : σ →₀ ℕ ↦ f v) heq
          rw [Finsupp.single_eq_of_ne (Ne.symm hwv), Finsupp.single_eq_same] at h1
          exact zero_ne_one h1
        simp [hne]
      · intro hv'; exact absurd (Finset.mem_univ v) hv'
    · have hzero : p.coeff d = 0 := by
        by_contra hne
        exact hle ((le_totalDegree (mem_support_iff.mpr hne)).trans h)
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hne : Finsupp.single i (1 : ℕ) ≠ d := fun heq ↦ hle (by rw [← heq]; simp)
      simp [hne]

theorem pderiv_eq_C_of_totalDegree_le_one {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ K} (h : p.totalDegree ≤ 1) (i : σ) :
    pderiv i p = C (p.coeff (Finsupp.single i 1)) := by
  classical
  conv_lhs => rw [eq_affine_of_totalDegree_le_one h]
  simp only [map_add, pderiv_C, zero_add, map_sum, pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem coeff_rename_single_of_injective {σ τ : Type*} {f : σ → τ} (hf : Injective f)
    (p : MvPolynomial σ K) (i : σ) :
    (rename f p).coeff (Finsupp.single (f i) 1) = p.coeff (Finsupp.single i 1) := by
  have hmap : Finsupp.mapDomain f (Finsupp.single i (1 : ℕ)) = Finsupp.single (f i) 1 :=
    Finsupp.mapDomain_single
  rw [← hmap, coeff_rename_mapDomain f hf]

theorem coeff_rename_single_of_notMem_range {σ τ : Type*} (f : σ → τ) (p : MvPolynomial σ K)
    {j : τ} (hj : ∀ i, f i ≠ j) :
    (rename f p).coeff (Finsupp.single j 1) = 0 := by
  classical
  by_contra hne
  have hmem : Finsupp.single j 1 ∈ (rename f p).support := mem_support_iff.mpr hne
  have hdeg : 1 ≤ (rename f p).degreeOf j := by
    simpa using monomial_le_degreeOf j hmem
  have hjv : j ∈ (rename f p).vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
  obtain ⟨i, _, hfi⟩ := mem_vars_rename f p hjv
  exact hj i hfi

theorem degreeOf_rename_eq_zero_of_notMem_range {σ τ : Type*} (f : σ → τ) (p : MvPolynomial σ K)
    {j : τ} (hj : ∀ i, f i ≠ j) :
    (rename f p).degreeOf j = 0 := by
  classical
  by_contra hne
  have hjv : j ∈ (rename f p).vars := mem_vars_iff_degreeOf_ne_zero.mpr hne
  obtain ⟨i, _, hfi⟩ := mem_vars_rename f p hjv
  exact hj i hfi

theorem totalDegree_le_one_eq_add_C_mul_X {n : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (h : p.totalDegree ≤ 1) :
    p = rename Fin.succ (eval₂ C (Fin.cons 0 X) p) +
          C (p.coeff (Finsupp.single 0 1)) * X 0 := by
  conv_lhs => rw [eq_affine_of_totalDegree_le_one h]
  have htail :
      eval₂ C (Fin.cons 0 X) p =
        C (p.coeff 0) + ∑ i : Fin n, C (p.coeff (Finsupp.single i.succ 1)) * X i := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one h]
    rw [eval₂_add, eval₂_C, eval₂_sum, Fin.sum_univ_succ]
    simp only [eval₂_mul, eval₂_C, eval₂_X, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
  rw [htail, map_add, rename_C, map_sum, Fin.sum_univ_succ]
  simp only [map_mul, rename_C, rename_X]
  ring

theorem totalDegree_le_one_eq_add_C_mul_X_last {n : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (h : p.totalDegree ≤ 1) :
    p = rename Fin.castSucc (eval₂ C (Fin.snoc X 0) p) +
          C (p.coeff (Finsupp.single (Fin.last n) 1)) * X (Fin.last n) := by
  conv_lhs => rw [eq_affine_of_totalDegree_le_one h]
  have htail :
      eval₂ C (Fin.snoc X 0) p =
        C (p.coeff 0) + ∑ i : Fin n, C (p.coeff (Finsupp.single i.castSucc 1)) * X i := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one h]
    rw [eval₂_add, eval₂_C, eval₂_sum, Fin.sum_univ_castSucc]
    simp only [eval₂_mul, eval₂_C, eval₂_X, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  rw [htail, map_add, rename_C, map_sum, Fin.sum_univ_castSucc]
  simp only [map_mul, rename_C, rename_X]
  ring

/-- A nonconstant affine polynomial in three variables is never associate to its one-step shift. -/
theorem not_associated_shift_fin3 {H : MvPolynomial (Fin 3) K} (hH : H.totalDegree = 1) :
    ¬ Associated (rename Fin.castSucc H) (rename Fin.succ H) := by
  intro hassoc
  obtain ⟨c, hc, heq⟩ := associated_iff_exists_C_mul.mp hassoc
  have hcoeff (j : Fin 4) :
      (rename Fin.succ H).coeff (Finsupp.single j 1) =
        c * (rename Fin.castSucc H).coeff (Finsupp.single j 1) := by
    rw [heq, coeff_C_mul]
  have h0 : H.coeff (Finsupp.single 0 1) = 0 := by
    have h := hcoeff 0
    rw [coeff_rename_single_of_notMem_range Fin.succ H (fun i ↦ Fin.succ_ne_zero i),
      show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  have h1 : H.coeff (Finsupp.single 1 1) = 0 := by
    have h := hcoeff 1
    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.succ_injective 3), h0,
      show Fin.succ (0 : Fin 3) = Fin.castSucc (1 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  have h2 : H.coeff (Finsupp.single 2 1) = 0 := by
    have h := hcoeff 2
    rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.succ_injective 3), h1,
      show Fin.succ (1 : Fin 3) = Fin.castSucc (2 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  have hH_const : H = C (H.coeff 0) := by
    rw [eq_affine_of_totalDegree_le_one (le_of_eq hH), Fin.sum_univ_three]
    simp [h0, h1, h2]
  rw [hH_const, totalDegree_C] at hH
  exact zero_ne_one hH

/-- Two nonconstant affine polynomials in three variables cannot both be cross-associate to each
other's shifts (`L ~ M^σ` and `M ~ L^σ`). -/
theorem not_both_cross_associated {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (_hM : M.totalDegree = 1) :
    ¬ (Associated (rename Fin.castSucc L) (rename Fin.succ M) ∧
        Associated (rename Fin.castSucc M) (rename Fin.succ L)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨c1, hc1, heq1⟩ := associated_iff_exists_C_mul.mp h1
  obtain ⟨c2, hc2, heq2⟩ := associated_iff_exists_C_mul.mp h2
  have hc1' (j : Fin 4) :
      (rename Fin.succ M).coeff (Finsupp.single j 1) =
        c1 * (rename Fin.castSucc L).coeff (Finsupp.single j 1) := by
    rw [heq1, coeff_C_mul]
  have hc2' (j : Fin 4) :
      (rename Fin.succ L).coeff (Finsupp.single j 1) =
        c2 * (rename Fin.castSucc M).coeff (Finsupp.single j 1) := by
    rw [heq2, coeff_C_mul]
  have hL0 : L.coeff (Finsupp.single 0 1) = 0 := by
    have h := hc1' 0
    rw [coeff_rename_single_of_notMem_range Fin.succ M (fun i ↦ Fin.succ_ne_zero i),
      show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc1
  have hM0 : M.coeff (Finsupp.single 0 1) = 0 := by
    have h := hc2' 0
    rw [coeff_rename_single_of_notMem_range Fin.succ L (fun i ↦ Fin.succ_ne_zero i),
      show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc2
  have hL1 : L.coeff (Finsupp.single 1 1) = 0 := by
    have h := hc1' 1
    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.succ_injective 3), hM0,
      show Fin.succ (0 : Fin 3) = Fin.castSucc (1 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc1
  have hM1 : M.coeff (Finsupp.single 1 1) = 0 := by
    have h := hc2' 1
    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.succ_injective 3), hL0,
      show Fin.succ (0 : Fin 3) = Fin.castSucc (1 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc2
  have hL2 : L.coeff (Finsupp.single 2 1) = 0 := by
    have h := hc1' 2
    rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.succ_injective 3), hM1,
      show Fin.succ (1 : Fin 3) = Fin.castSucc (2 : Fin 3) from rfl,
      coeff_rename_single_of_injective (Fin.castSucc_injective 3)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc1
  have hL_const : L = C (L.coeff 0) := by
    rw [eq_affine_of_totalDegree_le_one (le_of_eq hL), Fin.sum_univ_three]
    simp [hL0, hL1, hL2]
  rw [hL_const, totalDegree_C] at hL
  exact zero_ne_one hL

/-- Exhaustive factorization of a degree-2 polynomial in `K[x₁, x₂, x₃]`. -/
theorem factor_totalDegree_two {p : MvPolynomial (Fin 3) K} (hp : p.totalDegree = 2) :
    Irreducible p ∨
      (∃ (c : K) (L : MvPolynomial (Fin 3) K), c ≠ 0 ∧ L.totalDegree = 1 ∧ p = C c * L ^ 2) ∨
      (∃ (L M : MvPolynomial (Fin 3) K),
        L.totalDegree = 1 ∧ M.totalDegree = 1 ∧ ¬ Associated L M ∧ p = L * M) := by
  by_cases hirr : Irreducible p
  · exact Or.inl hirr
  · right
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
    have hnu : ¬ IsUnit p := by
      intro hu
      obtain ⟨c, _, rfl⟩ := isUnit_mvPolynomial_iff.mp hu
      simp at hp
    rw [irreducible_iff] at hirr
    push Not at hirr
    obtain ⟨L, M, hLM, hLu, hMu⟩ := hirr hnu
    have hL0 : L ≠ 0 := fun h0 ↦ hp0 (by rw [hLM, h0, zero_mul])
    have hM0 : M ≠ 0 := fun h0 ↦ hp0 (by rw [hLM, h0, mul_zero])
    have hLpos : 0 < L.totalDegree := by
      by_contra h0
      have hd0 : L.totalDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hd0
      exact hLu (isUnit_mvPolynomial_iff.mpr ⟨c, fun hc ↦ hL0 (by simp [hc]), rfl⟩)
    have hMpos : 0 < M.totalDegree := by
      by_contra h0
      have hd0 : M.totalDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hd0
      exact hMu (isUnit_mvPolynomial_iff.mpr ⟨c, fun hc ↦ hM0 (by simp [hc]), rfl⟩)
    have hsum : L.totalDegree + M.totalDegree = 2 := by
      rw [← totalDegree_mul_eq hL0 hM0, ← hLM, hp]
    have hLd : L.totalDegree = 1 := by omega
    have hMd : M.totalDegree = 1 := by omega
    by_cases hassoc : Associated L M
    · left
      obtain ⟨c, hc, rfl⟩ := associated_iff_exists_C_mul.mp hassoc
      exact ⟨c, L, hc, hLd, by rw [hLM]; ring⟩
    · right
      exact ⟨L, M, hLd, hMd, hassoc, hLM⟩

/-- Over an infinite field, a nonzero polynomial in finitely many variables has a nonvanishing point. -/
theorem exists_eval_ne_zero [Infinite K] {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

end PolyAlgebra

/-! ## 2. Cube vertices, layer gradients, chain rule, and exact two-variable Taylor expansion -/

section LayerGradients

variable {K : Type*} [Field K]

/-- The weight-one vertex of the 4-cube with only coordinate `n` true. -/
def single4V (n : Fin 4) : Vertex 4 := update bot4V n true

/-- Inserting coordinate `n` as `true` into a 4-cube vertex. -/
def insert4V (n : Fin 4) (v : Vertex 4) : Vertex 4 := update v n true

@[simp] theorem vertexComplement_single4V (n : Fin 4) :
    vertexComplement (single4V n) = lagW3 n := by
  funext i
  by_cases hi : i = n <;> simp [vertexComplement, single4V, lagW3, bot4V, top4V, hi]

@[simp] theorem vertexComplement_lagW3 (n : Fin 4) :
    vertexComplement (lagW3 n) = single4V n := by
  rw [← vertexComplement_single4V n, vertexComplement_involutive]

theorem weight_single4V (n : Fin 4) : weight (single4V n) = 1 := by
  revert n; decide

theorem weight_lagW3 (n : Fin 4) : weight (lagW3 n) = 3 := by
  revert n; decide

theorem weightFin5_single4V (n : Fin 4) : weightFin5 (single4V n) = 1 := by
  ext; simp [weightFin5, weight_single4V]

theorem weightFin5_lagW3 (n : Fin 4) : weightFin5 (lagW3 n) = 3 := by
  ext; simp [weightFin5, weight_lagW3]

theorem insert4V_bot4V (n : Fin 4) : insert4V n bot4V = single4V n := rfl

theorem insert4V_lagW3 (n : Fin 4) : insert4V n (lagW3 n) = top4V := by
  revert n; decide

theorem lagW3_apply_self (n : Fin 4) : lagW3 n n = false := by
  simp [lagW3]

theorem insert4V_single4V_comm (i j : Fin 4) :
    insert4V j (single4V i) = insert4V i (single4V j) := by
  revert i j; decide

/-- The four bottom/singleton quadratic couplings `p_n = q_{∅, {n}}`. -/
noncomputable def pCoeff (P : MvPolynomial (Vertex 4) K) (n : Fin 4) : K :=
  quadCoeff P bot4V (single4V n)

theorem rCoeff_complementPoly (P : MvPolynomial (Vertex 4) K) (n : Fin 4) :
    rCoeff (complementPoly P) n = pCoeff P n := by
  have hne1 : (top4V : Vertex 4) ≠ lagW3 n := by
    intro h; have := congrFun h n; simp [top4V, lagW3] at this
  have hne2 : (bot4V : Vertex 4) ≠ single4V n := by
    intro h; have := congrFun h n; simp [bot4V, single4V] at this
  simp only [rCoeff, pCoeff, quadCoeff, hne1, hne2, ite_false, complementPoly]
  have hmap : Finsupp.mapDomain vertexComplement
      (Finsupp.single bot4V 1 + Finsupp.single (single4V n) 1) =
      Finsupp.single top4V 1 + Finsupp.single (lagW3 n) 1 := by
    simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  rw [← hmap, coeff_rename_mapDomain vertexComplement (complementEquiv 4).injective]

/-- The affine layer-gradient polynomial `G_v(x₀,…,x₄) = (∂_v P)(x_{|w|})`. -/
noncomputable def layerGrad (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    MvPolynomial (Fin 5) K :=
  rename weightFin5 (pderiv v P)

theorem eval_layerGrad (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (x : Fin 5 → K) :
    eval x (layerGrad P v) = eval (fun w ↦ x (weightFin5 w)) (pderiv v P) := by
  rw [layerGrad, eval_rename]; rfl

theorem layerGrad_C_mul (s : K) (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    layerGrad (C s * P) v = C s * layerGrad P v := by
  simp [layerGrad]

theorem layerGrad_complementPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    layerGrad (complementPoly P) v = rename Fin.rev (layerGrad P (vertexComplement v)) := by
  rw [layerGrad, layerGrad, pderiv_complementPoly, complementPoly, rename_rename, rename_rename]
  have hfun : (weightFin5 ∘ vertexComplement : Vertex 4 → Fin 5) = Fin.rev ∘ weightFin5 :=
    funext weightFin5_vertexComplement
  rw [hfun]

theorem totalDegree_layerGrad_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (v : Vertex 4) : (layerGrad P v).totalDegree ≤ 1 := by
  rw [layerGrad, pderiv_eq_of_isQuadric h v, map_add, rename_C, map_sum]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ ↦ ?_)
  rw [map_mul, rename_C, rename_X]
  exact (totalDegree_C_mul_le _ _).trans (by simp)

/-- The layer chain rule: `∂_k F = ∑_{|v|=k} G_v`. -/
theorem pderiv_layerPoly (P : MvPolynomial (Vertex 4) K) (k : Fin 5) :
    pderiv k (layerPoly P) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), layerGrad P v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [layerPoly, layerGrad]
  | add p q hp hq =>
    simp only [layerPoly, layerGrad, map_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p w ih =>
    simp only [layerPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul] at ih ⊢
    rw [ih]
    have hsum :
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
            layerGrad (p * X w) v =
          (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
            layerGrad p v) * X (weightFin5 w) +
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
            rename weightFin5 p * (if v = w then 1 else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [layerGrad, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, rename_X]
      by_cases hvw : v = w
      · subst hvw; simp [add_comm, mul_comm]
      · simp [hvw, mul_comm]
    rw [hsum, mul_comm (X (weightFin5 w)) _]
    have hterm :
        rename weightFin5 p *
            Pi.single (M := fun _ ↦ MvPolynomial (Fin 5) K) k 1 (weightFin5 w) =
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
            rename weightFin5 p * (if v = w then 1 else 0) := by
      by_cases hwk : weightFin5 w = k
      · subst hwk
        rw [Pi.single_eq_same, mul_one, Finset.sum_eq_single w]
        · simp
        · intro v _ hvw; simp [hvw]
        · intro hw; exact False.elim (hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩))
      · rw [Pi.single_eq_of_ne hwk, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro v hv
        have hvw : v ≠ w := fun h ↦ hwk (h ▸ (Finset.mem_filter.mp hv).2)
        simp [hvw]
    rw [hterm, add_comm]

theorem layerGrad_bot4V {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    layerGrad P bot4V = C (layerAlpha P) * X 4 + rename midToFin5 (layerBeta P) := by
  have hchain := pderiv_layerPoly P 0
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by
    ext v; simp [weightFin5_eq_zero_iff]
  rw [hfilt, Finset.sum_singleton] at hchain
  rw [← hchain, layerPoly_eq_decomp h]
  have h0m (q : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 5) (rename midToFin5 q) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨i, _, hi⟩ := mem_vars_rename midToFin5 q hm
    fin_cases i <;> simp [midToFin5] at hi
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, pderiv_C, h0m]
  simp
  ring

theorem layerGrad_top4V {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    layerGrad P top4V = C (layerAlpha P) * X 0 + rename midToFin5 (layerGamma P) := by
  have hchain := pderiv_layerPoly P 4
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by
    ext v; simp [weightFin5_eq_four_iff]
  rw [hfilt, Finset.sum_singleton] at hchain
  rw [← hchain, layerPoly_eq_decomp h]
  have h4m (q : MvPolynomial (Fin 3) K) : pderiv (4 : Fin 5) (rename midToFin5 q) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨i, _, hi⟩ := mem_vars_rename midToFin5 q hm
    fin_cases i <;> simp [midToFin5] at hi
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, pderiv_C, h4m]
  simp

theorem pderiv_4_layerGrad_lagW3 {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) (n : Fin 4) :
    pderiv 4 (layerGrad P (lagW3 n)) = C (rCoeff P n) := by
  rw [layerGrad, pderiv_eq_of_isQuadric h (lagW3 n), map_add, rename_C, map_sum,
    map_add, pderiv_C, zero_add, map_sum]
  rw [Finset.sum_eq_single top4V]
  · simp [rCoeff, quadCoeff_symm]
  · intro w _ hwt
    have hne : weightFin5 w ≠ 4 := fun h4 ↦ hwt ((weightFin5_eq_four_iff w).mp h4)
    simp [Pi.single_eq_of_ne hne]
  · intro ht; exact absurd (Finset.mem_univ top4V) ht

theorem pderiv_0_layerGrad_single4V {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (n : Fin 4) :
    pderiv 0 (layerGrad P (single4V n)) = C (pCoeff P n) := by
  rw [layerGrad, pderiv_eq_of_isQuadric h (single4V n), map_add, rename_C, map_sum,
    map_add, pderiv_C, zero_add, map_sum]
  rw [Finset.sum_eq_single bot4V]
  · simp [pCoeff, quadCoeff_symm]
  · intro w _ hwb
    have hne : weightFin5 w ≠ 0 := fun h0 ↦ hwb ((weightFin5_eq_zero_iff w).mp h0)
    simp [Pi.single_eq_of_ne hne]
  · intro hb; exact absurd (Finset.mem_univ bot4V) hb

/-- Exact two-variable Taylor expansion of a multiaffine quadric over any commutative ring `S`. -/
theorem quadric_taylor_two_vars {S : Type*} [CommRing S] (f : K →+* S)
    {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (X₀ : Vertex 4 → S) {u v : Vertex 4} (huv : u ≠ v) (t z : S) :
    eval₂ f (update (update X₀ u (X₀ u + t)) v (X₀ v + z)) P =
      eval₂ f X₀ P + eval₂ f X₀ (pderiv u P) * t + eval₂ f X₀ (pderiv v P) * z +
        f (quadCoeff P u v) * t * z := by
  have h1 : ∀ Q : MvPolynomial (Vertex 4) K, IsQuadric Q →
      eval₂ f (update (update X₀ u (X₀ u + t)) v (X₀ v + z)) Q =
        eval₂ f X₀ Q + eval₂ f X₀ (pderiv u Q) * t + eval₂ f X₀ (pderiv v Q) * z +
          f (quadCoeff Q u v) * t * z := by
    intro Q hQ
    refine quadric_linear_ind hQ
      (fun R ↦ eval₂ f (update (update X₀ u (X₀ u + t)) v (X₀ v + z)) R =
        eval₂ f X₀ R + eval₂ f X₀ (pderiv u R) * t + eval₂ f X₀ (pderiv v R) * z +
          f (quadCoeff R u v) * t * z) ?_ ?_ ?_ ?_ ?_ ?_
    · simp [quadCoeff]
    · intro p q hp hq
      have hqc : quadCoeff (p + q) u v = quadCoeff p u v + quadCoeff q u v := by
        simp [quadCoeff, huv]
      simp only [eval₂_add, map_add, hqc] at hp hq ⊢
      rw [hp, hq]; ring
    · intro c p hp
      have hqc : quadCoeff (C c * p) u v = c * quadCoeff p u v := by
        simp [quadCoeff, huv]
      simp only [eval₂_mul, eval₂_C, pderiv_C_mul, hqc, map_mul] at hp ⊢
      rw [hp]; ring
    · have h0 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single u 1 + Finsupp.single v 1 := by
        intro hEq; have := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g u) hEq; simp [huv] at this
      simp [quadCoeff, huv, coeff_one, h0]
    · intro w
      have hneq : Finsupp.single w 1 ≠ Finsupp.single u 1 + Finsupp.single v 1 := by
        intro hEq
        have hsum := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g.sum fun _ e ↦ e) hEq
        rw [Finsupp.sum_single_index rfl,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
        omega
      simp only [eval₂_X, pderiv_X, quadCoeff, huv, ite_false, coeff_X, hneq, map_zero,
        zero_mul, add_zero]
      by_cases hwv : w = v
      · subst hwv
        simp [Pi.single_eq_of_ne (Ne.symm huv), Pi.single_eq_same]
      · by_cases hwu : w = u
        · subst hwu
          simp [hwv, Pi.single_eq_same]
        · simp [hwv, hwu]
    · intro a b hab
      have hmon : (X a * X b : MvPolynomial (Vertex 4) K) =
          monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
        rw [X, X, monomial_mul_monomial, mul_one]
      have hqab : quadCoeff (X a * X b : MvPolynomial (Vertex 4) K) u v =
          if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0 := by
        simp only [quadCoeff, huv, ite_false, hmon, coeff_monomial]
        congr 1
        apply propext
        constructor
        · intro heq
          have hu := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g u) heq
          have hv := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g v) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, huv, Ne.symm huv,
            ite_false, add_zero, zero_add] at hu hv
          by_cases hau : a = u
          · subst hau
            have hbv : b = v := by by_contra h; simp [huv, h] at hv
            exact Or.inl ⟨rfl, hbv⟩
          · have hbu : b = u := by by_contra h; simp [hau, h] at hu
            subst hbu
            have hav : a = v := by by_contra h; simp [h] at hv; exact huv hv
            exact Or.inr ⟨hav, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact add_comm _ _
      simp only [eval₂_mul, eval₂_X, Derivation.leibniz, pderiv_X, smul_eq_mul, eval₂_add, hqab]
      by_cases hau : a = u <;> by_cases hav : a = v <;>
        by_cases hbu : b = u <;> by_cases hbv : b = v
      all_goals
        first
        | exact absurd (hau.symm.trans hav) huv
        | exact absurd (hbu.symm.trans hbv) huv
        | exact absurd (hau.trans hbu.symm) hab
        | exact absurd (hav.trans hbv.symm) hab
        | simp [hau, hav, hbu, hbv, huv, Ne.symm huv]
      all_goals ring
  exact h1 P h

private theorem fin6_lower_eq {α : Type*} (x : Fin 6 → α) (k : Fin 5) :
    x ⟨k.val, Nat.lt_trans k.isLt (by omega)⟩ = ![x 0, x 1, x 2, x 3, x 4] k := by
  fin_cases k <;> rfl

private theorem fin6_upper_eq {α : Type*} (x : Fin 6 → α) (k : Fin 5) :
    x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = ![x 1, x 2, x 3, x 4, x 5] k := by
  fin_cases k <;> rfl

/-- Criterion for `HasRegularPropGradPair P` stated purely in terms of `layerPoly` and `layerGrad`. -/
theorem hasRegularPropGradPair_of_layer {P : MvPolynomial (Vertex 4) K} (x : Fin 6 → K)
    (hF0 : eval ![x 0, x 1, x 2, x 3, x 4] (layerPoly P) = 0)
    (hF1 : eval ![x 1, x 2, x 3, x 4, x 5] (layerPoly P) = 0)
    (hA0 : eval ![x 0, x 1, x 2, x 3, x 4] (layerGrad P top4V) ≠ 0)
    (hA1 : eval ![x 1, x 2, x 3, x 4, x 5] (layerGrad P top4V) ≠ 0)
    (hprop : ∃ ω : K, ∀ v : Vertex 4,
      eval ![x 1, x 2, x 3, x 4, x 5] (layerGrad P v) =
        ω * eval ![x 0, x 1, x 2, x 3, x 4] (layerGrad P v)) :
    HasRegularPropGradPair P := by
  have hlow : layerProfileLower x = fun v ↦ ![x 0, x 1, x 2, x 3, x 4] (weightFin5 v) :=
    funext fun v ↦ fin6_lower_eq x (weightFin5 v)
  have hup : layerProfileUpper x = fun v ↦ ![x 1, x 2, x 3, x 4, x 5] (weightFin5 v) :=
    funext fun v ↦ fin6_upper_eq x (weightFin5 v)
  obtain ⟨ω, hω⟩ := hprop
  refine ⟨x, ?_, ?_, ?_, ?_, fun v ↦ ?_⟩
  · rw [hlow, ← eval_layerPoly]; exact hF0
  · rw [hup, ← eval_layerPoly]; exact hF1
  · rw [hlow, ← eval_layerGrad]; exact hA0
  · rw [hup, ← eval_layerGrad]; exact hA1
  · rw [hlow, hup, ← eval_layerGrad, ← eval_layerGrad, ← eval_layerGrad, ← eval_layerGrad,
      hω top4V, hω v]
    ring

end LayerGradients

/-! ## 3. The centre chart `R4 K`, fraction field `FF4 K`, birational shift, and numerators -/

section CentreChart

variable {K : Type*} [Field K]

/-- Polynomial ring `K[x₁, x₂, x₃, x₄]` on the four centre variables. -/
abbrev R4 (K : Type*) [Field K] := MvPolynomial (Fin 4) K

/-- Function field `K(x₁, x₂, x₃, x₄)` on the four centre variables. -/
abbrev FF4 (K : Type*) [Field K] := FractionRing (R4 K)

/-- Canonical inclusion `R4 K →+* FF4 K`. -/
def toFF4 : R4 K →+* FF4 K := algebraMap (R4 K) (FF4 K)

/-- Canonical scalar inclusion `K →+* FF4 K`. -/
def constFF4 : K →+* FF4 K := (toFF4 (K := K)).comp C

theorem toFF4_injective : Injective (toFF4 (K := K)) :=
  IsFractionRing.injective (R4 K) (FF4 K)

theorem toFF4_eq_zero_iff (p : R4 K) : toFF4 p = 0 ↔ p = 0 :=
  ⟨fun h ↦ toFF4_injective (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

theorem toFF4_ne_zero_iff (p : R4 K) : toFF4 p ≠ 0 ↔ p ≠ 0 :=
  not_congr (toFF4_eq_zero_iff p)

private theorem vec5_val0 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 0 = a := rfl
private theorem vec5_val4 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl
private theorem vec4_val0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private theorem vec4_val3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- Lower backward solving slope `D = α x₄ + β(x₁, x₂, x₃)` in `R4 K`. -/
def centreD (P : MvPolynomial (Vertex 4) K) : R4 K :=
  C (layerAlpha P) * X 3 + rename Fin.castSucc (layerBeta P)

/-- Upper forward solving slope `E = α x₁ + γ(x₂, x₃, x₄)` in `R4 K`. -/
def centreE (P : MvPolynomial (Vertex 4) K) : R4 K :=
  C (layerAlpha P) * X 0 + rename Fin.succ (layerGamma P)

/-- Unshifted discriminant `Δ(x₁, x₂, x₃)` in `R4 K`. -/
def centreDelta0 (P : MvPolynomial (Vertex 4) K) : R4 K :=
  rename Fin.castSucc (layerDisc P)

/-- Shifted discriminant `Δ(x₂, x₃, x₄)` in `R4 K`. -/
def centreDelta1 (P : MvPolynomial (Vertex 4) K) : R4 K :=
  rename Fin.succ (layerDisc P)

/-- Numerator of the backward solve `-(γ(x₁, x₂, x₃) x₄ + δ(x₁, x₂, x₃))` in `R4 K`. -/
def centrePsiNum (P : MvPolynomial (Vertex 4) K) : R4 K :=
  -(rename Fin.castSucc (layerGamma P) * X 3 + rename Fin.castSucc (layerDelta P))

/-- Numerator of the forward solve `-(β(x₂, x₃, x₄) x₁ + δ(x₂, x₃, x₄))` in `R4 K`. -/
def centrePhiNum (P : MvPolynomial (Vertex 4) K) : R4 K :=
  -(rename Fin.succ (layerBeta P) * X 0 + rename Fin.succ (layerDelta P))

/-- Backward solve `x₀ = ψ(y)` in `FF4 K`. -/
def centrePsi (P : MvPolynomial (Vertex 4) K) : FF4 K :=
  toFF4 (centrePsiNum P) / toFF4 (centreD P)

/-- Forward solve `x₅ = φ(y)` in `FF4 K`. -/
def centrePhi (P : MvPolynomial (Vertex 4) K) : FF4 K :=
  toFF4 (centrePhiNum P) / toFF4 (centreE P)

/-- Generic lower five-tuple `X = (ψ(y), x₁, x₂, x₃, x₄)` in `FF4 K`. -/
def lowerTuple (P : MvPolynomial (Vertex 4) K) : Fin 5 → FF4 K :=
  ![centrePsi P, toFF4 (X 0), toFF4 (X 1), toFF4 (X 2), toFF4 (X 3)]

/-- Generic upper five-tuple `Y = (x₁, x₂, x₃, x₄, φ(y))` in `FF4 K`. -/
def upperTuple (P : MvPolynomial (Vertex 4) K) : Fin 5 → FF4 K :=
  ![toFF4 (X 0), toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), centrePhi P]

/-- Polynomial numerator `N[G] = D · G(ψ(y), y)` in `R4 K` for affine `G ∈ K[x₀,…,x₄]`. -/
def numN (P : MvPolynomial (Vertex 4) K) (G : MvPolynomial (Fin 5) K) : R4 K :=
  centreD P * eval₂ C ![0, X 0, X 1, X 2, X 3] G +
    C (G.coeff (Finsupp.single 0 1)) * centrePsiNum P

/-- Polynomial numerator `N'[G] = E · G(y, φ(y))` in `R4 K` for affine `G ∈ K[x₀,…,x₄]`. -/
def numN' (P : MvPolynomial (Vertex 4) K) (G : MvPolynomial (Fin 5) K) : R4 K :=
  centreE P * eval₂ C ![X 0, X 1, X 2, X 3, 0] G +
    C (G.coeff (Finsupp.single 4 1)) * centrePhiNum P

theorem centreDelta0_ne_zero {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    centreDelta0 P ≠ 0 := by
  intro h
  exact hΔ ((rename_eq_zero_iff_of_injective (layerDisc P) (Fin.castSucc_injective 3)).mp h)

theorem centreDelta1_ne_zero {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    centreDelta1 P ≠ 0 := by
  intro h
  exact hΔ ((rename_eq_zero_iff_of_injective (layerDisc P) (Fin.succ_injective 3)).mp h)

theorem centreD_ne_zero {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    centreD P ≠ 0 := by
  intro h
  have hα : layerAlpha P = 0 := by
    have hc := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 3 1)) h
    rw [centreD, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
      coeff_rename_single_of_notMem_range Fin.castSucc (layerBeta P)
        (fun i ↦ Fin.ne_of_lt i.is_lt),
      AddMonoidAlgebra.coeff_zero] at hc
    simpa using hc
  have hβ : layerBeta P = 0 := by
    rw [centreD, hα, map_zero, zero_mul, zero_add] at h
    exact (rename_eq_zero_iff_of_injective (layerBeta P) (Fin.castSucc_injective 3)).mp h
  apply hΔ
  simp [layerDisc, hα, hβ]

theorem centreE_ne_zero {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    centreE P ≠ 0 := by
  intro h
  have hα : layerAlpha P = 0 := by
    have hc := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) h
    rw [centreE, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
      coeff_rename_single_of_notMem_range Fin.succ (layerGamma P)
        (fun i ↦ Fin.succ_ne_zero i),
      AddMonoidAlgebra.coeff_zero] at hc
    simpa using hc
  have hγ : layerGamma P = 0 := by
    rw [centreE, hα, map_zero, zero_mul, zero_add] at h
    exact (rename_eq_zero_iff_of_injective (layerGamma P) (Fin.succ_injective 3)).mp h
  apply hΔ
  simp [layerDisc, hα, hγ]

theorem totalDegree_centreD_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (centreD P).totalDegree ≤ 1 := by
  rw [centreD]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_C_mul_le _ _).trans (by simp)
  · exact (totalDegree_rename_le _ _).trans (totalDegree_layerBeta_le h)

theorem totalDegree_centreE_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (centreE P).totalDegree ≤ 1 := by
  rw [centreE]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_C_mul_le _ _).trans (by simp)
  · exact (totalDegree_rename_le _ _).trans (totalDegree_layerGamma_le h)

theorem totalDegree_centrePsiNum_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (centrePsiNum P).totalDegree ≤ 2 := by
  rw [centrePsiNum, totalDegree_neg]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le Fin.castSucc (layerGamma P)).trans (totalDegree_layerGamma_le h)
    have h2 : (X 3 : R4 K).totalDegree ≤ 1 := by simp
    omega
  · exact (totalDegree_rename_le _ _).trans (totalDegree_layerDelta_le h)

theorem totalDegree_centrePhiNum_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    (centrePhiNum P).totalDegree ≤ 2 := by
  rw [centrePhiNum, totalDegree_neg]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le Fin.succ (layerBeta P)).trans (totalDegree_layerBeta_le h)
    have h2 : (X 0 : R4 K).totalDegree ≤ 1 := by simp
    omega
  · exact (totalDegree_rename_le _ _).trans (totalDegree_layerDelta_le h)

theorem numN_add (P : MvPolynomial (Vertex 4) K) (G₁ G₂ : MvPolynomial (Fin 5) K) :
    numN P (G₁ + G₂) = numN P G₁ + numN P G₂ := by
  simp only [numN, eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  ring

theorem numN_C_mul_arg (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN P (C c * G) = C c * numN P G := by
  simp only [numN, eval₂_mul, eval₂_C, coeff_C_mul, map_mul]
  ring

theorem numN_sub (P : MvPolynomial (Vertex 4) K) (G₁ G₂ : MvPolynomial (Fin 5) K) :
    numN P (G₁ - G₂) = numN P G₁ - numN P G₂ := by
  rw [sub_eq_add_neg, numN_add, show -G₂ = C (-1 : K) * G₂ by simp, numN_C_mul_arg]
  simp [sub_eq_add_neg]

theorem numN'_add (P : MvPolynomial (Vertex 4) K) (G₁ G₂ : MvPolynomial (Fin 5) K) :
    numN' P (G₁ + G₂) = numN' P G₁ + numN' P G₂ := by
  simp only [numN', eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  ring

theorem numN'_C_mul_arg (P : MvPolynomial (Vertex 4) K) (c : K) (G : MvPolynomial (Fin 5) K) :
    numN' P (C c * G) = C c * numN' P G := by
  simp only [numN', eval₂_mul, eval₂_C, coeff_C_mul, map_mul]
  ring

theorem numN'_sub (P : MvPolynomial (Vertex 4) K) (G₁ G₂ : MvPolynomial (Fin 5) K) :
    numN' P (G₁ - G₂) = numN' P G₁ - numN' P G₂ := by
  rw [sub_eq_add_neg, numN'_add, show -G₂ = C (-1 : K) * G₂ by simp, numN'_C_mul_arg]
  simp [sub_eq_add_neg]

theorem totalDegree_numN_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    (numN P G).totalDegree ≤ 2 := by
  rw [numN]
  have hev : (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G).totalDegree ≤ 1 := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one hG]
    rw [eval₂_add, eval₂_C, eval₂_sum]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    rw [eval₂_mul, eval₂_C, eval₂_X]
    refine (totalDegree_C_mul_le _ _).trans ?_
    fin_cases i <;> simp
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_centreD_le h) hev)
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_centrePsiNum_le h)

theorem totalDegree_numN'_le {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    (numN' P G).totalDegree ≤ 2 := by
  rw [numN']
  have hev : (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G).totalDegree ≤ 1 := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one hG]
    rw [eval₂_add, eval₂_C, eval₂_sum]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    rw [eval₂_mul, eval₂_C, eval₂_X]
    refine (totalDegree_C_mul_le _ _).trans ?_
    fin_cases i <;> simp
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_centreE_le h) hev)
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_centrePhiNum_le h)

private theorem eval₂_constFF4_rename_midToFin5_lower (P : MvPolynomial (Vertex 4) K)
    (q : MvPolynomial (Fin 3) K) :
    eval₂ constFF4 (lowerTuple P) (rename midToFin5 q) = toFF4 (rename Fin.castSucc q) := by
  rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem eval₂_constFF4_rename_midToFin5_upper (P : MvPolynomial (Vertex 4) K)
    (q : MvPolynomial (Fin 3) K) :
    eval₂ constFF4 (upperTuple P) (rename midToFin5 q) = toFF4 (rename Fin.succ q) := by
  rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem eval_lowerTuple_eq_numN_div {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    eval₂ constFF4 (lowerTuple P) G = toFF4 (numN P G) / toFF4 (centreD P) := by
  have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hsplit := totalDegree_le_one_eq_add_C_mul_X hG
  have htail :
      eval₂ constFF4 (lowerTuple P) (rename Fin.succ (eval₂ C (Fin.cons 0 X) G)) =
        toFF4 (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) := by
    rw [eval₂_rename]
    have hL : eval₂ constFF4 (lowerTuple P ∘ Fin.succ) (eval₂ C (Fin.cons 0 X) G) =
        eval₂ ((eval₂Hom constFF4 (lowerTuple P ∘ Fin.succ)).comp C)
          (eval₂Hom constFF4 (lowerTuple P ∘ Fin.succ) ∘ Fin.cons 0 X) G :=
      hom_eval₂ G C (eval₂Hom constFF4 (lowerTuple P ∘ Fin.succ)) (Fin.cons 0 X)
    have hR : toFF4 (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) =
        eval₂ constFF4 (toFF4 ∘ (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K)) G :=
      hom_eval₂ G C toFF4 _
    rw [hL, hR]
    congr 1
    · ext c; simp
    · funext i
      fin_cases i
      · change eval₂ constFF4 (lowerTuple P ∘ Fin.succ) 0 = toFF4 0; simp
      · change eval₂ constFF4 (lowerTuple P ∘ Fin.succ) (X 0) = toFF4 (X 0); simp [lowerTuple]
      · change eval₂ constFF4 (lowerTuple P ∘ Fin.succ) (X 1) = toFF4 (X 1); simp [lowerTuple]
      · change eval₂ constFF4 (lowerTuple P ∘ Fin.succ) (X 2) = toFF4 (X 2); simp [lowerTuple]
      · change eval₂ constFF4 (lowerTuple P ∘ Fin.succ) (X 3) = toFF4 (X 3); simp [lowerTuple]
  conv_lhs => rw [hsplit]
  rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, htail]
  simp only [lowerTuple, vec5_val0, centrePsi, numN, map_add, map_mul, constFF4,
    RingHom.comp_apply]
  field_simp [hD]

theorem eval_upperTuple_eq_numN'_div {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    eval₂ constFF4 (upperTuple P) G = toFF4 (numN' P G) / toFF4 (centreE P) := by
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hsplit := totalDegree_le_one_eq_add_C_mul_X_last hG
  have htail :
      eval₂ constFF4 (upperTuple P) (rename Fin.castSucc (eval₂ C (Fin.snoc X 0) G)) =
        toFF4 (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) := by
    rw [eval₂_rename]
    have hL : eval₂ constFF4 (upperTuple P ∘ Fin.castSucc) (eval₂ C (Fin.snoc X 0) G) =
        eval₂ ((eval₂Hom constFF4 (upperTuple P ∘ Fin.castSucc)).comp C)
          (eval₂Hom constFF4 (upperTuple P ∘ Fin.castSucc) ∘ Fin.snoc X 0) G :=
      hom_eval₂ G C (eval₂Hom constFF4 (upperTuple P ∘ Fin.castSucc)) (Fin.snoc X 0)
    have hR : toFF4 (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) =
        eval₂ constFF4 (toFF4 ∘ (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K)) G :=
      hom_eval₂ G C toFF4 _
    rw [hL, hR]
    congr 1
    · ext c; simp
    · funext i
      fin_cases i
      · change eval₂ constFF4 (upperTuple P ∘ Fin.castSucc) (X 0) = toFF4 (X 0); simp [upperTuple]
      · change eval₂ constFF4 (upperTuple P ∘ Fin.castSucc) (X 1) = toFF4 (X 1); simp [upperTuple]
      · change eval₂ constFF4 (upperTuple P ∘ Fin.castSucc) (X 2) = toFF4 (X 2); simp [upperTuple]
      · change eval₂ constFF4 (upperTuple P ∘ Fin.castSucc) (X 3) = toFF4 (X 3); simp [upperTuple]
      · change eval₂ constFF4 (upperTuple P ∘ Fin.castSucc) 0 = toFF4 0; simp
  conv_lhs => rw [hsplit]
  rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, htail]
  have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
  rw [hlast]
  simp only [upperTuple, vec5_val4, centrePhi, numN', map_add, map_mul, constFF4,
    RingHom.comp_apply]
  field_simp [hE]

theorem numN_bot4V {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    numN P (layerGrad P bot4V) = centreD P ^ 2 := by
  rw [layerGrad_bot4V h, numN]
  have h0m : (rename midToFin5 (layerBeta P)).coeff (Finsupp.single 0 1) = 0 :=
    coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
  have h0x : (C (layerAlpha P) * X 4 : MvPolynomial (Fin 5) K).coeff (Finsupp.single 0 1) = 0 := by
    rw [coeff_C_mul, coeff_X]
    have h40 : (Finsupp.single (4 : Fin 5) (1 : ℕ)) ≠ Finsupp.single 0 1 := by
      intro heq; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) heq; simp at this
    simp [h40]
  have hevm : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 (layerBeta P)) =
      rename Fin.castSucc (layerBeta P) := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, h0x, h0m, add_zero, map_zero, zero_mul, hevm, vec5_val4, centreD]
  ring

theorem numN_top4V {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    numN P (layerGrad P top4V) = - centreDelta0 P := by
  rw [layerGrad_top4V h, numN]
  have h0m : (rename midToFin5 (layerGamma P)).coeff (Finsupp.single 0 1) = 0 :=
    coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
  have h0x : (C (layerAlpha P) * X 0 : MvPolynomial (Fin 5) K).coeff (Finsupp.single 0 1) =
      layerAlpha P := by
    rw [coeff_C_mul, coeff_X]; simp
  have hevm : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 (layerGamma P)) =
      rename Fin.castSucc (layerGamma P) := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, h0x, h0m, add_zero, hevm, vec5_val0, mul_zero, zero_add]
  simp only [centreD, centrePsiNum, centreDelta0, layerDisc, map_sub, map_mul, rename_C]
  ring

theorem numN'_bot4V {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    numN' P (layerGrad P bot4V) = - centreDelta1 P := by
  rw [layerGrad_bot4V h, numN']
  have h4m : (rename midToFin5 (layerBeta P)).coeff (Finsupp.single 4 1) = 0 :=
    coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
  have h4x : (C (layerAlpha P) * X 4 : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) =
      layerAlpha P := by
    rw [coeff_C_mul, coeff_X]; simp
  have hevm : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 (layerBeta P)) =
      rename Fin.succ (layerBeta P) := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, h4x, h4m, add_zero, hevm, vec5_val4, mul_zero, zero_add]
  simp only [centreE, centrePhiNum, centreDelta1, layerDisc, map_sub, map_mul, rename_C]
  ring

theorem numN'_top4V {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P) :
    numN' P (layerGrad P top4V) = centreE P ^ 2 := by
  rw [layerGrad_top4V h, numN']
  have h4m : (rename midToFin5 (layerGamma P)).coeff (Finsupp.single 4 1) = 0 :=
    coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)
  have h4x : (C (layerAlpha P) * X 0 : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) = 0 := by
    rw [coeff_C_mul, coeff_X]
    have h04 : (Finsupp.single (0 : Fin 5) (1 : ℕ)) ≠ Finsupp.single 4 1 := by
      intro heq; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) heq; simp at this
    simp [h04]
  have hevm : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 (layerGamma P)) =
      rename Fin.succ (layerGamma P) := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, h4x, h4m, add_zero, map_zero, zero_mul, hevm, vec5_val0, centreE]
  ring

theorem eval_layerPoly_lowerTuple {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) :
    eval₂ constFF4 (lowerTuple P) (layerPoly P) = 0 := by
  have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  rw [layerPoly_eq_decomp h]
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_constFF4_rename_midToFin5_lower]
  simp only [lowerTuple, vec5_val0, vec5_val4, centrePsi, centrePsiNum,
    map_neg, map_add, map_mul, constFF4, RingHom.comp_apply]
  field_simp [hD]
  simp only [centreD, map_add, map_mul]
  ring

theorem eval_layerPoly_upperTuple {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (hΔ : layerDisc P ≠ 0) :
    eval₂ constFF4 (upperTuple P) (layerPoly P) = 0 := by
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  rw [layerPoly_eq_decomp h]
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_constFF4_rename_midToFin5_upper]
  simp only [upperTuple, vec5_val0, vec5_val4, centrePhi, centrePhiNum,
    map_neg, map_add, map_mul, constFF4, RingHom.comp_apply]
  field_simp [hE]
  simp only [centreE, map_add, map_mul]
  ring

/-! ### Complement symmetry of centre-chart objects -/

private theorem fin_rev_comp_succ :
    (Fin.rev : Fin 4 → Fin 4) ∘ (Fin.succ : Fin 3 → Fin 4) =
      (Fin.castSucc : Fin 3 → Fin 4) ∘ (Fin.rev : Fin 3 → Fin 3) := by
  funext i; fin_cases i <;> rfl

private theorem fin_rev_comp_castSucc :
    (Fin.rev : Fin 4 → Fin 4) ∘ (Fin.castSucc : Fin 3 → Fin 4) =
      (Fin.succ : Fin 3 → Fin 4) ∘ (Fin.rev : Fin 3 → Fin 3) := by
  funext i; fin_cases i <;> rfl

theorem centreD_complementPoly (P : MvPolynomial (Vertex 4) K) :
    centreD (complementPoly P) = rename Fin.rev (centreE P) := by
  simp only [centreD, centreE, layerAlpha_complementPoly, layerBeta_complementPoly,
    map_add, map_mul, rename_C, rename_X, rename_rename, fin_rev_comp_succ]
  rfl

theorem centreE_complementPoly (P : MvPolynomial (Vertex 4) K) :
    centreE (complementPoly P) = rename Fin.rev (centreD P) := by
  simp only [centreD, centreE, layerAlpha_complementPoly, layerGamma_complementPoly,
    map_add, map_mul, rename_C, rename_X, rename_rename, fin_rev_comp_castSucc]
  rfl

theorem centrePsiNum_complementPoly (P : MvPolynomial (Vertex 4) K) :
    centrePsiNum (complementPoly P) = rename Fin.rev (centrePhiNum P) := by
  simp only [centrePsiNum, centrePhiNum, layerGamma_complementPoly, layerDelta_complementPoly,
    map_neg, map_add, map_mul, rename_X, rename_rename, fin_rev_comp_succ]
  rfl

theorem numN_complementPoly (P : MvPolynomial (Vertex 4) K) (G : MvPolynomial (Fin 5) K) :
    numN (complementPoly P) (rename Fin.rev G) = rename Fin.rev (numN' P G) := by
  simp only [numN, numN', centreD_complementPoly, centrePsiNum_complementPoly, map_add, map_mul,
    rename_C]
  congr 1
  · congr 1
    rw [eval₂_rename]
    have hR : rename (Fin.rev : Fin 4 → Fin 4) (eval₂ C ![X 0, X 1, X 2, X 3, 0] G) =
        eval₂ ((rename (Fin.rev : Fin 4 → Fin 4) (R := K)).toRingHom.comp C)
          (rename (Fin.rev : Fin 4 → Fin 4) ∘ ![X 0, X 1, X 2, X 3, 0]) G :=
      hom_eval₂ G C (rename (Fin.rev : Fin 4 → Fin 4) (R := K)).toRingHom _
    rw [hR]
    have hc : (rename (Fin.rev : Fin 4 → Fin 4) (R := K)).toRingHom.comp C = C := by
      ext c; simp
    rw [hc]
    congr 1
    funext i
    fin_cases i <;> simp [Fin.rev]
  · congr 2
    have hrev : (0 : Fin 5) = Fin.rev (4 : Fin 5) := rfl
    rw [hrev, coeff_rename_single_of_injective Fin.rev_injective]

/-! ### Birational shift automorphism `layerShift : FF4 K ≃+* FF4 K` -/

/-- Forward shift on `R4 K`, landing in `FF4 K`. -/
def shiftPolyHom (P : MvPolynomial (Vertex 4) K) : R4 K →+* FF4 K :=
  eval₂Hom constFF4 ![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), centrePhi P]

/-- Backward shift on `R4 K`, landing in `FF4 K`. -/
def backPolyHom (P : MvPolynomial (Vertex 4) K) : R4 K →+* FF4 K :=
  eval₂Hom constFF4 ![centrePsi P, toFF4 (X 0), toFF4 (X 1), toFF4 (X 2)]

private theorem backPolyHom_rename_succ (P : MvPolynomial (Vertex 4) K)
    (q : MvPolynomial (Fin 3) K) :
    backPolyHom P (rename Fin.succ q) = toFF4 (rename Fin.castSucc q) := by
  rw [backPolyHom, coe_eval₂Hom, eval₂_rename, rename_eq_eval₂, hom_eval₂]
  congr 1; funext i; fin_cases i <;> rfl

private theorem shiftPolyHom_rename_castSucc (P : MvPolynomial (Vertex 4) K)
    (q : MvPolynomial (Fin 3) K) :
    shiftPolyHom P (rename Fin.castSucc q) = toFF4 (rename Fin.succ q) := by
  rw [shiftPolyHom, coe_eval₂Hom, eval₂_rename, rename_eq_eval₂, hom_eval₂]
  congr 1; funext i; fin_cases i <;> rfl

theorem backPolyHom_centreE {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    backPolyHom P (centreE P) = - toFF4 (centreDelta0 P) / toFF4 (centreD P) := by
  have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  rw [centreE, map_add, map_mul, backPolyHom_rename_succ]
  simp only [backPolyHom, coe_eval₂Hom, eval₂_C, eval₂_X, vec4_val0, centrePsi,
    centrePsiNum, centreDelta0, layerDisc, map_sub, map_neg, map_add, map_mul,
    rename_C, constFF4, RingHom.comp_apply]
  field_simp [hD]
  simp only [centreD, map_add, map_mul]
  ring

theorem shiftPolyHom_centreD {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    shiftPolyHom P (centreD P) = - toFF4 (centreDelta1 P) / toFF4 (centreE P) := by
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  rw [centreD, map_add, map_mul, shiftPolyHom_rename_castSucc]
  simp only [shiftPolyHom, coe_eval₂Hom, eval₂_C, eval₂_X, vec4_val3, centrePhi,
    centrePhiNum, centreDelta1, layerDisc, map_sub, map_neg, map_add, map_mul,
    rename_C, constFF4, RingHom.comp_apply]
  field_simp [hE]
  simp only [centreE, map_add, map_mul]
  ring

theorem shiftPolyHom_injective {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    Injective (shiftPolyHom P) := by
  let L := Localization.Away (centreE P)
  have hE0 : centreE P ≠ 0 := centreE_ne_zero hΔ
  have hD0 : centreD P ≠ 0 := centreD_ne_zero hΔ
  have hΔ0 : centreDelta0 P ≠ 0 := centreDelta0_ne_zero hΔ
  have htE_ne : backPolyHom P (centreE P) ≠ 0 := by
    rw [backPolyHom_centreE hΔ]
    exact div_ne_zero (neg_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr hΔ0))
      ((toFF4_ne_zero_iff _).mpr hD0)
  let tLift : L →+* FF4 K :=
    IsLocalization.Away.lift (centreE P) (isUnit_iff_ne_zero.mpr htE_ne)
  let inc : L →+* FF4 K :=
    IsLocalization.Away.lift (centreE P) (isUnit_iff_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr hE0))
  have hinc_alg (r : R4 K) : inc (algebraMap (R4 K) L r) = toFF4 r :=
    IsLocalization.Away.lift_eq _ _ r
  have htLift_alg (r : R4 K) : tLift (algebraMap (R4 K) L r) = backPolyHom P r :=
    IsLocalization.Away.lift_eq _ _ r
  have hinc_inj : Injective inc := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (centreE P)) x
    have hmul : toFF4 s * inc (IsLocalization.mk' L r ⟨s, hs⟩) = toFF4 r := by
      rw [← hinc_alg s, ← map_mul, IsLocalization.mk'_spec' L r ⟨s, hs⟩, hinc_alg r]
    rw [hx, mul_zero] at hmul
    have hr0 : r = 0 := (toFF4_eq_zero_iff r).mp hmul.symm
    rw [hr0, IsLocalization.mk'_zero]
  let phiL : L := IsLocalization.mk' L (centrePhiNum P) ⟨centreE P, Submonoid.mem_powers _⟩
  let sLoc : R4 K →+* L :=
    eval₂Hom ((algebraMap (R4 K) L).comp C)
      ![algebraMap (R4 K) L (X 1), algebraMap (R4 K) L (X 2), algebraMap (R4 K) L (X 3), phiL]
  have hcomp_inc : inc.comp sLoc = shiftPolyHom P := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [sLoc, shiftPolyHom, hinc_alg, constFF4]
    · intro i
      fin_cases i
      · simp [sLoc, shiftPolyHom, hinc_alg]
      · simp [sLoc, shiftPolyHom, hinc_alg]
      · simp [sLoc, shiftPolyHom, hinc_alg]
      · simp only [RingHom.comp_apply, sLoc, shiftPolyHom, coe_eval₂Hom, eval₂_X]
        change inc phiL = centrePhi P
        have hEne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr hE0
        rw [centrePhi, eq_div_iff hEne, mul_comm, ← hinc_alg (centreE P), ← map_mul]
        change inc (algebraMap (R4 K) L (centreE P) *
          IsLocalization.mk' L (centrePhiNum P) ⟨centreE P, _⟩) = _
        rw [IsLocalization.mk'_spec' L (centrePhiNum P) ⟨centreE P, Submonoid.mem_powers _⟩,
          hinc_alg]
  have hcomp_t : tLift.comp sLoc = toFF4 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [sLoc, htLift_alg, backPolyHom, constFF4]
    · intro i
      fin_cases i
      · simp [sLoc, htLift_alg, backPolyHom]
      · simp [sLoc, htLift_alg, backPolyHom]
      · simp [sLoc, htLift_alg, backPolyHom]
      · simp only [RingHom.comp_apply, sLoc, coe_eval₂Hom, eval₂_X]
        change tLift phiL = toFF4 (X 3)
        have hmul : backPolyHom P (centreE P) * tLift phiL = backPolyHom P (centrePhiNum P) := by
          rw [← htLift_alg (centreE P), ← map_mul]
          change tLift (algebraMap (R4 K) L (centreE P) *
            IsLocalization.mk' L (centrePhiNum P) ⟨centreE P, _⟩) = _
          rw [IsLocalization.mk'_spec' L (centrePhiNum P) ⟨centreE P, Submonoid.mem_powers _⟩,
            htLift_alg]
        have hnum : backPolyHom P (centrePhiNum P) =
            backPolyHom P (centreE P) * toFF4 (X 3) := by
          rw [centrePhiNum, map_neg, map_add, map_mul, backPolyHom_rename_succ,
            backPolyHom_rename_succ, backPolyHom_centreE hΔ]
          have hDne : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr hD0
          simp only [backPolyHom, coe_eval₂Hom, eval₂_X, vec4_val0, centrePsi,
            centrePsiNum, centreDelta0, layerDisc, map_sub, map_neg, map_add, map_mul, rename_C]
          field_simp [hDne]
          simp only [centreD, map_add, map_mul]
          ring
        exact mul_left_cancel₀ htE_ne (hmul.trans hnum)
  intro p q hpq
  have h1 : inc (sLoc p) = inc (sLoc q) := by
    simpa [← RingHom.comp_apply, hcomp_inc] using hpq
  have h2 : sLoc p = sLoc q := hinc_inj h1
  have h3 : toFF4 p = toFF4 q := by
    simpa [← RingHom.comp_apply, hcomp_t] using congrArg tLift h2
  exact toFF4_injective h3

theorem backPolyHom_injective {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) :
    Injective (backPolyHom P) := by
  let L := Localization.Away (centreD P)
  have hD0 : centreD P ≠ 0 := centreD_ne_zero hΔ
  have hE0 : centreE P ≠ 0 := centreE_ne_zero hΔ
  have hΔ1 : centreDelta1 P ≠ 0 := centreDelta1_ne_zero hΔ
  have hsD_ne : shiftPolyHom P (centreD P) ≠ 0 := by
    rw [shiftPolyHom_centreD hΔ]
    exact div_ne_zero (neg_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr hΔ1))
      ((toFF4_ne_zero_iff _).mpr hE0)
  let sLift : L →+* FF4 K :=
    IsLocalization.Away.lift (centreD P) (isUnit_iff_ne_zero.mpr hsD_ne)
  let inc : L →+* FF4 K :=
    IsLocalization.Away.lift (centreD P) (isUnit_iff_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr hD0))
  have hinc_alg (r : R4 K) : inc (algebraMap (R4 K) L r) = toFF4 r :=
    IsLocalization.Away.lift_eq _ _ r
  have hsLift_alg (r : R4 K) : sLift (algebraMap (R4 K) L r) = shiftPolyHom P r :=
    IsLocalization.Away.lift_eq _ _ r
  have hinc_inj : Injective inc := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (centreD P)) x
    have hmul : toFF4 s * inc (IsLocalization.mk' L r ⟨s, hs⟩) = toFF4 r := by
      rw [← hinc_alg s, ← map_mul, IsLocalization.mk'_spec' L r ⟨s, hs⟩, hinc_alg r]
    rw [hx, mul_zero] at hmul
    have hr0 : r = 0 := (toFF4_eq_zero_iff r).mp hmul.symm
    rw [hr0, IsLocalization.mk'_zero]
  let psiL : L := IsLocalization.mk' L (centrePsiNum P) ⟨centreD P, Submonoid.mem_powers _⟩
  let tLoc : R4 K →+* L :=
    eval₂Hom ((algebraMap (R4 K) L).comp C)
      ![psiL, algebraMap (R4 K) L (X 0), algebraMap (R4 K) L (X 1), algebraMap (R4 K) L (X 2)]
  have hcomp_inc : inc.comp tLoc = backPolyHom P := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [tLoc, backPolyHom, hinc_alg, constFF4]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, tLoc, backPolyHom, coe_eval₂Hom, eval₂_X]
        change inc psiL = centrePsi P
        have hDne : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr hD0
        rw [centrePsi, eq_div_iff hDne, mul_comm, ← hinc_alg (centreD P), ← map_mul]
        change inc (algebraMap (R4 K) L (centreD P) *
          IsLocalization.mk' L (centrePsiNum P) ⟨centreD P, _⟩) = _
        rw [IsLocalization.mk'_spec' L (centrePsiNum P) ⟨centreD P, Submonoid.mem_powers _⟩,
          hinc_alg]
      · simp [tLoc, backPolyHom, hinc_alg]
      · simp [tLoc, backPolyHom, hinc_alg]
      · simp [tLoc, backPolyHom, hinc_alg]
  have hcomp_s : sLift.comp tLoc = toFF4 := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [tLoc, hsLift_alg, shiftPolyHom, constFF4]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, tLoc, coe_eval₂Hom, eval₂_X]
        change sLift psiL = toFF4 (X 0)
        have hmul : shiftPolyHom P (centreD P) * sLift psiL = shiftPolyHom P (centrePsiNum P) := by
          rw [← hsLift_alg (centreD P), ← map_mul]
          change sLift (algebraMap (R4 K) L (centreD P) *
            IsLocalization.mk' L (centrePsiNum P) ⟨centreD P, _⟩) = _
          rw [IsLocalization.mk'_spec' L (centrePsiNum P) ⟨centreD P, Submonoid.mem_powers _⟩,
            hsLift_alg]
        have hnum : shiftPolyHom P (centrePsiNum P) =
            shiftPolyHom P (centreD P) * toFF4 (X 0) := by
          rw [centrePsiNum, map_neg, map_add, map_mul, shiftPolyHom_rename_castSucc,
            shiftPolyHom_rename_castSucc, shiftPolyHom_centreD hΔ]
          have hEne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr hE0
          simp only [shiftPolyHom, coe_eval₂Hom, eval₂_X, vec4_val3, centrePhi,
            centrePhiNum, centreDelta1, layerDisc, map_sub, map_neg, map_add, map_mul, rename_C]
          field_simp [hEne]
          simp only [centreE, map_add, map_mul]
          ring
        exact mul_left_cancel₀ hsD_ne (hmul.trans hnum)
      · simp [tLoc, hsLift_alg, shiftPolyHom]
      · simp [tLoc, hsLift_alg, shiftPolyHom]
      · simp [tLoc, hsLift_alg, shiftPolyHom]
  intro p q hpq
  have h1 : inc (tLoc p) = inc (tLoc q) := by
    simpa [← RingHom.comp_apply, hcomp_inc] using hpq
  have h2 : tLoc p = tLoc q := hinc_inj h1
  have h3 : toFF4 p = toFF4 q := by
    simpa [← RingHom.comp_apply, hcomp_s] using congrArg sLift h2
  exact toFF4_injective h3

/-- The birational layer-shift automorphism `s : FF4 K ≃+* FF4 K` sending
`(x₁, x₂, x₃, x₄) ↦ (x₂, x₃, x₄, φ(y))` with inverse `(ψ(y), x₁, x₂, x₃)`. -/
def layerShift {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) : FF4 K ≃+* FF4 K :=
  let s : FF4 K →+* FF4 K := IsFractionRing.lift (shiftPolyHom_injective hΔ)
  let t : FF4 K →+* FF4 K := IsFractionRing.lift (backPolyHom_injective hΔ)
  have hs_alg (q : R4 K) : s (toFF4 q) = shiftPolyHom P q :=
    IsFractionRing.lift_algebraMap (shiftPolyHom_injective hΔ) q
  have ht_alg (q : R4 K) : t (toFF4 q) = backPolyHom P q :=
    IsFractionRing.lift_algebraMap (backPolyHom_injective hΔ) q
  have hst : s.comp t = RingHom.id (FF4 K) := by
    apply IsFractionRing.ringHom_ext (A := R4 K)
    intro p
    have hcomp : (s.comp t).comp toFF4 = toFF4 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply]
        change s (t (toFF4 (C c))) = toFF4 (C c)
        rw [ht_alg, backPolyHom, coe_eval₂Hom, eval₂_C]
        change s (toFF4 (C c)) = toFF4 (C c)
        rw [hs_alg, shiftPolyHom, coe_eval₂Hom, eval₂_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply]
        change s (t (toFF4 (X i))) = toFF4 (X i)
        rw [ht_alg]
        fin_cases i
        · simp only [backPolyHom, coe_eval₂Hom, eval₂_X]
          change s (centrePsi P) = toFF4 (X 0)
          rw [centrePsi, map_div₀, hs_alg, hs_alg]
          have hsD : shiftPolyHom P (centreD P) ≠ 0 := by
            rw [shiftPolyHom_centreD hΔ]
            exact div_ne_zero (neg_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr (centreDelta1_ne_zero hΔ)))
              ((toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ))
          rw [div_eq_iff hsD, centrePsiNum, map_neg, map_add, map_mul,
            shiftPolyHom_rename_castSucc, shiftPolyHom_rename_castSucc, shiftPolyHom_centreD hΔ]
          have hEne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
          simp only [shiftPolyHom, coe_eval₂Hom, eval₂_X, vec4_val3, centrePhi,
            centrePhiNum, centreDelta1, layerDisc, map_sub, map_neg, map_add, map_mul, rename_C]
          field_simp [hEne]
          simp only [centreE, map_add, map_mul]
          ring
        · simp [backPolyHom, hs_alg, shiftPolyHom]
        · simp [backPolyHom, hs_alg, shiftPolyHom]
        · simp [backPolyHom, hs_alg, shiftPolyHom]
    exact congrArg (fun f : R4 K →+* FF4 K ↦ f p) hcomp
  have hts : t.comp s = RingHom.id (FF4 K) := by
    apply IsFractionRing.ringHom_ext (A := R4 K)
    intro p
    have hcomp : (t.comp s).comp toFF4 = toFF4 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply]
        change t (s (toFF4 (C c))) = toFF4 (C c)
        rw [hs_alg, shiftPolyHom, coe_eval₂Hom, eval₂_C]
        change t (toFF4 (C c)) = toFF4 (C c)
        rw [ht_alg, backPolyHom, coe_eval₂Hom, eval₂_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply]
        change t (s (toFF4 (X i))) = toFF4 (X i)
        rw [hs_alg]
        fin_cases i
        · simp [shiftPolyHom, ht_alg, backPolyHom]
        · simp [shiftPolyHom, ht_alg, backPolyHom]
        · simp [shiftPolyHom, ht_alg, backPolyHom]
        · simp only [shiftPolyHom, coe_eval₂Hom, eval₂_X]
          change t (centrePhi P) = toFF4 (X 3)
          rw [centrePhi, map_div₀, ht_alg, ht_alg]
          have htE : backPolyHom P (centreE P) ≠ 0 := by
            rw [backPolyHom_centreE hΔ]
            exact div_ne_zero (neg_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr (centreDelta0_ne_zero hΔ)))
              ((toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ))
          rw [div_eq_iff htE, centrePhiNum, map_neg, map_add, map_mul,
            backPolyHom_rename_succ, backPolyHom_rename_succ, backPolyHom_centreE hΔ]
          have hDne : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
          simp only [backPolyHom, coe_eval₂Hom, eval₂_X, vec4_val0, centrePsi,
            centrePsiNum, centreDelta0, layerDisc, map_sub, map_neg, map_add, map_mul, rename_C]
          field_simp [hDne]
          simp only [centreD, map_add, map_mul]
          ring
    exact congrArg (fun f : R4 K →+* FF4 K ↦ f p) hcomp
  { toFun := s
    invFun := t
    left_inv := fun x ↦ congrArg (fun f : FF4 K →+* FF4 K ↦ f x) hts
    right_inv := fun x ↦ congrArg (fun f : FF4 K →+* FF4 K ↦ f x) hst
    map_mul' := s.map_mul
    map_add' := s.map_add }

theorem layerShift_toFF4 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (p : R4 K) :
    layerShift hΔ (toFF4 p) = shiftPolyHom P p :=
  IsFractionRing.lift_algebraMap (shiftPolyHom_injective hΔ) p

theorem layerShift_symm_toFF4 {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (p : R4 K) :
    (layerShift hΔ).symm (toFF4 p) = backPolyHom P p :=
  IsFractionRing.lift_algebraMap (backPolyHom_injective hΔ) p

theorem layerShift_const {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (c : K) :
    layerShift hΔ (constFF4 c) = constFF4 c := by
  change layerShift hΔ (toFF4 (C c)) = constFF4 c
  rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom, eval₂_C]

theorem layerShift_lowerTuple {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0) (i : Fin 5) :
    layerShift hΔ (lowerTuple P i) = upperTuple P i := by
  fin_cases i
  · change layerShift hΔ (centrePsi P) = toFF4 (X 0)
    have hback : (layerShift hΔ).symm (toFF4 (X 0)) = centrePsi P := by
      rw [layerShift_symm_toFF4]; simp [backPolyHom]
    rw [← hback, RingEquiv.apply_symm_apply]
  · change layerShift hΔ (toFF4 (X 0)) = toFF4 (X 1)
    rw [layerShift_toFF4]; simp [shiftPolyHom]
  · change layerShift hΔ (toFF4 (X 1)) = toFF4 (X 2)
    rw [layerShift_toFF4]; simp [shiftPolyHom]
  · change layerShift hΔ (toFF4 (X 2)) = toFF4 (X 3)
    rw [layerShift_toFF4]; simp [shiftPolyHom]
  · change layerShift hΔ (toFF4 (X 3)) = centrePhi P
    rw [layerShift_toFF4]; simp [shiftPolyHom]

theorem layerShift_eval_lowerTuple {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (G : MvPolynomial (Fin 5) K) :
    layerShift hΔ (eval₂ constFF4 (lowerTuple P) G) = eval₂ constFF4 (upperTuple P) G := by
  have h := hom_eval₂ G constFF4 (layerShift hΔ).toRingHom (lowerTuple P)
  change layerShift hΔ (eval₂ constFF4 (lowerTuple P) G) = _ at h
  rw [h]
  congr 1
  · ext c; exact layerShift_const hΔ c
  · funext i; exact layerShift_lowerTuple hΔ i

theorem layerShift_numN_div_D {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    layerShift hΔ (toFF4 (numN P G) / toFF4 (centreD P)) =
      toFF4 (numN' P G) / toFF4 (centreE P) := by
  rw [← eval_lowerTuple_eq_numN_div hΔ hG, ← eval_upperTuple_eq_numN'_div hΔ hG]
  exact layerShift_eval_lowerTuple hΔ G

theorem numN_eq_zero_iff_numN'_eq_zero {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    numN P G = 0 ↔ numN' P G = 0 := by
  have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have h := layerShift_numN_div_D hΔ hG
  constructor
  · intro h0
    rw [h0, map_zero, zero_div, map_zero] at h
    exact (toFF4_eq_zero_iff _).mp ((div_eq_zero_iff.mp h.symm).resolve_right hE)
  · intro h0
    rw [h0, map_zero, zero_div] at h
    have h1 : toFF4 (numN P G) / toFF4 (centreD P) = 0 :=
      (layerShift hΔ).injective (by rw [h, map_zero])
    exact (toFF4_eq_zero_iff _).mp ((div_eq_zero_iff.mp h1).resolve_right hD)

/-! ### Injectivity of `numN` and `numN'` on affine forms -/

/-- For `α ≠ 0` and `Δ ≠ 0`, `numN P` is injective on affine forms `G ∈ K[x₀,…,x₄]`. -/
theorem numN_eq_zero_imp_zero_of_alpha_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P ≠ 0)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hN : numN P G = 0) : G = 0 := by
  set m := G.coeff (Finsupp.single 0 1)
  set a := eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G
  have hA_eq : numN P G =
      centreD P * (a - C (m * (layerAlpha P)⁻¹) * rename Fin.castSucc (layerGamma P)) -
        C (m * (layerAlpha P)⁻¹) * centreDelta0 P := by
    simp only [numN, a, m, centreD, centrePsiNum, centreDelta0, layerDisc,
      map_sub, map_mul, rename_C]
    have hα_inv : C (layerAlpha P) * C (layerAlpha P)⁻¹ = (1 : R4 K) := by
      rw [← map_mul, mul_inv_cancel₀ hα, map_one]
    linear_combination
      (C m * (rename Fin.castSucc (layerDelta P) + rename Fin.castSucc (layerGamma P) * X 3)) *
        hα_inv
  rw [hA_eq, sub_eq_zero] at hN
  set q := a - C (m * (layerAlpha P)⁻¹) * rename Fin.castSucc (layerGamma P)
  have hdegD : (centreD P).degreeOf 3 = 1 := by
    rw [centreD]
    have hβ3 : (rename Fin.castSucc (layerBeta P)).degreeOf 3 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
    have hα3 : (C (layerAlpha P) * X 3 : R4 K).degreeOf 3 = 1 := by
      rw [degreeOf_mul_eq (by simp [hα]) (X_ne_zero 3), degreeOf_C, zero_add, degreeOf_X]
      simp
    have hle : (C (layerAlpha P) * X 3 + rename Fin.castSucc (layerBeta P)).degreeOf 3 ≤ 1 :=
      (degreeOf_add_le 3 _ _).trans (max_le (le_of_eq hα3) (by omega))
    have hge : 1 ≤ (C (layerAlpha P) * X 3 + rename Fin.castSucc (layerBeta P)).degreeOf 3 := by
      have hc : (C (layerAlpha P) * X 3 + rename Fin.castSucc (layerBeta P)).coeff
          (Finsupp.single 3 1) = layerAlpha P := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
          coeff_rename_single_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)]
        simp
      have hmem : Finsupp.single 3 1 ∈
          (C (layerAlpha P) * X 3 + rename Fin.castSucc (layerBeta P)).support :=
        mem_support_iff.mpr (by rw [hc]; exact hα)
      simpa using monomial_le_degreeOf 3 hmem
    omega
  have hdegRHS : (C (m * (layerAlpha P)⁻¹) * centreDelta0 P).degreeOf 3 = 0 := by
    have h1 := degreeOf_mul_le (3 : Fin 4) (C (m * (layerAlpha P)⁻¹)) (centreDelta0 P)
    have h2 : (centreDelta0 P).degreeOf 3 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
    rw [degreeOf_C, h2, zero_add] at h1
    omega
  have hq0 : q = 0 := by
    by_contra hqne
    have hdegLHS : (centreD P * q).degreeOf 3 = 1 + q.degreeOf 3 := by
      rw [degreeOf_mul_eq (centreD_ne_zero hΔ) hqne, hdegD]
    rw [hN] at hdegLHS
    omega
  have hm0 : m = 0 := by
    rw [hq0, mul_zero] at hN
    rcases mul_eq_zero.mp hN.symm with hc | hΔ0
    · have hmc : m * (layerAlpha P)⁻¹ = 0 := C_eq_zero.mp hc
      exact (mul_eq_zero.mp hmc).resolve_right (inv_ne_zero hα)
    · exact absurd hΔ0 (centreDelta0_ne_zero hΔ)
  have ha0 : a = 0 := by
    simpa [q, hm0] using hq0
  have hsplit := totalDegree_le_one_eq_add_C_mul_X hG
  have ha_eq : eval₂ C (Fin.cons 0 X) G = a := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [hsplit, ha_eq, ha0, map_zero, zero_add]
  simp [m, hm0]

theorem numN'_eq_zero_imp_zero_of_alpha_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P ≠ 0)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hN' : numN' P G = 0) : G = 0 :=
  numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα hG
    ((numN_eq_zero_iff_numN'_eq_zero hΔ hG).mpr hN')

/-- For `α = 0`, if `D` does not divide `centrePsiNum P` in `R4 K`, then `numN P` and `numN'`
are injective on affine forms. -/
theorem numN_eq_zero_imp_zero_of_not_dvd {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0)
    (hnd : ¬ centreD P ∣ centrePsiNum P)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hN : numN P G = 0) : G = 0 := by
  set m := G.coeff (Finsupp.single 0 1)
  set a := eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G
  have hN' : centreD P * a + C m * centrePsiNum P = 0 := hN
  have hm0 : m = 0 := by
    by_contra hmne
    apply hnd
    refine ⟨-C m⁻¹ * a, ?_⟩
    have h1 : C m * centrePsiNum P = -(centreD P * a) := by
      linear_combination hN'
    have h2 := congrArg (C m⁻¹ * ·) h1
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hmne, map_one, one_mul] at h2
    rw [h2]; ring
  have ha0 : a = 0 := by
    rw [hm0, map_zero, zero_mul, add_zero] at hN'
    exact (mul_eq_zero.mp hN').resolve_left (centreD_ne_zero hΔ)
  have hsplit := totalDegree_le_one_eq_add_C_mul_X hG
  have ha_eq : eval₂ C (Fin.cons 0 X) G = a := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [hsplit, ha_eq, ha0, map_zero, zero_add]
  simp [m, hm0]

theorem numN'_eq_zero_imp_zero_of_not_dvd {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0)
    (hnd : ¬ centreD P ∣ centrePsiNum P)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hN' : numN' P G = 0) : G = 0 :=
  numN_eq_zero_imp_zero_of_not_dvd hΔ hnd hG
    ((numN_eq_zero_iff_numN'_eq_zero hΔ hG).mpr hN')

end CentreChart

/-! ## 4. Dominant-layer first-jet identities, generic nonvanishing, and exact Möbius identities -/

section FirstJetAbstract

-- Finite-combinatorics helpers isolated so `decide` is instant.

private def delCoord (i : Fin 5) (w : Vertex 5) : Vertex 4 :=
  fun k ↦ w (Fin.succAbove i k)

private theorem insertNth_delCoord {i : Fin 5} {b : Bool} {w : Vertex 5} (h : w i = b) :
    Fin.insertNth (α := fun _ ↦ Bool) i b (delCoord i w) = w := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [delCoord]

private theorem insertNth_eq_iff_delCoord {i : Fin 5} {b : Bool} {v : Vertex 4} {w : Vertex 5} :
    Fin.insertNth (α := fun _ ↦ Bool) i b v = w ↔ w i = b ∧ v = delCoord i w := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    funext k; simp [delCoord]
  · rintro ⟨hb, rfl⟩
    exact insertNth_delCoord hb

private theorem fin_insertNth_castSucc_succ_eq (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    Fin.insertNth (α := fun _ ↦ Bool) n.castSucc true v n.succ = false := by
  revert v n hvn; decide

private theorem delCoord_succ_insertNth_castSucc (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    delCoord n.succ (Fin.insertNth (α := fun _ ↦ Bool) n.castSucc true v) = insert4V n v := by
  revert v n hvn; decide

private theorem succAbove_castSucc_self (n : Fin 4) :
    Fin.succAbove n.castSucc n = n.succ := by
  revert n; decide

private theorem succAbove_succ_self (n : Fin 4) :
    Fin.succAbove n.succ n = n.castSucc := by
  revert n; decide

private theorem succAbove_castSucc_eq_succ (n k : Fin 4) (hkn : k ≠ n) :
    Fin.succAbove n.castSucc k = Fin.succAbove n.succ k := by
  revert n k hkn; decide

private theorem exists_single4V_of_weight_one (v : Vertex 4) (hw : weight v = 1) :
    ∃ n : Fin 4, v = single4V n := by
  revert v hw; decide

private theorem exists_pair_of_weight_two (v : Vertex 4) (hw : weight v = 2) :
    ∃ i j : Fin 4, i ≠ j ∧ v = insert4V j (single4V i) := by
  revert v hw; decide

private theorem exists_lagW3_of_weight_three (v : Vertex 4) (hw : weight v = 3) :
    ∃ n : Fin 4, v = lagW3 n := by
  revert v hw; decide

private theorem eq_lagW3_of_not_le_two (v : Vertex 4) (n : Fin 4)
    (hvn : v n = false) (hw : ¬ weight v ≤ 2) : v = lagW3 n := by
  revert v n hvn hw; decide

private theorem insertNth_true_lagW3 (i : Fin 5) (k : Fin 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i true (lagW3 k) =
      Fin.insertNth (α := fun _ ↦ Bool) (Fin.succAbove i k) false top4V := by
  revert i k; decide

private theorem mobius_M_weight_lt_four (a b : Fin 4) (hab : a < b) :
    weight (fun k : Fin 5 ↦ decide (k ≠ a.castSucc ∧ k ≠ b.succ)) < 4 := by
  revert a b hab; decide

private theorem mobius_insert_low_i (a b : Fin 4) (hab : a < b) :
    Fin.insertNth (α := fun _ ↦ Bool) a.castSucc false (lagW3 b) =
      (fun k : Fin 5 ↦ decide (k ≠ a.castSucc ∧ k ≠ b.succ)) := by
  revert a b hab; decide

private theorem mobius_insert_low_i' (a b : Fin 4) (hab : a < b) :
    Fin.insertNth (α := fun _ ↦ Bool) b.succ false (lagW3 a) =
      (fun k : Fin 5 ↦ decide (k ≠ a.castSucc ∧ k ≠ b.succ)) := by
  revert a b hab; decide

private theorem mobius_insert_up_i (a b : Fin 4) (hab : a < b) :
    Fin.insertNth (α := fun _ ↦ Bool) a.castSucc true (lagW3 b) =
      Fin.insertNth (α := fun _ ↦ Bool) b.succ false top4V := by
  revert a b hab; decide

private theorem mobius_insert_up_i' (a b : Fin 4) (hab : a < b) :
    Fin.insertNth (α := fun _ ↦ Bool) b.succ true (lagW3 a) =
      Fin.insertNth (α := fun _ ↦ Bool) a.castSucc false top4V := by
  revert a b hab; decide

-- Abstract field `L` versions so Lean never unfolds `FractionRing (MvPolynomial (Fin 4) K)`
-- during `isDefEq`/`whnf` inside `LayeredBackground` or `PowerSeries` proofs!

section OverFieldL

variable {K L : Type*} [Field K] [Field L]

private def initU6 (x : Fin 6 → L) : ℕ → L
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | _ => 0

private def lower5 (x : Fin 6 → L) : Fin 5 → L := ![x 0, x 1, x 2, x 3, x 4]
private def upper5 (x : Fin 6 → L) : Fin 5 → L := ![x 1, x 2, x 3, x 4, x 5]

private theorem initU6_eq_lower5 (x : Fin 6 → L) (k : Fin 5) (hk : k.val < 4) :
    initU6 x k.val = lower5 x k := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd hk (by decide)

private theorem initU6_eq_upper5 (x : Fin 6 → L) (k : Fin 5) (hk : k.val < 4) :
    (if 1 + k.val < 4 then initU6 x (1 + k.val)
      else if 1 + k.val = 4 then x 4 else 0) = upper5 x k := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd hk (by decide)

private theorem slope4_map_update_top4V (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (y : Fin 5 → L) :
    slope4 (polyFn (map f P)) (update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V 0) =
      eval₂ f y (layerGrad P top4V) := by
  have hd : (map f P).degreeOf top4V ≤ 1 := BaseChange4.degreeOf_map_le_one f hQ.1 top4V
  rw [slope4, polyFn, polyFn,
    eval_update_of_degreeOf_le_one hd _ 1, eval_update_of_degreeOf_le_one hd _ 0]
  simp only [one_mul, zero_mul, zero_add, add_sub_cancel_right]
  rw [pderiv_map, eval_map]
  have hindep :
      eval₂ f (update (fun v ↦ y (weightFin5 v)) top4V 0) (pderiv top4V P) =
        eval₂ f (fun v ↦ y (weightFin5 v)) (pderiv top4V P) := by
    rw [pderiv_eq_of_isQuadric hQ top4V, eval₂_add, eval₂_add, eval₂_C, eval₂_C,
      eval₂_sum, eval₂_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_X]
    by_cases hw : w = top4V
    · subst hw; simp [quadCoeff_self]
    · rw [update_of_ne hw]
  rw [hindep, layerGrad, eval₂_rename]
  rfl

private theorem solve4_map_update_top4V (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (y : Fin 5 → L)
    (hs : eval₂ f y (layerGrad P top4V) ≠ 0)
    (hzero : eval₂ f y (layerPoly P) = 0) :
    solve4 (polyFn (map f P)) (update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V 0) = y 4 := by
  have hs' : slope4 (polyFn (map f P))
      (update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V 0) ≠ 0 := by
    rw [slope4_map_update_top4V f hQ y]; exact hs
  have hma : MultiAffine4 (polyFn (map f P)) :=
    multiAffine4_polyFn (BaseChange4.degreeOf_map_le_one f hQ.1)
  symm
  rw [← solve4_spec hma _ hs', update_idem]
  have hupd : update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V (y 4) =
      fun v ↦ y (weightFin5 v) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp
    · exact update_of_ne hv _ _
  rw [hupd, polyFn, eval_map]
  have hl : eval₂ f (fun v ↦ y (weightFin5 v)) P = eval₂ f y (layerPoly P) := by
    rw [layerPoly, eval₂_rename]; rfl
  rw [hl, hzero]

private theorem lowerProfile_initU6 (x : Fin 6 → L) :
    LayeredBackground.lowerProfile (initU6 x) =
      update (fun v : Vertex 4 ↦ lower5 x (weightFin5 v)) top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw : weight (top4V : Vertex 4) = 4 := by decide
    simp [LayeredBackground.lowerProfile, hw]
  · rw [update_of_ne hv]
    have hlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    simp only [LayeredBackground.lowerProfile, hlt, ite_true]
    exact initU6_eq_lower5 x (weightFin5 v) hlt

private theorem upperProfile_initU6 (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5 x) (layerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5 x) (layerPoly P) = 0) :
    LayeredBackground.upperProfile (polyFn (map f P)) (initU6 x) =
      update (fun v : Vertex 4 ↦ upper5 x (weightFin5 v)) top4V 0 := by
  have hsol : solve4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6 x)) = x 4 := by
    rw [lowerProfile_initU6]
    exact solve4_map_update_top4V f hQ (lower5 x) hA0 hF0
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw : weight (top4V : Vertex 4) = 4 := by decide
    simp [LayeredBackground.upperProfile, hw]
  · rw [update_of_ne hv]
    have hlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    simp only [LayeredBackground.upperProfile, hsol]
    exact initU6_eq_upper5 x (weightFin5 v) hlt

private theorem fill4_initU6_lower (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5 x) (layerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5 x) (layerPoly P) = 0)
    (j : Fin 5) (v : Vertex 4) :
    fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
      (Fin.insertNth j false v) = lower5 x (weightFin5 v) := by
  have hsol : solve4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6 x)) = x 4 := by
    rw [lowerProfile_initU6]
    exact solve4_map_update_top4V f hQ (lower5 x) hA0 hF0
  by_cases hv : v = top4V
  · subst hv
    have hne : Fin.insertNth j false top4V ≠ top5V := fun h ↦ by
      have := (insertNth_eq_top5_iff j false top4V).mp h; simp at this
    rw [fill4, update_of_ne hne, ext1_lowerTop, lowerVal4, LayeredBackground.lower4_initial, hsol]
    rfl
  · have hlt : weight (Fin.insertNth j false v) < 4 := lower4_of_ne_top j hv
    rw [fill4_extends _ _ ⟨_, hlt⟩]
    have hw : weight (Fin.insertNth j false v) = weight v := by
      simp [Cube.CountingCompletion.weight_insertNth]
    have hvlt : (weightFin5 v).val < 4 := by
      change weight v < 4; omega
    simp only [LayeredBackground.initial, hw]
    exact initU6_eq_lower5 x (weightFin5 v) hvlt

private theorem fill4_initU6_upper (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5 x) (layerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5 x) (layerPoly P) = 0)
    (hA1 : eval₂ f (upper5 x) (layerGrad P top4V) ≠ 0)
    (hF1 : eval₂ f (upper5 x) (layerPoly P) = 0)
    (i : Fin 5) (v : Vertex 4) :
    fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
      (Fin.insertNth i true v) = upper5 x (weightFin5 v) := by
  have hsol0 : solve4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6 x)) = x 4 := by
    rw [lowerProfile_initU6]
    exact solve4_map_update_top4V f hQ (lower5 x) hA0 hF0
  have hsol1 : solve4 (polyFn (map f P))
      (LayeredBackground.upperProfile (polyFn (map f P)) (initU6 x)) = x 5 := by
    rw [upperProfile_initU6 f hQ x hA0 hF0]
    exact solve4_map_update_top4V f hQ (upper5 x) hA1 hF1
  by_cases hv : v = top4V
  · subst hv
    have htop : Fin.insertNth i true top4V = top5V :=
      (insertNth_eq_top5_iff i true top4V).mpr ⟨rfl, rfl⟩
    rw [htop, fill4, update_self, top4, LayeredBackground.upper4_initial, hsol1]
    rfl
  · have hne : Fin.insertNth i true v ≠ top5V := fun h ↦
      hv ((insertNth_eq_top5_iff i true v).mp h).2
    rw [fill4, update_of_ne hne]
    have hw : weight (Fin.insertNth i true v) = 1 + weight v := by
      simp [Cube.CountingCompletion.weight_insertNth]
    have hlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    have hext : ext1 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
        (Fin.insertNth i true v) =
        if 1 + weight v < 4 then initU6 x (1 + weight v)
        else if 1 + weight v = 4 then x 4 else 0 := by
      by_cases hw3 : weight v = 3
      · have hw4 : weight (Fin.insertNth i true v) = 4 := by omega
        simp only [ext1, hw4, lt_self_iff_false, dite_false, ite_true, lowerVal4,
          LayeredBackground.lower4_initial, hsol0, hw3]
        simp
      · have hwlt : weight (Fin.insertNth i true v) < 4 := by omega
        have hlt1 : 1 + weight v < 4 := by omega
        simp only [ext1, dite_true, LayeredBackground.initial, hw, hlt1, ite_true]
    rw [hext]
    exact initU6_eq_upper5 x (weightFin5 v) hlt

private def gNormL (f : K →+* L) (P : MvPolynomial (Vertex 4) K) (x : Fin 6 → L) (v : Vertex 4) : L :=
  eval₂ f (lower5 x) (layerGrad P v) / eval₂ f (lower5 x) (layerGrad P top4V)

private def hNormL (f : K →+* L) (P : MvPolynomial (Vertex 4) K) (x : Fin 6 → L) (v : Vertex 4) : L :=
  eval₂ f (upper5 x) (layerGrad P v) / eval₂ f (upper5 x) (layerGrad P top4V)

private def cJetL (f : K →+* L) (P : MvPolynomial (Vertex 4) K) (x : Fin 6 → L)
    (i : Fin 5) (M : Vertex 5) : L :=
  -(if M i = true then hNormL f P x (delCoord i M) else 0) +
    ∑ k : Fin 4,
      if M (Fin.succAbove i k) = false then
        hNormL f P x (lagW3 k) * gNormL f P x (delCoord (Fin.succAbove i k) M)
      else 0

private theorem cJetL_eq [Infinite K] [Infinite L] (f : K →+* L)
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5 x) (layerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5 x) (layerPoly P) = 0)
    (hA1 : eval₂ f (upper5 x) (layerGrad P top4V) ≠ 0)
    (hF1 : eval₂ f (upper5 x) (layerPoly P) = 0)
    (M : InitialVertex 4) (i₁ i₂ : Fin 5) :
    cJetL f P x i₁ M.val = cJetL f P x i₂ M.val := by
  have hP_L : ∀ v, (map f P).degreeOf v ≤ 1 := BaseChange4.degreeOf_map_le_one f hQ.1
  have hc_L : Consistent5 (polyFn (map f P)) :=
    (BaseChange4.consistent5_map_iff f hQ.1).mpr hc
  have hl : slope4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6 x)) ≠ 0 := by
    rw [lowerProfile_initU6, slope4_map_update_top4V f hQ (lower5 x)]; exact hA0
  have hu : slope4 (polyFn (map f P))
      (LayeredBackground.upperProfile (polyFn (map f P)) (initU6 x)) ≠ 0 := by
    rw [upperProfile_initU6 f hQ x hA0 hF0, slope4_map_update_top4V f hQ (upper5 x)]; exact hA1
  let a : InitialData 4 (PowerSeries L) := fun v ↦
    PowerSeries.C (initU6 x (weight v.val)) + if v = M then PowerSeries.X else 0
  have ha : ∀ v, PowerSeries.constantCoeff (a v) = initU6 x (weight v.val) := by
    intro v
    simp only [a, map_add, PowerSeries.constantCoeff_C]
    split_ifs <;> simp
  obtain ⟨s, hs_init, _, hs_jet⟩ :=
    LayeredBackground.exists_jet_tower hP_L hc_L (initU6 x) hl hu a ha
  have hforce (i : Fin 5) (b : Bool) : faceJetForcing (map f P) 1 s i b = 0 := by
    rw [faceJetForcing]
    have hpref : PolynomialJetTower.jetPrefix 1 (fun v ↦ s (Fin.insertNth i b v)) =
        fun v ↦ PowerSeries.C (PowerSeries.constantCoeff (s (Fin.insertNth i b v))) := by
      funext v; ext k; rw [PolynomialJetTower.coeff_prefix]
      cases k with
      | zero => simp
      | succ k => simp
    rw [hpref]
    have hC : eval₂ PowerSeries.C
        (fun v ↦ PowerSeries.C (PowerSeries.constantCoeff (s (Fin.insertNth i b v)))) (map f P) =
        PowerSeries.C (eval (fun v ↦ PowerSeries.constantCoeff (s (Fin.insertNth i b v)))
          (map f P)) := by
      have h := hom_eval₂ (map f P) (RingHom.id L) PowerSeries.C
        (fun v ↦ PowerSeries.constantCoeff (s (Fin.insertNth i b v)))
      simpa only [RingHom.comp_id, eval₂_id] using h.symm
    rw [hC, PowerSeries.coeff_C, ite_eq_right (by decide)]
  have hs1_init (v : InitialVertex 4) :
      PowerSeries.coeff 1 (s v.val) = if v = M then 1 else 0 := by
    rw [hs_init v]
    simp only [a, map_add, PowerSeries.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add]
    split_ifs <;> simp
  have hs1_w4 (j : Fin 5) :
      PowerSeries.coeff 1 (s (Fin.insertNth j false top4V)) =
        if M.val j = false then - gNormL f P x (delCoord j M.val) else 0 := by
    have heq := hs_jet 1 zero_lt_one j false
    rw [hforce j false, zero_add] at heq
    have hgrad (v : Vertex 4) :
        eval (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
          (Fin.insertNth j false w)) (pderiv v (map f P)) =
          eval₂ f (lower5 x) (layerGrad P v) := by
      have hfun : (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
          (Fin.insertNth j false w)) = fun w ↦ lower5 x (weightFin5 w) :=
        funext (fill4_initU6_lower f hQ x hA0 hF0 j)
      rw [hfun, pderiv_map, eval_map, layerGrad, eval₂_rename]; rfl
    simp only [hgrad] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at heq
    have hrest :
        ∑ v ∈ Finset.univ.erase top4V,
            eval₂ f (lower5 x) (layerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth j false v)) =
          if M.val j = false then eval₂ f (lower5 x) (layerGrad P (delCoord j M.val)) else 0 := by
      by_cases hMj : M.val j = false
      · rw [ite_eq_left hMj]
        have hdel_ne : delCoord j M.val ≠ top4V := by
          intro htop
          have hM4 := insertNth_delCoord hMj
          rw [htop] at hM4
          have hw := congrArg weight hM4
          rw [weight_insertNth_false_top] at hw
          exact absurd hw (ne_of_gt M.property)
        rw [Finset.sum_eq_single (delCoord j M.val)]
        · have hlt := lower4_of_ne_top j hdel_ne
          have hM_eq : (⟨Fin.insertNth j false (delCoord j M.val), hlt⟩ : InitialVertex 4) = M :=
            Subtype.ext (insertNth_delCoord hMj)
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth j false (delCoord j M.val))) = 1 by
            simpa [hM_eq] using hs1_init ⟨_, hlt⟩, mul_one]
        · intro v hv hvd
          have hlt := lower4_of_ne_top j (Finset.mem_erase.mp hv).1
          have hneM : (⟨Fin.insertNth j false v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
            hvd (insertNth_eq_iff_delCoord.mp (congrArg Subtype.val hEq)).2
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth j false v)) = 0 by
            simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨hdel_ne, Finset.mem_univ _⟩) hnot
      · rw [ite_eq_right hMj]
        apply Finset.sum_eq_zero
        intro v hv
        have hlt := lower4_of_ne_top j (Finset.mem_erase.mp hv).1
        have hneM : (⟨Fin.insertNth j false v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
          hMj (insertNth_eq_iff_delCoord.mp (congrArg Subtype.val hEq)).1
        rw [show PowerSeries.coeff 1 (s (Fin.insertNth j false v)) = 0 by
          simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
    rw [hrest] at heq
    split_ifs at heq ⊢ with hMj
    · rw [gNormL]
      apply mul_left_cancel₀ hA0
      have hdiv := mul_div_cancel₀ (eval₂ f (lower5 x) (layerGrad P (delCoord j M.val))) hA0
      linear_combination heq + hdiv
    · rw [add_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left hA0
  have hs1_top (i : Fin 5) : PowerSeries.coeff 1 (s top5V) = cJetL f P x i M.val := by
    have heq := hs_jet 1 zero_lt_one i true
    rw [hforce i true, zero_add] at heq
    have hgrad (v : Vertex 4) :
        eval (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
          (Fin.insertNth i true w)) (pderiv v (map f P)) =
          eval₂ f (upper5 x) (layerGrad P v) := by
      have hfun : (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
          (Fin.insertNth i true w)) = fun w ↦ upper5 x (weightFin5 w) :=
        funext (fill4_initU6_upper f hQ x hA0 hF0 hA1 hF1 i)
      rw [hfun, pderiv_map, eval_map, layerGrad, eval₂_rename]; rfl
    simp only [hgrad] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at heq
    have htop5 : Fin.insertNth i true top4V = top5V :=
      (insertNth_eq_top5_iff i true top4V).mpr ⟨rfl, rfl⟩
    rw [htop5] at heq
    have hsplit :
        ∑ v ∈ Finset.univ.erase top4V,
            eval₂ f (upper5 x) (layerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v)) =
          (∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ weight v < 3),
            eval₂ f (upper5 x) (layerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v))) +
          (∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ ¬ weight v < 3),
            eval₂ f (upper5 x) (layerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpart1 :
        ∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ weight v < 3),
            eval₂ f (upper5 x) (layerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v)) =
          if M.val i = true then eval₂ f (upper5 x) (layerGrad P (delCoord i M.val)) else 0 := by
      by_cases hMi : M.val i = true
      · rw [ite_eq_left hMi]
        have hdel_w : weight (delCoord i M.val) < 3 := by
          have hw := congrArg weight (insertNth_delCoord hMi)
          rw [Cube.CountingCompletion.weight_insertNth] at hw
          have hMlt := M.property; simp at hw; omega
        have hdel_ne : delCoord i M.val ≠ top4V := by
          intro ht; rw [ht] at hdel_w; exact absurd hdel_w (by decide)
        rw [Finset.sum_eq_single (delCoord i M.val)]
        · have hlt : weight (Fin.insertNth i true (delCoord i M.val)) < 4 := by
            rw [insertNth_delCoord hMi]; exact M.property
          have hM_eq : (⟨Fin.insertNth i true (delCoord i M.val), hlt⟩ : InitialVertex 4) = M :=
            Subtype.ext (insertNth_delCoord hMi)
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth i true (delCoord i M.val))) = 1 by
            simpa [hM_eq] using hs1_init ⟨_, hlt⟩, mul_one]
        · intro v hv hvd
          have hvlt : weight v < 3 := (Finset.mem_filter.mp hv).2
          have hlt : weight (Fin.insertNth i true v) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          have hneM : (⟨Fin.insertNth i true v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
            hvd (insertNth_eq_iff_delCoord.mp (congrArg Subtype.val hEq)).2
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth i true v)) = 0 by
            simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hdel_ne, Finset.mem_univ _⟩,
            hdel_w⟩) hnot
      · rw [ite_eq_right hMi]
        apply Finset.sum_eq_zero
        intro v hv
        have hvlt : weight v < 3 := (Finset.mem_filter.mp hv).2
        have hlt : weight (Fin.insertNth i true v) < 4 := by
          rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
        have hneM : (⟨Fin.insertNth i true v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
          hMi (insertNth_eq_iff_delCoord.mp (congrArg Subtype.val hEq)).1
        rw [show PowerSeries.coeff 1 (s (Fin.insertNth i true v)) = 0 by
          simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
    have hfilt_w3 :
        (Finset.univ.erase top4V).filter (fun v : Vertex 4 ↦ ¬ weight v < 3) =
          Finset.univ.image lagW3 := by
      decide
    have hlag_inj : Injective lagW3 := by
      intro k₁ k₂ h; have h1 := congrFun h k₁; by_contra hne; simp [lagW3, hne] at h1
    have hpart2 :
        ∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ ¬ weight v < 3),
            eval₂ f (upper5 x) (layerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v)) =
          ∑ k : Fin 4,
            eval₂ f (upper5 x) (layerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                - gNormL f P x (delCoord (Fin.succAbove i k) M.val) else 0) := by
      rw [hfilt_w3, Finset.sum_image (fun a _ b _ h ↦ hlag_inj h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [insertNth_true_lagW3 i k, hs1_w4]
    rw [hsplit, hpart1, hpart2] at heq
    apply mul_left_cancel₀ hA1
    have hcjet_mul :
        eval₂ f (upper5 x) (layerGrad P top4V) * cJetL f P x i M.val =
          -(if M.val i = true then eval₂ f (upper5 x) (layerGrad P (delCoord i M.val)) else 0) +
          ∑ k : Fin 4,
            eval₂ f (upper5 x) (layerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                gNormL f P x (delCoord (Fin.succAbove i k) M.val) else 0) := by
      rw [cJetL, mul_add, mul_neg, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine congrArg Neg.neg ?_
        split_ifs
        · exact mul_div_cancel₀ _ hA1
        · simp
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · rw [hNormL, ← mul_assoc, mul_div_cancel₀ _ hA1]
        · simp
    rw [hcjet_mul]
    have hsum_neg :
        ∑ k : Fin 4,
            eval₂ f (upper5 x) (layerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                - gNormL f P x (delCoord (Fin.succAbove i k) M.val) else 0) =
          - ∑ k : Fin 4,
            eval₂ f (upper5 x) (layerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                gNormL f P x (delCoord (Fin.succAbove i k) M.val) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_neg] at heq
    linear_combination heq
  rw [← hs1_top i₁, hs1_top i₂]

private theorem insertNth_bool_inj (i : Fin 5) (b : Bool) {u v : Vertex 4}
    (h : Fin.insertNth (α := fun _ ↦ Bool) i b u = Fin.insertNth i b v) : u = v := by
  funext k
  simpa using congrFun h (Fin.succAbove i k)

private theorem totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [totalDegree, totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hm' : m ∈ p.support := mem_support_iff.mpr fun h0 ↦
    mem_support_iff.mp hm (by rw [coeff_map, h0, map_zero])
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm'

private theorem exact_upper_mobius_abstract [Infinite K] [Infinite L] (f : K →+* L)
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5 x) (layerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5 x) (layerPoly P) = 0)
    (hA1 : eval₂ f (upper5 x) (layerGrad P top4V) ≠ 0)
    (hF1 : eval₂ f (upper5 x) (layerPoly P) = 0)
    (a b : Fin 4) (hab : a < b)
    (hPaX_ne : eval₂ f (lower5 x) (layerGrad P (lagW3 a)) ≠ 0)
    (hPbY_ne : eval₂ f (upper5 x) (layerGrad P (lagW3 b)) ≠ 0) :
    eval₂ f (upper5 x) (layerGrad P top4V) * (f (rCoeff P a) - f (rCoeff P b)) =
      f (rCoeff P b) * eval₂ f (lower5 x) (layerGrad P (lagW3 a)) -
        f (rCoeff P a) * eval₂ f (lower5 x) (layerGrad P (lagW3 b)) := by
  have hP_L : ∀ v, (map f P).degreeOf v ≤ 1 := BaseChange4.degreeOf_map_le_one f hQ.1
  have hQ_L : IsQuadric (map f P) := ⟨hP_L, (totalDegree_map_le f P).trans hQ.2⟩
  have hc_L : Consistent5 (polyFn (map f P)) := (BaseChange4.consistent5_map_iff f hQ.1).mpr hc
  have hl : slope4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6 x)) ≠ 0 := by
    rw [lowerProfile_initU6, slope4_map_update_top4V f hQ (lower5 x)]; exact hA0
  have hu : slope4 (polyFn (map f P))
      (LayeredBackground.upperProfile (polyFn (map f P)) (initU6 x)) ≠ 0 := by
    rw [upperProfile_initU6 f hQ x hA0 hF0, slope4_map_update_top4V f hQ (upper5 x)]; exact hA1
  let i : Fin 5 := a.castSucc
  let i' : Fin 5 := b.succ
  let M_val : Vertex 5 := fun k ↦ decide (k ≠ i ∧ k ≠ i')
  have hMlt : weight M_val < 4 := mobius_M_weight_lt_four a b hab
  let M : InitialVertex 4 := ⟨M_val, hMlt⟩
  let bg : Vertex 5 → L := fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6 x))
  have hhr := (LayeredBackground.forwardRegular4_initial_iff
    (polyFn (map f P)) (initU6 x)).mpr ⟨hl, hu⟩
  have hcomp := LayeredBackground.completion (multiAffine4_polyFn hP_L) (initU6 x) hl hu
  let initS : InitialData 4 (PowerSeries L) := fun v ↦
    PowerSeries.C (initU6 x (weight v.val)) + if v = M then PowerSeries.X else 0
  have hinit_c : ∀ v : InitialVertex 4, PowerSeries.constantCoeff (initS v) = bg v.val := by
    intro v
    dsimp only [bg]
    rw [hcomp.1 v]
    simp only [initS, map_add, PowerSeries.constantCoeff_C]
    split_ifs <;> simp
  obtain ⟨s, hs_init, hs_const, hs_face⟩ :=
    PolynomialSource.exists_series_completion_at hP_L hc_L bg
      (by simpa only [bg, fill4_extends] using hhr)
      (fun j ↦ hcomp.2 j false) (hcomp.2 0 true) initS hinit_c
  set A : L := eval₂ f (lower5 x) (layerGrad P top4V)
  set B : L := eval₂ f (upper5 x) (layerGrad P top4V)
  set PaX : L := eval₂ f (lower5 x) (layerGrad P (lagW3 a))
  set PbX : L := eval₂ f (lower5 x) (layerGrad P (lagW3 b))
  set PaY : L := eval₂ f (upper5 x) (layerGrad P (lagW3 a))
  set PbY : L := eval₂ f (upper5 x) (layerGrad P (lagW3 b))
  set qa : L := f (rCoeff P a)
  set qb : L := f (rCoeff P b)
  have hquad_map (n : Fin 4) : quadCoeff (map f P) (lagW3 n) top4V = f (rCoeff P n) := by
    have hne : (lagW3 n : Vertex 4) ≠ top4V := by
      intro h; have := congrFun h n; simp [lagW3, top4V] at this
    rw [quadCoeff_symm, rCoeff]
    simp [quadCoeff, Ne.symm hne, coeff_map]
  have hpderiv_low (v : Vertex 4) :
      eval₂ PowerSeries.C (fun w ↦ PowerSeries.C (lower5 x (weightFin5 w)))
        (pderiv v (map f P)) =
        PowerSeries.C (eval₂ f (lower5 x) (layerGrad P v)) := by
    rw [pderiv_map, eval₂_map, layerGrad, eval₂_rename, hom_eval₂]; rfl
  have hpderiv_up (v : Vertex 4) :
      eval₂ PowerSeries.C (fun w ↦ PowerSeries.C (upper5 x (weightFin5 w)))
        (pderiv v (map f P)) =
        PowerSeries.C (eval₂ f (upper5 x) (layerGrad P v)) := by
    rw [pderiv_map, eval₂_map, layerGrad, eval₂_rename, hom_eval₂]; rfl
  have hP_low :
      eval₂ PowerSeries.C (fun w ↦ PowerSeries.C (lower5 x (weightFin5 w))) (map f P) = 0 := by
    rw [eval₂_map]
    have h1 : eval₂ (PowerSeries.C.comp f) (fun w ↦ PowerSeries.C (lower5 x (weightFin5 w))) P =
        PowerSeries.C (eval₂ f (lower5 x) (layerPoly P)) := by
      rw [layerPoly, eval₂_rename, hom_eval₂]; rfl
    rw [h1, hF0, map_zero]
  have hP_up :
      eval₂ PowerSeries.C (fun w ↦ PowerSeries.C (upper5 x (weightFin5 w))) (map f P) = 0 := by
    rw [eval₂_map]
    have h1 : eval₂ (PowerSeries.C.comp f) (fun w ↦ PowerSeries.C (upper5 x (weightFin5 w))) P =
        PowerSeries.C (eval₂ f (upper5 x) (layerPoly P)) := by
      rw [layerPoly, eval₂_rename, hom_eval₂]; rfl
    rw [h1, hF1, map_zero]
  let z (j : Fin 5) : PowerSeries L := s (Fin.insertNth j false top4V) - PowerSeries.C (x 4)
  let τ : PowerSeries L := s top5V - PowerSeries.C (x 5)
  have hτ0 : PowerSeries.constantCoeff τ = 0 := by
    simp only [τ, map_sub, hs_const, PowerSeries.constantCoeff_C]
    have htop : bg top5V = x 5 := by
      have h := fill4_initU6_upper f hQ x hA0 hF0 hA1 hF1 0 top4V
      have ht : Fin.insertNth (0 : Fin 5) true top4V = top5V :=
        (insertNth_eq_top5_iff 0 true top4V).mpr ⟨rfl, rfl⟩
      rw [ht] at h
      simpa [bg, upper5] using h
    rw [htop, sub_self]
  have hz_other (j : Fin 5) (hji : j ≠ i) (hji' : j ≠ i') : z j = 0 := by
    have hfj := hs_face j false
    have hvec : (fun v ↦ s (Fin.insertNth j false v)) =
        update (update (fun w ↦ PowerSeries.C (lower5 x (weightFin5 w)))
          (lagW3 a) (PowerSeries.C (lower5 x (weightFin5 (lagW3 a))) + 0))
          top4V (PowerSeries.C (lower5 x (weightFin5 top4V)) + z j) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [z, lower5]
      · rw [update_of_ne hv]
        have hlt := lower4_of_ne_top j hv
        have hneM : (⟨Fin.insertNth j false v, hlt⟩ : InitialVertex 4) ≠ M := by
          intro hEq
          have hMj := congrFun (congrArg Subtype.val hEq) j
          simp [M, M_val, hji, hji'] at hMj
        have hxv := hs_init ⟨Fin.insertNth j false v, hlt⟩
        simp only [initS, hneM, ite_false, add_zero] at hxv
        have hbg := fill4_initU6_lower f hQ x hA0 hF0 j v
        rw [fill4_extends _ _ ⟨_, hlt⟩] at hbg
        simp only [LayeredBackground.initial] at hbg
        rw [hxv, hbg]
        by_cases hva : v = lagW3 a <;> simp [hva]
    rw [hvec, quadric_taylor_two_vars PowerSeries.C hQ_L _
        (by intro h; have := congrFun h a; simp [lagW3, top4V] at this),
      hP_low, hpderiv_low top4V] at hfj
    simp only [zero_add, mul_zero, add_zero, zero_mul] at hfj
    have hCA : PowerSeries.C A ≠ 0 := fun h0 ↦
      hA0 (by simpa using congrArg PowerSeries.constantCoeff h0)
    exact (mul_eq_zero.mp hfj).resolve_left hCA
  have hM_low_i : Fin.insertNth (α := fun _ ↦ Bool) i false (lagW3 b) = M_val :=
    mobius_insert_low_i a b hab
  have hM_low_i' : Fin.insertNth (α := fun _ ↦ Bool) i' false (lagW3 a) = M_val :=
    mobius_insert_low_i' a b hab
  have hzi : (PowerSeries.C A + PowerSeries.C qb * PowerSeries.X) * z i =
      - PowerSeries.C PbX * PowerSeries.X := by
    have hfi := hs_face i false
    have hvec : (fun v ↦ s (Fin.insertNth i false v)) =
        update (update (fun w ↦ PowerSeries.C (lower5 x (weightFin5 w)))
          (lagW3 b) (PowerSeries.C (lower5 x (weightFin5 (lagW3 b))) + PowerSeries.X))
          top4V (PowerSeries.C (lower5 x (weightFin5 top4V)) + z i) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [z, lower5]
      · rw [update_of_ne hv]
        have hlt := lower4_of_ne_top i hv
        have hxv := hs_init ⟨Fin.insertNth i false v, hlt⟩
        have hbg := fill4_initU6_lower f hQ x hA0 hF0 i v
        rw [fill4_extends _ _ ⟨_, hlt⟩] at hbg
        simp only [LayeredBackground.initial] at hbg
        by_cases hvb : v = lagW3 b
        · subst hvb
          have hEq : (⟨Fin.insertNth i false (lagW3 b), hlt⟩ : InitialVertex 4) = M :=
            Subtype.ext hM_low_i
          simp only [initS, ite_eq_left hEq] at hxv
          rw [update_self, hxv, hbg]
        · have hneM : (⟨Fin.insertNth i false v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
            hvb (insertNth_bool_inj i false ((congrArg Subtype.val hEq).trans hM_low_i.symm))
          simp only [initS, hneM, ite_false, add_zero] at hxv
          rw [update_of_ne hvb, hxv, hbg]
    rw [hvec, quadric_taylor_two_vars PowerSeries.C hQ_L _
        (by intro h; have := congrFun h b; simp [lagW3, top4V] at this),
      hP_low, hpderiv_low (lagW3 b), hpderiv_low top4V, hquad_map b] at hfi
    linear_combination hfi
  have hzi' : (PowerSeries.C A + PowerSeries.C qa * PowerSeries.X) * z i' =
      - PowerSeries.C PaX * PowerSeries.X := by
    have hfi' := hs_face i' false
    have hvec : (fun v ↦ s (Fin.insertNth i' false v)) =
        update (update (fun w ↦ PowerSeries.C (lower5 x (weightFin5 w)))
          (lagW3 a) (PowerSeries.C (lower5 x (weightFin5 (lagW3 a))) + PowerSeries.X))
          top4V (PowerSeries.C (lower5 x (weightFin5 top4V)) + z i') := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [z, lower5]
      · rw [update_of_ne hv]
        have hlt := lower4_of_ne_top i' hv
        have hxv := hs_init ⟨Fin.insertNth i' false v, hlt⟩
        have hbg := fill4_initU6_lower f hQ x hA0 hF0 i' v
        rw [fill4_extends _ _ ⟨_, hlt⟩] at hbg
        simp only [LayeredBackground.initial] at hbg
        by_cases hva : v = lagW3 a
        · subst hva
          have hEq : (⟨Fin.insertNth i' false (lagW3 a), hlt⟩ : InitialVertex 4) = M :=
            Subtype.ext hM_low_i'
          simp only [initS, ite_eq_left hEq] at hxv
          rw [update_self, hxv, hbg]
        · have hneM : (⟨Fin.insertNth i' false v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
            hva (insertNth_bool_inj i' false ((congrArg Subtype.val hEq).trans hM_low_i'.symm))
          simp only [initS, hneM, ite_false, add_zero] at hxv
          rw [update_of_ne hva, hxv, hbg]
    rw [hvec, quadric_taylor_two_vars PowerSeries.C hQ_L _
        (by intro h; have := congrFun h a; simp [lagW3, top4V] at this),
      hP_low, hpderiv_low (lagW3 a), hpderiv_low top4V, hquad_map a] at hfi'
    linear_combination hfi'
  have hup_i_b : Fin.insertNth (α := fun _ ↦ Bool) i true (lagW3 b) =
      Fin.insertNth (α := fun _ ↦ Bool) i' false top4V :=
    mobius_insert_up_i a b hab
  have hup_i'_a : Fin.insertNth (α := fun _ ↦ Bool) i' true (lagW3 a) =
      Fin.insertNth (α := fun _ ↦ Bool) i false top4V :=
    mobius_insert_up_i' a b hab
  have hτ_i : (PowerSeries.C B + PowerSeries.C qb * z i') * τ = - PowerSeries.C PbY * z i' := by
    have hfi := hs_face i true
    have hvec : (fun v ↦ s (Fin.insertNth i true v)) =
        update (update (fun w ↦ PowerSeries.C (upper5 x (weightFin5 w)))
          (lagW3 b) (PowerSeries.C (upper5 x (weightFin5 (lagW3 b))) + z i'))
          top4V (PowerSeries.C (upper5 x (weightFin5 top4V)) + τ) := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        have ht : Fin.insertNth i true top4V = top5V :=
          (insertNth_eq_top5_iff i true top4V).mpr ⟨rfl, rfl⟩
        simp [ht, τ, upper5]
      · rw [update_of_ne hv]
        by_cases hvb : v = lagW3 b
        · subst hvb
          rw [update_self, hup_i_b]
          simp [z, upper5, weightFin5_lagW3]
        · rw [update_of_ne hvb]
          rcases AffineSource.upper_weight i ⟨v, hv⟩ with hlt | hw4
          · have hneM : (⟨Fin.insertNth i true v, hlt⟩ : InitialVertex 4) ≠ M := by
              intro hEq; have hMi := congrFun (congrArg Subtype.val hEq) i; simp [M, M_val] at hMi
            have hxv := hs_init ⟨Fin.insertNth i true v, hlt⟩
            simp only [initS, hneM, ite_false, add_zero] at hxv
            have hbg := fill4_initU6_upper f hQ x hA0 hF0 hA1 hF1 i v
            rw [fill4_extends _ _ ⟨_, hlt⟩] at hbg
            simp only [LayeredBackground.initial] at hbg
            rw [hxv, hbg]
          · obtain ⟨j, hj⟩ : ∃ j : Fin 5,
                Fin.insertNth (α := fun _ ↦ Bool) i true v =
                  Fin.insertNth (α := fun _ ↦ Bool) j false top4V :=
              ⟨missCoord (Fin.insertNth i true v), eq_insertNth_missCoord _ hw4⟩
            have hji : j ≠ i := fun hEq ↦ by subst hEq; have := congrFun hj i; simp at this
            have hji' : j ≠ i' := fun hEq ↦ by
              subst hEq; exact hvb (insertNth_bool_inj i true (hj.trans hup_i_b.symm))
            have hx_eq : s (Fin.insertNth j false top4V) = PowerSeries.C (x 4) :=
              sub_eq_zero.mp (hz_other j hji hji')
            rw [hj, hx_eq]
            have hwv3 : weight v = 3 := by
              rw [Cube.CountingCompletion.weight_insertNth] at hw4; simp at hw4; omega
            have hwf : weightFin5 v = 3 := Fin.ext hwv3
            rw [hwf]; rfl
    rw [hvec, quadric_taylor_two_vars PowerSeries.C hQ_L _
        (by intro h; have := congrFun h b; simp [lagW3, top4V] at this),
      hP_up, hpderiv_up (lagW3 b), hpderiv_up top4V, hquad_map b] at hfi
    linear_combination hfi
  have hτ_i' : (PowerSeries.C B + PowerSeries.C qa * z i) * τ = - PowerSeries.C PaY * z i := by
    have hfi' := hs_face i' true
    have hvec : (fun v ↦ s (Fin.insertNth i' true v)) =
        update (update (fun w ↦ PowerSeries.C (upper5 x (weightFin5 w)))
          (lagW3 a) (PowerSeries.C (upper5 x (weightFin5 (lagW3 a))) + z i))
          top4V (PowerSeries.C (upper5 x (weightFin5 top4V)) + τ) := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        have ht : Fin.insertNth i' true top4V = top5V :=
          (insertNth_eq_top5_iff i' true top4V).mpr ⟨rfl, rfl⟩
        simp [ht, τ, upper5]
      · rw [update_of_ne hv]
        by_cases hva : v = lagW3 a
        · subst hva
          rw [update_self, hup_i'_a]
          simp [z, upper5, weightFin5_lagW3]
        · rw [update_of_ne hva]
          rcases AffineSource.upper_weight i' ⟨v, hv⟩ with hlt | hw4
          · have hneM : (⟨Fin.insertNth i' true v, hlt⟩ : InitialVertex 4) ≠ M := by
              intro hEq; have hMi' := congrFun (congrArg Subtype.val hEq) i'; simp [M, M_val] at hMi'
            have hxv := hs_init ⟨Fin.insertNth i' true v, hlt⟩
            simp only [initS, hneM, ite_false, add_zero] at hxv
            have hbg := fill4_initU6_upper f hQ x hA0 hF0 hA1 hF1 i' v
            rw [fill4_extends _ _ ⟨_, hlt⟩] at hbg
            simp only [LayeredBackground.initial] at hbg
            rw [hxv, hbg]
          · obtain ⟨j, hj⟩ : ∃ j : Fin 5,
                Fin.insertNth (α := fun _ ↦ Bool) i' true v =
                  Fin.insertNth (α := fun _ ↦ Bool) j false top4V :=
              ⟨missCoord (Fin.insertNth i' true v), eq_insertNth_missCoord _ hw4⟩
            have hji' : j ≠ i' := fun hEq ↦ by subst hEq; have := congrFun hj i'; simp at this
            have hji : j ≠ i := fun hEq ↦ by
              subst hEq; exact hva (insertNth_bool_inj i' true (hj.trans hup_i'_a.symm))
            have hx_eq : s (Fin.insertNth j false top4V) = PowerSeries.C (x 4) :=
              sub_eq_zero.mp (hz_other j hji hji')
            rw [hj, hx_eq]
            have hwv3 : weight v = 3 := by
              rw [Cube.CountingCompletion.weight_insertNth] at hw4; simp at hw4; omega
            have hwf : weightFin5 v = 3 := Fin.ext hwv3
            rw [hwf]; rfl
    rw [hvec, quadric_taylor_two_vars PowerSeries.C hQ_L _
        (by intro h; have := congrFun h a; simp [lagW3, top4V] at this),
      hP_up, hpderiv_up (lagW3 a), hpderiv_up top4V, hquad_map a] at hfi'
    linear_combination hfi'
  have heq1 :
      (PowerSeries.C (A * B) + PowerSeries.C (qa * B - qb * PaX) * PowerSeries.X) * τ =
        PowerSeries.C (PbY * PaX) * PowerSeries.X := by
    have h1 := congrArg ((PowerSeries.C A + PowerSeries.C qa * PowerSeries.X) * ·) hτ_i
    simp only [map_mul, map_sub] at h1 ⊢
    linear_combination h1 - (PowerSeries.C qb * τ + PowerSeries.C PbY) * hzi'
  have heq2 :
      (PowerSeries.C (A * B) + PowerSeries.C (qb * B - qa * PbX) * PowerSeries.X) * τ =
        PowerSeries.C (PaY * PbX) * PowerSeries.X := by
    have h2 := congrArg ((PowerSeries.C A + PowerSeries.C qb * PowerSeries.X) * ·) hτ_i'
    simp only [map_mul, map_sub] at h2 ⊢
    linear_combination h2 - (PowerSeries.C qa * τ + PowerSeries.C PaY) * hzi
  have hc1 := congrArg (PowerSeries.coeff 1) heq1
  simp only [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc,
    PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff, hτ0,
    mul_zero, add_zero, PowerSeries.coeff_X, ↓reduceIte, mul_one] at hc1
  have hτ1_ne : PowerSeries.coeff 1 τ ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hc1
    exact mul_ne_zero hPbY_ne hPaX_ne hc1.symm
  have hc2_1 := congrArg (PowerSeries.coeff 2) heq1
  have hc2_2 := congrArg (PowerSeries.coeff 2) heq2
  simp only [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc,
    PowerSeries.coeff_succ_X_mul 1, PowerSeries.coeff_X,
    ite_eq_right (by decide : (2 : ℕ) ≠ 1), mul_zero] at hc2_1 hc2_2
  have hdiff : (qa * B - qb * PaX - (qb * B - qa * PbX)) * PowerSeries.coeff 1 τ = 0 := by
    linear_combination hc2_1 - hc2_2
  have h0 := (mul_eq_zero.mp hdiff).resolve_right hτ1_ne
  linear_combination h0

private theorem exact_upper_mobius_poly [Infinite K] [Infinite L] (toL : R4 K →+* L)
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (a b : Fin 4) (hab : a < b)
    (hD : toL (centreD P) ≠ 0) (hE : toL (centreE P) ≠ 0)
    (hΔ0 : toL (centreDelta0 P) ≠ 0)
    (hNa : toL (numN P (layerGrad P (lagW3 a))) ≠ 0)
    (hNb' : toL (numN' P (layerGrad P (lagW3 b))) ≠ 0) :
    toL (centreE P * centreD P * C (rCoeff P a - rCoeff P b)) =
      toL (C (rCoeff P b) * numN P (layerGrad P (lagW3 a)) -
        C (rCoeff P a) * numN P (layerGrad P (lagW3 b))) := by
  let f : K →+* L := toL.comp C
  let x : Fin 6 → L :=
    ![toL (centrePsiNum P) / toL (centreD P),
      toL (X 0), toL (X 1), toL (X 2), toL (X 3),
      toL (centrePhiNum P) / toL (centreE P)]
  have hlow_eq (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
      eval₂ f (lower5 x) G = toL (numN P G) / toL (centreD P) := by
    have hsplit := totalDegree_le_one_eq_add_C_mul_X hG
    have htail :
        eval₂ f (lower5 x) (rename Fin.succ (eval₂ C (Fin.cons 0 X) G)) =
          toL (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) := by
      rw [eval₂_rename]
      have hL : eval₂ f (lower5 x ∘ Fin.succ) (eval₂ C (Fin.cons 0 X) G) =
          eval₂ ((eval₂Hom f (lower5 x ∘ Fin.succ)).comp C)
            (eval₂Hom f (lower5 x ∘ Fin.succ) ∘ Fin.cons 0 X) G :=
        hom_eval₂ G C (eval₂Hom f (lower5 x ∘ Fin.succ)) (Fin.cons 0 X)
      have hR : toL (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) =
          eval₂ f (toL ∘ (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K)) G :=
        hom_eval₂ G C toL _
      rw [hL, hR]
      congr 1
      · ext c; simp
      · funext i
        fin_cases i
        · change eval₂ f (lower5 x ∘ Fin.succ) 0 = toL 0; simp
        · change eval₂ f (lower5 x ∘ Fin.succ) (X 0) = toL (X 0); simp [lower5, x]
        · change eval₂ f (lower5 x ∘ Fin.succ) (X 1) = toL (X 1); simp [lower5, x]
        · change eval₂ f (lower5 x ∘ Fin.succ) (X 2) = toL (X 2); simp [lower5, x]
        · change eval₂ f (lower5 x ∘ Fin.succ) (X 3) = toL (X 3); simp [lower5, x]
    conv_lhs => rw [hsplit]
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, htail]
    have hx0 : lower5 x 0 = toL (centrePsiNum P) / toL (centreD P) := rfl
    rw [hx0]
    simp only [numN, map_add, map_mul, f, RingHom.comp_apply]
    field_simp [hD]
  have hup_eq (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
      eval₂ f (upper5 x) G = toL (numN' P G) / toL (centreE P) := by
    have hsplit := totalDegree_le_one_eq_add_C_mul_X_last hG
    have htail :
        eval₂ f (upper5 x) (rename Fin.castSucc (eval₂ C (Fin.snoc X 0) G)) =
          toL (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) := by
      rw [eval₂_rename]
      have hL : eval₂ f (upper5 x ∘ Fin.castSucc) (eval₂ C (Fin.snoc X 0) G) =
          eval₂ ((eval₂Hom f (upper5 x ∘ Fin.castSucc)).comp C)
            (eval₂Hom f (upper5 x ∘ Fin.castSucc) ∘ Fin.snoc X 0) G :=
        hom_eval₂ G C (eval₂Hom f (upper5 x ∘ Fin.castSucc)) (Fin.snoc X 0)
      have hR : toL (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) =
          eval₂ f (toL ∘ (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K)) G :=
        hom_eval₂ G C toL _
      rw [hL, hR]
      congr 1
      · ext c; simp
      · funext i
        fin_cases i
        · change eval₂ f (upper5 x ∘ Fin.castSucc) (X 0) = toL (X 0); simp [upper5, x]
        · change eval₂ f (upper5 x ∘ Fin.castSucc) (X 1) = toL (X 1); simp [upper5, x]
        · change eval₂ f (upper5 x ∘ Fin.castSucc) (X 2) = toL (X 2); simp [upper5, x]
        · change eval₂ f (upper5 x ∘ Fin.castSucc) (X 3) = toL (X 3); simp [upper5, x]
        · change eval₂ f (upper5 x ∘ Fin.castSucc) 0 = toL 0; simp
    conv_lhs => rw [hsplit]
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, htail]
    have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
    rw [hlast]
    have hx4 : upper5 x 4 = toL (centrePhiNum P) / toL (centreE P) := rfl
    rw [hx4]
    simp only [numN', map_add, map_mul, f, RingHom.comp_apply]
    field_simp [hE]
  have hmid_low (p : MvPolynomial (Fin 3) K) :
      eval₂ f (lower5 x) (rename midToFin5 p) = toL (rename Fin.castSucc p) := by
    rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  have hmid_up (p : MvPolynomial (Fin 3) K) :
      eval₂ f (upper5 x) (rename midToFin5 p) = toL (rename Fin.succ p) := by
    rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  have hF0 : eval₂ f (lower5 x) (layerPoly P) = 0 := by
    rw [layerPoly_eq_decomp hQ]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hmid_low]
    have hx0 : lower5 x 0 = toL (centrePsiNum P) / toL (centreD P) := rfl
    have hx4 : lower5 x 4 = toL (X 3) := rfl
    rw [hx0, hx4]
    simp only [centrePsiNum, map_neg, map_add, map_mul, f, RingHom.comp_apply]
    field_simp [hD]
    simp only [centreD, map_add, map_mul]
    ring
  have hF1 : eval₂ f (upper5 x) (layerPoly P) = 0 := by
    rw [layerPoly_eq_decomp hQ]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hmid_up]
    have hx0 : upper5 x 0 = toL (X 0) := rfl
    have hx4 : upper5 x 4 = toL (centrePhiNum P) / toL (centreE P) := rfl
    rw [hx0, hx4]
    simp only [centrePhiNum, map_neg, map_add, map_mul, f, RingHom.comp_apply]
    field_simp [hE]
    simp only [centreE, map_add, map_mul]
    ring
  have hA0 : eval₂ f (lower5 x) (layerGrad P top4V) ≠ 0 := by
    rw [hlow_eq _ (totalDegree_layerGrad_le hQ top4V), numN_top4V hQ, map_neg]
    exact div_ne_zero (neg_ne_zero.mpr hΔ0) hD
  have hB_eq : eval₂ f (upper5 x) (layerGrad P top4V) = toL (centreE P) := by
    rw [hup_eq _ (totalDegree_layerGrad_le hQ top4V), numN'_top4V hQ, map_pow, sq,
      mul_div_cancel_right₀ _ hE]
  have hA1 : eval₂ f (upper5 x) (layerGrad P top4V) ≠ 0 := by rw [hB_eq]; exact hE
  have hPaX_ne : eval₂ f (lower5 x) (layerGrad P (lagW3 a)) ≠ 0 := by
    rw [hlow_eq _ (totalDegree_layerGrad_le hQ (lagW3 a))]; exact div_ne_zero hNa hD
  have hPbY_ne : eval₂ f (upper5 x) (layerGrad P (lagW3 b)) ≠ 0 := by
    rw [hup_eq _ (totalDegree_layerGrad_le hQ (lagW3 b))]; exact div_ne_zero hNb' hE
  have hmob := exact_upper_mobius_abstract f hQ hc x hA0 hF0 hA1 hF1 a b hab hPaX_ne hPbY_ne
  rw [hB_eq, hlow_eq _ (totalDegree_layerGrad_le hQ (lagW3 a)),
    hlow_eq _ (totalDegree_layerGrad_le hQ (lagW3 b))] at hmob
  simp only [map_sub, map_mul]
  simp only [f, RingHom.comp_apply] at hmob
  field_simp [hD] at hmob
  linear_combination hmob

end OverFieldL

end FirstJetAbstract

section FirstJetAndMobius

variable {K : Type*} [Field K]

private def centreTuple6 (P : MvPolynomial (Vertex 4) K) : Fin 6 → FF4 K :=
  ![centrePsi P, toFF4 (X 0), toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), centrePhi P]

private theorem lower5_centreTuple6 (P : MvPolynomial (Vertex 4) K) :
    lower5 (centreTuple6 P) = lowerTuple P := by
  funext i; fin_cases i <;> rfl

private theorem upper5_centreTuple6 (P : MvPolynomial (Vertex 4) K) :
    upper5 (centreTuple6 P) = upperTuple P := by
  funext i; fin_cases i <;> rfl

private theorem eval_lowerTuple_top4V_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hΔ : layerDisc P ≠ 0) :
    eval₂ constFF4 (lowerTuple P) (layerGrad P top4V) ≠ 0 := by
  rw [eval_lowerTuple_eq_numN_div hΔ (totalDegree_layerGrad_le hQ top4V), numN_top4V hQ, map_neg]
  exact div_ne_zero (neg_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr (centreDelta0_ne_zero hΔ)))
    ((toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ))

private theorem eval_upperTuple_top4V_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hΔ : layerDisc P ≠ 0) :
    eval₂ constFF4 (upperTuple P) (layerGrad P top4V) ≠ 0 := by
  rw [eval_upperTuple_eq_numN'_div hΔ (totalDegree_layerGrad_le hQ top4V), numN'_top4V hQ, map_pow]
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  exact div_ne_zero (pow_ne_zero 2 hE) hE

private theorem layerShift_gNormL {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (v : Vertex 4) :
    layerShift hΔ (gNormL constFF4 P (centreTuple6 P) v) =
      hNormL constFF4 P (centreTuple6 P) v := by
  simp only [gNormL, hNormL, lower5_centreTuple6, upper5_centreTuple6,
    map_div₀, layerShift_eval_lowerTuple]

variable [Infinite K]

/-- Uniform insertion/deletion identity on `centreTuple6 P`. -/
private theorem hNormL_eq_lagW3_mul_gNormL {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (v : Vertex 4) (hv : weight v ≤ 2) (n : Fin 4) (hvn : v n = false) :
    hNormL constFF4 P (centreTuple6 P) v =
      hNormL constFF4 P (centreTuple6 P) (lagW3 n) *
        gNormL constFF4 P (centreTuple6 P) (insert4V n v) := by
  have : Infinite (FF4 K) :=
    Infinite.of_injective (constFF4 (K := K)) (RingHom.injective (constFF4 (K := K)))
  let M_val : Vertex 5 := Fin.insertNth n.castSucc true v
  have hMlt : weight M_val < 4 := by
    simp only [M_val, Cube.CountingCompletion.weight_insertNth]; simp; omega
  let M : InitialVertex 4 := ⟨M_val, hMlt⟩
  have heq := cJetL_eq constFF4 hQ hc (centreTuple6 P)
    (by rw [lower5_centreTuple6]; exact eval_lowerTuple_top4V_ne_zero hQ hΔ)
    (by rw [lower5_centreTuple6]; exact eval_layerPoly_lowerTuple hQ hΔ)
    (by rw [upper5_centreTuple6]; exact eval_upperTuple_top4V_ne_zero hQ hΔ)
    (by rw [upper5_centreTuple6]; exact eval_layerPoly_upperTuple hQ hΔ)
    M n.castSucc n.succ
  have hM_c : M.val n.castSucc = true := by simp [M, M_val]
  have hM_s : M.val n.succ = false := fin_insertNth_castSucc_succ_eq v n hvn
  have hdel_c : delCoord n.castSucc M.val = v := by funext k; simp [delCoord, M, M_val]
  have hdel_s : delCoord n.succ M.val = insert4V n v :=
    delCoord_succ_insertNth_castSucc v n hvn
  have hterm_c :
      ∑ k : Fin 4,
          (if M.val (Fin.succAbove n.castSucc k) = false then
            hNormL constFF4 P (centreTuple6 P) (lagW3 k) *
              gNormL constFF4 P (centreTuple6 P) (delCoord (Fin.succAbove n.castSucc k) M.val)
          else 0) =
        hNormL constFF4 P (centreTuple6 P) (lagW3 n) *
          gNormL constFF4 P (centreTuple6 P) (insert4V n v) +
        ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.castSucc k) = false then
            hNormL constFF4 P (centreTuple6 P) (lagW3 k) *
              gNormL constFF4 P (centreTuple6 P) (delCoord (Fin.succAbove n.castSucc k) M.val)
          else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    congr 1
    rw [succAbove_castSucc_self n, ite_eq_left hM_s, hdel_s]
  have hterm_s :
      ∑ k : Fin 4,
          (if M.val (Fin.succAbove n.succ k) = false then
            hNormL constFF4 P (centreTuple6 P) (lagW3 k) *
              gNormL constFF4 P (centreTuple6 P) (delCoord (Fin.succAbove n.succ k) M.val)
          else 0) =
        ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.succ k) = false then
            hNormL constFF4 P (centreTuple6 P) (lagW3 k) *
              gNormL constFF4 P (centreTuple6 P) (delCoord (Fin.succAbove n.succ k) M.val)
          else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    rw [succAbove_succ_self n, hM_c]; simp
  have hsame :
      ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.castSucc k) = false then
            hNormL constFF4 P (centreTuple6 P) (lagW3 k) *
              gNormL constFF4 P (centreTuple6 P) (delCoord (Fin.succAbove n.castSucc k) M.val)
          else 0) =
        ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.succ k) = false then
            hNormL constFF4 P (centreTuple6 P) (lagW3 k) *
              gNormL constFF4 P (centreTuple6 P) (delCoord (Fin.succAbove n.succ k) M.val)
          else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [succAbove_castSucc_eq_succ n k (Finset.mem_erase.mp hk).1]
  simp only [cJetL, hM_c, hM_s, ite_true, hdel_c, hterm_c, hterm_s, hsame] at heq
  simp only [Bool.false_eq_true, ite_false, neg_zero, zero_add] at heq
  linear_combination -heq

/-- Generic nonvanishing of all 32 layered gradients (all `N_v ≠ 0` and `N'_v ≠ 0`) on the
dominant branch `layerDisc P ≠ 0`. -/
theorem numN_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (v : Vertex 4) :
    numN P (layerGrad P v) ≠ 0 := by
  have hA0 : eval₂ constFF4 (lowerTuple P) (layerGrad P top4V) ≠ 0 :=
    eval_lowerTuple_top4V_ne_zero hQ hΔ
  have hA1 : eval₂ constFF4 (upperTuple P) (layerGrad P top4V) ≠ 0 :=
    eval_upperTuple_top4V_ne_zero hQ hΔ
  have hg_iff (w : Vertex 4) :
      gNormL constFF4 P (centreTuple6 P) w ≠ 0 ↔ numN P (layerGrad P w) ≠ 0 := by
    rw [gNormL, lower5_centreTuple6,
      eval_lowerTuple_eq_numN_div hΔ (totalDegree_layerGrad_le hQ w)]
    have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
    simp [hA0, hD, toFF4_eq_zero_iff]
  have hgh (w : Vertex 4) :
      hNormL constFF4 P (centreTuple6 P) w ≠ 0 ↔ gNormL constFF4 P (centreTuple6 P) w ≠ 0 := by
    rw [← layerShift_gNormL hΔ w]
    exact not_congr ⟨fun h ↦ (layerShift hΔ).injective (by rw [h, map_zero]),
      fun h ↦ by rw [h, map_zero]⟩
  have hbot : hNormL constFF4 P (centreTuple6 P) bot4V ≠ 0 := by
    rw [hNormL, upper5_centreTuple6,
      eval_upperTuple_eq_numN'_div hΔ (totalDegree_layerGrad_le hQ bot4V),
      numN'_bot4V hQ, map_neg]
    exact div_ne_zero
      (div_ne_zero (neg_ne_zero.mpr ((toFF4_ne_zero_iff _).mpr (centreDelta1_ne_zero hΔ)))
        ((toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ))) hA1
  have hsingle (n : Fin 4) : gNormL constFF4 P (centreTuple6 P) (single4V n) ≠ 0 := by
    have heq := hNormL_eq_lagW3_mul_gNormL hQ hc hΔ bot4V (by decide) n rfl
    rw [insert4V_bot4V] at heq
    intro h0; rw [h0, mul_zero] at heq; exact hbot heq
  have hlag_h (n : Fin 4) : hNormL constFF4 P (centreTuple6 P) (lagW3 n) ≠ 0 := by
    have heq := hNormL_eq_lagW3_mul_gNormL hQ hc hΔ bot4V (by decide) n rfl
    intro h0; rw [h0, zero_mul] at heq; exact hbot heq
  have hlag_g (n : Fin 4) : gNormL constFF4 P (centreTuple6 P) (lagW3 n) ≠ 0 :=
    (hgh (lagW3 n)).mp (hlag_h n)
  have hsingle_h (n : Fin 4) : hNormL constFF4 P (centreTuple6 P) (single4V n) ≠ 0 :=
    (hgh (single4V n)).mpr (hsingle n)
  rw [← hg_iff]
  have hle := Cube.CountingCompletion.weight_le v
  rcases Nat.le_succ_iff.mp hle with hle3 | hw4
  · rcases Nat.le_succ_iff.mp hle3 with hle2 | hw3
    · rcases Nat.le_succ_iff.mp hle2 with hle1 | hw2
      · rcases Nat.le_succ_iff.mp hle1 with hw0 | hw1
        · have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext (Nat.eq_zero_of_le_zero hw0))
          subst hv0; exact (hgh bot4V).mp hbot
        · obtain ⟨n, rfl⟩ := exists_single4V_of_weight_one v hw1
          exact hsingle n
      · obtain ⟨i, j, hij, rfl⟩ := exists_pair_of_weight_two v hw2
        have hif : single4V i j = false := by simp [single4V, bot4V, hij.symm]
        have heq := hNormL_eq_lagW3_mul_gNormL hQ hc hΔ (single4V i)
          (by rw [weight_single4V]; omega) j hif
        intro h0; rw [h0, mul_zero] at heq; exact hsingle_h i heq
    · obtain ⟨n, rfl⟩ := exists_lagW3_of_weight_three v hw3
      exact hlag_g n
  · have hv4 : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw4)
    subst hv4
    rw [gNormL, lower5_centreTuple6, div_self hA0]
    exact one_ne_zero

theorem numN'_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (v : Vertex 4) :
    numN' P (layerGrad P v) ≠ 0 :=
  mt (numN_eq_zero_iff_numN'_eq_zero hΔ (totalDegree_layerGrad_le hQ v)).mpr (numN_ne_zero hQ hc hΔ v)

/-- All 32 bilinear first-jet identities in cleared numerator form in `R4 K`:
`N'_v * N_{n} = -Δ^σ * N_{v ∪ {n}}` for every `v` and `n` with `v n = false`. -/
theorem numN_first_jet {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    numN' P (layerGrad P v) * numN P (layerGrad P (single4V n)) =
      - centreDelta1 P * numN P (layerGrad P (insert4V n v)) := by
  have hA0 : eval₂ constFF4 (lowerTuple P) (layerGrad P top4V) ≠ 0 :=
    eval_lowerTuple_top4V_ne_zero hQ hΔ
  have hnorm :
      hNormL constFF4 P (centreTuple6 P) v * gNormL constFF4 P (centreTuple6 P) (single4V n) =
        hNormL constFF4 P (centreTuple6 P) bot4V *
          gNormL constFF4 P (centreTuple6 P) (insert4V n v) := by
    have hbot_n := hNormL_eq_lagW3_mul_gNormL hQ hc hΔ bot4V (by decide) n rfl
    rw [insert4V_bot4V] at hbot_n
    by_cases hw3 : weight v ≤ 2
    · have hv_n := hNormL_eq_lagW3_mul_gNormL hQ hc hΔ v hw3 n hvn
      rw [hv_n, hbot_n]; ring
    · have hvl : v = lagW3 n := eq_lagW3_of_not_le_two v n hvn hw3
      subst hvl
      have hgtop : gNormL constFF4 P (centreTuple6 P) top4V = 1 := by
        rw [gNormL, lower5_centreTuple6, div_self hA0]
      rw [insert4V_lagW3, hbot_n, hgtop, mul_one]
  have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  simp only [hNormL, gNormL, upper5_centreTuple6, lower5_centreTuple6,
    eval_upperTuple_eq_numN'_div hΔ (totalDegree_layerGrad_le hQ _),
    eval_lowerTuple_eq_numN_div hΔ (totalDegree_layerGrad_le hQ _),
    numN'_bot4V hQ, map_neg] at hnorm
  have hff :
      toFF4 (numN' P (layerGrad P v) * numN P (layerGrad P (single4V n))) =
        toFF4 (- centreDelta1 P * numN P (layerGrad P (insert4V n v))) := by
    simp only [map_mul, map_neg]
    have hA0n : toFF4 (numN P (layerGrad P top4V)) ≠ 0 :=
      (toFF4_ne_zero_iff _).mpr (numN_ne_zero hQ hc hΔ top4V)
    have hA1n : toFF4 (numN' P (layerGrad P top4V)) ≠ 0 :=
      (toFF4_ne_zero_iff _).mpr (numN'_ne_zero hQ hc hΔ top4V)
    field_simp [hD, hE, hA0n, hA1n] at hnorm
    linear_combination hnorm
  exact toFF4_injective hff

/-- Complementary numerator identity: `N_n * N'_{T\n} = Δ * Δ^σ`. -/
theorem numN_complementary {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (n : Fin 4) :
    numN P (layerGrad P (single4V n)) * numN' P (layerGrad P (lagW3 n)) =
      centreDelta0 P * centreDelta1 P := by
  have h := numN_first_jet hQ hc hΔ (lagW3 n) n (lagW3_apply_self n)
  rw [insert4V_lagW3, numN_top4V hQ] at h
  linear_combination h

/-- Singleton numerator ratio is `layerShift`-invariant: `N'_i * N_j = N'_j * N_i`. -/
theorem numN_singleton_ratio_inv {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (i j : Fin 4) :
    numN' P (layerGrad P (single4V i)) * numN P (layerGrad P (single4V j)) =
      numN' P (layerGrad P (single4V j)) * numN P (layerGrad P (single4V i)) := by
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, Ne.symm hij])
    have h2 := numN_first_jet hQ hc hΔ (single4V j) i (by simp [single4V, bot4V, hij])
    rw [h1, h2, insert4V_single4V_comm i j]

/-- Ratio form of singleton shift invariance in `FF4 K`:
`layerShift (N_i / N_j) = N_i / N_j`. -/
theorem layerShift_singleton_ratio {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (i j : Fin 4) :
    layerShift hΔ (toFF4 (numN P (layerGrad P (single4V i))) /
        toFF4 (numN P (layerGrad P (single4V j)))) =
      toFF4 (numN P (layerGrad P (single4V i))) /
        toFF4 (numN P (layerGrad P (single4V j))) := by
  have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hNj : toFF4 (numN P (layerGrad P (single4V j))) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (numN_ne_zero hQ hc hΔ (single4V j))
  have hNj' : toFF4 (numN' P (layerGrad P (single4V j))) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (numN'_ne_zero hQ hc hΔ (single4V j))
  have hrew :
      toFF4 (numN P (layerGrad P (single4V i))) / toFF4 (numN P (layerGrad P (single4V j))) =
        (toFF4 (numN P (layerGrad P (single4V i))) / toFF4 (centreD P)) /
          (toFF4 (numN P (layerGrad P (single4V j))) / toFF4 (centreD P)) := by
    field_simp [hD, hNj]
  rw [hrew, map_div₀,
    layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ (single4V i)),
    layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ (single4V j))]
  have hinv := congrArg (toFF4 (K := K)) (numN_singleton_ratio_inv hQ hc hΔ i j)
  simp only [map_mul] at hinv
  field_simp [hD, hE, hNj, hNj']
  linear_combination hinv

/-- Exact upper two-face Möbius identity (Lemma 2 of `o1-irreducible-discriminant-exclusion.md`):
`E * D * (q_a - q_b) = q_b * N_{lagW3 a} - q_a * N_{lagW3 b}` in `R4 K`. -/
theorem exact_upper_mobius {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    (a b : Fin 4) :
    centreE P * centreD P * C (rCoeff P a - rCoeff P b) =
      C (rCoeff P b) * numN P (layerGrad P (lagW3 a)) -
        C (rCoeff P a) * numN P (layerGrad P (lagW3 b)) := by
  suffices hlt : ∀ a b : Fin 4, a < b →
      centreE P * centreD P * C (rCoeff P a - rCoeff P b) =
        C (rCoeff P b) * numN P (layerGrad P (lagW3 a)) -
          C (rCoeff P a) * numN P (layerGrad P (lagW3 b)) by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt a b hab
    · simp
    · have h := hlt b a hba
      simp only [map_sub] at h ⊢
      linear_combination -h
  intro a b hab
  have : Infinite (FF4 K) :=
    Infinite.of_injective (constFF4 (K := K)) (RingHom.injective (constFF4 (K := K)))
  exact toFF4_injective (exact_upper_mobius_poly toFF4 hQ hc a b hab
    ((toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ))
    ((toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ))
    ((toFF4_ne_zero_iff _).mpr (centreDelta0_ne_zero hΔ))
    ((toFF4_ne_zero_iff _).mpr (numN_ne_zero hQ hc hΔ (lagW3 a)))
    ((toFF4_ne_zero_iff _).mpr (numN'_ne_zero hQ hc hΔ (lagW3 b))))

/-- Exact lower two-face Möbius identity, obtained by applying `exact_upper_mobius` to
`complementPoly P` using `hcRev`:
`D * E * (p_a - p_b) = p_b * N'_{single4V a} - p_a * N'_{single4V b}` in `R4 K`. -/
theorem exact_lower_mobius {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hcRev : Consistent5 (polyFn (complementPoly P))) (hΔ : layerDisc P ≠ 0)
    (a b : Fin 4) :
    centreD P * centreE P * C (pCoeff P a - pCoeff P b) =
      C (pCoeff P b) * numN' P (layerGrad P (single4V a)) -
        C (pCoeff P a) * numN' P (layerGrad P (single4V b)) := by
  have hΔ' : layerDisc (complementPoly P) ≠ 0 := by
    rw [layerDisc_complementPoly]
    intro h0
    exact hΔ ((rename_eq_zero_iff_of_injective (layerDisc P) Fin.rev_injective).mp h0)
  have h := congrArg (rename (Fin.rev : Fin 4 → Fin 4))
    (exact_upper_mobius (isQuadric_complementPoly hQ) hcRev hΔ' a b)
  simp only [centreE_complementPoly, centreD_complementPoly, rCoeff_complementPoly,
    layerGrad_complementPoly, vertexComplement_lagW3, numN_complementPoly,
    map_sub, map_mul, rename_C, rename_rename] at h
  have hid : (Fin.rev : Fin 4 → Fin 4) ∘ Fin.rev = id := by funext k; exact Fin.rev_rev k
  simp only [hid, rename_id, AlgHom.id_apply] at h
  simpa only [map_sub] using h

end FirstJetAndMobius

end IntegrableSystems.BHCC.Quadric
