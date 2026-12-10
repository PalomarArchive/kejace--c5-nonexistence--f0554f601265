/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR2
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroMoves
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Unconditional R2 Exclusion (`World2S2ZW3ZeroR2Close`)

Supplies the complete local-algebra bridge for arbitrary onto faces and rank-14 symmetric links
(Astra audit §5) purely via graded formal power series and Bézout elimination over `FractionRing`,
without assuming `g ≠ 0` or a four-private-lag chart:
1. Arbitrary-onto local unit: at any regular layered point where face `c` has surjective Jacobian,
   the common factor `G c` of the reduced cleared pair `(hatA, hatB)` is nonzero at `baseInit x`.
2. Rank-14 L1 nonvanishing: on each adjacent swap locus `Δ_(pair, pair+1)` where a face has
   restricted rank 14, `(hatA, hatB)` cannot both vanish on `Δ_(pair, pair+1)`.
3. Arbitrary-order transfer + `r2_onto` + `r2_full_closure` + `RegCascade.reg_false_of_order`
   yields unconditional `false_of_w3Zero_R2` and `false_of_isGlobalR2`.
-/

set_option maxHeartbeats 800000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open MvPolynomial Matrix IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T (upLimB)
open IntegrableSystems.BHCC.RegCascade (Ser linForm)

variable {K : Type*} [Field K]

/-! ## Section 1: Graded Formal Power Series and Formal Inversion -/

section GradedSeries

variable {σ τ α : Type*}

/-- A formal power series `f ∈ MvPolynomial σ K ⟦X⟧` is graded if its `n`-th coefficient is
homogeneous of total degree `n`. -/
def IsGraded (f : Ser σ K) : Prop :=
  ∀ n : ℕ, (PowerSeries.coeff n f).IsHomogeneous n

theorem isGraded_zero : IsGraded (0 : Ser σ K) := fun n ↦ by
  simp [MvPolynomial.isHomogeneous_zero]

theorem isGraded_one : IsGraded (1 : Ser σ K) := fun n ↦ by
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; exact MvPolynomial.isHomogeneous_one σ K
  · exact MvPolynomial.isHomogeneous_zero σ K n

theorem isGraded_C_C (c : K) : IsGraded (PowerSeries.C (C c : MvPolynomial σ K)) := fun n ↦ by
  rw [PowerSeries.coeff_C]
  split_ifs with h
  · subst h; exact MvPolynomial.isHomogeneous_C σ c
  · exact MvPolynomial.isHomogeneous_zero σ K n

private theorem coeff_C_mul_X (p : MvPolynomial σ K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C p * PowerSeries.X) = if n = 1 then p else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> simp

theorem isGraded_C_X_mul_X (v : σ) :
    IsGraded (PowerSeries.C (X v : MvPolynomial σ K) * PowerSeries.X) := fun n ↦ by
  rw [coeff_C_mul_X]
  split_ifs with h
  · subst h; exact MvPolynomial.isHomogeneous_X K v
  · exact MvPolynomial.isHomogeneous_zero σ K n

theorem isGraded_C_lin_mul_X {P : MvPolynomial σ K} (hP : P.IsHomogeneous 1) :
    IsGraded (PowerSeries.C P * PowerSeries.X) := fun n ↦ by
  rw [coeff_C_mul_X]
  split_ifs with h
  · subst h; exact hP
  · exact MvPolynomial.isHomogeneous_zero σ K n

theorem isGraded_add {f g : Ser σ K} (hf : IsGraded f) (hg : IsGraded g) :
    IsGraded (f + g) := fun n ↦ by
  rw [map_add]; exact (hf n).add (hg n)

theorem isGraded_neg {f : Ser σ K} (hf : IsGraded f) : IsGraded (-f) := fun n ↦ by
  rw [map_neg]; exact (hf n).neg

theorem isGraded_sub {f g : Ser σ K} (hf : IsGraded f) (hg : IsGraded g) :
    IsGraded (f - g) := by
  rw [sub_eq_add_neg]; exact isGraded_add hf (isGraded_neg hg)

theorem isGraded_mul {f g : Ser σ K} (hf : IsGraded f) (hg : IsGraded g) :
    IsGraded (f * g) := fun n ↦ by
  rw [PowerSeries.coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hsum]
  exact (hf p.1).mul (hg p.2)

theorem isGraded_pow {f : Ser σ K} (hf : IsGraded f) (k : ℕ) : IsGraded (f ^ k) := by
  induction k with
  | zero => simpa using isGraded_one
  | succ k ih => rw [pow_succ]; exact isGraded_mul ih hf

theorem isGraded_aeval {F : α → Ser σ K} (hF : ∀ a, IsGraded (F a)) (P : MvPolynomial α K) :
    IsGraded (aeval F P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    exact isGraded_C_C c
  | add p q hp hq => rw [map_add]; exact isGraded_add hp hq
  | mul_X p a ih => rw [map_mul, aeval_X]; exact isGraded_mul ih (hF a)

theorem isGraded_eval₂_C {F : α → Ser σ K} (hF : ∀ a, IsGraded (F a)) (P : MvPolynomial α K) :
    IsGraded (eval₂ (PowerSeries.C.comp (C : K →+* MvPolynomial σ K)) F P) := by
  have heq : eval₂ (PowerSeries.C.comp (C : K →+* MvPolynomial σ K)) F P = aeval F P := by
    rw [aeval_def]
    congr 1
    ext c
    simp [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [heq]; exact isGraded_aeval hF P

theorem isGraded_invOfUnit {f : Ser σ K} (hf : IsGraded f) {a₀ : K} (ha₀ : a₀ ≠ 0)
    (h0 : PowerSeries.constantCoeff f = C a₀) :
    IsGraded (PowerSeries.invOfUnit f
      (Units.map (C : K →+* MvPolynomial σ K).toMonoidHom (Units.mk0 a₀ ha₀))) := by
  set g := PowerSeries.invOfUnit f
    (Units.map (C : K →+* MvPolynomial σ K).toMonoidHom (Units.mk0 a₀ ha₀))
  have hmul : f * g = 1 := PowerSeries.mul_invOfUnit f _ (by simpa using h0)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    cases n with
    | zero =>
      simp only [Nat.succ_eq_add_one, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one,
        ↓reduceIte, h0] at hc
      have hg0 : PowerSeries.constantCoeff g = C a₀⁻¹ := by
        have h1 : C a₀ * (PowerSeries.constantCoeff g - C a₀⁻¹) = 0 := by
          rw [mul_sub, hc, ← map_mul, mul_inv_cancel₀ ha₀, map_one, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by simp [ha₀]))
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0]
      exact MvPolynomial.isHomogeneous_C σ a₀⁻¹
    | succ m =>
      rw [Finset.sum_range_succ'] at hc
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, h0,
        PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte] at hc
      have hrest : (∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) g).IsHomogeneous (m + 1) := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        have hlt : m + 1 - (k + 1) < m + 1 := by omega
        convert (hf (k + 1)).mul (ih (m + 1 - (k + 1)) hlt) using 1
        omega
      have hg_eq : PowerSeries.coeff (m + 1) g =
          C a₀⁻¹ * (-(∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) g)) := by
        have h2 : C a₀ * PowerSeries.coeff (m + 1) g =
            -(∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) g) := by
          linear_combination hc
        calc
          PowerSeries.coeff (m + 1) g = C (a₀⁻¹ * a₀) * PowerSeries.coeff (m + 1) g := by
            rw [inv_mul_cancel₀ ha₀, map_one, one_mul]
          _ = C a₀⁻¹ * (C a₀ * PowerSeries.coeff (m + 1) g) := by rw [map_mul, mul_assoc]
          _ = _ := by rw [h2]
      rw [hg_eq]
      exact hrest.neg.C_mul a₀⁻¹

/-- Pullback of a series along a linear change of variables `M : σ → τ → K`. -/
def pullSer [Fintype τ] (M : σ → τ → K) (f : Ser σ K) : Ser τ K :=
  PowerSeries.map (RegCascade.pull M).toRingHom f

theorem coeff_pullSer [Fintype τ] (M : σ → τ → K) (f : Ser σ K) (n : ℕ) :
    PowerSeries.coeff n (pullSer M f) = RegCascade.pull M (PowerSeries.coeff n f) :=
  PowerSeries.coeff_map _ n f

theorem constantCoeff_pullSer [Fintype τ] (M : σ → τ → K) (f : Ser σ K) :
    PowerSeries.constantCoeff (pullSer M f) = RegCascade.pull M (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_pullSer,
    PowerSeries.coeff_zero_eq_constantCoeff]

theorem pullSer_zero [Fintype τ] (M : σ → τ → K) : pullSer M (0 : Ser σ K) = 0 :=
  map_zero (PowerSeries.map (RegCascade.pull M).toRingHom)

theorem pullSer_neg [Fintype τ] (M : σ → τ → K) (f : Ser σ K) :
    pullSer M (-f) = -pullSer M f :=
  map_neg (PowerSeries.map (RegCascade.pull M).toRingHom) f

theorem pullSer_add [Fintype τ] (M : σ → τ → K) (f g : Ser σ K) :
    pullSer M (f + g) = pullSer M f + pullSer M g :=
  map_add (PowerSeries.map (RegCascade.pull M).toRingHom) f g

theorem pullSer_mul [Fintype τ] (M : σ → τ → K) (f g : Ser σ K) :
    pullSer M (f * g) = pullSer M f * pullSer M g :=
  map_mul (PowerSeries.map (RegCascade.pull M).toRingHom) f g

private theorem isHomogeneous_pull_r2 [Fintype τ] (M : σ → τ → K) {P : MvPolynomial σ K} {n : ℕ}
    (hP : P.IsHomogeneous n) : (RegCascade.pull M P).IsHomogeneous n := by
  classical
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hdeg : d.sum (fun _ e ↦ e) = n := by
    simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp hd)
  rw [RegCascade.pull, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hlin (v : σ) : (∑ t : τ, C (M v t) * X t : MvPolynomial τ K).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ ↦ (MvPolynomial.isHomogeneous_X K t).C_mul (M v t)
  have hprod : (d.prod fun v e ↦ (∑ t : τ, C (M v t) * X t : MvPolynomial τ K) ^ e).IsHomogeneous n := by
    rw [← hdeg]
    clear hP hd hdeg P
    induction d using Finsupp.induction with
    | zero => simpa using MvPolynomial.isHomogeneous_one τ K
    | single_add v e d hv he ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x m ↦ (∑ t : τ, C (M x t) * X t : MvPolynomial τ K) ^ m)
          (pow_zero _),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl]
      have hpow : ((∑ t : τ, C (M v t) * X t : MvPolynomial τ K) ^ e).IsHomogeneous e := by
        simpa using (hlin v).pow e
      exact hpow.mul ih
  exact hprod.C_mul (P.coeff d)

theorem isGraded_pullSer [Fintype τ] (M : σ → τ → K) {f : Ser σ K} (hf : IsGraded f) :
    IsGraded (pullSer M f) := fun n ↦ by
  rw [coeff_pullSer]
  exact isHomogeneous_pull_r2 M (hf n)

theorem pullSer_aeval [Fintype τ] (M : σ → τ → K) (F : α → Ser σ K) (P : MvPolynomial α K) :
    pullSer M (aeval F P) = aeval (fun a ↦ pullSer M (F a)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [pullSer, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [pullSer, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p a ih => simp only [pullSer, map_mul, aeval_X] at ih ⊢; rw [ih]

/-- Divisibility of `aeval Z P` by `X ^ k` when `P` is homogeneous of degree `k` and
every `Z v` has zero constant term. -/
theorem X_pow_dvd_aeval_of_isHomogeneous {Z : σ → Ser τ K}
    (hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0)
    {P : MvPolynomial σ K} {k : ℕ} (hP : P.IsHomogeneous k) :
    (PowerSeries.X : Ser τ K) ^ k ∣ aeval Z P := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.dvd_sum fun d hd ↦ ?_
  have hdeg : d.sum (fun _ e ↦ e) = k := by
    simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial]
  refine dvd_mul_of_dvd_right ?_ _
  rw [← hdeg, Finsupp.prod, Finsupp.sum]
  have hdvd (v : σ) : (PowerSeries.X : Ser τ K) ^ (d v) ∣ (Z v) ^ (d v) :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (hZ0 v)) (d v)
  have hprod := Finset.prod_dvd_prod_of_dvd (s := d.support)
    (fun v ↦ (PowerSeries.X : Ser τ K) ^ (d v)) (fun v ↦ (Z v) ^ (d v)) (fun v _ ↦ hdvd v)
  rwa [← Finset.prod_pow_eq_pow_sum]

theorem coeff_aeval_eq_zero_of_lt {Z : σ → Ser τ K}
    (hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0)
    {P : MvPolynomial σ K} {k : ℕ} (hP : P.IsHomogeneous k) {n : ℕ} (hn : n < k) :
    PowerSeries.coeff n (aeval Z P) = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_aeval_of_isHomogeneous hZ0 hP) n hn

/-- If two zero-constant-term series vectors agree strictly below degree `N`, then their evaluations
on any homogeneous polynomial of degree `k ≥ 2` agree at degree `N`. -/
theorem coeff_aeval_eq_of_lt {Z₁ Z₂ : σ → Ser τ K}
    (h10 : ∀ v, PowerSeries.constantCoeff (Z₁ v) = 0)
    (h20 : ∀ v, PowerSeries.constantCoeff (Z₂ v) = 0)
    {N : ℕ} (hagree : ∀ v m, m < N → PowerSeries.coeff m (Z₁ v) = PowerSeries.coeff m (Z₂ v))
    {P : MvPolynomial σ K} {k : ℕ} (hP : P.IsHomogeneous k) (hk : 2 ≤ k) :
    PowerSeries.coeff N (aeval Z₁ P) = PowerSeries.coeff N (aeval Z₂ P) := by
  classical
  have hmul_eq : ∀ {a₁ a₂ b₁ b₂ : Ser τ K} {M : ℕ},
      PowerSeries.constantCoeff a₁ = 0 → PowerSeries.constantCoeff a₂ = 0 →
      PowerSeries.constantCoeff b₁ = 0 → PowerSeries.constantCoeff b₂ = 0 →
      (∀ m < M, PowerSeries.coeff m a₁ = PowerSeries.coeff m a₂) →
      (∀ m < M, PowerSeries.coeff m b₁ = PowerSeries.coeff m b₂) →
      PowerSeries.coeff M (a₁ * b₁) = PowerSeries.coeff M (a₂ * b₂) := by
    intro a₁ a₂ b₁ b₂ M ha1 ha2 hb1 hb2 ha hb
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hsum : p.1 + p.2 = M := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, ha1, ha2, zero_mul, zero_mul]
    · by_cases hp2 : p.2 = 0
      · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hb1, hb2, mul_zero, mul_zero]
      · rw [ha p.1 (by omega), hb p.2 (by omega)]
  have hprod_lt : ∀ (l : List σ) (m : ℕ), m < N →
      PowerSeries.coeff m (l.map Z₁).prod = PowerSeries.coeff m (l.map Z₂).prod := by
    intro l
    induction l with
    | nil => intro m _; simp
    | cons v l ih =>
      intro m hm
      simp only [List.map_cons, List.prod_cons, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [hagree v p.1 (by omega), ih p.2 (by omega)]
  have hprod_ge2 : ∀ (l : List σ), 2 ≤ l.length →
      PowerSeries.coeff N (l.map Z₁).prod = PowerSeries.coeff N (l.map Z₂).prod := by
    intro l hl
    match l with
    | [] => simp at hl
    | [_] => simp at hl
    | v :: w :: rest =>
      simp only [List.map_cons, List.prod_cons]
      refine hmul_eq (h10 v) (h20 v) ?_ ?_ (hagree v) (hprod_lt (w :: rest))
      · simp [map_mul, h10 w]
      · simp [map_mul, h20 w]
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.sum (fun _ e ↦ e) = k := by
    simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1
  -- Express `d.prod (fun v e ↦ Z v ^ e)` as a list product of length `k ≥ 2`.
  have hex : ∀ (k' : ℕ), d.sum (fun _ e ↦ e) = k' → ∃ l : List σ, l.length = k' ∧
      d.prod (fun v e ↦ (Z₁ v) ^ e) = (l.map Z₁).prod ∧
      d.prod (fun v e ↦ (Z₂ v) ^ e) = (l.map Z₂).prod := by
    clear hP hd P hk hdeg k
    induction d using Finsupp.induction with
    | zero =>
      intro k' hk'; simp at hk'; subst hk'; exact ⟨[], rfl, by simp, by simp⟩
    | single_add v e d hv he ih =>
      intro k' hk'
      have hsum : e + d.sum (fun _ n ↦ n) = k' := by
        simpa [Finsupp.sum_add_index', Finsupp.sum_single_index] using hk'
      obtain ⟨l, hl_len, hl1, hl2⟩ := ih (d.sum (fun _ n ↦ n)) rfl
      refine ⟨List.replicate e v ++ l, by simp [hl_len, hsum], ?_, ?_⟩
      · rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun x m ↦ (Z₁ x) ^ m) (pow_zero _),
          List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, hl1]
      · rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun x m ↦ (Z₂ x) ^ m) (pow_zero _),
          List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, hl2]
  obtain ⟨l, hl_len, hl1, hl2⟩ := hex k hdeg
  rw [hl1, hl2]
  exact hprod_ge2 l (hl_len ▸ hk)

/-- Composition of a graded formal power series `f` with a zero-constant-term series vector `Z`. -/
def gradedComp (Z : σ → Ser τ K) (f : Ser σ K) : Ser τ K :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (aeval Z (PowerSeries.coeff k f))

theorem coeff_gradedComp (Z : σ → Ser τ K) (f : Ser σ K) (n : ℕ) :
    PowerSeries.coeff n (gradedComp Z f) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (aeval Z (PowerSeries.coeff k f)) :=
  PowerSeries.coeff_mk n _

theorem constantCoeff_gradedComp (Z : σ → Ser τ K) (f : Ser σ K) :
    PowerSeries.constantCoeff (gradedComp Z f) =
      PowerSeries.constantCoeff (aeval Z (PowerSeries.constantCoeff f)) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_gradedComp]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

theorem isGraded_gradedComp {Z : σ → Ser τ K} (hZ : ∀ v, IsGraded (Z v)) (f : Ser σ K) :
    IsGraded (gradedComp Z f) := fun n ↦ by
  rw [coeff_gradedComp]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ isGraded_aeval hZ _ n

theorem gradedComp_zero (Z : σ → Ser τ K) : gradedComp Z 0 = 0 := by
  ext n; simp [coeff_gradedComp]

theorem gradedComp_one (Z : σ → Ser τ K) : gradedComp Z 1 = 1 := by
  ext n
  rw [coeff_gradedComp, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro k _ hk; simp [PowerSeries.coeff_one, hk]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos n)))

theorem gradedComp_C_C (Z : σ → Ser τ K) (c : K) :
    gradedComp Z (PowerSeries.C (C c)) = PowerSeries.C (C c) := by
  ext n
  rw [coeff_gradedComp, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos n)))

theorem gradedComp_add (Z : σ → Ser τ K) (f g : Ser σ K) :
    gradedComp Z (f + g) = gradedComp Z f + gradedComp Z g := by
  ext n
  simp only [coeff_gradedComp, map_add, Finset.sum_add_distrib]

theorem gradedComp_neg (Z : σ → Ser τ K) (f : Ser σ K) :
    gradedComp Z (-f) = -gradedComp Z f := by
  ext n
  simp only [coeff_gradedComp, map_neg, Finset.sum_neg_distrib]

theorem gradedComp_mul {Z : σ → Ser τ K} (hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0)
    {f g : Ser σ K} (hf : IsGraded f) (hg : IsGraded g) :
    gradedComp Z (f * g) = gradedComp Z f * gradedComp Z g := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_gradedComp, PowerSeries.coeff_mul]
  simp only [coeff_gradedComp]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hlhs : ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (aeval Z (PowerSeries.coeff k (f * g))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ a ∈ Finset.range (p.1 + 1), ∑ b ∈ Finset.range (p.2 + 1),
          PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff a f)) *
            PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff b g)) := by
    calc
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (aeval Z (PowerSeries.coeff k (f * g)))
          = ∑ k ∈ Finset.range (n + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
              PowerSeries.coeff n (aeval Z (PowerSeries.coeff q.1 f) *
                aeval Z (PowerSeries.coeff q.2 g)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [PowerSeries.coeff_mul, map_sum, map_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by rw [map_mul]
      _ = ∑ k ∈ Finset.range (n + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff q.1 f)) *
                PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff q.2 g)) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦
              PowerSeries.coeff_mul _ _ _
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ k ∈ Finset.range (n + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
              PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff q.1 f)) *
                PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff q.2 g)) := by
            trans (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
                PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff q.1 f)) *
                  PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff q.2 g)))
            · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ a ∈ Finset.range (p.1 + 1), ∑ b ∈ Finset.range (p.2 + 1),
              PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff a f)) *
                PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff b g)) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have h1 : ∑ k ∈ Finset.range (n + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
                PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff q.1 f)) *
                  PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff q.2 g)) =
                ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
                  if a + b ≤ n then
                    PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff a f)) *
                      PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff b g))
                  else 0 := by
              rw [Finset.sum_sigma']
              have h2 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
                  (if a + b ≤ n then
                    PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff a f)) *
                      PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff b g))
                  else 0) =
                  ∑ ab ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun q ↦ q.1 + q.2 ≤ n),
                    PowerSeries.coeff p.1 (aeval Z (PowerSeries.coeff ab.1 f)) *
                      PowerSeries.coeff p.2 (aeval Z (PowerSeries.coeff ab.2 g)) := by
                rw [Finset.sum_filter, Finset.sum_product]
              rw [h2]
              refine Finset.sum_nbij (fun x ↦ x.2) ?_ ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_sigma, Finset.mem_range,
                  Finset.HasAntidiagonal.mem_antidiagonal] at hx
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                omega
              · intro x₁ hx₁ x₂ hx₂ heq
                dsimp only at heq
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
                  Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
                have hfst := congrArg Prod.fst heq
                have hsnd := congrArg Prod.snd heq
                exact Sigma.ext (by omega) (heq_of_eq heq)
              · intro ab hab
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
                refine ⟨⟨ab.1 + ab.2, ab⟩, ?_, rfl⟩
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
                  Finset.HasAntidiagonal.mem_antidiagonal]
                exact ⟨by omega, trivial⟩
              · intro _ _; rfl
            rw [h1]
            symm
            rw [← Finset.sum_subset (Finset.range_mono (show p.1 + 1 ≤ n + 1 by omega))]
            · refine Finset.sum_congr rfl fun a ha ↦ ?_
              have hap1 : a ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              rw [← Finset.sum_subset (Finset.range_mono (show p.2 + 1 ≤ n + 1 by omega))]
              · refine Finset.sum_congr rfl fun b hb ↦ ?_
                have hbp2 : b ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
                rw [if_pos (by omega)]
              · intro b _ hb
                have hgt : p.2 < b := by
                  simp only [Finset.mem_range, not_lt] at hb; omega
                split_ifs
                · rw [coeff_aeval_eq_zero_of_lt hZ0 (hg b) hgt, mul_zero]
                · rfl
            · intro a _ ha
              have hgt : p.1 < a := by
                simp only [Finset.mem_range, not_lt] at ha; omega
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              split_ifs
              · rw [coeff_aeval_eq_zero_of_lt hZ0 (hf a) hgt, zero_mul]
              · rfl
  exact hlhs

theorem gradedComp_aeval {Z : σ → Ser τ K} (hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0)
    {Ψ : α → Ser σ K} (hΨ : ∀ a, IsGraded (Ψ a)) (P : MvPolynomial α K) :
    gradedComp Z (aeval Ψ P) = aeval (fun a ↦ gradedComp Z (Ψ a)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
    exact gradedComp_C_C Z c
  | add p q hp hq =>
    rw [map_add, map_add, gradedComp_add, hp, hq]
  | mul_X p a ih =>
    rw [map_mul, map_mul, aeval_X, aeval_X, gradedComp_mul hZ0 (isGraded_aeval hΨ p) (hΨ a), ih]

/-- If `Z` has zero constant term and identity linear part, then `gradedComp Z f` preserves
the lowest nonzero homogeneous coefficient of any graded series `f`. -/
theorem coeff_gradedComp_eq_of_lt_zero {Z : σ → Ser σ K}
    (hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0)
    (hZ1 : ∀ v, PowerSeries.coeff 1 (Z v) = X v)
    {f : Ser σ K} (hf : IsGraded f) {d : ℕ}
    (hlt : ∀ k < d, PowerSeries.coeff k f = 0) :
    PowerSeries.coeff d (gradedComp Z f) = PowerSeries.coeff d f := by
  rw [coeff_gradedComp, Finset.sum_eq_single d]
  · have hlin : ∀ {P : MvPolynomial σ K} {k : ℕ}, P.IsHomogeneous k →
        PowerSeries.coeff k (aeval Z P) = P := by
      intro P k hP
      classical
      rw [P.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hdeg : e.sum (fun _ n ↦ n) = k := by
        simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp he)
      rw [MvPolynomial.aeval_monomial, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
      have hmono : ∀ (k' : ℕ), e.sum (fun _ n ↦ n) = k' →
          PowerSeries.coeff k' (e.prod fun v n ↦ (Z v) ^ n) = monomial e (1 : K) := by
        clear hP he P hdeg k
        induction e using Finsupp.induction with
        | zero =>
          intro k' hk'; simp at hk'; subst hk'; simp
        | single_add v n e hv hn ih =>
          intro k' hk'
          have hsum : n + e.sum (fun _ m ↦ m) = k' := by
            simpa [Finsupp.sum_add_index', Finsupp.sum_single_index] using hk'
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [Finsupp.prod_single_index (h := fun u m ↦ (Z u) ^ m) (pow_zero _)]
          have hpow : ∀ m : ℕ, PowerSeries.coeff m ((Z v) ^ m) = (X v : MvPolynomial σ K) ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
                Finset.sum_eq_single m]
              · simp [ihm, hZ1, pow_succ]
              · intro i hi him
                have him' : i < (m + 1).succ := Finset.mem_range.mp hi
                by_cases hlt' : i < m
                · have hdvd : (PowerSeries.X : Ser σ K) ^ m ∣ (Z v) ^ m :=
                    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (hZ0 v)) m
                  rw [PowerSeries.X_pow_dvd_iff.mp hdvd i hlt', zero_mul]
                · have hieq : i = m + 1 := by omega
                  rw [hieq, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hZ0 v, mul_zero]
              · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
          have hpow_lt : ∀ m i : ℕ, i < m → PowerSeries.coeff i ((Z v) ^ m) = 0 := fun m i hi ↦
            PowerSeries.X_pow_dvd_iff.mp
              (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (hZ0 v)) m) i hi
          have he_lt : ∀ i < e.sum (fun _ m ↦ m),
              PowerSeries.coeff i (e.prod fun u m ↦ (Z u) ^ m) = 0 := by
            intro i hi
            have hdvd : (PowerSeries.X : Ser σ K) ^ (e.sum fun _ m ↦ m) ∣
                e.prod fun u m ↦ (Z u) ^ m := by
              rw [Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
              exact Finset.prod_dvd_prod_of_dvd (s := e.support) _ _ fun u _ ↦
                pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (hZ0 u)) _
            exact PowerSeries.X_pow_dvd_iff.mp hdvd i hi
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_eq_single n]
          · rw [hpow n, show k' - n = e.sum (fun _ m ↦ m) by omega, ih _ rfl]
            conv_rhs =>
              rw [MvPolynomial.monomial_eq,
                Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
                Finsupp.prod_single_index (h := fun u m ↦ (X u : MvPolynomial σ K) ^ m) (pow_zero _)]
            rw [MvPolynomial.monomial_eq]
            simp
          · intro i hi hin
            have hik : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hil : i < n
            · rw [hpow_lt n i hil, zero_mul]
            · rw [he_lt (k' - i) (by omega), mul_zero]
          · intro hn'; exact False.elim (hn' (Finset.mem_range.mpr (by omega)))
      rw [hmono k hdeg, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    exact hlin (hf d)
  · intro k hk hkd
    have hlt' : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    rw [hlt k hlt', map_zero, map_zero]
  · intro hd; exact False.elim (hd (Finset.mem_range.mpr (Nat.lt_succ_self d)))

theorem gradedComp_ne_zero_of_linear_id {Z : σ → Ser σ K}
    (hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0)
    (hZ1 : ∀ v, PowerSeries.coeff 1 (Z v) = X v)
    {f : Ser σ K} (hf : IsGraded f) (hfne : f ≠ 0) : gradedComp Z f ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra hall; push Not at hall
    exact hfne (PowerSeries.ext hall)
  let d := Nat.find hex
  have hd : PowerSeries.coeff d f ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < d, PowerSeries.coeff k f = 0 := fun k hk ↦
    not_not.mp (Nat.find_min hex hk)
  intro h0
  have hc := congrArg (PowerSeries.coeff d) h0
  rw [map_zero, coeff_gradedComp_eq_of_lt_zero hZ0 hZ1 hf hlt] at hc
  exact hd hc

/-- Strong-recursive construction of the formal inverse coefficients of a graded series map
`Ψ : Fin m → Ser (Fin m ⊕ β) K` with `constantCoeff = 0` and `coeff 1 (Ψ r) = X (Sum.inl r)`. -/
private def invCoeffRec {m : ℕ} {β : Type*}
    (Ψ : Fin m → Ser (Fin m ⊕ β) K) : ℕ → Fin m → MvPolynomial (Fin m ⊕ β) K :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih r ↦
    match n with
    | 0 => 0
    | 1 => X (Sum.inl r)
    | k + 2 =>
      -(∑ j ∈ Finset.Icc 2 (k + 2),
        PowerSeries.coeff (k + 2) (aeval (Sum.elim
          (fun s ↦ PowerSeries.mk fun i ↦ if hi : i < k + 2 then ih i hi s else 0)
          (fun b ↦ PowerSeries.C (X (Sum.inr b)) * PowerSeries.X))
          (PowerSeries.coeff j (Ψ r))))

private theorem invCoeffRec_zero {m : ℕ} {β : Type*}
    (Ψ : Fin m → Ser (Fin m ⊕ β) K) (r : Fin m) : invCoeffRec Ψ 0 r = 0 := by
  unfold invCoeffRec; rw [WellFounded.fix_eq]

private theorem invCoeffRec_one {m : ℕ} {β : Type*}
    (Ψ : Fin m → Ser (Fin m ⊕ β) K) (r : Fin m) : invCoeffRec Ψ 1 r = X (Sum.inl r) := by
  unfold invCoeffRec; rw [WellFounded.fix_eq]

private theorem invCoeffRec_succ_succ {m : ℕ} {β : Type*}
    (Ψ : Fin m → Ser (Fin m ⊕ β) K) (k : ℕ) (r : Fin m) :
    invCoeffRec Ψ (k + 2) r =
      -(∑ j ∈ Finset.Icc 2 (k + 2),
        PowerSeries.coeff (k + 2) (aeval (Sum.elim
          (fun s ↦ PowerSeries.mk fun i ↦ if i < k + 2 then invCoeffRec Ψ i s else 0)
          (fun b ↦ PowerSeries.C (X (Sum.inr b)) * PowerSeries.X))
          (PowerSeries.coeff j (Ψ r)))) := by
  conv_lhs => unfold invCoeffRec; rw [WellFounded.fix_eq]
  change -(∑ j ∈ Finset.Icc 2 (k + 2),
    PowerSeries.coeff (k + 2) (aeval (Sum.elim
      (fun s ↦ PowerSeries.mk fun i ↦ if hi : i < k + 2 then invCoeffRec Ψ i s else 0)
      (fun b ↦ PowerSeries.C (X (Sum.inr b)) * PowerSeries.X))
      (PowerSeries.coeff j (Ψ r)))) = _
  simp only [dite_eq_ite]

/-- **Graded Formal Inverse Function Theorem:**
Any graded series vector `Ψ : Fin m → Ser (Fin m ⊕ β) K` with `constantCoeff (Ψ r) = 0`
and `coeff 1 (Ψ r) = X (Sum.inl r)` admits a graded formal inverse `Z : (Fin m ⊕ β) → Ser (Fin m ⊕ β) K`
fixing the `β` coordinates and satisfying `gradedComp Z (Ψ r) = C (X (Sum.inl r)) * X`. -/
theorem exists_graded_inverse {m : ℕ} {β : Type*}
    (Ψ : Fin m → Ser (Fin m ⊕ β) K)
    (hΨg : ∀ r, IsGraded (Ψ r))
    (hΨ0 : ∀ r, PowerSeries.constantCoeff (Ψ r) = 0)
    (hΨ1 : ∀ r, PowerSeries.coeff 1 (Ψ r) = X (Sum.inl r)) :
    ∃ Z : (Fin m ⊕ β) → Ser (Fin m ⊕ β) K,
      (∀ v, IsGraded (Z v)) ∧
      (∀ v, PowerSeries.constantCoeff (Z v) = 0) ∧
      (∀ v, PowerSeries.coeff 1 (Z v) = X v) ∧
      (∀ b, Z (Sum.inr b) = PowerSeries.C (X (Sum.inr b)) * PowerSeries.X) ∧
      (∀ r, gradedComp Z (Ψ r) = PowerSeries.C (X (Sum.inl r)) * PowerSeries.X) := by
  let Z : (Fin m ⊕ β) → Ser (Fin m ⊕ β) K :=
    Sum.elim (fun s ↦ PowerSeries.mk fun j ↦ invCoeffRec Ψ j s)
      (fun b ↦ PowerSeries.C (X (Sum.inr b)) * PowerSeries.X)
  have hZ_hom : ∀ n : ℕ, ∀ s : Fin m, (invCoeffRec Ψ n s).IsHomogeneous n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s
      match n with
      | 0 => rw [invCoeffRec_zero]; exact MvPolynomial.isHomogeneous_zero _ K 0
      | 1 => rw [invCoeffRec_one]; exact MvPolynomial.isHomogeneous_X K _
      | k + 2 =>
        rw [invCoeffRec_succ_succ]
        refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_).neg
        have htg : ∀ v, IsGraded (Sum.elim
            (fun s' ↦ PowerSeries.mk fun i ↦ if i < k + 2 then invCoeffRec Ψ i s' else 0)
            (fun b ↦ PowerSeries.C (X (Sum.inr b)) * PowerSeries.X) v) := by
          intro v; rcases v with s' | b
          · intro i; rw [Sum.elim_inl, PowerSeries.coeff_mk]
            split_ifs with hi
            · exact ih i hi s'
            · exact MvPolynomial.isHomogeneous_zero _ K i
          · exact isGraded_C_X_mul_X (Sum.inr b)
        exact isGraded_aeval htg (PowerSeries.coeff j (Ψ s)) (k + 2)
  have hZg : ∀ v, IsGraded (Z v) := by
    intro v; rcases v with s | b
    · intro n; dsimp only [Z]; rw [Sum.elim_inl, PowerSeries.coeff_mk]; exact hZ_hom n s
    · exact isGraded_C_X_mul_X (Sum.inr b)
  have hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0 := by
    intro v; rcases v with s | b
    · dsimp only [Z]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Sum.elim_inl, PowerSeries.coeff_mk,
        invCoeffRec_zero]
    · simp [Z]
  have hZ1 : ∀ v, PowerSeries.coeff 1 (Z v) = X v := by
    intro v; rcases v with s | b
    · dsimp only [Z]; rw [Sum.elim_inl, PowerSeries.coeff_mk, invCoeffRec_one]
    · dsimp only [Z]; rw [Sum.elim_inr, coeff_C_mul_X]; simp
  refine ⟨Z, hZg, hZ0, hZ1, fun _ ↦ rfl, fun r ↦ ?_⟩
  ext n
  rw [coeff_gradedComp]
  match n with
  | 0 =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hΨ0 r]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hΨ0 r, hΨ1 r, hZ1, coeff_C_mul_X]
  | k + 2 =>
    have hsplit : Finset.range (k + 3) = insert 0 (insert 1 (Finset.Icc 2 (k + 2))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      PowerSeries.coeff_zero_eq_constantCoeff, hΨ0 r, map_zero, map_zero, zero_add,
      hΨ1 r, aeval_X]
    have hZ_eq : PowerSeries.coeff (k + 2) (Z (Sum.inl r)) = invCoeffRec Ψ (k + 2) r := by
      simp [Z]
    rw [hZ_eq, invCoeffRec_succ_succ]
    have hsum_eq : ∑ j ∈ Finset.Icc 2 (k + 2),
        PowerSeries.coeff (k + 2) (aeval Z (PowerSeries.coeff j (Ψ r))) =
        ∑ j ∈ Finset.Icc 2 (k + 2),
          PowerSeries.coeff (k + 2) (aeval (Sum.elim
            (fun s ↦ PowerSeries.mk fun i ↦ if i < k + 2 then invCoeffRec Ψ i s else 0)
            (fun b ↦ PowerSeries.C (X (Sum.inr b)) * PowerSeries.X))
            (PowerSeries.coeff j (Ψ r))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      refine coeff_aeval_eq_of_lt hZ0 ?_ ?_ (hΨg r j) hj2
      · intro v; rcases v with s | b
        · rw [← PowerSeries.coeff_zero_eq_constantCoeff, Sum.elim_inl, PowerSeries.coeff_mk]
          simp [invCoeffRec_zero]
        · simp
      · intro v i hi; rcases v with s | b
        · simp [Z, hi]
        · rfl
    rw [hsum_eq, neg_add_cancel, coeff_C_mul_X]
    simp

end GradedSeries

/-! ## Section 2: Bézout Elimination and Coprime Non-Divisibility in Graded Series -/

section BezoutElim

/-- Equivalence `σ ≃ Option {j : σ // j ≠ i}` splitting off a single coordinate `i : σ`. -/
private def splitVarEquiv {σ : Type*} [DecidableEq σ] (i : σ) :
    σ ≃ Option {j : σ // j ≠ i} where
  toFun v := if h : v = i then none else some ⟨v, h⟩
  invFun o := o.elim i Subtype.val
  left_inv v := by by_cases h : v = i <;> simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some j => simp [j.2]

/-- Helper for Bézout elimination over any UFD `R`: coprime polynomials in `Polynomial R`
combine to a nonzero constant in `R`. -/
private theorem exists_bezout_poly {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a b : Polynomial R} (hcop : IsRelPrime a b) :
    ∃ u v : Polynomial R, ∃ r : R, r ≠ 0 ∧ u * a + v * b = Polynomial.C r := by
  classical
  let F := FractionRing R
  let af : Polynomial F := a.map (algebraMap R F)
  let bf : Polynomial F := b.map (algebraMap R F)
  have hcop_f : IsRelPrime af bf := by
    intro p hpa hpb
    by_cases hp0 : p = 0
    · subst hp0
      have ha0 : a = 0 := Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
        (by simpa [af] using zero_dvd_iff.mp hpa)
      have hb0 : b = 0 := Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
        (by simpa [bf] using zero_dvd_iff.mp hpb)
      rw [ha0, hb0] at hcop
      exact False.elim (not_isUnit_zero (hcop (dvd_zero 0) (dvd_zero 0)))
    haveI : NormalizationMonoid R :=
      (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
    haveI : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
    let p_int : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) p
    obtain ⟨c, hc0, hc_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    have hc_ne : algebraMap R F c ≠ 0 := fun hz ↦
      nonZeroDivisors.ne_zero hc0 (IsFractionRing.injective R F (hz.trans (map_zero _).symm))
    have hsm_p : c • p = Polynomial.C (algebraMap R F c) * p := by
      ext k; simp [Polynomial.coeff_C_mul, Algebra.smul_def]
    have hp_int_ne : p_int ≠ 0 := fun h0 ↦ hp0 <| by
      have h1 : Polynomial.C (algebraMap R F c) * p = 0 := by
        rw [← hsm_p, ← hc_eq]
        change Polynomial.map (algebraMap R F) p_int = 0
        rw [h0, Polynomial.map_zero]
      exact (mul_eq_zero.mp h1).resolve_left (by simp [hc_ne])
    let q : Polynomial R := p_int.primPart
    have hq_prim : q.IsPrimitive := Polynomial.isPrimitive_primPart p_int
    have hq_dvd_p : q.map (algebraMap R F) ∣ p := by
      have hfac := p_int.eq_C_content_mul_primPart
      have hmap := congrArg (Polynomial.map (algebraMap R F)) hfac
      rw [hc_eq, hsm_p, Polynomial.map_mul, Polynomial.map_C] at hmap
      refine ⟨Polynomial.C ((algebraMap R F c)⁻¹ * algebraMap R F p_int.content), ?_⟩
      calc
        p = Polynomial.C ((algebraMap R F c)⁻¹) * (Polynomial.C (algebraMap R F c) * p) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1, one_mul]
        _ = Polynomial.C ((algebraMap R F c)⁻¹) *
            (Polynomial.C (algebraMap R F p_int.content) * q.map (algebraMap R F)) := by
          rw [hmap]
        _ = q.map (algebraMap R F) *
            Polynomial.C ((algebraMap R F c)⁻¹ * algebraMap R F p_int.content) := by
          rw [Polynomial.C_mul]; ring
    have hqa : q ∣ a := hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_dvd_p.trans hpa)
    have hqb : q ∣ b := hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_dvd_p.trans hpb)
    have hq_unit : IsUnit q := hcop hqa hqb
    have hq_deg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hp_int_deg0 : p_int.natDegree = 0 := by
      have hfac := p_int.eq_C_content_mul_primPart
      have hcnt : p_int.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hp_int_ne
      rw [hfac, Polynomial.natDegree_C_mul hcnt, hq_deg0]
    have hp_deg0 : p.natDegree = 0 := by
      have h1 : (p_int.map (algebraMap R F)).natDegree = p.natDegree := by
        rw [hc_eq, hsm_p, Polynomial.natDegree_C_mul hc_ne]
      rw [← h1, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F), hp_int_deg0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hp0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg0, h0, map_zero]))
  have hgcd_unit : IsUnit (EuclideanDomain.gcd af bf) :=
    hcop_f (EuclideanDomain.gcd_dvd_left af bf) (EuclideanDomain.gcd_dvd_right af bf)
  obtain ⟨g_inv, hg_inv⟩ := hgcd_unit.exists_right_inv
  let uf : Polynomial F := EuclideanDomain.gcdA af bf * g_inv
  let vf : Polynomial F := EuclideanDomain.gcdB af bf * g_inv
  have hbez_f : uf * af + vf * bf = 1 := by
    have h1 := EuclideanDomain.gcd_eq_gcd_ab af bf
    calc
      uf * af + vf * bf = (af * EuclideanDomain.gcdA af bf + bf * EuclideanDomain.gcdB af bf) * g_inv := by
        dsimp only [uf, vf]; ring
      _ = EuclideanDomain.gcd af bf * g_inv := by rw [← h1]
      _ = 1 := hg_inv
  obtain ⟨du, hdu0, hdu_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) uf
  obtain ⟨dv, hdv0, hdv_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) vf
  let U0 : Polynomial R := Polynomial.C dv * IsLocalization.integerNormalization (nonZeroDivisors R) uf
  let V0 : Polynomial R := Polynomial.C du * IsLocalization.integerNormalization (nonZeroDivisors R) vf
  let d0 : R := du * dv
  have hd0_ne : d0 ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hdu0) (nonZeroDivisors.ne_zero hdv0)
  have hbez_S : U0 * a + V0 * b = Polynomial.C d0 := by
    apply Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    dsimp only [U0, V0, d0]
    have hsm_eq : ∀ (r : R) (p : Polynomial F), r • p = Polynomial.C (algebraMap R F r) * p :=
      fun r p ↦ by ext k; simp [Polynomial.coeff_C_mul, Algebra.smul_def]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      hdu_eq, hdv_eq, hsm_eq, hsm_eq, map_mul]
    change Polynomial.C (algebraMap R F dv) * (Polynomial.C (algebraMap R F du) * uf) * af +
        Polynomial.C (algebraMap R F du) * (Polynomial.C (algebraMap R F dv) * vf) * bf =
        Polynomial.C (algebraMap R F du * algebraMap R F dv)
    rw [Polynomial.C_mul]
    linear_combination Polynomial.C (algebraMap R F du) * Polynomial.C (algebraMap R F dv) * hbez_f
  exact ⟨U0, V0, d0, hd0_ne, hbez_S⟩

/-- **Bézout Variable Elimination:** For any coprime pair `A, B ∈ MvPolynomial σ K` and any
coordinate `i : σ`, there exist `U, V, R ∈ MvPolynomial σ K` such that `R ≠ 0`, `R.degreeOf i = 0`,
and `U * A + V * B = R`. -/
theorem exists_bezout_elim_var {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (i : σ) :
    ∃ U V R : MvPolynomial σ K, R ≠ 0 ∧ R.degreeOf i = 0 ∧ U * A + V * B = R := by
  classical
  let σ' := {j : σ // j ≠ i}
  let S := MvPolynomial σ' K
  let e1 : MvPolynomial σ K ≃ₐ[K] MvPolynomial (Option σ') K :=
    MvPolynomial.renameEquiv K (splitVarEquiv i)
  let e : MvPolynomial σ K ≃ₐ[K] Polynomial S := e1.trans (MvPolynomial.optionEquivLeft K σ')
  have hcop_ab : IsRelPrime (e A) (e B) := by
    intro d hda hdb
    have h1 : e.symm d ∣ A := by
      have := map_dvd e.symm hda; rwa [e.symm_apply_apply] at this
    have h2 : e.symm d ∣ B := by
      have := map_dvd e.symm hdb; rwa [e.symm_apply_apply] at this
    have hu := (hcop h1 h2).map e
    rwa [e.apply_symm_apply] at hu
  obtain ⟨U0, V0, d0, hd0_ne, hbez_S⟩ := exists_bezout_poly hcop_ab
  refine ⟨e.symm U0, e.symm V0, e.symm (Polynomial.C d0), ?_, ?_, ?_⟩
  · intro h0; apply hd0_ne
    have h1 := congrArg e h0
    rw [e.apply_symm_apply, map_zero] at h1
    exact Polynomial.C_eq_zero.mp h1
  · have he_symm_C : ∀ s : S, e.symm (Polynomial.C s) = rename Subtype.val s := by
      intro s
      apply e.injective
      rw [e.apply_symm_apply]
      dsimp only [e, AlgEquiv.trans_apply, e1]
      rw [MvPolynomial.renameEquiv_apply, rename_rename]
      have hcomp : splitVarEquiv i ∘ (Subtype.val : σ' → σ) = Option.some := by
        funext j; simp [splitVarEquiv, j.2]
      rw [hcomp]
      induction s using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j ih =>
        rw [map_mul, map_mul, rename_X, map_mul, MvPolynomial.optionEquivLeft_X_some, ih]
    rw [he_symm_C d0]
    rw [← not_ne_iff, ← MvPolynomial.mem_vars_iff_degreeOf_ne_zero]
    intro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Subtype.val d0 hm)
    exact j.2 hj
  · have h1 := congrArg e.symm hbez_S
    rw [map_add, map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply] at h1
    exact h1

/-- Homogeneous series embedding of `P : MvPolynomial σ K` into `Ser (σ ⊕ β) K`. -/
def homogSerInl {σ β : Type*} (P : MvPolynomial σ K) : Ser (σ ⊕ β) K :=
  aeval (fun r : σ ↦ PowerSeries.C (X (Sum.inl r) : MvPolynomial (σ ⊕ β) K) * PowerSeries.X) P

theorem coeff_homogSerInl {σ β : Type*} (P : MvPolynomial σ K) (k : ℕ) :
    PowerSeries.coeff k (homogSerInl (β := β) P) =
      rename Sum.inl (homogeneousComponent k P) := by
  classical
  have h1 : homogSerInl (β := β) P =
      PowerSeries.mk fun n ↦ rename Sum.inl (homogeneousComponent n P) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      refine PowerSeries.ext fun n ↦ ?_
      rw [homogSerInl, aeval_C, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq,
        PowerSeries.coeff_C, PowerSeries.coeff_mk]
      have hhc : homogeneousComponent n (C c : MvPolynomial σ K) = if n = 0 then C c else 0 := by
        ext d
        rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with h1 h2 h2
        · rfl
        · rw [MvPolynomial.coeff_C]; split_ifs with hd0
          · subst hd0; simp [Finsupp.degree] at h1; exact False.elim (h2 h1.symm)
          · rfl
        · rw [MvPolynomial.coeff_C]; split_ifs with hd0
          · subst hd0; subst h2; simp [Finsupp.degree] at h1
          · rfl
        · simp
      rw [hhc]; split_ifs <;> simp
    | add p q hp hq =>
      refine PowerSeries.ext fun n ↦ ?_
      rw [homogSerInl, map_add, ← homogSerInl, ← homogSerInl, hp, hq]
      simp [map_add]
    | mul_X p r ih =>
      refine PowerSeries.ext fun n ↦ ?_
      rw [homogSerInl, map_mul, aeval_X, ← homogSerInl, ih]
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
          PowerSeries.constantCoeff_X, mul_zero, mul_zero, PowerSeries.constantCoeff_mk]
        have h0 : homogeneousComponent 0 (p * X r) = 0 := by
          ext d
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
          split_ifs with hd0
          · rw [MvPolynomial.coeff_mul_X']
            split_ifs with hr
            · have hpos : 0 < d r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
              have hle : d r ≤ ∑ i ∈ d.support, d i :=
                Finset.single_le_sum (f := fun v ↦ d v) (fun _ _ ↦ Nat.zero_le _) hr
              have hsum0 : ∑ i ∈ d.support, d i = 0 := by
                simpa [Finsupp.degree_apply] using hd0
              omega
            · rfl
          · rfl
        rw [h0, map_zero]
      | succ m =>
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_eq_single m]
        · rw [PowerSeries.coeff_mk, show m + 1 - m = 1 by omega, coeff_C_mul_X,
            if_pos rfl, PowerSeries.coeff_mk]
          have hstep : homogeneousComponent (m + 1) (p * X r) =
              homogeneousComponent m p * X r := by
            ext d
            rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul_X',
              MvPolynomial.coeff_mul_X']
            split_ifs with h1 h2 h2
            · rw [MvPolynomial.coeff_homogeneousComponent, if_pos]
              have hsub : (d - Finsupp.single r 1).degree + 1 = d.degree := by
                have hadd : (d - Finsupp.single r 1) + Finsupp.single r 1 = d := by
                  ext v; by_cases hv : v = r
                  · subst hv; have hne := Finsupp.mem_support_iff.mp h2; simp; omega
                  · simp [hv]
                have := congrArg Finsupp.degree hadd
                simpa [map_add, Finsupp.degree_single] using this
              omega
            · rfl
            · rw [MvPolynomial.coeff_homogeneousComponent, if_neg]
              have hsub : (d - Finsupp.single r 1).degree + 1 = d.degree := by
                have hadd : (d - Finsupp.single r 1) + Finsupp.single r 1 = d := by
                  ext v; by_cases hv : v = r
                  · subst hv; have hne := Finsupp.mem_support_iff.mp h2; simp; omega
                  · simp [hv]
                have := congrArg Finsupp.degree hadd
                simpa [map_add, Finsupp.degree_single] using this
              omega
            · rfl
          rw [hstep, map_mul, rename_X]
        · intro j hj hjm
          have hne : m + 1 - j ≠ 1 := by
            have := Finset.mem_range.mp hj; omega
          rw [coeff_C_mul_X, if_neg hne, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
  rw [h1, PowerSeries.coeff_mk]

/-- **Core Coprime Non-Divisibility Theorem in Graded Formal Series:**
A nonunit graded series `g` (`constantCoeff g = 0`, `g ≠ 0`) cannot divide both `homogSerInl A`
and `homogSerInl B` when `IsRelPrime A B` and `eval 0 A = eval 0 B = 0`. -/
theorem false_of_graded_common_factor {σ β : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq β]
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B)
    (hB0 : eval (0 : σ → K) B = 0)
    {g d n : Ser (σ ⊕ β) K} (hg_gr : IsGraded g) (hg_ne : g ≠ 0)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hgd : g * d = homogSerInl A) (hgn : g * n = homogSerInl B) : False := by
  classical
  have hex : ∃ k : ℕ, PowerSeries.coeff k g ≠ 0 := by
    by_contra hall; push Not at hall; exact hg_ne (PowerSeries.ext hall)
  let deg_g := Nat.find hex
  have hgd_ne : PowerSeries.coeff deg_g g ≠ 0 := Nat.find_spec hex
  have hglt : ∀ k < deg_g, PowerSeries.coeff k g = 0 := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
  have hdeg_pos : 1 ≤ deg_g := by
    by_contra h0; push Not at h0
    have hze : deg_g = 0 := by omega
    rw [hze, PowerSeries.coeff_zero_eq_constantCoeff] at hgd_ne
    exact hgd_ne hg0
  set gd := PowerSeries.coeff deg_g g
  -- For any nonzero `R = U * A + V * B`, `gd` divides `rename Sum.inl (lowestHomog R)`.
  have hdvd_lowest : ∀ (U V R : MvPolynomial σ K), R ≠ 0 → U * A + V * B = R →
      ∃ k : ℕ, gd ∣ rename Sum.inl (homogeneousComponent k R) ∧
        homogeneousComponent k R ≠ 0 := by
    intro U V R hR hUV
    have hmul : g * (homogSerInl U * d + homogSerInl V * n) = homogSerInl R := by
      have h1 : homogSerInl (β := β) (U * A + V * B) =
          homogSerInl U * homogSerInl A + homogSerInl V * homogSerInl B := by
        simp only [homogSerInl, map_add, map_mul]
      rw [← hUV, h1, ← hgd, ← hgn]; ring
    set hser := homogSerInl U * d + homogSerInl V * n
    obtain ⟨r, -, hr_ne, hr_lt⟩ := RegCascade.exists_order hR
    have hser_ne : hser ≠ 0 := fun h0 ↦ hr_ne <| by
      have hc := congrArg (PowerSeries.coeff r) hmul
      rw [h0, mul_zero, map_zero, coeff_homogSerInl] at hc
      exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective
        (hc.symm.trans (map_zero _).symm)
    have hex_h : ∃ k : ℕ, PowerSeries.coeff k hser ≠ 0 := by
      by_contra hall; push Not at hall; exact hser_ne (PowerSeries.ext hall)
    let deg_h := Nat.find hex_h
    have hhd_ne : PowerSeries.coeff deg_h hser ≠ 0 := Nat.find_spec hex_h
    have hhlt : ∀ k < deg_h, PowerSeries.coeff k hser = 0 := fun k hk ↦
      not_not.mp (Nat.find_min hex_h hk)
    have hprod_coeff : PowerSeries.coeff (deg_g + deg_h) (g * hser) =
        gd * PowerSeries.coeff deg_h hser := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_eq_single deg_g]
      · simp [gd]
      · intro j hj hjd
        have hjle : j ≤ deg_g + deg_h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hlt : j < deg_g
        · rw [hglt j hlt, zero_mul]
        · rw [hhlt (deg_g + deg_h - j) (by omega), mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
    have hc := congrArg (PowerSeries.coeff (deg_g + deg_h)) hmul
    rw [hprod_coeff, coeff_homogSerInl] at hc
    refine ⟨deg_g + deg_h, ⟨PowerSeries.coeff deg_h hser, hc.symm⟩, fun hz ↦ ?_⟩
    rw [hz, map_zero] at hc
    exact mul_ne_zero hgd_ne hhd_ne hc
  -- Step 1: `gd` is free of every `Sum.inr b` (using `R = A ≠ 0`).
  have hA_ne : A ≠ 0 := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hdeg_inr (b : β) : gd.degreeOf (Sum.inr b) = 0 := by
    obtain ⟨k, ⟨q, hq⟩, hk_ne⟩ := hdvd_lowest 1 0 A hA_ne (by ring)
    have hq_ne : q ≠ 0 := fun h0 ↦ hk_ne (MvPolynomial.rename_injective Sum.inl Sum.inl_injective
      (by rw [hq, h0, mul_zero, map_zero]))
    have h0 : (rename (Sum.inl : σ → σ ⊕ β) (homogeneousComponent k A)).degreeOf (Sum.inr b) = 0 := by
      rw [← not_ne_iff, ← MvPolynomial.mem_vars_iff_degreeOf_ne_zero]
      intro hm
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Sum.inl _ hm)
      exact Sum.inl_ne_inr h
    rw [hq, MvPolynomial.degreeOf_mul_eq hgd_ne hq_ne] at h0
    omega
  -- Step 2: `gd` is free of every `Sum.inl i` (using `exists_bezout_elim_var hcop i`).
  have hdeg_inl (i : σ) : gd.degreeOf (Sum.inl i) = 0 := by
    obtain ⟨U, V, R, hR_ne, hR_deg, hUV⟩ := exists_bezout_elim_var hcop i
    obtain ⟨k, ⟨q, hq⟩, hk_ne⟩ := hdvd_lowest U V R hR_ne hUV
    have hq_ne : q ≠ 0 := fun h0 ↦ hk_ne (MvPolynomial.rename_injective Sum.inl Sum.inl_injective
      (by rw [hq, h0, mul_zero, map_zero]))
    have hhc_deg : (homogeneousComponent k R).degreeOf i = 0 := by
      rw [← not_ne_iff, ← MvPolynomial.mem_vars_iff_degreeOf_ne_zero]
      intro hm
      have hpos := Nat.pos_of_ne_zero (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hm)
      have hle : (homogeneousComponent k R).degreeOf i ≤ R.degreeOf i := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_mono fun d hd ↦ ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
        split_ifs at hd with h
        · exact MvPolynomial.mem_support_iff.mpr hd
        · exact False.elim (hd rfl)
      omega
    have h0 : (rename (Sum.inl : σ → σ ⊕ β) (homogeneousComponent k R)).degreeOf (Sum.inl i) = 0 := by
      rw [MvPolynomial.degreeOf_rename_of_injective Sum.inl_injective i, hhc_deg]
    rw [hq, MvPolynomial.degreeOf_mul_eq hgd_ne hq_ne] at h0
    omega
  -- Step 3: `gd` depends on NO variables, so it has homogeneous degree 0, contradicting `deg_g ≥ 1`!
  have hvars_empty : gd.vars = ∅ := by
    ext v; simp only [Finset.notMem_empty, iff_false]
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
    rcases v with i | b
    · exact hdeg_inl i
    · exact hdeg_inr b
  have hgd_C : gd = C (MvPolynomial.constantCoeff gd) := by
    refine MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ?_
    rw [MvPolynomial.totalDegree]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    change d.sum (fun _ e ↦ e) ≤ 0
    have hz : d.sum (fun _ e ↦ e) = 0 := by
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_mem : v ∈ gd.vars := (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩
      rw [hvars_empty] at hv_mem
      exact False.elim (Finset.notMem_empty v hv_mem)
    omega
  have hhom0 : gd.IsHomogeneous 0 := hgd_C ▸ MvPolynomial.isHomogeneous_C _ _
  have heq0 : deg_g = 0 := (hg_gr deg_g).inj_right hhom0 hgd_ne
  omega

/-- **Core Rank-14 L1 Non-Vanishing Theorem in Graded Formal Series:**
If `IsRelPrime A B` in `MvPolynomial (Fin 15) K` and a graded series map
`Ψ : Fin 15 → Ser (Fin 14) K` has identity linear part on the 14 coordinates `r ≠ drop`,
then `aeval Ψ A` and `aeval Ψ B` cannot both be zero! -/
theorem false_of_rank14_vanish {A B : MvPolynomial (Fin 15) K} (hcop : IsRelPrime A B)
    (drop : Fin 15) (Ψ : Fin 15 → Ser (Fin 14) K)
    (hΨg : ∀ r, IsGraded (Ψ r))
    (hΨ0 : ∀ r, PowerSeries.constantCoeff (Ψ r) = 0)
    (hΨ1 : ∀ j : Fin 14, PowerSeries.coeff 1 (Ψ (drop.succAbove j)) = X j)
    (hA0 : aeval Ψ A = 0) (hB0 : aeval Ψ B = 0) : False := by
  classical
  -- Transport `Ψ` to `Fin 14 ⊕ Empty` and apply `exists_graded_inverse`!
  let emb : Fin 14 → Fin 14 ⊕ Empty := Sum.inl
  let proj : Fin 14 ⊕ Empty → Fin 14 := Sum.elim id Empty.elim
  have hproj_emb : proj ∘ emb = id := rfl
  let liftSer : Ser (Fin 14) K →+* Ser (Fin 14 ⊕ Empty) K :=
    PowerSeries.map (rename emb).toRingHom
  let Ψ' : Fin 14 → Ser (Fin 14 ⊕ Empty) K := fun j ↦ liftSer (Ψ (drop.succAbove j))
  have hhom_ren : ∀ {P : MvPolynomial (Fin 14) K} {n : ℕ}, P.IsHomogeneous n →
      (rename emb P).IsHomogeneous n := by
    intro P n hP
    rw [P.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    have hdeg : d.sum (fun _ e ↦ e) = n := by
      simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.rename_monomial]
    have hwt : (Finsupp.mapDomain emb d).sum (fun _ e ↦ e) = n := by
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hdeg]
    intro e he
    rw [MvPolynomial.coeff_monomial] at he
    split_ifs at he with hed
    · subst hed; simpa [Finsupp.weight_apply] using hwt
    · exact False.elim (he rfl)
  have hΨ'g : ∀ j, IsGraded (Ψ' j) := fun j n ↦ by
    change (PowerSeries.coeff n (PowerSeries.map (rename emb).toRingHom (Ψ (drop.succAbove j)))).IsHomogeneous n
    rw [PowerSeries.coeff_map]
    exact hhom_ren (hΨg (drop.succAbove j) n)
  have hΨ'0 : ∀ j, PowerSeries.constantCoeff (Ψ' j) = 0 := fun j ↦ by
    change PowerSeries.constantCoeff (PowerSeries.map (rename emb).toRingHom (Ψ (drop.succAbove j))) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hΨ0, map_zero]
  have hΨ'1 : ∀ j, PowerSeries.coeff 1 (Ψ' j) = X (Sum.inl j) := fun j ↦ by
    change PowerSeries.coeff 1 (PowerSeries.map (rename emb).toRingHom (Ψ (drop.succAbove j))) = _
    rw [PowerSeries.coeff_map, hΨ1 j]; simp [emb]
  obtain ⟨Z, _, hZ0, _, _, hZinv⟩ := exists_graded_inverse Ψ' hΨ'g hΨ'0 hΨ'1
  -- Eliminate `drop` from `(A, B)`: `U * A + V * B = R ≠ 0` with `R.degreeOf drop = 0`!
  obtain ⟨U, V, R, hR_ne, hR_deg, hUV⟩ := exists_bezout_elim_var hcop drop
  have hR0 : aeval (fun r ↦ liftSer (Ψ r)) R = 0 := by
    have hlift_aeval (P : MvPolynomial (Fin 15) K) :
        aeval (fun r ↦ liftSer (Ψ r)) P = liftSer (aeval Ψ P) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [liftSer, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p r ih => simp only [map_mul, aeval_X, ih]
    rw [← hUV, map_add, map_mul, map_mul, hlift_aeval A, hlift_aeval B, hA0, hB0,
      map_zero, mul_zero, mul_zero, add_zero]
  have hΨ_all_g : ∀ r : Fin 15, IsGraded (liftSer (Ψ r)) := fun r n ↦ by
    change (PowerSeries.coeff n (PowerSeries.map (rename emb).toRingHom (Ψ r))).IsHomogeneous n
    rw [PowerSeries.coeff_map]; exact hhom_ren (hΨg r n)
  have hcomp0 : aeval (fun r ↦ gradedComp Z (liftSer (Ψ r))) R = 0 := by
    rw [← gradedComp_aeval hZ0 hΨ_all_g R, hR0, gradedComp_zero]
  -- Express `R = rename drop.succAbove R14'` (since `R.degreeOf drop = 0`).
  have hR_not_drop : drop ∉ R.vars := by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]; exact hR_deg
  let invDrop : Fin 15 → Fin 14 := fun r ↦
    if h : r = drop then 0 else (Fin.exists_succAbove_eq h).choose
  let R14' : MvPolynomial (Fin 14) K := rename invDrop R
  have hR14' : rename drop.succAbove R14' = R := by
    rw [MvPolynomial.rename_rename]
    have hvars : ∀ r ∈ R.vars, (drop.succAbove ∘ invDrop) r = r := fun r hr ↦ by
      have hne : r ≠ drop := fun h ↦ hR_not_drop (h ▸ hr)
      simp only [Function.comp_apply, invDrop, dif_neg hne]
      exact (Fin.exists_succAbove_eq hne).choose_spec
    have hren_eq : ∀ P : MvPolynomial (Fin 15) K,
        (∀ r ∈ P.vars, (drop.succAbove ∘ invDrop) r = r) →
        rename (drop.succAbove ∘ invDrop) P = P := fun P hP ↦ by
      conv_lhs => rw [P.as_sum]
      conv_rhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [MvPolynomial.rename_monomial]
      congr 1
      have hcongr : Finsupp.mapDomain (drop.succAbove ∘ invDrop) d = Finsupp.mapDomain id d :=
        Finsupp.mapDomain_congr fun r hr ↦
          hP r ((MvPolynomial.mem_vars_iff_mem_support r).mpr ⟨d, hd, hr⟩)
      rw [hcongr, Finsupp.mapDomain_id]
    exact hren_eq R hvars
  have hR14'_ne : R14' ≠ 0 := fun h0 ↦ hR_ne (by rw [← hR14', h0, map_zero])
  rw [← hR14', MvPolynomial.aeval_rename] at hcomp0
  have hcomp_eq : (fun r ↦ gradedComp Z (liftSer (Ψ r))) ∘ drop.succAbove =
      fun j : Fin 14 ↦ PowerSeries.C (X (Sum.inl j) : MvPolynomial (Fin 14 ⊕ Empty) K) * PowerSeries.X := by
    funext j; exact hZinv j
  rw [hcomp_eq] at hcomp0
  change homogSerInl (β := Empty) R14' = 0 at hcomp0
  obtain ⟨k, -, hk_ne, -⟩ := RegCascade.exists_order hR14'_ne
  have hc := congrArg (PowerSeries.coeff k) hcomp0
  rw [map_zero, coeff_homogSerInl] at hc
  exact hk_ne (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (hc.trans (map_zero _).symm))

end BezoutElim

/-! ## Section 3: Cleared Factors, Symmetric Restriction, Local Unit & L1 for `SingData` -/

private abbrev InitRingR2 (K : Type*) [Field K] := MvPolynomial (InitialVertex 4) K

private abbrev hatA_r2 (Q : MvPolynomial (Vertex 4) K) (c : Fin 5) : InitRingR2 K :=
  upperA4 (polyFn Q) c

private abbrev hatB_r2 (Q : MvPolynomial (Vertex 4) K) (c : Fin 5) : InitRingR2 K :=
  upperB4 (polyFn Q) c

private def taylorR2 (y0 : InitialData 4 K) : InitRingR2 K →ₐ[K] Ser (Vertex 5) K :=
  aeval (regPath y0)

private theorem constantCoeff_taylorR2 (y0 : InitialData 4 K) (P : InitRingR2 K) :
    PowerSeries.constantCoeff (taylorR2 y0 P) = C (eval y0 P) := by
  change PowerSeries.constantCoeff (aeval (regPath y0) P) = C (eval y0 P)
  induction P using MvPolynomial.induction_on with
  | C a => simp [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, eval_X, ih, regPath, map_add, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, add_zero]

private theorem isGraded_regPath (y0 : InitialData 4 K) (M : InitialVertex 4) :
    IsGraded (regPath y0 M) :=
  isGraded_add (isGraded_C_C (y0 M)) (isGraded_C_X_mul_X M.1)

private theorem isGraded_taylorR2 (y0 : InitialData 4 K) (P : InitRingR2 K) :
    IsGraded (taylorR2 y0 P) :=
  isGraded_aeval (isGraded_regPath y0) P

private theorem isGraded_regUpSer {Q : MvPolynomial (Vertex 4) K} {y0 : InitialData 4 K}
    (hreg : ∀ m, eval (lower4 y0 m) (pderiv top4V Q) ≠ 0) (i : Fin 5) (v : Vertex 4) :
    IsGraded (regUpSer Q y0 i v) := by
  have hlin (m : Fin 5) (w : Vertex 4) : IsGraded (regLin y0 m w) := by
    unfold regLin regLowEta
    split_ifs
    · simpa using isGraded_C_C (lower4 y0 m w)
    · exact isGraded_add (isGraded_C_C _) (isGraded_C_X_mul_X _)
  have hSA (m : Fin 5) : IsGraded (regSA Q y0 m) := isGraded_eval₂_C (hlin m) _
  have hSB (m : Fin 5) : IsGraded (regSB Q y0 m) := isGraded_eval₂_C (hlin m) _
  unfold regUpSer
  split_ifs with hlt heq
  · exact isGraded_regPath y0 ⟨_, hlt⟩
  · refine isGraded_mul (isGraded_neg (hSB _)) ?_
    unfold regInv
    rw [dite_eq_right (hreg _)]
    exact isGraded_invOfUnit (hSA _) (hreg _) (constantCoeff_regSA Q y0 _)
  · exact isGraded_zero

private theorem isGraded_regF {Q : MvPolynomial (Vertex 4) K} {y0 : InitialData 4 K}
    {U : Vertex 4 → K} (hreg : ∀ m, eval (lower4 y0 m) (pderiv top4V Q) ≠ 0)
    (i : Fin 5) (r : Fin 15) : IsGraded (regF Q y0 U i r) :=
  isGraded_sub (isGraded_regUpSer hreg i (v4Low r)) (isGraded_C_C _)

private theorem taylorR2_ne_zero [Infinite K] (y0 : InitialData 4 K) {P : InitRingR2 K}
    (hP : P ≠ 0) : taylorR2 y0 P ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP
  have hall : ∀ (η : Vertex 5 → K) (k : ℕ),
      PowerSeries.coeff k (PowerSeries.map (MvPolynomial.eval η) (taylorR2 y0 P)) = 0 := by
    intro η k; rw [h0, map_zero, map_zero]
  let η0 : Vertex 5 → K := fun v ↦ if hw : weight v < 4 then z ⟨v, hw⟩ - y0 ⟨v, hw⟩ else 0
  have hpoly : ∀ Q' : InitRingR2 K,
      PowerSeries.map (MvPolynomial.eval η0) (taylorR2 y0 Q') =
        (aeval (fun M : InitialVertex 4 ↦ Polynomial.C (y0 M) + Polynomial.C (η0 M.1) * Polynomial.X) Q' :
          Polynomial K) := by
    intro Q'
    induction Q' using MvPolynomial.induction_on with
    | C a =>
      simp [taylorR2, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      simp only [map_add, hp, hq, Polynomial.coe_add]
    | mul_X p M ih =>
      simp only [taylorR2, map_mul, aeval_X, Polynomial.coe_mul] at ih ⊢
      rw [ih]
      congr 1
      refine PowerSeries.ext fun n ↦ ?_
      cases n with
      | zero => simp [regPath]
      | succ m =>
        cases m with
        | zero => simp [regPath]
        | succ m => simp [regPath]
  have hPpoly : (aeval (fun M : InitialVertex 4 ↦ Polynomial.C (y0 M) + Polynomial.C (η0 M.1) * Polynomial.X) P :
      Polynomial K) = 0 := by
    ext k
    have h1 := hall η0 k
    rw [hpoly P, Polynomial.coeff_coe] at h1
    exact h1
  have hev1 := congrArg (Polynomial.eval (1 : K)) hPpoly
  rw [Polynomial.eval_zero] at hev1
  have hev_eq : ∀ Q' : InitRingR2 K, Polynomial.eval (1 : K)
      (aeval (fun M : InitialVertex 4 ↦ Polynomial.C (y0 M) + Polynomial.C (η0 M.1) * Polynomial.X) Q') =
      eval z Q' := by
    intro Q'
    induction Q' using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p M ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, mul_one, eval_X, ih, η0, M.2, ↓reduceDIte, add_sub_cancel]
  rw [hev_eq P] at hev1
  exact hz hev1

/-- Cleared reduced factorization of `(hatA, hatB)` in the 26-variable UFD `InitRingR2 K`. -/
private theorem cleared_reduced_r2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q) (ht : top4V ∈ Q.vars)
    (hC : Consistent5 (polyFn Q)) :
    ∃ (N D : InitRingR2 K) (G : Fin 5 → InitRingR2 K), D ≠ 0 ∧ IsRelPrime N D ∧
      (∀ c, hatA_r2 Q c = G c * D) ∧ (∀ c, hatB_r2 Q c = -G c * N) := by
  classical
  have hcross (c d : Fin 5) : hatA_r2 Q c * hatB_r2 Q d = hatA_r2 Q d * hatB_r2 Q c := by
    have h := sub_eq_zero.mp (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC c d)
    change upperB4 (polyFn Q) c * upperA4 (polyFn Q) d =
      upperB4 (polyFn Q) d * upperA4 (polyFn Q) c at h
    linear_combination -h
  have hA0 : hatA_r2 Q 0 ≠ 0 := upperA4_ne_zero_of_irreducible_top hMA hI ht 0
  let _ : GCDMonoid (InitRingR2 K) := UniqueFactorizationMonoid.toGCDMonoid (InitRingR2 K)
  obtain ⟨D, N, hD, hN, hrel⟩ := extract_gcd (hatA_r2 Q 0) (-hatB_r2 Q 0)
  set H := gcd (hatA_r2 Q 0) (-hatB_r2 Q 0)
  have hH0 : H ≠ 0 := fun hz ↦ hA0 (by rw [hD, hz, zero_mul])
  have hD0 : D ≠ 0 := fun hz ↦ hA0 (by rw [hD, hz, mul_zero])
  have hND : IsRelPrime N D := (gcd_isUnit_iff_isRelPrime.mp hrel).symm
  have hex : ∀ c, ∃ g, hatA_r2 Q c = g * D ∧ hatB_r2 Q c = -g * N := by
    intro c
    have hratio : hatA_r2 Q c * N = D * (-hatB_r2 Q c) := by
      apply mul_left_cancel₀ hH0
      linear_combination -(hcross c 0) - hatA_r2 Q c * hN - hatB_r2 Q c * hD
    obtain ⟨g, hg⟩ := hND.symm.dvd_of_dvd_mul_right ⟨-hatB_r2 Q c, hratio⟩
    refine ⟨g, by rw [hg, mul_comm], ?_⟩
    apply mul_left_cancel₀ hD0
    linear_combination hratio - N * hg
  choose G hG using hex
  exact ⟨N, D, G, hD0, hND, fun c ↦ (hG c).1, fun c ↦ (hG c).2⟩

private theorem eval₂_congr_vars {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [DecidableEq σ] {f : R →+* S} {g₁ g₂ : σ → S} {P : MvPolynomial σ R}
    (h : ∀ v ∈ P.vars, g₁ v = g₂ v) : eval₂ f g₁ P = eval₂ f g₂ P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [h v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

private theorem notMem_vars_killVarBT_r2 (v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    v ∉ (killVarBT v P).vars := by
  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
  exact degreeOf_killVarBT_self v P

private theorem notMem_vars_pderiv_r2 {v : Vertex 4} {P : MvPolynomial (Vertex 4) K}
    (h : P.degreeOf v ≤ 1) : v ∉ (pderiv v P).vars := by
  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
  exact degreeOf_pderiv_self_eq_zero_bt h

/-- Clearing of `taylorR2 y0 (hatA_r2 Q i)` and `taylorR2 y0 (hatB_r2 Q i)` into `regF`. -/
private theorem taylorR2_clear_upper [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {y0 : InitialData 4 K} {U : Vertex 4 → K}
    (hreg : ∀ m, eval (lower4 y0 m) (pderiv top4V Q) ≠ 0)
    (hU : ∀ i, upLimB y0 (lowVal Q y0) i = U) (i : Fin 5) :
    taylorR2 y0 (hatA_r2 Q i) =
      (∏ m ∈ Finset.univ.erase i, taylorR2 y0 (lowerA4 (polyFn Q) m)) *
        aeval (regF Q y0 U i) (regPsi U (pderiv top4V Q)) ∧
    taylorR2 y0 (hatB_r2 Q i) =
      (∏ m ∈ Finset.univ.erase i, taylorR2 y0 (lowerA4 (polyFn Q) m)) *
        aeval (regF Q y0 U i) (regPsi U (killVarBT top4V Q)) := by
  rw [aeval_regF_regPsi hU i, aeval_regF_regPsi hU i]
  -- Check `taylorR2 y0 (lowerA4 (polyFn Q) m) = regSA Q y0 m` and `lowerB4 = regSB`!
  have hlowAB (m : Fin 5) :
      taylorR2 y0 (lowerA4 (polyFn Q) m) = regSA Q y0 m ∧
      taylorR2 y0 (lowerB4 (polyFn Q) m) = regSB Q y0 m := by
    have hvec (t : K) (v : Vertex 4) :
        taylorR2 y0 (lowerVec4 (C t) m v) =
          if v = top4V then PowerSeries.C (C t) else regLin y0 m v := by
      unfold lowerVec4 regLin regLowEta lower4 ext0
      by_cases hv : v = top4V
      · subst hv
        have hw4 : ¬ weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by
          have : weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
          omega
        simp [hw4, taylorR2, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · have hw : weight (Fin.insertNth m false v : Vertex 5) < 4 := by
          have h1 : ∀ (k : Fin 5) (w : Vertex 4), w ≠ top4V →
              weight (Fin.insertNth k false w : Vertex 5) < 4 := by decide
          exact h1 m v hv
        simp [hv, hw, taylorR2, regPath]
    have hmap_homog (n d : Vertex 4 → InitRingR2 K) :
        taylorR2 y0 (homog4 (polyFn Q) n d) =
          homog4 (polyFn Q) (fun v ↦ taylorR2 y0 (n v)) (fun v ↦ taylorR2 y0 (d v)) := by
      simp only [homog4, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes]
    have hev_kill (f : K →+* Ser (Vertex 5) K) (g : Vertex 4 → Ser (Vertex 5) K) :
        eval₂ f (update g top4V 0) Q = eval₂ f g (killVarBT top4V Q) := by
      have hQ := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
      have h0 := congrArg (eval₂ f (update g top4V 0)) hQ
      rw [eval₂_add, eval₂_mul, eval₂_X, update_self, zero_mul, add_zero] at h0
      rw [h0]
      refine eval₂_congr_vars fun v hv ↦ ?_
      have hne : v ≠ top4V := fun h ↦ notMem_vars_killVarBT_r2 top4V Q (h ▸ hv)
      rw [update_of_ne hne]
    have hB : taylorR2 y0 (lowerB4 (polyFn Q) m) = regSB Q y0 m := by
      unfold lowerB4 regSB
      rw [hmap_homog]
      have h1 : (fun v ↦ taylorR2 y0 (lowerVec4 0 m v)) = update (regLin y0 m) top4V 0 := by
        funext v; rw [← map_zero C, hvec 0 v]
        by_cases hv : v = top4V <;> simp [hv]
      have h2 : (fun v : Vertex 4 ↦ taylorR2 y0 ((1 : Vertex 4 → InitRingR2 K) v)) = 1 :=
        funext fun _ ↦ map_one _
      rw [h1, h2]
      have hhom := homog4_eq_eval₂ (K := K) (A := Ser (Vertex 5) K) hMA (update (regLin y0 m) top4V 0)
      rw [hhom]
      have halg : (algebraMap K (Ser (Vertex 5) K)) = regCK := by
        ext a; simp [regCK, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      rw [halg, hev_kill]
    have hA : taylorR2 y0 (lowerA4 (polyFn Q) m) = regSA Q y0 m := by
      have hsub : lowerA4 (polyFn Q) m =
          homog4 (polyFn Q) (lowerVec4 1 m) 1 - lowerB4 (polyFn Q) m := rfl
      rw [hsub, map_sub, hmap_homog, hB]
      have h1 : (fun v ↦ taylorR2 y0 (lowerVec4 1 m v)) = update (regLin y0 m) top4V 1 := by
        funext v; rw [← map_one C, hvec 1 v]
        by_cases hv : v = top4V <;> simp [hv]
      have h2 : (fun v : Vertex 4 ↦ taylorR2 y0 ((1 : Vertex 4 → InitRingR2 K) v)) = 1 :=
        funext fun _ ↦ map_one _
      rw [h1, h2]
      have hhom1 := homog4_eq_eval₂ (K := K) (A := Ser (Vertex 5) K) hMA (update (regLin y0 m) top4V 1)
      have halg : (algebraMap K (Ser (Vertex 5) K)) = regCK := by
        ext a; simp [regCK, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      rw [hhom1, halg]
      have hQ := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
      have h1' := congrArg (eval₂ regCK (update (regLin y0 m) top4V 1)) hQ
      rw [eval₂_add, eval₂_mul, eval₂_X, update_self, one_mul] at h1'
      have hkill_upd : eval₂ regCK (update (regLin y0 m) top4V 1) (killVarBT top4V Q) =
          eval₂ regCK (regLin y0 m) (killVarBT top4V Q) := by
        refine eval₂_congr_vars fun v hv ↦ ?_
        have hne : v ≠ top4V := fun h ↦ notMem_vars_killVarBT_r2 top4V Q (h ▸ hv)
        rw [update_of_ne hne]
      have hpd_upd : eval₂ regCK (update (regLin y0 m) top4V 1) (pderiv top4V Q) =
          eval₂ regCK (regLin y0 m) (pderiv top4V Q) := by
        refine eval₂_congr_vars fun v hv ↦ ?_
        have hne : v ≠ top4V := fun h ↦
          notMem_vars_pderiv_r2 (hMA top4V) (h ▸ hv)
        rw [update_of_ne hne]
      rw [hkill_upd, hpd_upd] at h1'
      unfold regSA regSB
      linear_combination h1'
    exact ⟨hA, hB⟩
  -- Now prove `taylorR2 y0 (upperN4 0 i v) = taylorR2 y0 (upperD4 1 i v) * regUpSer Q y0 i v`!
  have hscale (v : Vertex 4) :
      taylorR2 y0 (upperN4 (polyFn Q) 0 i v) =
        taylorR2 y0 (upperD4 (polyFn Q) 1 i v) * regUpSer Q y0 i v := by
    unfold upperN4 upperD4 regUpSer
    split_ifs with hlt heq
    · simp [taylorR2]
    · rw [map_neg, (hlowAB _).1, (hlowAB _).2]
      unfold regInv
      rw [dite_eq_right (hreg _)]
      have hmul := PowerSeries.mul_invOfUnit (regSA Q y0 (missCoord (Fin.insertNth i true v)))
        (Units.map (C : K →+* MvPolynomial (Vertex 5) K).toMonoidHom
          (Units.mk0 _ (hreg (missCoord (Fin.insertNth i true v)))))
        (by simpa using constantCoeff_regSA Q y0 (missCoord (Fin.insertNth i true v)))
      calc
        -regSB Q y0 _ = -(regSB Q y0 _) * 1 := by ring
        _ = -(regSB Q y0 _) * (regSA Q y0 _ * PowerSeries.invOfUnit (regSA Q y0 _) _) := by
          rw [hmul]
        _ = regSA Q y0 _ * (-(regSB Q y0 _) * PowerSeries.invOfUnit (regSA Q y0 _) _) := by ring
    · simp
  -- Apply Boolean homogenization scaling!
  let φ := taylorR2 y0
  let n : Vertex 4 → Ser (Vertex 5) K := fun v ↦ φ (upperN4 (polyFn Q) 0 i v)
  let d : Vertex 4 → Ser (Vertex 5) K := fun v ↦ φ (upperD4 (polyFn Q) 1 i v)
  have htop : ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 ∧
      weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
    have : weight (Fin.insertNth i true top4V : Vertex 5) = 5 :=
      (show ∀ k : Fin 5, weight (Fin.insertNth k true top4V : Vertex 5) = 5 by decide) i
    omega
  have hdtop : d top4V = 1 := by simp [d, upperD4, htop]
  have hn1 : (fun v ↦ φ (upperN4 (polyFn Q) 1 i v)) = update n top4V 1 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [n, upperN4, htop]
    · simp only [update_of_ne hv, n, upperN4]
      have hwt : weight (Fin.insertNth i true v : Vertex 5) < 4 ∨
          weight (Fin.insertNth i true v : Vertex 5) = 4 := by
        have h1 : ∀ (k : Fin 5) (w : Vertex 4), w ≠ top4V →
            weight (Fin.insertNth k true w : Vertex 5) ≤ 4 := by decide
        have := h1 i v hv; omega
      rcases hwt with hw | hw <;> simp [hw]
  have hd0 : (fun v ↦ φ (upperD4 (polyFn Q) 0 i v)) = update d top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [d, upperD4, htop]
    · simp only [update_of_ne hv, d, upperD4]
      have hwt : weight (Fin.insertNth i true v : Vertex 5) < 4 ∨
          weight (Fin.insertNth i true v : Vertex 5) = 4 := by
        have h1 : ∀ (k : Fin 5) (w : Vertex 4), w ≠ top4V →
            weight (Fin.insertNth k true w : Vertex 5) ≤ 4 := by decide
        have := h1 i v hv; omega
      rcases hwt with hw | hw <;> simp [hw]
  have hdn (t : Ser (Vertex 5) K) :
      update n top4V t = fun v ↦ d v * update (regUpSer Q y0 i) top4V t v := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [hdtop]
    · simpa only [update_of_ne hv] using hscale v
  have hd1 : update d top4V 1 = d := update_eq_self_iff.mpr hdtop.symm
  have hn0 : update n top4V 0 = n := update_eq_self_iff.mpr (by
    dsimp only [n]; simp [upperN4, htop])
  have hprod : (∏ v, d v) = ∏ m ∈ Finset.univ.erase i, φ (lowerA4 (polyFn Q) m) := by
    have hbij : ∏ v : Vertex 4, d v =
        ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight (Fin.insertNth i true v : Vertex 5) = 4),
          φ (lowerA4 (polyFn Q) (missCoord (Fin.insertNth i true v))) := by
      rw [← Finset.prod_subset (Finset.filter_subset
          (fun v : Vertex 4 ↦ weight (Fin.insertNth i true v : Vertex 5) = 4) Finset.univ)]
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        have heq := (Finset.mem_filter.mp hv).2
        simp [d, upperD4, heq]
      · intro v _ hv
        have hne : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by
          simpa using hv
        simp [d, upperD4, hne]
    rw [hbij]
    refine Finset.prod_nbij (fun v ↦ missCoord (Fin.insertNth i true v)) ?_ ?_ ?_ ?_
    · intro v hv
      have heq := (Finset.mem_filter.mp hv).2
      have hne : missCoord (Fin.insertNth i true v) ≠ i :=
        (show ∀ (k : Fin 5) (w : Vertex 4), weight (Fin.insertNth k true w : Vertex 5) = 4 →
          missCoord (Fin.insertNth k true w) ≠ k by decide) i v heq
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      exact (show ∀ (k : Fin 5) (w₁ w₂ : Vertex 4),
        weight (Fin.insertNth k true w₁ : Vertex 5) = 4 →
        weight (Fin.insertNth k true w₂ : Vertex 5) = 4 →
        missCoord (Fin.insertNth k true w₁) = missCoord (Fin.insertNth k true w₂) →
        w₁ = w₂ by decide) i v₁ v₂ h1 h2 heq
    · intro m hm
      have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      have hex : ∃ v : Vertex 4, weight (Fin.insertNth i true v : Vertex 5) = 4 ∧
          missCoord (Fin.insertNth i true v) = m :=
        (show ∀ (k m' : Fin 5), m' ≠ k → ∃ v : Vertex 4,
          weight (Fin.insertNth k true v : Vertex 5) = 4 ∧
          missCoord (Fin.insertNth k true v) = m' by decide) i m hmi
      obtain ⟨v, hv1, hv2⟩ := hex
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩, hv2⟩
    · intro _ _; rfl
  have hmap_homog (a' b' : Vertex 4 → InitRingR2 K) :
      φ (homog4 (polyFn Q) a' b') =
        homog4 (polyFn Q) (fun v ↦ φ (a' v)) (fun v ↦ φ (b' v)) := by
    simp only [homog4, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes]
  have hhom (t : Ser (Vertex 5) K) :
      homog4 (polyFn Q) (update n top4V t) d =
        (∏ v, d v) * homog4 (polyFn Q) (update (regUpSer Q y0 i) top4V t) 1 := by
    rw [hdn]
    have hh := homog4_mul (polyFn Q) d (update (regUpSer Q y0 i) top4V t) 1
    simpa only [Pi.one_apply, mul_one] using hh
  have heval_B : homog4 (polyFn Q) (update (regUpSer Q y0 i) top4V 0) 1 =
      aeval (regUpSer Q y0 i) (killVarBT top4V Q) := by
    rw [homog4_eq_eval₂ (K := K) (A := Ser (Vertex 5) K) hMA, aeval_def]
    have hQ := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
    have h0 := congrArg (eval₂ (algebraMap K (Ser (Vertex 5) K)) (update (regUpSer Q y0 i) top4V 0)) hQ
    rw [eval₂_add, eval₂_mul, eval₂_X, update_self, zero_mul, add_zero] at h0
    rw [h0]
    refine eval₂_congr_vars fun v hv ↦ ?_
    have hne : v ≠ top4V := fun h ↦ notMem_vars_killVarBT_r2 top4V Q (h ▸ hv)
    rw [update_of_ne hne]
  have heval_A : homog4 (polyFn Q) (update (regUpSer Q y0 i) top4V 1) 1 -
      homog4 (polyFn Q) (update (regUpSer Q y0 i) top4V 0) 1 =
      aeval (regUpSer Q y0 i) (pderiv top4V Q) := by
    rw [homog4_eq_eval₂ (K := K) (A := Ser (Vertex 5) K) hMA,
      homog4_eq_eval₂ (K := K) (A := Ser (Vertex 5) K) hMA]
    have hQ := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
    have h1 := congrArg (eval₂ (algebraMap K (Ser (Vertex 5) K)) (update (regUpSer Q y0 i) top4V 1)) hQ
    have h0 := congrArg (eval₂ (algebraMap K (Ser (Vertex 5) K)) (update (regUpSer Q y0 i) top4V 0)) hQ
    rw [eval₂_add, eval₂_mul, eval₂_X, update_self, one_mul] at h1
    rw [eval₂_add, eval₂_mul, eval₂_X, update_self, zero_mul, add_zero] at h0
    have hkill_eq : eval₂ (algebraMap K (Ser (Vertex 5) K)) (update (regUpSer Q y0 i) top4V 1)
          (killVarBT top4V Q) =
        eval₂ (algebraMap K (Ser (Vertex 5) K)) (update (regUpSer Q y0 i) top4V 0)
          (killVarBT top4V Q) := by
      refine eval₂_congr_vars fun v hv ↦ ?_
      have hne : v ≠ top4V := fun h ↦ notMem_vars_killVarBT_r2 top4V Q (h ▸ hv)
      rw [update_of_ne hne, update_of_ne hne]
    have hpd_eq : eval₂ (algebraMap K (Ser (Vertex 5) K)) (update (regUpSer Q y0 i) top4V 1)
          (pderiv top4V Q) = aeval (regUpSer Q y0 i) (pderiv top4V Q) := by
      rw [aeval_def]
      refine eval₂_congr_vars fun v hv ↦ ?_
      have hne : v ≠ top4V := fun h ↦ notMem_vars_pderiv_r2 (hMA top4V) (h ▸ hv)
      rw [update_of_ne hne]
    rw [hkill_eq, hpd_eq] at h1
    linear_combination h1 - h0
  constructor
  · change φ (upperA4 (polyFn Q) i) = _
    unfold upperA4
    rw [hmap_homog, hn1, hd0]
    have htop_hom : homog4 (polyFn Q) (update n top4V 1) (update d top4V 0) =
        homog4 (polyFn Q) (update n top4V 1) d - homog4 (polyFn Q) (update n top4V 0) d := by
      unfold homog4
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_sub]
      congr 1
      by_cases hts : top4V ∈ s
      · have hnotc : top4V ∉ sᶜ := by simpa using hts
        have hcomp (t s' : Ser (Vertex 5) K) :
            ∏ w ∈ sᶜ, (update d top4V s' w - update n top4V t w) = ∏ w ∈ sᶜ, (d w - n w) := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hne : w ≠ top4V := fun h ↦ hnotc (h ▸ hw)
          rw [update_of_ne hne, update_of_ne hne]
        have herase (t : Ser (Vertex 5) K) :
            ∏ w ∈ s.erase top4V, update n top4V t w = ∏ w ∈ s.erase top4V, n w := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          rw [update_of_ne (Finset.mem_erase.mp hw).1]
        rw [← Finset.mul_prod_erase s (fun w ↦ update n top4V 1 w) hts,
          ← Finset.mul_prod_erase s (fun w ↦ update n top4V 0 w) hts,
          update_self, update_self,
          herase, herase, hcomp 1 0, ← hd1, hcomp 1 1, hcomp 0 1, hd1]
        ring
      · have hinc : top4V ∈ sᶜ := by simpa using hts
        have hmem (t : Ser (Vertex 5) K) :
            ∏ w ∈ s, update n top4V t w = ∏ w ∈ s, n w := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hne : w ≠ top4V := fun h ↦ hts (h ▸ hw)
          rw [update_of_ne hne]
        have herase (t s' : Ser (Vertex 5) K) :
            ∏ w ∈ sᶜ.erase top4V, (update d top4V s' w - update n top4V t w) =
              ∏ w ∈ sᶜ.erase top4V, (d w - n w) := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hne : w ≠ top4V := (Finset.mem_erase.mp hw).1
          rw [update_of_ne hne, update_of_ne hne]
        rw [hmem 1, hmem 0,
          ← Finset.mul_prod_erase sᶜ (fun w ↦ update d top4V 0 w - update n top4V 1 w) hinc,
          ← Finset.mul_prod_erase sᶜ (fun w ↦ d w - update n top4V 1 w) hinc,
          ← Finset.mul_prod_erase sᶜ (fun w ↦ d w - update n top4V 0 w) hinc,
          update_self, update_self, update_self, hdtop,
          herase 1 0, ← hd1, herase 1 1, herase 0 1, hd1]
        ring
    rw [htop_hom, hhom 1, hhom 0, ← mul_sub, hprod, heval_A]
  · change φ (upperB4 (polyFn Q) i) = _
    unfold upperB4
    rw [hmap_homog]
    change homog4 (polyFn Q) n d = _
    rw [← hn0, hhom 0, hprod, heval_B]

/-- **Arbitrary-Onto Local Unit Theorem:**
If `Q` satisfies `SingData Q` at a regular layered point `x` and face `c` has surjective Jacobian
`RegCascade.act (regM Q (layB ...) c)`, then in any reduced factorization `hatA = G * D`,
`hatB = -G * N`, **`eval (layB ...) (G c) ≠ 0`**! -/
theorem anchor_unit_of_onto [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {N D : InitRingR2 K} {G : Fin 5 → InitRingR2 K}
    (hfacA : ∀ i, hatA_r2 Q i = G i * D)
    (hfacB : ∀ i, hatB_r2 Q i = -G i * N)
    {c : Fin 5} (honto : Function.Surjective (RegCascade.act (regM Q (layB (x 0) (x 1) (x 2) (x 3)) c))) :
    eval (layB (x 0) (x 1) (x 2) (x 3)) (G c) ≠ 0 := by
  classical
  set y0 := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hreg : ∀ m, eval (lower4 y0 m) (pderiv top4V Q) ≠ 0 := fun m ↦ by
    rw [(eval_layB_A_B hMA x m).1]; exact hAx
  have hU : ∀ i, upLimB y0 (lowVal Q y0) i = U := fun i ↦ upLimB_layB_eq_layU hMA h.hΔ hαx hAx i
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, -⟩ := sing_reg_setup h hαx hAx
  obtain ⟨hclrA, hclrB⟩ := taylorR2_clear_upper hMA hreg hU c
  -- Right inverse `S_c : (Fin 15 → K) → (Vertex 5 → K)` of `J_c := act (regM Q y0 c)`.
  obtain ⟨S_c, hSc⟩ := RegCascade.exists_rightInv (regM Q y0 c) honto
  -- Linear map `L : (Fin 15 ⊕ Vertex 5 → K) → (Vertex 5 → K)` with `J_c (L (z, u)) = z` and `L` surjective!
  let L : Vertex 5 → (Fin 15 ⊕ Vertex 5) → K := fun v w ↦
    match w with
    | Sum.inl r => S_c v r
    | Sum.inr u => (if v = u then 1 else 0) - ∑ r : Fin 15, S_c v r * regM Q y0 c r u
  have hJL : ∀ (z : Fin 15 → K) (u : Vertex 5 → K),
      RegCascade.act (regM Q y0 c) (RegCascade.act L (Sum.elim z u)) = z := by
    intro z u
    have hL_act : RegCascade.act L (Sum.elim z u) =
        RegCascade.act S_c z + (u - RegCascade.act S_c (RegCascade.act (regM Q y0 c) u)) := by
      funext v
      simp only [RegCascade.act, Pi.add_apply, Pi.sub_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, L, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
    have hact_sub (a b : Vertex 5 → K) :
        RegCascade.act (regM Q y0 c) (a - b) =
          RegCascade.act (regM Q y0 c) a - RegCascade.act (regM Q y0 c) b := by
      funext r; simp [RegCascade.act, mul_sub, Finset.sum_sub_distrib]
    rw [hL_act, RegCascade.act_add, hact_sub, hSc z, hSc]
    abel
  have hL_surj : Function.Surjective (RegCascade.act L) := by
    intro η
    refine ⟨Sum.elim (RegCascade.act (regM Q y0 c) η) η, ?_⟩
    funext v
    simp only [RegCascade.act, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, L,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcancel' : (∑ r : Fin 15, S_c v r * ∑ x : Vertex 5, regM Q y0 c r x * η x) =
        ∑ w : Vertex 5, ∑ r : Fin 15, S_c v r * regM Q y0 c r w * η w := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hcancel']; ring
  -- Pull back `regF c` along `L` into `Ser (Fin 15 ⊕ Vertex 5) K`!
  let Ψ : Fin 15 → Ser (Fin 15 ⊕ Vertex 5) K := fun r ↦ pullSer L (regF Q y0 U c r)
  have hΨg : ∀ r, IsGraded (Ψ r) := fun r ↦ isGraded_pullSer L (isGraded_regF hreg c r)
  have hΨ0 : ∀ r, PowerSeries.constantCoeff (Ψ r) = 0 := fun r ↦ by
    dsimp only [Ψ]; rw [constantCoeff_pullSer, hF0 c r, map_zero]
  have hΨ1 : ∀ r, PowerSeries.coeff 1 (Ψ r) = X (Sum.inl r) := fun r ↦ by
    rw [coeff_pullSer, hF1 c r]
    refine MvPolynomial.funext fun w ↦ ?_
    rw [RegCascade.eval_pull, RegCascade.eval_linForm, eval_X]
    have h1 := congrFun (hJL (fun r' ↦ w (Sum.inl r')) (fun u ↦ w (Sum.inr u))) r
    have hw : Sum.elim (fun r' ↦ w (Sum.inl r')) (fun u ↦ w (Sum.inr u)) = w := by
      funext x; cases x <;> rfl
    rw [hw] at h1
    exact h1
  obtain ⟨Z, hZg, hZ0, hZ1, _, hZinv⟩ := exists_graded_inverse Ψ hΨg hΨ0 hΨ1
  -- Apply `gradedComp Z ∘ pullSer L` to `hclrA` and `hclrB`!
  set μc := ∏ m ∈ Finset.univ.erase c, taylorR2 y0 (lowerA4 (polyFn Q) m)
  have hμ_gr : IsGraded μc := by
    refine Finset.prod_induction _ IsGraded (fun _ _ ha hb ↦ isGraded_mul ha hb) isGraded_one
      fun m _ ↦ isGraded_taylorR2 y0 _
  have hμ_c0 : PowerSeries.constantCoeff μc = C ((eval x (allDegA Q)) ^ 4) := by
    rw [map_prod]
    have hterm (m : Fin 5) : PowerSeries.constantCoeff (taylorR2 y0 (lowerA4 (polyFn Q) m)) =
        C (eval x (allDegA Q)) := by
      rw [constantCoeff_taylorR2, eval_lowerA4 (multiAffine4_polyFn hMA)]
      have hs : slope4 (polyFn Q) (lower4 y0 m) = eval (lower4 y0 m) (pderiv top4V Q) := by
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y0 m) 1
        have h0 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y0 m) 0
        unfold slope4 polyFn; linear_combination h1 - h0
      rw [hs, (eval_layB_A_B hMA x m).1]
    rw [Finset.prod_congr rfl fun m _ ↦ hterm m, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, map_pow]
  set uSer := gradedComp Z (pullSer L μc)
  have hu_c0 : PowerSeries.constantCoeff uSer = C ((eval x (allDegA Q)) ^ 4) := by
    rw [constantCoeff_gradedComp, constantCoeff_pullSer, hμ_c0]
    simp only [RegCascade.pull, aeval_C, PowerSeries.algebraMap_apply,
      MvPolynomial.algebraMap_eq, PowerSeries.constantCoeff_C]
  have hu_inv : ∃ uInv : Ser (Fin 15 ⊕ Vertex 5) K, uInv * uSer = 1 := by
    let u0 := Units.map (C : K →+* MvPolynomial (Fin 15 ⊕ Vertex 5) K).toMonoidHom
      (Units.mk0 ((eval x (allDegA Q)) ^ 4) (pow_ne_zero 4 hAx))
    refine ⟨PowerSeries.invOfUnit uSer u0, ?_⟩
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit uSer u0 (by simpa [u0] using hu_c0)
  obtain ⟨uInv, huInv⟩ := hu_inv
  -- Assume `eval y0 (G c) = 0` for contradiction!
  intro hGc0
  have hGc_ne : G c ≠ 0 := fun h0 ↦
    upperA4_ne_zero_of_irreducible_top hMA (allDegCandidate_of_isBHCCPoly h.hQ).1.irreducible
      ((allDegCandidate_of_isBHCCPoly h.hQ).1.fullSupport top4V) c
      (show hatA_r2 Q c = 0 by rw [hfacA c, h0, zero_mul])
  have hGc_pull_ne : pullSer L (taylorR2 y0 (G c)) ≠ 0 := by
    have ht_ne := taylorR2_ne_zero y0 hGc_ne
    intro h0; apply ht_ne
    refine PowerSeries.ext fun n ↦ ?_
    have hc := congrArg (PowerSeries.coeff n) h0
    rw [map_zero, coeff_pullSer] at hc
    by_contra hne
    exact RegCascade.pull_ne_zero hL_surj hne hc
  set gSer := gradedComp Z (pullSer L (taylorR2 y0 (G c)))
  have hg_gr : IsGraded gSer := isGraded_gradedComp hZg _
  have hg_ne : gSer ≠ 0 :=
    gradedComp_ne_zero_of_linear_id hZ0 hZ1 (isGraded_pullSer L (isGraded_taylorR2 y0 _)) hGc_pull_ne
  have hg0 : PowerSeries.constantCoeff gSer = 0 := by
    rw [constantCoeff_gradedComp, constantCoeff_pullSer, constantCoeff_taylorR2, hGc0,
      map_zero, map_zero, map_zero, map_zero]
  have hgd : gSer * (uInv * gradedComp Z (pullSer L (taylorR2 y0 D))) =
      homogSerInl (regPsi U (pderiv top4V Q)) := by
    have h1 := congrArg (fun s ↦ gradedComp Z (pullSer L s)) hclrA
    rw [hfacA c, map_mul, pullSer_mul, pullSer_mul, pullSer_aeval, gradedComp_mul hZ0
        (isGraded_pullSer L (isGraded_taylorR2 y0 _)) (isGraded_pullSer L (isGraded_taylorR2 y0 _)),
      gradedComp_mul hZ0 (isGraded_pullSer L hμ_gr) (isGraded_aeval hΨg _),
      gradedComp_aeval hZ0 hΨg] at h1
    have hfun : (fun r ↦ gradedComp Z (Ψ r)) =
        fun r ↦ PowerSeries.C (X (Sum.inl r) : MvPolynomial (Fin 15 ⊕ Vertex 5) K) * PowerSeries.X :=
      funext hZinv
    rw [hfun] at h1
    change gSer * gradedComp Z (pullSer L (taylorR2 y0 D)) =
      uSer * homogSerInl (regPsi U (pderiv top4V Q)) at h1
    calc
      gSer * (uInv * gradedComp Z (pullSer L (taylorR2 y0 D)))
          = uInv * (gSer * gradedComp Z (pullSer L (taylorR2 y0 D))) := by ring
      _ = uInv * (uSer * homogSerInl (regPsi U (pderiv top4V Q))) := by rw [h1]
      _ = (uInv * uSer) * homogSerInl (regPsi U (pderiv top4V Q)) := by ring
      _ = homogSerInl (regPsi U (pderiv top4V Q)) := by rw [huInv, one_mul]
  have hgn : gSer * (-uInv * gradedComp Z (pullSer L (taylorR2 y0 N))) =
      homogSerInl (regPsi U (killVarBT top4V Q)) := by
    have h1 := congrArg (fun s ↦ gradedComp Z (pullSer L s)) hclrB
    rw [hfacB c, map_mul, map_neg, pullSer_mul, pullSer_neg, pullSer_mul, pullSer_aeval,
      gradedComp_mul hZ0 (isGraded_neg (isGraded_pullSer L (isGraded_taylorR2 y0 _)))
        (isGraded_pullSer L (isGraded_taylorR2 y0 _)),
      gradedComp_neg,
      gradedComp_mul hZ0 (isGraded_pullSer L hμ_gr) (isGraded_aeval hΨg _),
      gradedComp_aeval hZ0 hΨg] at h1
    have hfun : (fun r ↦ gradedComp Z (Ψ r)) =
        fun r ↦ PowerSeries.C (X (Sum.inl r) : MvPolynomial (Fin 15 ⊕ Vertex 5) K) * PowerSeries.X :=
      funext hZinv
    rw [hfun] at h1
    change -gSer * gradedComp Z (pullSer L (taylorR2 y0 N)) =
      uSer * homogSerInl (regPsi U (killVarBT top4V Q)) at h1
    calc
      gSer * (-uInv * gradedComp Z (pullSer L (taylorR2 y0 N)))
          = uInv * (-gSer * gradedComp Z (pullSer L (taylorR2 y0 N))) := by ring
      _ = uInv * (uSer * homogSerInl (regPsi U (killVarBT top4V Q))) := by rw [h1]
      _ = (uInv * uSer) * homogSerInl (regPsi U (killVarBT top4V Q)) := by ring
      _ = homogSerInl (regPsi U (killVarBT top4V Q)) := by rw [huInv, one_mul]
  exact false_of_graded_common_factor hcop hB0 hg_gr hg_ne hg0 hgd hgn

/-! ### Adjacent symmetric restriction (`deltaMap`) and Rank-14 L1 Nonvanishing -/

private def swapVertexR2 (c : Fin 4) (v : Vertex 5) : Vertex 5 :=
  fun k ↦ v ((Equiv.swap c.castSucc c.succ) k)

private def deltaVertexR2 (c : Fin 4) (v : Vertex 5) : Vertex 5 :=
  if v c.castSucc = true ∧ v c.succ = false then swapVertexR2 c v else v

private theorem weight_deltaVertexR2 :
    ∀ c : Fin 4, ∀ v : Vertex 5, weight (deltaVertexR2 c v) = weight v := by decide

private def deltaRepR2 (c : Fin 4) (M : InitialVertex 4) : InitialVertex 4 :=
  ⟨deltaVertexR2 c M.1, by rw [weight_deltaVertexR2]; exact M.2⟩

private def deltaMapR2 (c : Fin 4) : InitRingR2 K →ₐ[K] InitRingR2 K := rename (deltaRepR2 c)

private def lowerCodeR2 (m : Fin 5) (v : Vertex 4) : Option (InitialVertex 4) :=
  if h : weight (Fin.insertNth m false v) < 4 then some ⟨_, h⟩ else none

private def faceRepR2 (c : Fin 4) (m : Fin 5) : Fin 5 :=
  if m = c.succ then c.castSucc else m

private def upperCodeR2 (m : Fin 5) (v : Vertex 4) : Option (InitialVertex 4 ⊕ Fin 5) :=
  if h : weight (Fin.insertNth m true v) < 4 then some (Sum.inl ⟨_, h⟩)
  else if weight (Fin.insertNth m true v) = 4 then
    some (Sum.inr (missCoord (Fin.insertNth m true v))) else none

private theorem lowerCode_pair_r2 : ∀ c : Fin 4, ∀ v : Vertex 4,
    (lowerCodeR2 c.castSucc v).map (deltaRepR2 c) =
      (lowerCodeR2 c.succ v).map (deltaRepR2 c) := by decide

private theorem upperCode_pair_r2 : ∀ c : Fin 4, ∀ v : Vertex 4,
    (upperCodeR2 c.castSucc v).map (Sum.map (deltaRepR2 c) (faceRepR2 c)) =
      (upperCodeR2 c.succ v).map (Sum.map (deltaRepR2 c) (faceRepR2 c)) := by
  have hinj : Function.Injective (fun s : Option (InitialVertex 4 ⊕ Fin 5) ↦
      (s.map (Sum.elim some (fun _ ↦ none)),
        s.map (Sum.elim (fun _ ↦ none) some))) := by
    intro a b hab
    rcases a with _ | (a | a) <;> rcases b with _ | (b | b) <;> simpa using hab
  intro c v; apply hinj; apply Prod.ext
  · revert c v; decide
  · revert c v; decide

private theorem map_homog_r2 (φ : InitRingR2 K →ₐ[K] InitRingR2 K)
    (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → InitRingR2 K) :
    φ (homog4 Q n d) = homog4 Q (fun v ↦ φ (n v)) (fun v ↦ φ (d v)) := by
  have hC (t : K) : φ (C t) = C t := φ.commutes t
  simp only [homog4, map_sum, map_mul, map_prod, map_sub, MvPolynomial.algebraMap_eq, hC]

private theorem delta_lowerVec_r2 (c : Fin 4) (t : InitRingR2 K) (m : Fin 5) (v : Vertex 4) :
    deltaMapR2 c (lowerVec4 t m v) =
      ((lowerCodeR2 m v).map (deltaRepR2 c)).elim (deltaMapR2 c t) X := by
  unfold lowerVec4 lowerCodeR2; split_ifs <;> simp [deltaMapR2]

private theorem delta_lowerB_pair_r2 (Q : (Vertex 4 → K) → K) (c : Fin 4) :
    deltaMapR2 c (lowerB4 Q c.castSucc) = deltaMapR2 c (lowerB4 Q c.succ) := by
  unfold lowerB4; rw [map_homog_r2, map_homog_r2]; congr 1
  funext v; rw [delta_lowerVec_r2, delta_lowerVec_r2, lowerCode_pair_r2]

private theorem delta_lowerA_pair_r2 (Q : (Vertex 4 → K) → K) (c : Fin 4) :
    deltaMapR2 c (lowerA4 Q c.castSucc) = deltaMapR2 c (lowerA4 Q c.succ) := by
  have hh : deltaMapR2 c (homog4 Q (lowerVec4 (1 : InitRingR2 K) c.castSucc) 1) =
      deltaMapR2 c (homog4 Q (lowerVec4 (1 : InitRingR2 K) c.succ) 1) := by
    rw [map_homog_r2, map_homog_r2]; congr 1
    funext v; rw [delta_lowerVec_r2, delta_lowerVec_r2, lowerCode_pair_r2]
  change deltaMapR2 c (_ - lowerB4 Q c.castSucc) = deltaMapR2 c (_ - lowerB4 Q c.succ)
  rw [map_sub, map_sub, hh, delta_lowerB_pair_r2]

private theorem delta_upperN_r2 (Q : (Vertex 4 → K) → K) (c : Fin 4) (t : InitRingR2 K)
    (m : Fin 5) (v : Vertex 4) :
    deltaMapR2 c (upperN4 Q t m v) =
      ((upperCodeR2 m v).map (Sum.map (deltaRepR2 c) (faceRepR2 c))).elim (deltaMapR2 c t)
        (Sum.elim X (fun k ↦ -deltaMapR2 c (lowerB4 Q k))) := by
  unfold upperN4 upperCodeR2
  split_ifs with hlt heq
  · simp [deltaMapR2]
  · simp only [Option.map_some, Sum.map_inr, Option.elim_some, Sum.elim_inr, map_neg]
    dsimp only [faceRepR2]
    split_ifs with h
    · rw [h, delta_lowerB_pair_r2]
    · rfl
  · rfl

private theorem delta_upperD_r2 (Q : (Vertex 4 → K) → K) (c : Fin 4) (t : InitRingR2 K)
    (m : Fin 5) (v : Vertex 4) :
    deltaMapR2 c (upperD4 Q t m v) =
      ((upperCodeR2 m v).map (Sum.map (deltaRepR2 c) (faceRepR2 c))).elim (deltaMapR2 c t)
        (Sum.elim (fun _ ↦ 1) (fun k ↦ deltaMapR2 c (lowerA4 Q k))) := by
  unfold upperD4 upperCodeR2
  split_ifs with hlt heq
  · simp
  · simp only [Option.map_some, Sum.map_inr, Option.elim_some, Sum.elim_inr]
    dsimp only [faceRepR2]
    split_ifs with h
    · rw [h, delta_lowerA_pair_r2]
    · rfl
  · rfl

private theorem delta_hatA_r2 (Q : MvPolynomial (Vertex 4) K) (c : Fin 4) :
    deltaMapR2 c (hatA_r2 Q c.castSucc) = deltaMapR2 c (hatA_r2 Q c.succ) := by
  unfold hatA_r2 upperA4; rw [map_homog_r2, map_homog_r2]; congr 1
  · funext v; rw [delta_upperN_r2, delta_upperN_r2, upperCode_pair_r2]
  · funext v; rw [delta_upperD_r2, delta_upperD_r2, upperCode_pair_r2]

private theorem delta_hatB_r2 (Q : MvPolynomial (Vertex 4) K) (c : Fin 4) :
    deltaMapR2 c (hatB_r2 Q c.castSucc) = deltaMapR2 c (hatB_r2 Q c.succ) := by
  unfold hatB_r2 upperB4; rw [map_homog_r2, map_homog_r2]; congr 1
  · funext v; rw [delta_upperN_r2, delta_upperN_r2, upperCode_pair_r2]
  · funext v; rw [delta_upperD_r2, delta_upperD_r2, upperCode_pair_r2]

private theorem eval_deltaMap_layered_r2 (x : Fin 4 → K) (c : Fin 4) (P : InitRingR2 K) :
    eval (layB (x 0) (x 1) (x 2) (x 3)) (deltaMapR2 c P) =
      eval (layB (x 0) (x 1) (x 2) (x 3)) P := by
  rw [deltaMapR2, eval_rename]
  apply congrArg (fun y : InitialData 4 K ↦ MvPolynomial.eval y P)
  funext M
  have hw : weight (deltaRepR2 c M).1 = weight M.1 := weight_deltaVertexR2 c M.1
  simp only [Function.comp_apply, layB, w3PerturbInit]; simp [hw]

/-- **Rank-14 L1 Nonvanishing Theorem:**
If `S : Vertex 5 → Fin 14 → K` is a linear lift into the symmetric tangent space `TΔ_pair`
whose `regM Q y0 face` image hits all 14 rows `drop.succAbove j`, then `deltaMapR2 pair (hatA Q face)`
and `deltaMapR2 pair (hatB Q face)` cannot both be zero! -/
theorem delta_nonzero_of_rank14_symLift [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (pair : Fin 4) (face : Fin 5) (drop : Fin 15)
    (S : Vertex 5 → Fin 14 → K)
    (hS_sym : ∀ (M : InitialVertex 4) (j : Fin 14), S (deltaRepR2 pair M).1 j = S M.1 j)
    (hS_lift : ∀ (z : Fin 14 → K) (j : Fin 14),
      RegCascade.act (regM Q (layB (x 0) (x 1) (x 2) (x 3)) face) (RegCascade.act S z)
        (drop.succAbove j) = z j) :
    deltaMapR2 pair (hatA_r2 Q face) ≠ 0 ∨ deltaMapR2 pair (hatB_r2 Q face) ≠ 0 := by
  by_contra hboth; push Not at hboth
  obtain ⟨hA0, hB0⟩ := hboth
  set y0 := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hreg : ∀ m, eval (lower4 y0 m) (pderiv top4V Q) ≠ 0 := fun m ↦ by
    rw [(eval_layB_A_B hMA x m).1]; exact hAx
  have hU : ∀ i, upLimB y0 (lowVal Q y0) i = U := fun i ↦ upLimB_layB_eq_layU hMA h.hΔ hαx hAx i
  obtain ⟨hcop, -, -, -, -, hF0, hF1, -⟩ := sing_reg_setup h hαx hAx
  obtain ⟨hclrA, hclrB⟩ := taylorR2_clear_upper hMA hreg hU face
  -- Show `pullSer S (taylorR2 y0 (deltaMapR2 pair P)) = pullSer S (taylorR2 y0 P)`!
  have hpull_delta (P : InitRingR2 K) :
      pullSer S (taylorR2 y0 (deltaMapR2 pair P)) = pullSer S (taylorR2 y0 P) := by
    have hvar (M : InitialVertex 4) :
        pullSer S (regPath y0 (deltaRepR2 pair M)) = pullSer S (regPath y0 M) := by
      have hw : weight (deltaRepR2 pair M).1 = weight M.1 := weight_deltaVertexR2 pair M.1
      have hy : y0 (deltaRepR2 pair M) = y0 M := by simp [y0, layB, w3PerturbInit, hw]
      refine PowerSeries.ext fun n ↦ ?_
      rw [coeff_pullSer, coeff_pullSer]
      cases n with
      | zero => simp [regPath, hy]
      | succ m =>
        cases m with
        | zero =>
          simp only [regPath, map_add, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte, zero_add,
            coeff_C_mul_X, RegCascade.pull, aeval_X, RegCascade.linForm]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hS_sym M j]
        | succ m =>
          simp [regPath, coeff_C_mul_X]
    induction P using MvPolynomial.induction_on with
    | C a => simp [deltaMapR2, taylorR2, pullSer, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, pullSer_add, hp, hq]
    | mul_X p M ih =>
      simp only [deltaMapR2, taylorR2, map_mul, rename_X, aeval_X, pullSer_mul] at ih ⊢
      rw [ih, hvar M]
  have hA_zero : pullSer S (taylorR2 y0 (hatA_r2 Q face)) = 0 := by
    rw [← hpull_delta, hA0, map_zero, pullSer_zero]
  have hB_zero : pullSer S (taylorR2 y0 (hatB_r2 Q face)) = 0 := by
    rw [← hpull_delta, hB0, map_zero, pullSer_zero]
  set μf := ∏ m ∈ Finset.univ.erase face, taylorR2 y0 (lowerA4 (polyFn Q) m)
  have hμ_ne : pullSer S μf ≠ 0 := by
    intro hz
    have hc := congrArg PowerSeries.constantCoeff hz
    rw [map_zero, constantCoeff_pullSer, map_prod] at hc
    have hterm (m : Fin 5) : PowerSeries.constantCoeff (taylorR2 y0 (lowerA4 (polyFn Q) m)) =
        C (eval x (allDegA Q)) := by
      rw [constantCoeff_taylorR2, eval_lowerA4 (multiAffine4_polyFn hMA)]
      have hs : slope4 (polyFn Q) (lower4 y0 m) = eval (lower4 y0 m) (pderiv top4V Q) := by
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y0 m) 1
        have h0 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y0 m) 0
        unfold slope4 polyFn; linear_combination h1 - h0
      rw [hs, (eval_layB_A_B hMA x m).1]
    rw [Finset.prod_congr rfl fun m _ ↦ hterm m, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ face), Finset.card_univ, Fintype.card_fin,
      map_pow] at hc
    simp only [RegCascade.pull, aeval_C, MvPolynomial.algebraMap_eq] at hc
    have hev := congrArg (eval (0 : Fin 14 → K)) hc
    rw [map_zero, map_pow, eval_C] at hev
    exact pow_ne_zero 4 hAx hev
  let Ψ : Fin 15 → Ser (Fin 14) K := fun r ↦ pullSer S (regF Q y0 U face r)
  have hΨA : aeval Ψ (regPsi U (pderiv top4V Q)) = 0 := by
    have h1 := congrArg (pullSer S) hclrA
    rw [hA_zero, pullSer_mul, pullSer_aeval] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hμ_ne
  have hΨB : aeval Ψ (regPsi U (killVarBT top4V Q)) = 0 := by
    have h1 := congrArg (pullSer S) hclrB
    rw [hB_zero, pullSer_mul, pullSer_aeval] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hμ_ne
  have hΨg : ∀ r, IsGraded (Ψ r) := fun r ↦ isGraded_pullSer S (isGraded_regF hreg face r)
  have hΨ0 : ∀ r, PowerSeries.constantCoeff (Ψ r) = 0 := fun r ↦ by
    dsimp only [Ψ]; rw [constantCoeff_pullSer, hF0 face r, map_zero]
  have hΨ1 : ∀ j : Fin 14, PowerSeries.coeff 1 (Ψ (drop.succAbove j)) = X j := fun j ↦ by
    rw [coeff_pullSer, hF1 face (drop.succAbove j)]
    refine MvPolynomial.funext fun z ↦ ?_
    rw [RegCascade.eval_pull, RegCascade.eval_linForm, eval_X]
    exact hS_lift z j
  exact false_of_rank14_vanish hcop drop Ψ hΨg hΨ0 hΨ1 hΨA hΨB

/-- Arbitrary-order usability transfer from `taylorR2_clear_upper` and `G_c * hatR_d = G_d * hatR_c`. -/
private theorem transfer_lowest_r2 {σ τ ι : Type*} [Fintype σ] [Fintype τ]
    (F : ι → σ → Ser τ K) (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0)
    (M : ι → σ → τ → K) (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    (G μ : ι → Ser τ K) (γ : ι → K) (m0 : K) (hm0 : m0 ≠ 0)
    (hG0 : ∀ i, PowerSeries.constantCoeff (G i) = C (γ i))
    (hμ0 : ∀ i, PowerSeries.constantCoeff (μ i) = C m0)
    {P : MvPolynomial σ K} {a : ℕ} (hP : P ∈ idealOfVars σ K ^ a) (c d : ι)
    (hcr : μ d * aeval (F d) P * G c = μ c * aeval (F c) P * G d) :
    C (γ c) * RegCascade.pull (M d) (homogeneousComponent a P) =
      C (γ d) * RegCascade.pull (M c) (homogeneousComponent a P) := by
  obtain ⟨ρc, hρc, hρc0⟩ := RegCascade.aeval_ser_order (hF0 c) hP
  obtain ⟨ρd, hρd, hρd0⟩ := RegCascade.aeval_ser_order (hF0 d) hP
  rw [funext (hF1 c)] at hρc0
  rw [funext (hF1 d)] at hρd0
  change PowerSeries.constantCoeff ρc = RegCascade.pull (M c) _ at hρc0
  change PowerSeries.constantCoeff ρd = RegCascade.pull (M d) _ at hρd0
  rw [hρc, hρd] at hcr
  have hred : μ d * ρd * G c = μ c * ρc * G d := by
    apply mul_left_cancel₀ (pow_ne_zero a (PowerSeries.X_ne_zero : (PowerSeries.X : Ser τ K) ≠ 0))
    linear_combination hcr
  have he := congrArg PowerSeries.constantCoeff hred
  simp only [map_mul, hG0, hμ0, hρc0, hρd0] at he
  have hmC : (C m0 : MvPolynomial τ K) ≠ 0 := by
    intro hz
    have h := congrArg (eval (0 : τ → K)) hz
    exact hm0 (by simpa only [eval_C, map_zero] using h)
  apply mul_left_cancel₀ hmC
  linear_combination he

/-! ## Section 4: Exact Symmetric Rank-14 Lifts for R2 and Unconditional R2 Exclusion -/

section R2Close

variable [CharZero K]

private def r2SymLift0 (P c : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, y 0, y 0, 0, 0, 0, y 1, y 2, y 3, (y 11) / P + (y 13) / P + (-y 12) / P, y 2, y 3,
    (y 11) / P + (y 13) / P + (-y 12) / P, y 2 + -y 1 + (y 14) / P + -c * y 0,
    y 2 + -y 1 + (y 13) / P + -c * y 0, y 3 + -y 1 + (y 12) / P + -c * y 0,
    y 10, y 9, y 8, y 7, y 6, y 5, y 7, y 6, y 5, 0]

private def r2SymLift1 (P c : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, y 0, y 0, 0, 0,
    y 2 + y 4 + -y 3 + (y 12) / P + (y 14) / P + (-y 11) / P + (-y 13) / P,
    y 2 + y 4 + -y 3 + (y 12) / P + (y 14) / P + (-y 11) / P + (-y 13) / P,
    (y 14) / P, (y 13) / P, y 2, y 3, y 4, y 3, y 4,
    y 3 + -y 2 + (y 11) / P + -c * y 0,
    y 10, y 9, y 8, y 9, y 8, 0, y 7, y 6, y 5, y 5]

private def r2SymLift2 (P c : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, 0, y 0, y 0, 0,
    y 2 + -y 3 + c * y 0 + (y 14) / P,
    y 2 + y 4 + -y 3 + (y 12) / P + (y 14) / P + (-y 11) / P + (-y 13) / P,
    y 2 + y 4 + -y 3 + (y 12) / P + (y 14) / P + (-y 11) / P + (-y 13) / P,
    (y 12) / P, y 2, y 2, (y 11) / P, y 3, y 4, y 4,
    y 10, y 10, 0, y 9, y 8, y 8, y 7, y 6, y 6, y 5]

private def r2SymLift3 (P c : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, 0, 0, y 0, y 0,
    y 2 + -y 4 + c * y 0 + (y 13) / P,
    y 3 + -y 4 + c * y 0 + (y 12) / P,
    (y 12) / P + (y 14) / P + (-y 13) / P,
    (y 12) / P + (y 14) / P + (-y 13) / P,
    y 3 + -y 4 + c * y 0 + (y 11) / P, y 2, y 2, y 3, y 3, y 4,
    0, y 10, y 10, y 9, y 9, y 8, y 7, y 7, y 6, y 5]

private def r2SymLiftPair (pair : Fin 4) (P c : K) (y : Fin 15 → K) : Fin 26 → K :=
  match pair with
  | ⟨0, _⟩ => r2SymLift0 P c y
  | ⟨1, _⟩ => r2SymLift1 P c y
  | ⟨2, _⟩ => r2SymLift2 P c y
  | ⟨3, _⟩ => r2SymLift3 P c y

private def r2SymFace : Fin 4 → Fin 5 := ![1, 1, 3, 3]
private def r2SymDrop : Fin 4 → Fin 15 := ![4, 1, 1, 1]

private theorem v5InitIdx_isSome_of_lt4 :
    ∀ u : Vertex 5, Cube.weight u < 4 → (v5InitIdx u).isSome = true := by decide

private def r2DeltaIdx (pair : Fin 4) (k : Fin 26) : Fin 26 :=
  match pair.val, k.val with
  | 0, 1 => 2 | 0, 7 => 10 | 0, 8 => 11 | 0, 9 => 12 | 0, 19 => 22 | 0, 20 => 23 | 0, 21 => 24
  | 1, 2 => 3 | 1, 6 => 7 | 1, 11 => 13 | 1, 12 => 14 | 1, 17 => 19 | 1, 18 => 20 | 1, 24 => 25
  | 2, 3 => 4 | 2, 7 => 8 | 2, 10 => 11 | 2, 14 => 15 | 2, 16 => 17 | 2, 20 => 21 | 2, 23 => 24
  | 3, 4 => 5 | 3, 8 => 9 | 3, 11 => 12 | 3, 13 => 14 | 3, 17 => 18 | 3, 19 => 20 | 3, 22 => 23
  | _, _ => k

private theorem v5InitIdx_deltaVertex :
    ∀ pair : Fin 4, ∀ u : Vertex 5,
      v5InitIdx (deltaVertexR2 pair u) = (v5InitIdx u).map (r2DeltaIdx pair) := by decide

private theorem r2SymLift_sym (pair : Fin 4) (P c : K) (y : Fin 15 → K) (M : InitialVertex 4) :
    embedV5 (r2SymLiftPair pair P c y) (deltaRepR2 pair M).1 =
      embedV5 (r2SymLiftPair pair P c y) M.1 := by
  have h1 : ∃ k : Fin 26, v5InitIdx M.1 = some k :=
    Option.isSome_iff_exists.mp (v5InitIdx_isSome_of_lt4 M.1 M.2)
  obtain ⟨k, hk⟩ := h1
  have h2 : v5InitIdx (deltaRepR2 pair M).1 = some (r2DeltaIdx pair k) := by
    change v5InitIdx (deltaVertexR2 pair M.1) = _
    rw [v5InitIdx_deltaVertex, hk]; rfl
  unfold embedV5
  rw [hk, h2]; simp only [Option.elim_some]
  fin_cases pair
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl

private theorem r2_lowCol_c : ∀ i r, tauLowCol i r =
  (![![1, 6, 7, 8, 9, 21, 20, 19, 18, 17, 16], ![2, 6, 10, 11, 12, 24, 23, 22, 18, 17, 16], ![3, 7,
    10, 13, 14, 25, 23, 22, 20, 19, 16], ![4, 8, 11, 13, 15, 25, 24, 22, 21, 19, 17], ![5, 9, 12,
    14, 15, 25, 24, 23, 21, 20, 18]]) i r := by decide

private theorem r2_w3Col_c : ∀ i r, tauW3Col i r =
  (![![0, 2, 3, 4, 5, 15, 14, 13, 12, 11, 10, 25, 24, 23, 22], ![0, 1, 3, 4, 5, 15, 14, 13, 9, 8, 7,
    25, 21, 20, 19], ![0, 1, 2, 4, 5, 15, 12, 11, 9, 8, 6, 24, 21, 18, 17], ![0, 1, 2, 3, 5, 14, 12,
    10, 9, 7, 6, 23, 20, 18, 16], ![0, 1, 2, 3, 4, 13, 11, 10, 8, 7, 6, 22, 19, 17, 16]]) i r := by
  decide

private theorem r2Mat1_apply_c (P c : K) (n : Fin 26 → K) :
    r2Mat P c 1 *ᵥ n =
      ![n 2, n 6, n 10, n 11, n 12, n 24, n 23, n 22, n 18, n 17, n 16,
        c * P * n 3 + -c * P * n 4 + P * n 10 + -P * n 11 + P * n 12 + -P * n 14 + P * n 15,
        c * P * n 2 + -c * P * n 4 + P * n 6 + -P * n 8 + P * n 9 + -P * n 12 + P * n 15,
        c * P * n 2 + -c * P * n 3 + P * n 6 + -P * n 7 + P * n 9 + -P * n 12 + P * n 14,
        c * P * n 2 + -c * P * n 3 + P * n 6 + -P * n 7 + P * n 8 + -P * n 11 + P * n 13] := by
  funext r; fin_cases r
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 0
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 1
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 2
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 3
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 4
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 5
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 6
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 7
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 8
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 9
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 10
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 0 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 1 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 2 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 3 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private theorem r2Mat3_apply_c (P c : K) (n : Fin 26 → K) :
    r2Mat P c 3 *ᵥ n =
      ![n 4, n 8, n 11, n 13, n 15, n 25, n 24, n 22, n 21, n 19, n 17,
        c * P * n 3 + -c * P * n 4 + P * n 10 + -P * n 11 + P * n 12 + -P * n 14 + P * n 15,
        c * P * n 3 + -c * P * n 4 + P * n 7 + -P * n 8 + P * n 9 + -P * n 14 + P * n 15,
        c * P * n 2 + -c * P * n 4 + P * n 6 + -P * n 8 + P * n 9 + -P * n 12 + P * n 15,
        c * P * n 2 + -c * P * n 3 + P * n 6 + -P * n 7 + P * n 8 + -P * n 11 + P * n 13] := by
  funext r; fin_cases r
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 0
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 1
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 2
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 3
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 4
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 5
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 6
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 7
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 8
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 9
  · simpa [r2Mat, r2_lowCol_c] using tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 10
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 0 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 1 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 2 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 3 using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col_c, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private theorem r2SymLift_image (pair : Fin 4) (P c : K) (hP : P ≠ 0) (y : Fin 15 → K)
    (j : Fin 14) :
    (r2Mat P c (r2SymFace pair) *ᵥ r2SymLiftPair pair P c y) ((r2SymDrop pair).succAbove j) =
      y ((r2SymDrop pair).succAbove j) := by
  fin_cases pair
  · change (r2Mat P c 1 *ᵥ r2SymLift0 P c y) ((4 : Fin 15).succAbove j) = y ((4 : Fin 15).succAbove j)
    rw [r2Mat1_apply_c]
    fin_cases j <;> simp [r2SymLift0, Fin.succAbove] <;> field_simp [hP] <;> ring
  · change (r2Mat P c 1 *ᵥ r2SymLift1 P c y) ((1 : Fin 15).succAbove j) = y ((1 : Fin 15).succAbove j)
    rw [r2Mat1_apply_c]
    fin_cases j <;> simp [r2SymLift1, Fin.succAbove] <;> field_simp [hP] <;> ring
  · change (r2Mat P c 3 *ᵥ r2SymLift2 P c y) ((1 : Fin 15).succAbove j) = y ((1 : Fin 15).succAbove j)
    rw [r2Mat3_apply_c]
    fin_cases j <;> simp [r2SymLift2, Fin.succAbove] <;> field_simp [hP] <;> ring
  · change (r2Mat P c 3 *ᵥ r2SymLift3 P c y) ((1 : Fin 15).succAbove j) = y ((1 : Fin 15).succAbove j)
    rw [r2Mat3_apply_c]
    fin_cases j <;> simp [r2SymLift3, Fin.succAbove] <;> field_simp [hP] <;> ring

private theorem r2SymLiftPair_add (pair : Fin 4) (P c : K) (y₁ y₂ : Fin 15 → K) :
    r2SymLiftPair pair P c (y₁ + y₂) = r2SymLiftPair pair P c y₁ + r2SymLiftPair pair P c y₂ := by
  fin_cases pair
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift0] <;> ring
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift1] <;> ring
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift2] <;> ring
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift3] <;> ring

private theorem r2SymLiftPair_smul (pair : Fin 4) (P c a : K) (y₁ : Fin 15 → K) :
    r2SymLiftPair pair P c (a • y₁) = a • r2SymLiftPair pair P c y₁ := by
  fin_cases pair
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift0] <;> ring
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift1] <;> ring
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift2] <;> ring
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift3] <;> ring

private theorem r2SymLiftPair_zero (pair : Fin 4) (P c : K) :
    r2SymLiftPair pair P c 0 = 0 := by
  fin_cases pair
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift0]
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift1]
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift2]
  · funext k; fin_cases k <;> simp [r2SymLiftPair, r2SymLift3]

/-- **Unconditional R2 Matrix Exclusion:** at any regular layered point whose Jacobian matches
`r2Mat P c`, `SingData Q` yields `False` (with NO auxiliary U/S/L1/order-two hypotheses). -/
theorem false_of_r2_matrix [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (P c : K) (hP : P ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      r2Mat P c i *ᵥ restrictV5 η) : False := by
  classical
  set y0 := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  have hcand := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hcand.multiAffine
  have hreg : ∀ m, eval (lower4 y0 m) (pderiv top4V Q) ≠ 0 := fun m ↦ by
    rw [(eval_layB_A_B hMA x m).1]; exact hAx
  have hU : ∀ i, upLimB y0 (lowVal Q y0) i = U := fun i ↦ upLimB_layB_eq_layU hMA h.hΔ hαx hAx i
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  have honto : ∀ i ∈ (r2Faces : Set (Fin 5)),
      Function.Surjective (RegCascade.act (regM Q y0 i)) := by
    intro i hi y
    obtain ⟨n, hn⟩ := r2_onto P c hP i hi y
    exact ⟨embedV5 n, (regM_embedV5 hG n i).trans hn⟩
  -- Reduced cleared factorization `hatA = G * D`, `hatB = -G * N`.
  obtain ⟨N, D, G, -, -, hfacA, hfacB⟩ :=
    cleared_reduced_r2 hMA hcand.irreducible (hcand.fullSupport top4V) hcand.consistent
  -- Arbitrary-onto local unit at anchor face 1 ∈ r2Faces!
  have hγ1 : eval y0 (G 1) ≠ 0 :=
    anchor_unit_of_onto h hαx hAx hfacA hfacB (honto 1 (by decide))
  -- Four adjacent links from rank-14 symmetric lifts `r2SymLift0..3`!
  have hlink : ∀ pair : Fin 4, eval y0 (G pair.castSucc) = eval y0 (G pair.succ) := by
    intro pair
    let drop := r2SymDrop pair
    let face := r2SymFace pair
    -- Build the `Vertex 5 × Fin 14` matrix `S` from `embedV5 ∘ r2SymLiftPair pair P c`!
    let S : Vertex 5 → Fin 14 → K := fun v j ↦
      embedV5 (r2SymLiftPair pair P c (Pi.single (drop.succAbove j) 1)) v
    let yOfZ (z : Fin 14 → K) : Fin 15 → K :=
      fun r ↦ if hr : r = drop then 0 else z (Fin.exists_succAbove_eq hr).choose
    have hyOfZ_succ (z : Fin 14 → K) (j : Fin 14) : yOfZ z (drop.succAbove j) = z j := by
      have hne : drop.succAbove j ≠ drop := Fin.succAbove_ne drop j
      simp only [yOfZ, dif_neg hne]
      congr 1
      exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
    have hS_act (z : Fin 14 → K) :
        RegCascade.act S z = embedV5 (r2SymLiftPair pair P c (yOfZ z)) := by
      have hsum_lift : ∀ (f : Fin 14 → Fin 15 → K),
          r2SymLiftPair pair P c (∑ j : Fin 14, f j) =
            ∑ j : Fin 14, r2SymLiftPair pair P c (f j) := fun f ↦ by
        induction (Finset.univ : Finset (Fin 14)) using Finset.induction_on with
        | empty => simpa using r2SymLiftPair_zero pair P c
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, r2SymLiftPair_add, ih]
      have h1 : RegCascade.act S z =
          embedV5 (r2SymLiftPair pair P c (∑ j : Fin 14, z j • Pi.single (drop.succAbove j) 1)) := by
        rw [hsum_lift]
        funext v
        simp only [RegCascade.act, S]
        rw [show embedV5 (∑ j : Fin 14, r2SymLiftPair pair P c (z j • Pi.single (drop.succAbove j) 1)) v =
            ∑ j : Fin 14, embedV5 (r2SymLiftPair pair P c (z j • Pi.single (drop.succAbove j) 1)) v by
          unfold embedV5; cases v5InitIdx v <;> simp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [r2SymLiftPair_smul, mul_comm]
        unfold embedV5; cases v5InitIdx v <;> simp
      rw [h1]
      congr 2
      funext r
      by_cases hr : r = drop
      · subst hr; simp [yOfZ, Fin.succAbove_ne]
      · obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hr
        rw [hyOfZ_succ, Finset.sum_apply, Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne
          have hne' : drop.succAbove j₀ ≠ drop.succAbove j := fun he ↦
            hne (Fin.succAbove_right_injective he).symm
          simp [Pi.single_eq_of_ne hne']
        · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
    have hnv : deltaMapR2 pair (hatA_r2 Q face) ≠ 0 ∨ deltaMapR2 pair (hatB_r2 Q face) ≠ 0 := by
      refine delta_nonzero_of_rank14_symLift h hαx hAx pair face drop S ?_ ?_
      · intro M j; exact r2SymLift_sym pair P c _ M
      · intro z j
        rw [hS_act z, regM_embedV5 hG]
        change (r2Mat P c (r2SymFace pair) *ᵥ r2SymLiftPair pair P c (yOfZ z))
          ((r2SymDrop pair).succAbove j) = z j
        rw [r2SymLift_image pair P c hP _ j, hyOfZ_succ]
    -- Use `hnv` to cancel `deltaMapR2 pair D` or `deltaMapR2 pair N`!
    have hGeq : deltaMapR2 pair (G pair.castSucc) = deltaMapR2 pair (G pair.succ) := by
      rcases hnv with hA_nv | hB_nv
      · have hD_nv : deltaMapR2 pair D ≠ 0 := fun h0 ↦ hA_nv (by rw [hfacA face, map_mul, h0, mul_zero])
        apply mul_right_cancel₀ hD_nv
        rw [← map_mul, ← map_mul, ← hfacA, ← hfacA, delta_hatA_r2]
      · have hN_nv : deltaMapR2 pair N ≠ 0 := fun h0 ↦ hB_nv (by rw [hfacB face, map_mul, h0, mul_zero])
        have hneg : -(deltaMapR2 pair (G pair.castSucc) * deltaMapR2 pair N) =
            -(deltaMapR2 pair (G pair.succ) * deltaMapR2 pair N) := by
          rw [← neg_mul, ← neg_mul, ← map_neg, ← map_neg, ← map_mul, ← map_mul, ← hfacB, ← hfacB,
            delta_hatB_r2]
        exact mul_right_cancel₀ hN_nv (neg_injective hneg)
    have he := congrArg (eval y0) hGeq
    dsimp only [y0] at he ⊢
    simpa only [eval_deltaMap_layered_r2] using he
  have hγ_all (i : Fin 5) : eval y0 (G i) = eval y0 (G 1) := by
    have h01 := hlink 0; have h12 := hlink 1; have h23 := hlink 2; have h34 := hlink 3
    fin_cases i
    · exact h01
    · rfl
    · exact h12.symm
    · exact h23.symm.trans h12.symm
    · exact h34.symm.trans (h23.symm.trans h12.symm)
  -- Arbitrary-order transfer of usability from face 1 to ALL 5 faces!
  set μ : Fin 5 → Ser (Vertex 5) K := fun i ↦
    ∏ m ∈ Finset.univ.erase i, taylorR2 y0 (lowerA4 (polyFn Q) m)
  have hμ0 (i : Fin 5) : PowerSeries.constantCoeff (μ i) = C ((eval x (allDegA Q)) ^ 4) := by
    rw [map_prod]
    have hterm (m : Fin 5) : PowerSeries.constantCoeff (taylorR2 y0 (lowerA4 (polyFn Q) m)) =
        C (eval x (allDegA Q)) := by
      rw [constantCoeff_taylorR2, eval_lowerA4 (multiAffine4_polyFn hMA)]
      have hs : slope4 (polyFn Q) (lower4 y0 m) = eval (lower4 y0 m) (pderiv top4V Q) := by
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y0 m) 1
        have h0 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 y0 m) 0
        unfold slope4 polyFn; linear_combination h1 - h0
      rw [hs, (eval_layB_A_B hMA x m).1]
    rw [Finset.prod_congr rfl fun m _ ↦ hterm m, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, map_pow]
  have husable : ∀ (H : Fin 5 → InitRingR2 K) (P0 : MvPolynomial (Fin 15) K) (a : ℕ),
      (∀ d, H d * G 1 = H 1 * G d) →
      (∀ i, taylorR2 y0 (H i) = μ i * aeval (regF Q y0 U i) P0) →
      P0 ∈ idealOfVars (Fin 15) K ^ a →
      homogeneousComponent a P0 ≠ 0 →
      ∀ i ∈ (Set.univ : Set (Fin 5)),
        RegCascade.pull (regM Q y0 i) (homogeneousComponent a P0) ≠ 0 := by
    intro H P0 a hfac hclr hPa hL i _
    have h1_ne : RegCascade.pull (regM Q y0 1) (homogeneousComponent a P0) ≠ 0 :=
      RegCascade.pull_ne_zero (honto 1 (by decide)) hL
    have hc := congrArg (taylorR2 y0) (hfac i)
    rw [map_mul, map_mul, hclr i, hclr 1] at hc
    have htr := transfer_lowest_r2 (regF Q y0 U) hF0 (regM Q y0) hF1
      (fun j ↦ taylorR2 y0 (G j)) μ (fun j ↦ eval y0 (G j)) ((eval x (allDegA Q)) ^ 4)
      (pow_ne_zero 4 hAx) (fun j ↦ constantCoeff_taylorR2 y0 (G j)) hμ0 hPa 1 i hc
    rw [hγ_all i] at htr
    intro hz
    rw [hz, mul_zero] at htr
    exact mul_ne_zero (by intro hC; exact hγ1 (by simpa using congrArg (eval 0) hC)) h1_ne htr.symm
  -- Full closure from `r2_full_closure`!
  have hclos : ∀ T : Submodule K (Fin 15 → K),
      (∀ i ∈ (r2Faces : Set (Fin 5)), ∀ j ∈ (Set.univ : Set (Fin 5)), ∀ n : Vertex 5 → K,
        RegCascade.act (regM Q y0 j) n ∈ T → RegCascade.act (regM Q y0 i) n ∈ T) →
      ∀ e : Fin 15 → K, ∑ v : Fin 15, (0 : Fin 15 → K) v * e v = 0 → e ∈ T := by
    intro T hT e _
    apply r2_full_closure P c hP T _ e
    intro i hi j n hn
    have hmem : RegCascade.act (regM Q y0 j) (embedV5 n) ∈ T := by rwa [regM_embedV5 hG]
    have hm := hT i hi j (Set.mem_univ j) (embedV5 n) hmem
    rwa [regM_embedV5 hG] at hm
  -- Split on order of `A` vs `B` and apply `RegCascade.reg_false_of_order`!
  have hAne : regPsi U (pderiv top4V Q) ≠ 0 :=
    RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hBne : regPsi U (killVarBT top4V Q) ≠ 0 :=
    RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := RegCascade.exists_order hAne
  obtain ⟨b, hBb, hLb, -⟩ := RegCascade.exists_order hBne
  rcases le_total a b with hab | hba
  · exact RegCascade.reg_false_of_order (regF Q y0 U) hF0 (regM Q y0) hF1 hcop hA0 a hAa
      (Ideal.pow_le_pow_right hab hBb) hLa (r2Faces : Set (Fin 5)) Set.univ (Set.subset_univ _)
      (fun i _ j _ ↦ hcr i j) honto
      (husable (hatA_r2 Q) (regPsi U (pderiv top4V Q)) a
        (fun d ↦ by rw [hfacA d, hfacA 1]; ring)
        (fun i ↦ (taylorR2_clear_upper hMA hreg hU i).1) hAa hLa)
      0 hclos
  · exact RegCascade.reg_false_of_order (regF Q y0 U) hF0 (regM Q y0) hF1 hcop.symm hB0 b hBb
      (Ideal.pow_le_pow_right hba hAa) hLb (r2Faces : Set (Fin 5)) Set.univ (Set.subset_univ _)
      (fun i _ j _ ↦ by linear_combination hcr j i) honto
      (husable (hatB_r2 Q) (regPsi U (killVarBT top4V Q)) b
        (fun d ↦ by rw [hfacB d, hfacB 1]; ring)
        (fun i ↦ (taylorR2_clear_upper hMA hreg hU i).2) hBb hLb)
      0 hclos

/-- **Unconditional Pointwise R2 Exclusion:** R2 is impossible at any regular layered point,
for any middle singleton parameter `c = C / P` (including `c = 0`). -/
theorem false_of_w3Zero_R2 [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {P c : K} (hP : P ≠ 0)
    (hc : normC Q x = P • moveC c)
    (ha : ∀ r : Fin 6, normA Q x r = r2Sign r * P)
    (hg : normG Q x = 0) : False := by
  have hgrad : cagVec (normC Q x) (normA Q x) (normG Q x) = r2Grad P c := by
    rw [hc, hg]
    funext r
    fin_cases r <;> simp [cagVec, ha, r2Sign, r2Grad, moveC]
  apply false_of_r2_matrix h hαx hAx P c hP
  intro η i
  have hm := tauUp_eq_tauMat_of_hW123
    (tauUp_layB_lagW3_eq_w123_of_splitProfX
      (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine h.hΔ hαx hAx) η i
  change _ = tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ
    restrictV5 η at hm
  simpa only [hgrad, r2Mat] using hm

/-- **Unconditional Global R2 Exclusion:** wires `IsGlobalR2 Q` directly to `false_of_w3Zero_R2`. -/
theorem false_of_isGlobalR2 [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hR2 : IsGlobalR2 Q) : False := by
  obtain ⟨hc0, hc3, hP_ne, hpt⟩ := hR2
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    h.hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := by
    intro h0
    have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
      unfold allDegA
      rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
        mul_one]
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
    exact h.hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
      (h1.symm.trans (map_zero _).symm))
  have hprod_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) * allDegA Q *
      clearedGradX Q (w2V 5) ≠ 0 := mul_ne_zero (mul_ne_zero hα4 hA_ne) hP_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hPx⟩ := hx
  obtain ⟨hC12, ha⟩ := hpt x hαx hAx
  have hP0_ne : normA Q x 5 ≠ 0 := by
    intro h0; apply hPx
    rw [eval_clearedGradX Q (w2V 5) x hαx]
    have hp0 : eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0 := by
      unfold normA at h0; field_simp [hAx] at h0; rw [mul_zero] at h0; exact neg_eq_zero.mp h0
    rw [hp0, mul_zero]
  have hg0 : normG Q x = 0 := by
    funext q
    have h0 := congrArg (eval x) (hw3 q)
    rw [map_zero, eval_clearedGradX Q _ x hαx] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    simp [normG, hp0]
  have hc0x : normC Q x 0 = 0 := by
    have h0 := congrArg (eval x) hc0
    rw [map_zero, eval_clearedGradX Q _ x hαx] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    simp [normC, hp0]
  have hc3x : normC Q x 3 = 0 := by
    have h0 := congrArg (eval x) hc3
    rw [map_zero, eval_clearedGradX Q _ x hαx] at h0
    have hp0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
    simp [normC, hp0]
  set P0 := normA Q x 5
  set c0 := normC Q x 1 / P0
  have hc_eq : normC Q x = P0 • moveC c0 := by
    funext i; fin_cases i
    · simp [moveC, hc0x]
    · simp [moveC, c0, mul_div_cancel₀ _ hP0_ne]
    · have h2 : normC Q x 2 = -normC Q x 1 := by linear_combination hC12
      simp [moveC, h2, c0, mul_div_cancel₀ _ hP0_ne]
    · simp [moveC, hc3x]
  exact false_of_w3Zero_R2 h hαx hAx hP0_ne hc_eq ha hg0

end R2Close

#print axioms exists_graded_inverse
#print axioms exists_bezout_elim_var
#print axioms false_of_graded_common_factor
#print axioms false_of_rank14_vanish
#print axioms anchor_unit_of_onto
#print axioms delta_nonzero_of_rank14_symLift
#print axioms false_of_r2_matrix
#print axioms false_of_w3Zero_R2
#print axioms false_of_isGlobalR2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
